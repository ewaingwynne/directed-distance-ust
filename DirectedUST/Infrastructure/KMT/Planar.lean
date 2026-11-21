module

public import DirectedUST.Infrastructure.KMT.PlanarStep
public import DirectedUST.Infrastructure.KMT.PlanarGlue
public import DirectedUST.Infrastructure.Brownian.Planar
public import DirectedUST.Infrastructure.Brownian.Rotation
public import DirectedUST.Infrastructure.Brownian.Wiener
public import DirectedUST.Frozen.Probability.IsCouplingSeq
import Mathlib.Probability.Independence.Integration

/-!
# Planar KMT couplings (K15): `exists_kmt_coupling`

Non-vacuity witness of the frozen predicates `DirectedUST.IsCouplingSeq` and
`DirectedUST.KMTMoment` (Proposition 7.2 / Lemma 7.3).

On `PlanarSpace` (`Brownian/Planar.lean`) let `L = pW true`, `R = pW false` be independent Brownian motions
and `U = (L + R)/√2`, `V = (L - R)/√2` their rotation (independent Brownian motions,
`isBrownianReal_rotate`).  For each `n` the sample space is `PlanarSpace` times four `±1` step
sequences `(dU, dV), (dL, dR)`, with probability measure `planarMeasure ⊗ₘ kerAll κ n` where the
four draws are conditionally independent with kernels `κ n` (the 1-D KMT kernel, `kernel_pkg`)
applied to the integer skeletons of `U`, `V`, `L`, `R` (`drawKer`).

* the `ℤ²`-walk `planarZ` is `stepOf (dU i, dV i)` (so `L + R` and `L - R` coordinates are the
  `U`- and `V`-sign walks) and the pair `planarS` is `(dL i, dR i)`;
* `isCouplingSeq_planar`: the laws (`hasLaw_drawsUV`, `hasLaw_drawsWW`: conditional independence
  plus independence of the skeletons gives the product law), the Brownian marginals and the
  independence of `L`, `R`;
* `kmtMoment_planar`: rotation is an isometry, `|√2 Z_j - (L_j, R_j)| ≤ |walk_U - U_j| + |walk_V - V_j|`,
  then `exp(b (x + y)) ≤ exp(2 b x) + exp(2 b y)` reduces both moments to two 1-D bounds
  (no independence between the two coordinate couplings is needed);
* `DrawPkg` is the (non-vacuous: `kernel_pkg`) package of 1-D hypotheses used by the
  conditional helpers; `exists_kmt_coupling` assumes nothing.
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal
open DirectedUST.Infrastructure.Brownian
open scoped ENNReal NNReal

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

/-- The base processes: two independent Brownian motions on `PlanarSpace`. -/
noncomputable def pW (c : Bool) (t : ℝ≥0) (ω : PlanarSpace) : ℝ := wB t (ω (c, true))

theorem measurable_pW (c : Bool) (t : ℝ≥0) : Measurable (pW c t) :=
  (measurable_wB t).comp (measurable_pi_apply (c, true))

theorem isBrownianReal_pW (c : Bool) : IsBrownianReal (pW c) planarMeasure :=
  show IsBrownianReal (fun t ω => wB t (ω (c, true))) planarMeasure from
    isBrownianReal_of_measurePreserving isBrownianReal_wB
      (measurePreserving_eval_infinitePi (fun _ : Bool × Bool => wMeasure) (c, true))

theorem indepFun_pW : IndepFun (fun ω t => pW true t ω) (fun ω t => pW false t ω) planarMeasure := by
  have h := iIndepFun_infinitePi (P := fun _ : Bool × Bool => wMeasure)
    (X := fun _ (η : WSpace) (t : ℝ≥0) => wB t η) (fun _ => measurable_wBPath)
  exact h.indepFun (i := (true, true)) (j := (false, true)) (by simp)

/-- The 45-degree rotations of the base processes. -/
noncomputable def pU (t : ℝ≥0) (ω : PlanarSpace) : ℝ := (pW true t ω + pW false t ω) / Real.sqrt 2

noncomputable def pV (t : ℝ≥0) (ω : PlanarSpace) : ℝ := (pW true t ω - pW false t ω) / Real.sqrt 2

theorem measurable_pU (t : ℝ≥0) : Measurable (pU t) :=
  ((measurable_pW true t).add (measurable_pW false t)).div_const _

theorem measurable_pV (t : ℝ≥0) : Measurable (pV t) :=
  ((measurable_pW true t).sub (measurable_pW false t)).div_const _

theorem rotate_pW : IsBrownianReal pU planarMeasure ∧ IsBrownianReal pV planarMeasure ∧
    IndepFun (fun ω t => pU t ω) (fun ω t => pV t ω) planarMeasure :=
  isBrownianReal_rotate (isBrownianReal_pW true) (isBrownianReal_pW false) indepFun_pW

theorem indepFun_bmSkeleton {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B C : ℝ≥0 → Ω → ℝ}
    (h : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) μ) (n : ℕ) :
    IndepFun (bmSkeleton n B) (bmSkeleton n C) μ := by
  have hm : Measurable fun (f : ℝ≥0 → ℝ) (i : Fin (n + 1)) => f ((i : ℕ) : ℝ≥0) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  exact h.comp hm hm


section Construction

variable (κ : ∀ n : ℕ, Kernel (Fin (n + 1) → ℝ) (Fin n → Bool))

/-- The kernel drawing the `±1` steps from the integer skeleton of the process `B`. -/
noncomputable def drawKer (n : ℕ) {B : ℝ≥0 → PlanarSpace → ℝ} (hB : ∀ t, Measurable (B t)) :
    Kernel PlanarSpace (Fin n → Bool) :=
  (κ n).comap (bmSkeleton n B) (measurable_bmSkeleton n hB)

/-- Two conditionally independent draws, from the rotated processes `U`, `V`. -/
noncomputable def kerUV (n : ℕ) : Kernel PlanarSpace ((Fin n → Bool) × (Fin n → Bool)) :=
  drawKer κ n measurable_pU ×ₖ drawKer κ n measurable_pV

/-- Two conditionally independent draws, from the coordinates `W₁`, `W₂`. -/
noncomputable def kerWW (n : ℕ) : Kernel PlanarSpace ((Fin n → Bool) × (Fin n → Bool)) :=
  drawKer κ n (measurable_pW true) ×ₖ drawKer κ n (measurable_pW false)

/-- The sample space of the `n`-th coupling: the planar Brownian sample and four step draws. -/
abbrev PlanarOmega (n : ℕ) : Type :=
  PlanarSpace × (((Fin n → Bool) × (Fin n → Bool)) × ((Fin n → Bool) × (Fin n → Bool)))

noncomputable def kerAll (n : ℕ) :
    Kernel PlanarSpace (((Fin n → Bool) × (Fin n → Bool)) × ((Fin n → Bool) × (Fin n → Bool))) :=
  kerUV κ n ×ₖ kerWW κ n

/-- The probability space of the `n`-th coupling. -/
noncomputable def planarP (n : ℕ) : Measure (PlanarOmega n) := planarMeasure ⊗ₘ kerAll κ n

/-- The `ℤ²`-walk steps. -/
def planarZ (n : ℕ) (ω : PlanarOmega n) : Fin n → DirectedUST.Step :=
  fun i => stepOf (ω.2.1.1 i, ω.2.1.2 i)

/-- The pair of `±1` walks. -/
def planarS (n : ℕ) (ω : PlanarOmega n) : Fin n → Bool × Bool :=
  fun i => (ω.2.2.1 i, ω.2.2.2 i)

noncomputable def planarL (_n : ℕ) (t : ℝ≥0) (ω : PlanarOmega _n) : ℝ := pW true t ω.1

noncomputable def planarR (_n : ℕ) (t : ℝ≥0) (ω : PlanarOmega _n) : ℝ := pW false t ω.1

/-- The one-dimensional kernel draws satisfy the law and moment bounds of `kmt_1d_kernel_comap`
for every Brownian motion on `PlanarSpace`. -/
def DrawPkg (b₀ b₁ K : ℝ) : Prop :=
  ∀ (n : ℕ) (B : ℝ≥0 → PlanarSpace → ℝ), IsBrownianReal B planarMeasure →
    ∀ hm : ∀ t, Measurable (B t),
      (planarMeasure ⊗ₘ drawKer κ n hm).snd = Measure.pi (fun _ : Fin n => uniformBool) ∧
      (1 ≤ n → ∫⁻ q, ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
        |(walkSum q.2 j : ℝ) - B ((j : ℕ) : ℝ≥0) q.1|)) ∂(planarMeasure ⊗ₘ drawKer κ n hm) ≤
          ENNReal.ofReal (K * (n : ℝ) ^ b₁))

variable [hκ : ∀ n, IsMarkovKernel (κ n)]

instance (n : ℕ) {B : ℝ≥0 → PlanarSpace → ℝ} (hB : ∀ t, Measurable (B t)) :
    IsMarkovKernel (drawKer κ n hB) := by unfold drawKer; infer_instance

instance (n : ℕ) : IsMarkovKernel (kerUV κ n) := by unfold kerUV; infer_instance

instance (n : ℕ) : IsMarkovKernel (kerWW κ n) := by unfold kerWW; infer_instance

instance (n : ℕ) : IsMarkovKernel (kerAll κ n) := by unfold kerAll; infer_instance

instance (n : ℕ) : IsProbabilityMeasure (planarP κ n) := by unfold planarP; infer_instance

theorem planarP_map_UV (n : ℕ) :
    (planarP κ n).map (fun ω => (ω.1, ω.2.1)) = planarMeasure ⊗ₘ kerUV κ n := by
  have := map_compProd_proj planarMeasure (kerAll κ n) (kerUV κ n) (π := Prod.fst) measurable_fst
    (fun a => by simp [kerAll, Kernel.prod_apply])
  exact this

theorem planarP_map_WW (n : ℕ) :
    (planarP κ n).map (fun ω => (ω.1, ω.2.2)) = planarMeasure ⊗ₘ kerWW κ n := by
  have := map_compProd_proj planarMeasure (kerAll κ n) (kerWW κ n) (π := Prod.snd) measurable_snd
    (fun a => by simp [kerAll, Kernel.prod_apply])
  exact this

theorem planarP_map_U (n : ℕ) :
    (planarP κ n).map (fun ω => (ω.1, ω.2.1.1)) = planarMeasure ⊗ₘ drawKer κ n measurable_pU := by
  have h1 := map_compProd_proj planarMeasure (kerUV κ n) (drawKer κ n measurable_pU)
    (π := Prod.fst) measurable_fst (fun a => by simp [kerUV, Kernel.prod_apply])
  rw [← h1, ← planarP_map_UV, Measure.map_map (measurable_id.prodMap measurable_fst)
    (measurable_fst.prodMk measurable_snd.fst)]
  rfl

theorem planarP_map_V (n : ℕ) :
    (planarP κ n).map (fun ω => (ω.1, ω.2.1.2)) = planarMeasure ⊗ₘ drawKer κ n measurable_pV := by
  have h1 := map_compProd_proj planarMeasure (kerUV κ n) (drawKer κ n measurable_pV)
    (π := Prod.snd) measurable_snd (fun a => by simp [kerUV, Kernel.prod_apply])
  rw [← h1, ← planarP_map_UV, Measure.map_map (measurable_id.prodMap measurable_snd)
    (measurable_fst.prodMk measurable_snd.fst)]
  rfl

theorem planarP_map_W1 (n : ℕ) :
    (planarP κ n).map (fun ω => (ω.1, ω.2.2.1)) =
      planarMeasure ⊗ₘ drawKer κ n (measurable_pW true) := by
  have h1 := map_compProd_proj planarMeasure (kerWW κ n) (drawKer κ n (measurable_pW true))
    (π := Prod.fst) measurable_fst (fun a => by simp [kerWW, Kernel.prod_apply])
  rw [← h1, ← planarP_map_WW, Measure.map_map (measurable_id.prodMap measurable_fst)
    (measurable_fst.prodMk measurable_snd.snd)]
  rfl

theorem planarP_map_W2 (n : ℕ) :
    (planarP κ n).map (fun ω => (ω.1, ω.2.2.2)) =
      planarMeasure ⊗ₘ drawKer κ n (measurable_pW false) := by
  have h1 := map_compProd_proj planarMeasure (kerWW κ n) (drawKer κ n (measurable_pW false))
    (π := Prod.snd) measurable_snd (fun a => by simp [kerWW, Kernel.prod_apply])
  rw [← h1, ← planarP_map_WW, Measure.map_map (measurable_id.prodMap measurable_snd)
    (measurable_fst.prodMk measurable_snd.snd)]
  rfl

theorem hasLaw_drawsUV {b₀ b₁ K : ℝ} (hpkg : DrawPkg κ b₀ b₁ K) (n : ℕ) :
    HasLaw (fun ω : PlanarOmega n => ω.2.1)
      ((Measure.pi fun _ : Fin n => uniformBool).prod (Measure.pi fun _ : Fin n => uniformBool))
      (planarP κ n) := by
  refine ⟨measurable_snd.fst.aemeasurable, ?_⟩
  have h : (planarP κ n).map (fun ω => ω.2.1) = (planarMeasure ⊗ₘ kerUV κ n).snd := by
    rw [← planarP_map_UV, Measure.snd, Measure.map_map measurable_snd
      (measurable_fst.prodMk measurable_snd.fst)]
    rfl
  rw [h, kerUV]
  unfold drawKer
  rw [snd_compProd_prod_of_indep planarMeasure (κ n) (κ n) _ _
    (indepFun_bmSkeleton rotate_pW.2.2 n)]
  exact congrArg₂ _ (hpkg n pU rotate_pW.1 measurable_pU).1
    (hpkg n pV rotate_pW.2.1 measurable_pV).1

theorem hasLaw_drawsWW {b₀ b₁ K : ℝ} (hpkg : DrawPkg κ b₀ b₁ K) (n : ℕ) :
    HasLaw (fun ω : PlanarOmega n => ω.2.2)
      ((Measure.pi fun _ : Fin n => uniformBool).prod (Measure.pi fun _ : Fin n => uniformBool))
      (planarP κ n) := by
  refine ⟨measurable_snd.snd.aemeasurable, ?_⟩
  have h : (planarP κ n).map (fun ω => ω.2.2) = (planarMeasure ⊗ₘ kerWW κ n).snd := by
    rw [← planarP_map_WW, Measure.snd, Measure.map_map measurable_snd
      (measurable_fst.prodMk measurable_snd.snd)]
    rfl
  rw [h, kerWW]
  unfold drawKer
  rw [snd_compProd_prod_of_indep planarMeasure (κ n) (κ n) _ _
    (indepFun_bmSkeleton indepFun_pW n)]
  exact congrArg₂ _ (hpkg n _ (isBrownianReal_pW true) (measurable_pW true)).1
    (hpkg n _ (isBrownianReal_pW false) (measurable_pW false)).1

theorem measurePreserving_planarP_fst (n : ℕ) :
    MeasurePreserving (Prod.fst : PlanarOmega n → PlanarSpace) (planarP κ n) planarMeasure :=
  ⟨measurable_fst, Measure.fst_compProd _ _⟩

theorem indepFun_comp_of_measurePreserving {Ω A X : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace X] {P : Measure Ω} {μ : Measure A} [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] {p : Ω → A} (hp : MeasurePreserving p P μ) {f g : A → X}
    (hf : Measurable f) (hg : Measurable g) (h : IndepFun f g μ) :
    IndepFun (f ∘ p) (g ∘ p) P := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf.comp hp.measurable).aemeasurable
    (hg.comp hp.measurable).aemeasurable]
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable] at h
  have e1 : P.map (f ∘ p) = μ.map f := by
    rw [← hp.map_eq, Measure.map_map hf hp.measurable]
  have e2 : P.map (g ∘ p) = μ.map g := by
    rw [← hp.map_eq, Measure.map_map hg hp.measurable]
  rw [e1, e2, ← h, ← hp.map_eq, Measure.map_map (hf.prodMk hg) hp.measurable]
  rfl

theorem isCouplingSeq_planar {b₀ b₁ K : ℝ} (hpkg : DrawPkg κ b₀ b₁ K) :
    DirectedUST.IsCouplingSeq (Ω := PlanarOmega) (fun n => planarP κ n) planarZ planarS planarL
      planarR where
  prob n := inferInstance
  hZ n := hasLaw_stepWalk (dU := fun ω : PlanarOmega n => ω.2.1.1) (dV := fun ω => ω.2.1.2)
    (hasLaw_drawsUV κ hpkg n)
  hS n := hasLaw_signPairs (dU := fun ω : PlanarOmega n => ω.2.2.1) (dV := fun ω => ω.2.2.2)
    (hasLaw_drawsWW κ hpkg n)
  hL n := (isBrownianReal_of_measurePreserving (isBrownianReal_pW true)
    (measurePreserving_planarP_fst κ n)).isBrownianRealOn n
  hR n := (isBrownianReal_of_measurePreserving (isBrownianReal_pW false)
    (measurePreserving_planarP_fst κ n)).isBrownianRealOn n
  hLR n := by
    have hm : Measurable fun (x : ℝ≥0 → ℝ) (t : Set.Icc (0 : ℝ≥0) (n : ℝ≥0)) => x t :=
      measurable_pi_iff.2 fun t => measurable_pi_apply _
    have hp : ∀ c : Bool, Measurable fun (a : PlanarSpace) (t : Set.Icc (0 : ℝ≥0) (n : ℝ≥0)) =>
        pW c t a := fun c => measurable_pi_iff.2 fun t => measurable_pW c t
    exact indepFun_comp_of_measurePreserving (measurePreserving_planarP_fst κ n) (hp true) (hp false)
      (indepFun_pW.comp hm hm)

omit hκ in
theorem lintegral_draw_le {b₀ b₁ K : ℝ} (hpkg : DrawPkg κ b₀ b₁ K) {n : ℕ} (hn : 1 ≤ n)
    {B : ℝ≥0 → PlanarSpace → ℝ} (hB : IsBrownianReal B planarMeasure)
    (hm : ∀ t, Measurable (B t)) {π : PlanarOmega n → Fin n → Bool} (hπ : Measurable π)
    (hmap : (planarP κ n).map (fun ω => (ω.1, π ω)) = planarMeasure ⊗ₘ drawKer κ n hm) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
      |(walkSum (π ω) j : ℝ) - B ((j : ℕ) : ℝ≥0) ω.1|)) ∂(planarP κ n) ≤
        ENNReal.ofReal (K * (n : ℝ) ^ b₁) := by
  have hF : Measurable fun q : PlanarSpace × (Fin n → Bool) => ENNReal.ofReal (Real.exp (b₀ *
      ⨆ j : Fin (n + 1), |(walkSum q.2 j : ℝ) - B ((j : ℕ) : ℝ≥0) q.1|)) := by
    have := (measurable_skelDev n).comp
      (measurable_snd.prodMk ((measurable_bmSkeleton n hm).comp measurable_fst))
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul this))
  have hmeas : Measurable fun ω : PlanarOmega n => (ω.1, π ω) := measurable_fst.prodMk hπ
  have := (hpkg n B hB hm).2 hn
  rw [← hmap, lintegral_map hF hmeas] at this
  exact this

end Construction

theorem walkPair {n : ℕ} (dU dV : Fin n → Bool) (j : ℕ) :
    (listWalkAt (List.ofFn fun i => stepOf (dU i, dV i)) j).1 +
        (listWalkAt (List.ofFn fun i => stepOf (dU i, dV i)) j).2 = walkSum dU j ∧
      (listWalkAt (List.ofFn fun i => stepOf (dU i, dV i)) j).1 -
        (listWalkAt (List.ofFn fun i => stepOf (dU i, dV i)) j).2 = walkSum dV j := by
  rw [listWalkAt_ofFn]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact ⟨Finset.sum_congr rfl fun i _ => (stepOf_vec _ _).1,
    Finset.sum_congr rfl fun i _ => (stepOf_vec _ _).2⟩

section Moment

variable (κ : ∀ n : ℕ, Kernel (Fin (n + 1) → ℝ) (Fin n → Bool)) [hκ : ∀ n, IsMarkovKernel (κ n)]

theorem integrand_Z_le {b₀ : ℝ} (hb₀ : 0 < b₀) (n : ℕ) (ω : PlanarOmega n) :
    ENNReal.ofReal (Real.exp (b₀ / 2 * ⨆ j : Fin (n + 1),
      eucl (Real.sqrt 2 * ((listWalkAt (List.ofFn (planarZ n ω)) j).1 : ℝ),
          Real.sqrt 2 * ((listWalkAt (List.ofFn (planarZ n ω)) j).2 : ℝ))
        (planarL n ((j : ℕ) : ℝ≥0) ω, planarR n ((j : ℕ) : ℝ≥0) ω))) ≤
      ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
        |(walkSum ω.2.1.1 j : ℝ) - pU ((j : ℕ) : ℝ≥0) ω.1|)) +
      ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
        |(walkSum ω.2.1.2 j : ℝ) - pV ((j : ℕ) : ℝ≥0) ω.1|)) := by
  have key := exp_iSup_le (n := n) (b := b₀ / 2) (by positivity)
    (fun j : Fin (n + 1) => eucl (Real.sqrt 2 * ((listWalkAt (List.ofFn (planarZ n ω)) j).1 : ℝ),
          Real.sqrt 2 * ((listWalkAt (List.ofFn (planarZ n ω)) j).2 : ℝ))
        (planarL n ((j : ℕ) : ℝ≥0) ω, planarR n ((j : ℕ) : ℝ≥0) ω))
    (fun j : Fin (n + 1) => |(walkSum ω.2.1.1 j : ℝ) - pU ((j : ℕ) : ℝ≥0) ω.1|)
    (fun j : Fin (n + 1) => |(walkSum ω.2.1.2 j : ℝ) - pV ((j : ℕ) : ℝ≥0) ω.1|)
    (fun j => by
      obtain ⟨h1, h2⟩ := walkPair ω.2.1.1 ω.2.1.2 j
      refine eucl_rot_le _ _ _ _ _ _ _ _ ?_ ?_ rfl rfl
      · exact_mod_cast h1.symm
      · exact_mod_cast h2.symm)
  rw [show 2 * (b₀ / 2) = b₀ by ring] at key
  calc _ ≤ ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
        |(walkSum ω.2.1.1 j : ℝ) - pU ((j : ℕ) : ℝ≥0) ω.1|) +
        Real.exp (b₀ * ⨆ j : Fin (n + 1), |(walkSum ω.2.1.2 j : ℝ) - pV ((j : ℕ) : ℝ≥0) ω.1|)) :=
        ENNReal.ofReal_le_ofReal key
    _ = _ := ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le

theorem integrand_S_le {b₀ : ℝ} (hb₀ : 0 < b₀) (n : ℕ) (ω : PlanarOmega n) :
    ENNReal.ofReal (Real.exp (b₀ / 2 * ⨆ j : Fin (n + 1),
      eucl ((signWalk (fun i => (planarS n ω i).1) ((j : ℕ) : ℤ) : ℝ),
          (signWalk (fun i => (planarS n ω i).2) ((j : ℕ) : ℤ) : ℝ))
        (planarL n ((j : ℕ) : ℝ≥0) ω, planarR n ((j : ℕ) : ℝ≥0) ω))) ≤
      ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
        |(walkSum ω.2.2.1 j : ℝ) - pW true ((j : ℕ) : ℝ≥0) ω.1|)) +
      ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
        |(walkSum ω.2.2.2 j : ℝ) - pW false ((j : ℕ) : ℝ≥0) ω.1|)) := by
  have key := exp_iSup_le (n := n) (b := b₀ / 2) (by positivity)
    (fun j : Fin (n + 1) => eucl ((signWalk (fun i => (planarS n ω i).1) ((j : ℕ) : ℤ) : ℝ),
          (signWalk (fun i => (planarS n ω i).2) ((j : ℕ) : ℤ) : ℝ))
        (planarL n ((j : ℕ) : ℝ≥0) ω, planarR n ((j : ℕ) : ℝ≥0) ω))
    (fun j : Fin (n + 1) => |(walkSum ω.2.2.1 j : ℝ) - pW true ((j : ℕ) : ℝ≥0) ω.1|)
    (fun j : Fin (n + 1) => |(walkSum ω.2.2.2 j : ℝ) - pW false ((j : ℕ) : ℝ≥0) ω.1|)
    (fun j => by
      refine (eucl_sign_le _ _ _ _).trans (le_of_eq ?_)
      simp only [planarS, signWalk_eq_walkSum, planarL, planarR])
  rw [show 2 * (b₀ / 2) = b₀ by ring] at key
  calc _ ≤ ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
        |(walkSum ω.2.2.1 j : ℝ) - pW true ((j : ℕ) : ℝ≥0) ω.1|) +
        Real.exp (b₀ * ⨆ j : Fin (n + 1), |(walkSum ω.2.2.2 j : ℝ) - pW false ((j : ℕ) : ℝ≥0) ω.1|)) :=
        ENNReal.ofReal_le_ofReal key
    _ = _ := ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le

omit hκ in
theorem measurable_devFun {n : ℕ} {Ω' : Type*} [MeasurableSpace Ω'] {B : ℝ≥0 → PlanarSpace → ℝ}
    (hm : ∀ t, Measurable (B t)) {a : Ω' → PlanarSpace} (ha : Measurable a)
    {π : Ω' → Fin n → Bool} (hπ : Measurable π) (b : ℝ) :
    Measurable fun ω => ENNReal.ofReal (Real.exp (b * ⨆ j : Fin (n + 1),
      |(walkSum (π ω) j : ℝ) - B ((j : ℕ) : ℝ≥0) (a ω)|)) := by
  have := (measurable_skelDev n).comp (hπ.prodMk ((measurable_bmSkeleton n hm).comp ha))
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul this))

theorem kmtMoment_planar {b₀ b₁ K : ℝ} (hpkg : DrawPkg κ b₀ b₁ K) (hb₀ : 0 < b₀) (hK : 0 < K) :
    DirectedUST.KMTMoment (Ω := PlanarOmega) (fun n => planarP κ n) planarZ planarS planarL planarR
      (b₀ / 2) b₁ := by
  have hnn : ∀ n : ℕ, 0 ≤ K * (n : ℝ) ^ b₁ := fun n => by positivity
  have hsum : ∀ n : ℕ, ENNReal.ofReal (K * (n : ℝ) ^ b₁) + ENNReal.ofReal (K * (n : ℝ) ^ b₁) =
      ENNReal.ofReal ((2 * K) * (n : ℝ) ^ b₁) := fun n => by
    rw [← ENNReal.ofReal_add (hnn n) (hnn n)]; congr 1; ring
  refine ⟨⟨2 * K, Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩⟩,
    ⟨2 * K, Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩⟩⟩
  · calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
            |(walkSum ω.2.1.1 j : ℝ) - pU ((j : ℕ) : ℝ≥0) ω.1|)) +
          ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
            |(walkSum ω.2.1.2 j : ℝ) - pV ((j : ℕ) : ℝ≥0) ω.1|))) ∂(planarP κ n) :=
          lintegral_mono fun ω => integrand_Z_le hb₀ n ω
      _ = _ + _ := lintegral_add_left (measurable_devFun measurable_pU measurable_fst
            (measurable_snd.fst.fst) _) _
      _ ≤ _ := by
          rw [← hsum n]
          gcongr
          · exact lintegral_draw_le κ hpkg hn rotate_pW.1 measurable_pU measurable_snd.fst.fst
              (planarP_map_U κ n)
          · exact lintegral_draw_le κ hpkg hn rotate_pW.2.1 measurable_pV measurable_snd.fst.snd
              (planarP_map_V κ n)
  · calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
            |(walkSum ω.2.2.1 j : ℝ) - pW true ((j : ℕ) : ℝ≥0) ω.1|)) +
          ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
            |(walkSum ω.2.2.2 j : ℝ) - pW false ((j : ℕ) : ℝ≥0) ω.1|))) ∂(planarP κ n) :=
          lintegral_mono fun ω => integrand_S_le hb₀ n ω
      _ = _ + _ := lintegral_add_left (measurable_devFun (measurable_pW true) measurable_fst
            (measurable_snd.snd.fst) _) _
      _ ≤ _ := by
          rw [← hsum n]
          gcongr
          · exact lintegral_draw_le κ hpkg hn (isBrownianReal_pW true) (measurable_pW true)
              measurable_snd.snd.fst (planarP_map_W1 κ n)
          · exact lintegral_draw_le κ hpkg hn (isBrownianReal_pW false) (measurable_pW false)
              measurable_snd.snd.snd (planarP_map_W2 κ n)

end Moment

/-- **The planar KMT couplings of Proposition 7.2** (non-vacuity of the frozen predicates
`IsCouplingSeq` and `KMTMoment`).  Two independent Brownian coordinates `(L, R)` on a probability
space, their 45-degree rotation `(U, V)`, and four step sequences drawn through the one-dimensional
KMT kernel from the integer skeletons of `U`, `V`, `L`, `R`; the `ℤ²`-walk `Z` comes from the
`(U, V)` signs and the pair `S` from the `(L, R)` signs. -/
theorem exists_kmt_coupling : ∃ b₀ b₁ : ℝ, 0 < b₀ ∧
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (Z : ∀ n, Ω n → Fin n → DirectedUST.Step) (S : ∀ n, Ω n → Fin n → Bool × Bool)
      (L R : ∀ n, ℝ≥0 → Ω n → ℝ),
      DirectedUST.IsCouplingSeq P Z S L R ∧ DirectedUST.KMTMoment P Z S L R b₀ b₁ := by
  obtain ⟨b₀, b₁, K, hb₀, -, hK, hk⟩ := kernel_pkg
  choose κ hκ hB using hk
  have hpkg : DrawPkg κ b₀ b₁ K := fun n B hBr hm =>
    hB n planarMeasure B hBr hm
  have := hκ
  exact ⟨b₀ / 2, b₁, by positivity, PlanarOmega, inferInstance, fun n => planarP κ n, planarZ,
    planarS, planarL, planarR, isCouplingSeq_planar κ hpkg, kmtMoment_planar κ hpkg hb₀ hK⟩

end

end DirectedUST.Infrastructure.KMT
