module

public import DirectedUST.Infrastructure.KMT.OneDim
public import DirectedUST.Infrastructure.Brownian.Wiener

/-!
# The 1-D KMT theorem: measure and kernel forms (KM4, part 3)

Source: S. Chatterjee, *A new approach to strong embeddings*, arXiv:0711.0501v3, Lemma 5.1
(`chatterjee_lemma_5_1`); statement shapes from `review/plans/KMT-design.md` §2.3.

The skeleton coupling of Lemma 5.1 is a probability measure `ρ` on pairs
`(Brownian skeleton, walk steps)`; its disintegration along the skeleton (`Measure.condKernel`,
the second factor is a finite type) is a Markov kernel `κ` from skeletons to steps.  Every
Brownian motion has the skeleton law of `ρ` (`IsSkelLaw.unique`), hence the walk sampled through
`κ` from the skeleton of any Brownian motion has the right law and the exponential moment bound.

* `exists_skeleton_coupling`: the skeleton coupling as a measure.
* `kmt_1d_kernel`: the kernel form, for every probability space carrying a Brownian motion.
* `kmt_1d_kernel_comap`: the same, as a measure on `Ω × (Fin n → Bool)` (kernel `κ ∘ skeleton`).
* `kmt_1d_kernel_contPath`: the kernel form on the space `ContPath` of continuous paths.
  **Carrier correction.**  The design states the kernel form for a measure on `ℝ≥0 → ℝ` with the
  product σ-algebra, but `IsBrownianReal` is unsatisfiable there (almost-sure continuity is not
  product-measurable); the premise is therefore stated for `ContPath`.
* `kmt_1d_kernel_wiener`: its premise is satisfied by Wiener measure (`exists_wiener`).
* `IsKMTCoupling1`, `kmt_1d`: the measure form with a Brownian motion on `ℝ≥0`.
-/

open MeasureTheory ProbabilityTheory
open DirectedUST.Infrastructure.Brownian (ContPath exists_wiener)
open scoped ENNReal NNReal

namespace DirectedUST.Infrastructure.KMT

universe u

@[expose] public section

/-- The integer-time skeleton `(B_0, …, B_n)` of a path process. -/
def bmSkeleton {Ω : Type*} (n : ℕ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : Fin (n + 1) → ℝ :=
  fun i => B ((i : ℕ) : ℝ≥0) ω

theorem measurable_bmSkeleton {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} (n : ℕ)
    (hB : ∀ t, Measurable (B t)) : Measurable (bmSkeleton n B) :=
  measurable_pi_iff.2 fun _ => hB _

section Coupling

/-- **Lemma 5.1 as a measure**: universal constants `b₀ > 0`, `b₁ ≥ 0`, `K > 0` and for every
`n ≥ 1` a probability measure on (skeleton, steps) with first marginal a Brownian skeleton law,
second marginal the law of the steps, and `E exp(b₀ max_j |S_j - Y_j|) ≤ K n^{b₁}`. -/
theorem exists_skeleton_coupling : ∃ b₀ b₁ K : ℝ, 0 < b₀ ∧ 0 ≤ b₁ ∧ 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ ρ : Measure ((Fin (n + 1) → ℝ) × (Fin n → Bool)), IsProbabilityMeasure ρ ∧
      IsSkelLaw n ρ.fst ∧ ρ.snd = Measure.pi (fun _ : Fin n => uniformBool) ∧
      ∫⁻ q, ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
        |(walkSum q.2 j : ℝ) - q.1 j|)) ∂ρ ≤ ENNReal.ofReal (K * (n : ℝ) ^ b₁) := by
  obtain ⟨B, lam, hB, hlam, h⟩ := chatterjee_lemma_5_1
  refine ⟨lam, B, B, hlam, by linarith, by linarith, fun n hn => ?_⟩
  obtain ⟨Ω, mΩ, P, ε, Z, hP, hε, hZm, hZ, -, hmom⟩ := h n hn
  have hm : AEMeasurable (fun ω => (Z ω, ε ω)) P := hZm.aemeasurable.prodMk hε.aemeasurable
  refine ⟨P.map fun ω => (Z ω, ε ω), inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hm]
    exact hZ
  · rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hm]
    exact hε.map_eq
  · have hG : Measurable fun q : (Fin (n + 1) → ℝ) × (Fin n → Bool) =>
        ENNReal.ofReal (Real.exp (lam * ⨆ j : Fin (n + 1), |(walkSum q.2 j : ℝ) - q.1 j|)) := by
      have := (measurable_skelDev n).comp measurable_swap
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul this))
    rw [lintegral_map' hG.aemeasurable hm]
    refine hmom.trans (le_of_eq ?_)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.rpow_def_of_pos hn0, mul_comm (Real.log n) B]

end Coupling

section Kernel

/-- **1-D KMT, kernel form.**  There are universal constants `b₀ > 0`, `b₁ ≥ 0`, `K > 0` and, for
each `n ≥ 1`, a Markov kernel `κ` from skeletons `(y_0, …, y_n)` to step sequences such that for
every probability space carrying a Brownian motion `B`, the walk sampled through `κ` from the
skeleton `(B_0, …, B_n)` has the law of the simple walk and
`E exp(b₀ max_{j ≤ n} |S_j - B_j|) ≤ K n^{b₁}`. -/
theorem kmt_1d_kernel : ∃ b₀ b₁ K : ℝ, 0 < b₀ ∧ 0 ≤ b₁ ∧ 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ κ : Kernel (Fin (n + 1) → ℝ) (Fin n → Bool), IsMarkovKernel κ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
        IsBrownianReal B μ →
        ((μ.map (bmSkeleton n B)) ⊗ₘ κ).snd = Measure.pi (fun _ : Fin n => uniformBool) ∧
        ∫⁻ q, ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
            |(walkSum q.2 j : ℝ) - q.1 j|)) ∂((μ.map (bmSkeleton n B)) ⊗ₘ κ) ≤
          ENNReal.ofReal (K * (n : ℝ) ^ b₁) := by
  obtain ⟨b₀, b₁, K, hb₀, hb₁, hK, h⟩ := exists_skeleton_coupling
  refine ⟨b₀, b₁, K, hb₀, hb₁, hK, fun n hn => ?_⟩
  obtain ⟨ρ, hρ, hsk, hsn, hmom⟩ := h n hn
  refine ⟨ρ.condKernel, inferInstance, fun {Ω} _ μ B hB => ?_⟩
  have hlaw : μ.map (bmSkeleton n B) = ρ.fst :=
    (isSkelLaw_of_isBrownianReal hB n).unique hsk
  have hdis : (μ.map (bmSkeleton n B)) ⊗ₘ ρ.condKernel = ρ := by
    rw [hlaw]; exact Measure.disintegrate ρ ρ.condKernel
  rw [hdis]
  exact ⟨hsn, hmom⟩

/-- The kernel form as a measure on `Ω × (Fin n → Bool)`, for a Brownian motion with measurable
coordinates: the kernel is composed with the skeleton map. -/
theorem kmt_1d_kernel_comap : ∃ b₀ b₁ K : ℝ, 0 < b₀ ∧ 0 ≤ b₁ ∧ 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ κ : Kernel (Fin (n + 1) → ℝ) (Fin n → Bool), IsMarkovKernel κ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
        IsBrownianReal B μ → ∀ hm : ∀ t, Measurable (B t),
        (μ ⊗ₘ κ.comap (bmSkeleton n B) (measurable_bmSkeleton n hm)).snd =
          Measure.pi (fun _ : Fin n => uniformBool) ∧
        ∫⁻ q, ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
            |(walkSum q.2 j : ℝ) - B ((j : ℕ) : ℝ≥0) q.1|))
            ∂(μ ⊗ₘ κ.comap (bmSkeleton n B) (measurable_bmSkeleton n hm)) ≤
          ENNReal.ofReal (K * (n : ℝ) ^ b₁) := by
  obtain ⟨b₀, b₁, K, hb₀, hb₁, hK, h⟩ := kmt_1d_kernel.{u}
  refine ⟨b₀, b₁, K, hb₀, hb₁, hK, fun n hn => ?_⟩
  obtain ⟨κ, hκ, hκB⟩ := h n hn
  refine ⟨κ, hκ, fun {Ω} _ μ B hB hm => ?_⟩
  obtain ⟨h1, h2⟩ := hκB μ B hB
  have hP : IsProbabilityMeasure μ := (hB.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have hf := measurable_bmSkeleton n hm
  have key : (μ ⊗ₘ κ.comap (bmSkeleton n B) hf).map (Prod.map (bmSkeleton n B) id) =
      (μ.map (bmSkeleton n B)) ⊗ₘ κ := by
    ext s hs
    rw [Measure.map_apply (hf.prodMap measurable_id) hs,
      Measure.compProd_apply (hf.prodMap measurable_id hs), Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
    rfl
  refine ⟨?_, ?_⟩
  · rw [← h1, Measure.snd, Measure.snd, ← key, Measure.map_map measurable_snd
      (hf.prodMap measurable_id)]
    rfl
  · have hG : Measurable fun q : (Fin (n + 1) → ℝ) × (Fin n → Bool) =>
        ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1), |(walkSum q.2 j : ℝ) - q.1 j|)) := by
      have := (measurable_skelDev n).comp measurable_swap
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul this))
    rw [← key, lintegral_map hG (hf.prodMap measurable_id)] at h2
    exact h2

end Kernel


section ContPath

theorem measurable_contPath_eval (t : ℝ≥0) : Measurable fun ω : ContPath => ω.1 t :=
  (measurable_pi_apply t).comp measurable_subtype_coe

/-- **1-D KMT, kernel form on the space of continuous paths.**  The walk is a Markov-kernel image
of the Brownian path (through its integer-time skeleton), so that several walks can be glued over
one Brownian motion.  This is the corrected carrier of `KMT-design.md` §2.3 `kmt_1d_kernel`
(`ContPath` instead of `ℝ≥0 → ℝ` with the product σ-algebra, where `IsBrownianReal` is
unsatisfiable). -/
theorem kmt_1d_kernel_contPath : ∃ b₀ b₁ K : ℝ, 0 < b₀ ∧ 0 ≤ b₁ ∧ 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ κ : Kernel ContPath (Fin n → Bool), IsMarkovKernel κ ∧
      ∀ μ : Measure ContPath, IsBrownianReal (fun (t : ℝ≥0) (ω : ContPath) => ω.1 t) μ →
        (μ ⊗ₘ κ).snd = Measure.pi (fun _ : Fin n => uniformBool) ∧
        ∫⁻ q, ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
            |(walkSum q.2 j : ℝ) - q.1.1 ((j : ℕ) : ℝ≥0)|)) ∂(μ ⊗ₘ κ) ≤
          ENNReal.ofReal (K * (n : ℝ) ^ b₁) := by
  obtain ⟨b₀, b₁, K, hb₀, hb₁, hK, h⟩ := kmt_1d_kernel_comap.{0}
  refine ⟨b₀, b₁, K, hb₀, hb₁, hK, fun n hn => ?_⟩
  obtain ⟨κ, hκ, hκB⟩ := h n hn
  refine ⟨κ.comap (bmSkeleton n (fun (t : ℝ≥0) (ω : ContPath) => ω.1 t))
    (measurable_bmSkeleton n measurable_contPath_eval), inferInstance, fun μ hμ => ?_⟩
  exact hκB μ (fun (t : ℝ≥0) (ω : ContPath) => ω.1 t) hμ measurable_contPath_eval

/-- The premise of `kmt_1d_kernel_contPath` is satisfied by Wiener measure (`exists_wiener`): the
kernel form holds for a concrete probability measure on `ContPath` under which the coordinate
process is a Brownian motion. -/
theorem kmt_1d_kernel_wiener : ∃ b₀ b₁ K : ℝ, 0 < b₀ ∧ 0 ≤ b₁ ∧ 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ κ : Kernel ContPath (Fin n → Bool), IsMarkovKernel κ ∧
      ∃ μ : Measure ContPath, IsProbabilityMeasure μ ∧
        IsBrownianReal (fun (t : ℝ≥0) (ω : ContPath) => ω.1 t) μ ∧ (∀ᵐ ω ∂μ, ω.1 0 = 0) ∧
        (μ ⊗ₘ κ).snd = Measure.pi (fun _ : Fin n => uniformBool) ∧
        ∫⁻ q, ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
            |(walkSum q.2 j : ℝ) - q.1.1 ((j : ℕ) : ℝ≥0)|)) ∂(μ ⊗ₘ κ) ≤
          ENNReal.ofReal (K * (n : ℝ) ^ b₁) := by
  obtain ⟨b₀, b₁, K, hb₀, hb₁, hK, h⟩ := kmt_1d_kernel_contPath
  obtain ⟨μ, hμP, hμB, hμ0⟩ := exists_wiener
  refine ⟨b₀, b₁, K, hb₀, hb₁, hK, fun n hn => ?_⟩
  obtain ⟨κ, hκ, hκB⟩ := h n hn
  exact ⟨κ, hκ, μ, hμP, hμB, hμ0, hκB μ hμB⟩

end ContPath

section Measure

/-- A 1-D coupling at horizon `n` with exponential moment (7.9): the steps `ε` have the law of the
simple walk, `B` is a Brownian motion on `ℝ≥0` (with continuous paths), and
`E exp(b₀ max_{j ≤ n} |S_j - B_j|) ≤ K n^{b₁}`. -/
structure IsKMTCoupling1 (b₀ b₁ K : ℝ) (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ε : Ω → Fin n → Bool) (B : ℝ≥0 → Ω → ℝ) : Prop where
  prob : IsProbabilityMeasure P
  law : HasLaw ε (Measure.pi fun _ : Fin n => uniformBool) P
  bm : IsBrownianReal B P
  moment : ∫⁻ ω, ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
    |(walkSum (ε ω) j : ℝ) - B ((j : ℕ) : ℝ≥0) ω|)) ∂P ≤ ENNReal.ofReal (K * (n : ℝ) ^ b₁)

/-- **1-D KMT for the simple walk, measure form** (Chatterjee, Lemma 5.1 extended to paths): the
steps are coupled with a Brownian motion `B` on `ℝ≥0`, not only with its skeleton. -/
theorem kmt_1d : ∃ b₀ b₁ K : ℝ, 0 < b₀ ∧ 0 ≤ b₁ ∧ 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → Fin n → Bool)
      (B : ℝ≥0 → Ω → ℝ), IsKMTCoupling1 b₀ b₁ K n P ε B := by
  obtain ⟨b₀, b₁, K, hb₀, hb₁, hK, h⟩ := kmt_1d_kernel_wiener
  refine ⟨b₀, b₁, K, hb₀, hb₁, hK, fun n hn => ?_⟩
  obtain ⟨κ, hκ, μ, hμP, hμB, -, hsnd, hmom⟩ := h n hn
  have hfst : HasLaw (Prod.fst : ContPath × (Fin n → Bool) → ContPath) μ (μ ⊗ₘ κ) :=
    ⟨measurable_fst.aemeasurable, Measure.fst_compProd μ κ⟩
  refine ⟨ContPath × (Fin n → Bool), inferInstance, μ ⊗ₘ κ, Prod.snd,
    fun t q => q.1.1 t, ⟨inferInstance, ⟨measurable_snd.aemeasurable, hsnd⟩, ?_, hmom⟩⟩
  exact { hasLaw := fun I => (hμB.hasLaw I).comp hfst
          cont := Filter.Eventually.of_forall fun q => q.1.2 }

end Measure

end

end DirectedUST.Infrastructure.KMT
