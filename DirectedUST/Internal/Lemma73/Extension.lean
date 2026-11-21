/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Infrastructure.Brownian.Wiener
public import DirectedUST.Frozen.Brownian.IsBrownianRealOn
public import DirectedUST.Frozen.Brownian.Cond3
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Extending a Brownian motion on `[0, n]` to all of `ℝ≥0` (Lemma 7.3)

The couplings of `IsCouplingSeq` only give `IsBrownianRealOn n` for `L n`, `R n`.  The Brownian
estimates of `Infrastructure/Brownian` are stated for `IsBrownianReal`.  `extB n B` is the
extension of `B` past time `n` by an independent glued Lévy–Ciesielski motion on `Ω × WSpace`
(`isBrownianReal_extB`); it agrees with `B` on `[0, n]` (`extB_of_le`).  We also record that
`Cond3 n c` only depends on a path on `[0, n]` (`cond3_congr`) and that outer measure of a set of
`Ω` is at most that of its preimage in `Ω × WSpace` (`measure_le_prod_preimage_fst`).
-/

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Filter Topology Set
open scoped NNReal ENNReal

namespace DirectedUST.Internal

@[expose] public section

open DirectedUST DirectedUST.Infrastructure.Brownian

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {n : ℕ}

/-- The extension of `B` to all times by an independent motion `wB` run after time `n`. -/
noncomputable def extB (n : ℕ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω × WSpace) : ℝ :=
  B (min t n) ω.1 + wB (t - n) ω.2

lemma extB_of_le {t : ℝ≥0} (ht : t ≤ n) (ω : Ω × WSpace) : extB n B t ω = B t ω.1 := by
  simp [extB, min_eq_left ht, tsub_eq_zero_of_le ht, wB_zero]

lemma hasGaussianLaw_restrict_min (hB : IsBrownianRealOn (n : ℝ≥0) B P) (I : Finset ℝ≥0) :
    HasGaussianLaw (fun ω => fun i : I => B (min i n) ω) P := by
  classical
  set J : Finset ℝ≥0 := I.image (fun i => min i n) with hJ
  have hJn : ∀ t ∈ J, t ≤ n := by
    intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    exact min_le_right _ _
  have h := (hB.hasLaw J hJn).hasGaussianLaw
  let L : (J → ℝ) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj
      (⟨min i n, Finset.mem_image_of_mem _ i.2⟩ : J)
  exact h.map L


section Transfer
variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {V : Ω → E} {V' : α → E}

lemma hasGaussianLaw_comp_fst [IsProbabilityMeasure P] (h : HasGaussianLaw V P) :
    HasGaussianLaw (fun x : Ω × α => V x.1) (P.prod μ) := by
  have hfst : HasLaw Prod.fst P (P.prod μ) := ⟨measurable_fst.aemeasurable, by simp⟩
  have : HasLaw V (P.map V) P := ⟨h.aemeasurable, rfl⟩
  have h2 := this.comp hfst
  haveI := h.isGaussian_map
  exact h2.hasGaussianLaw

lemma hasGaussianLaw_comp_snd [IsProbabilityMeasure P] (h : HasGaussianLaw V' μ) :
    HasGaussianLaw (fun x : Ω × α => V' x.2) (P.prod μ) := by
  have hsnd : HasLaw Prod.snd μ (P.prod μ) := ⟨measurable_snd.aemeasurable, by simp⟩
  have : HasLaw V' (μ.map V') μ := ⟨h.aemeasurable, rfl⟩
  have h2 := this.comp hsnd
  haveI := h.isGaussian_map
  exact h2.hasGaussianLaw

end Transfer


lemma hasLaw_eval_of_le (hB : IsBrownianRealOn (n : ℝ≥0) B P) {t : ℝ≥0} (ht : t ≤ n) :
    HasLaw (B t) (gaussianReal 0 t) P :=
  (measurePreserving_eval_projectiveFamily (⟨t, by simp⟩ : ({t} : Finset ℝ≥0))).hasLaw.comp
    (hB.hasLaw {t} (by simpa using ht))

lemma covariance_eval_of_le (hB : IsBrownianRealOn (n : ℝ≥0) B P) {s t : ℝ≥0}
    (hs : s ≤ n) (ht : t ≤ n) : cov[B s, B t; P] = min s t := by
  convert (hB.hasLaw {s, t} (by simp [hs, ht])).covariance_fun_comp
    (f := Function.eval ⟨s, by simp⟩) (g := fun x ↦ x ⟨t, by simp⟩) ?_ ?_
  · simp
  · simp
  · rw [covariance_eval_projectiveFamily]
  all_goals exact Measurable.aemeasurable (by fun_prop)

section Process
variable [IsProbabilityMeasure P]

lemma isGaussianProcess_extB (hB : IsBrownianRealOn (n : ℝ≥0) B P) :
    IsGaussianProcess (extB n B) (P.prod wMeasure) where
  hasGaussianLaw I := by
    have h1 := hasGaussianLaw_comp_fst (μ := wMeasure) (hasGaussianLaw_restrict_min hB I)
    have h2 := hasGaussianLaw_comp_snd (P := P)
      ((isBrownianReal_wB.toIsPreBrownianReal.isGaussianProcess.comp_right
        (fun t : ℝ≥0 => t - (n : ℝ≥0))).hasGaussianLaw I)
    have hind := indepFun_prod₀ (μ := P) (ν := wMeasure)
      (hasGaussianLaw_restrict_min hB I).aemeasurable
      ((isBrownianReal_wB.toIsPreBrownianReal.isGaussianProcess.comp_right
        (fun t : ℝ≥0 => t - (n : ℝ≥0))).hasGaussianLaw I).aemeasurable
    have := iIndepFun.hasGaussianLaw_fun_add h1 h2 hind
    convert this using 1
    funext ω; funext i; rfl


lemma hasLaw_fst : HasLaw (Prod.fst : Ω × WSpace → Ω) P (P.prod wMeasure) :=
  ⟨measurable_fst.aemeasurable, by simp⟩

lemma hasLaw_snd : HasLaw (Prod.snd : Ω × WSpace → WSpace) wMeasure (P.prod wMeasure) :=
  ⟨measurable_snd.aemeasurable, by simp⟩

lemma hasLaw_X (hB : IsBrownianRealOn (n : ℝ≥0) B P) (t : ℝ≥0) :
    HasLaw (fun ω : Ω × WSpace => B (min t n) ω.1) (gaussianReal 0 (min t n)) (P.prod wMeasure) :=
  (hasLaw_eval_of_le hB (min_le_right _ _)).comp hasLaw_fst

lemma hasLaw_Y (t : ℝ≥0) :
    HasLaw (fun ω : Ω × WSpace => wB (t - n) ω.2) (gaussianReal 0 (t - n)) (P.prod wMeasure) :=
  (hasLaw_wB (t := t - n)).comp hasLaw_snd

theorem isBrownianReal_extB (hB : IsBrownianRealOn (n : ℝ≥0) B P) :
    IsBrownianReal (extB n B) (P.prod wMeasure) := by
  have hX := fun t => (hasLaw_X (n := n) hB t)
  have hY := fun t => (hasLaw_Y (P := P) (n := n) t)
  have hind : ∀ s t : ℝ≥0, IndepFun (fun ω : Ω × WSpace => B (min s n) ω.1)
      (fun ω : Ω × WSpace => wB (t - n) ω.2) (P.prod wMeasure) := fun s t =>
    indepFun_prod₀ (μ := P) (ν := wMeasure) (X := B (min s n)) (Y := wB (t - n))
      (hasLaw_eval_of_le hB (min_le_right _ _)).aemeasurable (hasLaw_wB (t := t - n)).aemeasurable
  refine { toIsPreBrownianReal := ?_, cont := ?_ }
  · refine (isGaussianProcess_extB hB).isPreBrownianReal_of_covariance (fun t => ?_) (fun s t hst => ?_)
    · have e : (extB n B t) = (fun ω : Ω × WSpace => B (min t n) ω.1) +
          (fun ω : Ω × WSpace => wB (t - n) ω.2) := rfl
      rw [e, integral_add' (hX t).hasGaussianLaw.integrable (hY t).hasGaussianLaw.integrable]
      simp only [(hX t).integral_eq, (hY t).integral_eq, integral_id_gaussianReal]
      norm_num
    · have e : ∀ u : ℝ≥0, (extB n B u) = (fun ω : Ω × WSpace => B (min u n) ω.1) +
          (fun ω : Ω × WSpace => wB (u - n) ω.2) := fun u => rfl
      rw [e s, e t]
      have m := fun u => (hX u).hasGaussianLaw.memLp_two
      have m' := fun u => (hY u).hasGaussianLaw.memLp_two
      rw [covariance_add_left (m s) (m' s) ((m t).add (m' t)),
        covariance_add_right (m s) (m t) (m' t), covariance_add_right (m' s) (m t) (m' t),
        (hind s t).covariance_eq_zero (m s) (m' t),
        (hind t s).symm.covariance_eq_zero (m' s) (m t)]
      have c1 : cov[fun ω : Ω × WSpace => B (min s n) ω.1, fun ω : Ω × WSpace => B (min t n) ω.1;
          P.prod wMeasure] = ((min s n : ℝ≥0) : ℝ) := by
        rw [hasLaw_fst.covariance_fun_comp (f := B (min s n)) (g := B (min t n))
          (hasLaw_eval_of_le hB (min_le_right _ _)).aemeasurable
          (hasLaw_eval_of_le hB (min_le_right _ _)).aemeasurable,
          covariance_eval_of_le hB (min_le_right _ _) (min_le_right _ _)]
        have : min (min s (n : ℝ≥0)) (min t n) = min s n := min_eq_left (min_le_min hst le_rfl)
        rw [this]
      have c2 : cov[fun ω : Ω × WSpace => wB (s - n) ω.2, fun ω : Ω × WSpace => wB (t - n) ω.2;
          P.prod wMeasure] = ((s - n : ℝ≥0) : ℝ) := by
        rw [hasLaw_snd.covariance_fun_comp (f := wB (s - n)) (g := wB (t - n))
          (hasLaw_wB (t := s - n)).aemeasurable (hasLaw_wB (t := t - n)).aemeasurable]
        exact covariance_wB (tsub_le_tsub_right hst _)
      rw [c1, c2, add_zero, zero_add, ← NNReal.coe_add]
      congr 1
      rcases le_total s n with h | h
      · simp [min_eq_left h, tsub_eq_zero_of_le h]
      · simp [min_eq_right h, add_tsub_cancel_of_le h]
  · filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := wMeasure)).ae hB.cont] with ω hω
    have h1 : Continuous fun t : ℝ≥0 => B (min t n) ω.1 :=
      hω.comp_continuous (continuous_id.min continuous_const) (fun t => min_le_right _ _)
    have h2 : Continuous fun t : ℝ≥0 => wB (t - n) ω.2 :=
      (continuous_wB ω.2).comp (continuous_id.sub continuous_const)
    exact h1.add h2
end Process

/-- Outer measure of a set of `Ω` is at most that of its preimage in the product with a probability
space (no measurability needed). -/
lemma measure_le_prod_preimage_fst {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (P : Measure Ω) [SigmaFinite P] (E : Set Ω) :
    P E ≤ (P.prod μ) (Prod.fst ⁻¹' E) := by
  obtain ⟨T, hT, hTm, hTeq⟩ := exists_measurable_superset (P.prod μ) (Prod.fst ⁻¹' E)
  rw [← hTeq, Measure.prod_apply hTm]
  have hE : E ⊆ {ω | 1 ≤ μ (Prod.mk ω ⁻¹' T)} := by
    intro ω hω
    have : Prod.mk ω ⁻¹' T = Set.univ := by
      refine Set.eq_univ_of_forall fun x => hT ?_
      exact hω
    simp [this]
  calc P E ≤ P {ω | 1 ≤ μ (Prod.mk ω ⁻¹' T)} := measure_mono hE
    _ = 1 * P {ω | 1 ≤ μ (Prod.mk ω ⁻¹' T)} := (one_mul _).symm
    _ ≤ ∫⁻ ω, μ (Prod.mk ω ⁻¹' T) ∂P :=
        mul_meas_ge_le_lintegral (measurable_measure_prodMk_left hTm) 1


/-- `Cond3 n c` only depends on the values of the path on `[0, n]`. -/
lemma cond3_congr {b b' : ℝ≥0 → ℝ} {c : ℝ} (h : ∀ t : ℝ≥0, (t : ℝ) ≤ n → b t = b' t)
    (hb : Cond3 n c b) : Cond3 n c b' := by
  intro i₁ i₂ hlt hi₂ h1 h2
  have hi : ∀ i : ℕ, i ≤ n → b i = b' i := fun i hi => h i (by simpa using hi)
  have e1 := hi i₁ (by omega)
  have e2 := hi i₂ hi₂
  have hset : ∀ j : ℕ, j ≤ n → (fun t : ℝ≥0 => b' t - b' i₁) '' {t | (j : ℝ) - 1 ≤ t ∧ (t : ℝ) ≤ j} =
      (fun t : ℝ≥0 => b t - b i₁) '' {t | (j : ℝ) - 1 ≤ t ∧ (t : ℝ) ≤ j} := by
    intro j hj
    refine Set.image_congr fun t ht => ?_
    have htn : (t : ℝ) ≤ n := le_trans ht.2 (by exact_mod_cast hj)
    rw [h t htn, e1]
  have := hb i₁ i₂ hlt hi₂ (fun t ht1 ht2 => by
      have htn : (t : ℝ) ≤ n := le_trans ht2 (by exact_mod_cast hi₂)
      have := h1 t ht1 ht2
      rwa [← h t htn, ← e1] at this)
    (by rw [e1, e2]; exact h2)
  convert this using 3
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hj, hj1, hj2⟩
    exact ⟨hj, hj1, by rwa [← hset j (by omega)]⟩
  · rintro ⟨hj, hj1, hj2⟩
    exact ⟨hj, hj1, by rwa [hset j (by omega)]⟩

end

end DirectedUST.Internal
