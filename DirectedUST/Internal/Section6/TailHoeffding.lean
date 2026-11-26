module

public import DirectedUST.Internal.Section6.CutProb
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Hoeffding for the first coordinate of the walk (packet S6-C, equation (6.11))

`L(k) = (walkAt ω k).1` is a sum of `k` i.i.d. centred steps in `[-1, 1]`, so
`P[L(k) ≤ -t] ≤ exp(-t² / (2k))` (Hoeffding); with `t = C̃^{3/8} √k` this is `exp(-C̃^{3/4}/2)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Mullin
open scoped ENNReal NNReal

namespace DirectedUST.Internal

/-- The negated first coordinate of the `i`-th step, as a real random variable. -/
noncomputable def negStepL (i : ℕ) (ω : ℕ → Step) : ℝ := -(((ω i).vec.1 : ℤ) : ℝ)

theorem negStepL_mem_Icc (i : ℕ) (ω : ℕ → Step) : negStepL i ω ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold negStepL
  rcases h : ω i <;> simp [Step.vec]

theorem measurable_negStepL (i : ℕ) : Measurable (negStepL i) := by
  unfold negStepL
  exact (measurable_of_countable (fun s : Step => -(((s.vec.1 : ℤ)) : ℝ))).comp
    (measurable_pi_apply i)

theorem iIndepFun_negStepL : iIndepFun negStepL walkLaw := by
  unfold walkLaw
  exact iIndepFun_infinitePi (P := fun _ : ℕ => uniformStep)
    (X := fun _ s => -((s.vec.1 : ℤ) : ℝ)) (fun _ => measurable_of_countable _)

theorem integral_negStepL (i : ℕ) : ∫ ω, negStepL i ω ∂walkLaw = 0 := by
  have hmap : walkLaw.map (fun ω : ℕ → Step => ω i) = uniformStep := by
    unfold walkLaw; exact Measure.infinitePi_map_eval _ i
  have : ∫ ω, negStepL i ω ∂walkLaw = ∫ s, (-((s.vec.1 : ℤ) : ℝ)) ∂uniformStep := by
    rw [← hmap, integral_map (measurable_pi_apply i).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    rfl
  rw [this, integral_fintype]
  have h4 : ∀ s : Step, uniformStep.real {s} = 4⁻¹ := fun s => by
    rw [measureReal_def, uniformStep_singleton]; simp
  simp only [h4]
  have : (Finset.univ : Finset Step) = {Step.e1, Step.e2, Step.n1, Step.n2} := by decide
  rw [this]
  simp [Step.vec]
  exact Integrable.of_finite


theorem walkAt_fst_eq_neg_sum (ω : ℕ → Step) (k : ℕ) :
    (((walkAt ω k).1 : ℤ) : ℝ) = -∑ i ∈ Finset.range k, negStepL i ω := by
  rw [Prop35.walkAt_eq_sum]
  simp [negStepL]

/-- **Hoeffding** (6.11): `P[L(k) ≤ -t] ≤ exp(-t²/(2k))` for `k ≥ 1`, `t ≥ 0`. -/
theorem walkLaw_L_le_neg (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    walkLaw.real {ω | (((walkAt ω k).1 : ℤ) : ℝ) ≤ -t} ≤ Real.exp (-(t ^ 2) / (2 * k)) := by
  have : IsProbabilityMeasure walkLaw := by unfold walkLaw; infer_instance
  have hsub : ∀ i < k, HasSubgaussianMGF (negStepL i) 1 walkLaw := by
    intro i _
    have := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := walkLaw) (X := negStepL i)
      (a := -1) (b := 1) (measurable_negStepL i).aemeasurable
      (ae_of_all _ (negStepL_mem_Icc i)) (integral_negStepL i)
    convert this using 1
    ext; simp; norm_num
  have h := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun iIndepFun_negStepL hsub ht
  have e : {ω : ℕ → Step | (((walkAt ω k).1 : ℤ) : ℝ) ≤ -t} =
      {ω | t ≤ ∑ i ∈ Finset.range k, negStepL i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, walkAt_fst_eq_neg_sum]
    constructor <;> intro h <;> linarith
  rw [e]
  simpa using h

end DirectedUST.Internal
