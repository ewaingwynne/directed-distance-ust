module

public import DirectedUST.Infrastructure.KMT.KrylovBogolyubov
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Tight

/-!
# Sub-Gaussian bounds, weak limits and tightness

* `SubGaussianBound b ν`: `∫ exp ⟪θ, x⟫ dν ≤ exp (b ‖θ‖²)` for all `θ` (in `lintegral` form).
* It holds for `dirac 0`, passes to Cesaro averages, and to weak limits (lower semicontinuity of
  `ν ↦ ∫ f dν` for continuous `f ≥ 0`, `lintegral_ofReal_le_of_tendsto`).
* In finite dimension a family of probability measures with a common bound is tight
  (`isTightMeasureSet_of_subGaussianBound`), via the second moment bound.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction RealInnerProductSpace

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- `ν` satisfies the sub-Gaussian exponential-moment bound `∫ exp⟪θ,x⟫ dν ≤ exp (b ‖θ‖²)`
for every `θ` (stated with `lintegral`, so no integrability is needed). -/
def SubGaussianBound (b : ℝ) (ν : Measure E) : Prop :=
  ∀ θ : E, ∫⁻ x, ENNReal.ofReal (Real.exp ⟪θ, x⟫) ∂ν ≤ ENNReal.ofReal (Real.exp (b * ‖θ‖ ^ 2))

theorem SubGaussianBound.dirac_zero [OpensMeasurableSpace E] {b : ℝ} (hb : 0 ≤ b) :
    SubGaussianBound b (Measure.dirac (0 : E)) := by
  intro θ
  rw [lintegral_dirac' _ (by fun_prop)]
  simp only [inner_zero_right, Real.exp_zero]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))

theorem SubGaussianBound.cesaro {b : ℝ} (κ : Kernel E E) [IsMarkovKernel κ] (x₀ : E)
    (h : ∀ n, SubGaussianBound b (kerPow κ n x₀)) (N : ℕ) :
    SubGaussianBound b (cesaro κ x₀ N) := by
  intro θ
  rw [lintegral_cesaro]
  calc _ ≤ (((N + 1 : ℕ) : ℝ≥0∞))⁻¹ *
        ∑ n ∈ Finset.range (N + 1), ENNReal.ofReal (Real.exp (b * ‖θ‖ ^ 2)) := by
        gcongr with n hn; exact h n θ
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

section Lsc

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]

/-- The truncation `min (f x) k` of a nonnegative continuous function, as a bounded continuous
`ℝ≥0`-valued function. -/
noncomputable def truncBCF {f : Ω → ℝ} (hf : Continuous f) (k : ℝ≥0) : Ω →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min (f x).toNNReal k, (continuous_real_toNNReal.comp hf).min continuous_const⟩
    k (fun x y => by
      have key : ∀ a b : ℝ≥0, a ≤ k → b ≤ k → dist a b ≤ k := fun a b ha hb => by
        rw [NNReal.dist_eq, abs_le]
        have := NNReal.coe_le_coe.2 ha
        have := NNReal.coe_le_coe.2 hb
        have := a.coe_nonneg
        have := b.coe_nonneg
        constructor <;> linarith
      exact key _ _ (min_le_right _ _) (min_le_right _ _))

omit [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
theorem coe_truncBCF {f : Ω → ℝ} (hf : Continuous f) (k : ℝ≥0) (x : Ω) :
    ((truncBCF hf k x : ℝ≥0) : ℝ≥0∞) = min (ENNReal.ofReal (f x)) k := by
  change (((min (f x).toNNReal k : ℝ≥0)) : ℝ≥0∞) = _
  rw [ENNReal.coe_min]; rfl

/-- Lower semicontinuity of `ν ↦ ∫ f dν` under weak convergence for `f ≥ 0` continuous. -/
theorem lintegral_ofReal_le_of_tendsto {ι : Type*} {F : Filter ι} [F.NeBot]
    {νs : ι → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω} (h : Tendsto νs F (𝓝 μ))
    {f : Ω → ℝ} (hf : Continuous f) {c : ℝ≥0∞}
    (hc : ∀ᶠ i in F, ∫⁻ x, ENNReal.ofReal (f x) ∂(νs i : Measure Ω) ≤ c) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure Ω) ≤ c := by
  have hmono : Monotone fun (k : ℕ) x => ((truncBCF hf (k : ℝ≥0) x : ℝ≥0) : ℝ≥0∞) := by
    intro k l hkl x
    simp only [coe_truncBCF]
    gcongr
  have hsup : (fun x => ENNReal.ofReal (f x))
      = fun x => ⨆ k : ℕ, ((truncBCF hf (k : ℝ≥0) x : ℝ≥0) : ℝ≥0∞) := by
    funext x
    simp only [coe_truncBCF]
    simp only [ENNReal.coe_natCast]
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  rw [hsup, lintegral_iSup
    (fun k => (truncBCF hf (k : ℝ≥0)).continuous.measurable.coe_nnreal_ennreal)
    hmono]
  refine iSup_le fun k => ?_
  have hk := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 h) (truncBCF hf (k : ℝ≥0))
  refine le_of_tendsto hk ?_
  filter_upwards [hc] with i hi
  refine le_trans (lintegral_mono fun x => ?_) hi
  rw [coe_truncBCF]
  exact min_le_left _ _

end Lsc

theorem SubGaussianBound.of_tendsto [BorelSpace E] {b : ℝ} {ι : Type*} {F : Filter ι} [F.NeBot]
    {νs : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E} (h : Tendsto νs F (𝓝 μ))
    (hν : ∀ᶠ i in F, SubGaussianBound b (νs i : Measure E)) :
    SubGaussianBound b (μ : Measure E) := fun θ =>
  lintegral_ofReal_le_of_tendsto h (f := fun x => Real.exp ⟪θ, x⟫)
    (Real.continuous_exp.comp (continuous_const.inner continuous_id))
    (hν.mono fun _ hi => hi θ)

section Tight

theorem sq_le_two_mul_exp_add_exp (y : ℝ) : y ^ 2 ≤ 2 * (Real.exp y + Real.exp (-y)) := by
  rcases le_total 0 y with hy | hy
  · have := Real.quadratic_le_exp_of_nonneg hy
    have := Real.exp_pos (-y)
    nlinarith [sq_nonneg y]
  · have := Real.quadratic_le_exp_of_nonneg (neg_nonneg.2 hy)
    have := Real.exp_pos y
    nlinarith [sq_nonneg y]

variable [BorelSpace E]

theorem lintegral_inner_sq_le {b : ℝ} {ν : Measure E} (hν : SubGaussianBound b ν) {u : E}
    (hu : ‖u‖ = 1) :
    ∫⁻ x, ENNReal.ofReal (⟪u, x⟫ ^ 2) ∂ν ≤ ENNReal.ofReal (4 * Real.exp b) := by
  have h1 := hν u
  have h2 := hν (-u)
  simp only [hu, norm_neg, inner_neg_left, one_pow, mul_one] at h1 h2
  calc ∫⁻ x, ENNReal.ofReal (⟪u, x⟫ ^ 2) ∂ν
      ≤ ∫⁻ x, (2 * (ENNReal.ofReal (Real.exp ⟪u, x⟫) + ENNReal.ofReal (Real.exp (-⟪u, x⟫)))) ∂ν :=
        lintegral_mono fun x => by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
            ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (sq_le_two_mul_exp_add_exp _)
    _ = 2 * (∫⁻ x, ENNReal.ofReal (Real.exp ⟪u, x⟫) ∂ν
          + ∫⁻ x, ENNReal.ofReal (Real.exp (-⟪u, x⟫)) ∂ν) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]
    _ ≤ 2 * (ENNReal.ofReal (Real.exp b) + ENNReal.ofReal (Real.exp b)) := by gcongr
    _ = ENNReal.ofReal (4 * Real.exp b) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
          ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

variable [FiniteDimensional ℝ E]

theorem lintegral_norm_sq_le {b : ℝ} {ν : Measure E} (hν : SubGaussianBound b ν) :
    ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂ν
      ≤ ENNReal.ofReal (4 * Real.exp b) * (Module.finrank ℝ E : ℝ≥0∞) := by
  let bs := stdOrthonormalBasis ℝ E
  have hx : ∀ x : E, ENNReal.ofReal (‖x‖ ^ 2)
      = ∑ i, ENNReal.ofReal (⟪bs i, x⟫ ^ 2) := fun x => by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _), ← bs.sum_sq_norm_inner_right x]
    simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hx]
  rw [lintegral_finsetSum _ (fun i _ => by fun_prop)]
  calc _ ≤ ∑ _i : Fin (Module.finrank ℝ E), ENNReal.ofReal (4 * Real.exp b) :=
        Finset.sum_le_sum fun i _ => lintegral_inner_sq_le hν (bs.orthonormal.1 i)
    _ = _ := by simp [mul_comm]

/-- A family of probability measures with a common sub-Gaussian bound is tight. -/
theorem isTightMeasureSet_of_subGaussianBound {b : ℝ} {S : Set (Measure E)}
    (hS : ∀ ν ∈ S, SubGaussianBound b ν) (hP : ∀ ν ∈ S, IsProbabilityMeasure ν) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  set C : ℝ≥0∞ := ENNReal.ofReal (4 * Real.exp b) * (Module.finrank ℝ E : ℝ≥0∞) with hC
  have hCtop : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
  -- choose a radius with `C ≤ ε * R²`
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ C ≤ ε * ENNReal.ofReal (R ^ 2) := by
    by_cases hεt : ε = ⊤
    · exact ⟨1, le_rfl, by simp [hεt]⟩
    · have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
      have hq : 0 ≤ C.toReal / ε.toReal := div_nonneg ENNReal.toReal_nonneg hε'.le
      refine ⟨C.toReal / ε.toReal + 1, by linarith, ?_⟩
      have hreal : C.toReal ≤ ε.toReal * (C.toReal / ε.toReal + 1) ^ 2 := by
        have : C.toReal = C.toReal / ε.toReal * ε.toReal := by field_simp
        nlinarith [mul_nonneg hq hε'.le, sq_nonneg (C.toReal / ε.toReal)]
      calc C = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hCtop).symm
        _ ≤ ENNReal.ofReal (ε.toReal * (C.toReal / ε.toReal + 1) ^ 2) :=
          ENNReal.ofReal_le_ofReal hreal
        _ = _ := by rw [ENNReal.ofReal_mul hε'.le, ENNReal.ofReal_toReal hεt]
  refine ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, fun ν hν => ?_⟩
  have := hP ν hν
  have hmk := mul_meas_ge_le_lintegral₀ (μ := ν)
    (f := fun x : E => ENNReal.ofReal (‖x‖ ^ 2)) (by fun_prop) (ENNReal.ofReal (R ^ 2))
  have hsub : (Metric.closedBall (0 : E) R)ᶜ
      ⊆ {x | ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (‖x‖ ^ 2)} := by
    intro x hx
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hpos : ENNReal.ofReal (R ^ 2) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have h3 : ENNReal.ofReal (R ^ 2) * ν {x | ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (‖x‖ ^ 2)}
      ≤ ENNReal.ofReal (R ^ 2) * ε :=
    hmk.trans ((lintegral_norm_sq_le (hS ν hν)).trans (hR.trans_eq (mul_comm _ _)))
  exact (measure_mono hsub).trans ((ENNReal.mul_le_mul_iff_right hpos ENNReal.ofReal_ne_top).1 h3)

end Tight

end

end DirectedUST.Infrastructure.KMT
