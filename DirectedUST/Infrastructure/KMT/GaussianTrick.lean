module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian moments for the Gaussian trick (KM1, part 2)

Source: S. Chatterjee, *A new approach to strong embeddings*, arXiv:0711.0501v3, proofs of Thm 3.1
(display `s2bd`) and Lemma 3.5.

* `integral_exp_quad_gaussian`: `E exp(b V² + a V) = (1 - 2b)^{-1/2} exp(a² / (2 (1 - 2b)))` for
  `V` standard Gaussian and `b < 1/2`.
* `integral_exp_mul_gaussian`: `E exp(t V) = exp(t²/2)`.
* `gaussian_trick`: a bound `E exp(t S) ≤ exp(q t²/2)` gives `E exp(c S²) ≤ (1 - 2qc)^{-1/2}`;
  `gaussian_trick_shift` is the version with a linear term `t κ`.
-/

open MeasureTheory ProbabilityTheory Real

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

theorem integral_exp_mul_gaussian (t : ℝ) :
    ∫ v, Real.exp (t * v) ∂(gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
  have h := mgf_id_gaussianReal (μ := 0) (v := 1)
  have := congrFun h t
  simpa [mgf] using this

theorem integrable_exp_quad_gaussian {a b : ℝ} (hb : b < 1 / 2) :
    Integrable (fun v => Real.exp (b * v ^ 2 + a * v)) (gaussianReal 0 1) := by
  have hq : 0 < (1 - 2 * b) / 2 := by linarith
  have h12 : 0 < 1 - 2 * b := by linarith
  rw [gaussianReal_of_var_ne_zero 0 (by simp : (1 : NNReal) ≠ 0)]
  rw [integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  set m : ℝ := a / (1 - 2 * b) with hm
  have key : ∀ v : ℝ, (gaussianPDF 0 1 v).toReal • Real.exp (b * v ^ 2 + a * v) =
      ((√(2 * Real.pi))⁻¹ * Real.exp (a ^ 2 / (2 * (1 - 2 * b)))) *
        Real.exp (-((1 - 2 * b) / 2) * (v - m) ^ 2) := by
    intro v
    simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    rw [hm]
    field_simp
    ring
  simp only [key]
  refine Integrable.const_mul ?_ _
  exact (integrable_exp_neg_mul_sq hq).comp_sub_right m

theorem integral_exp_quad_gaussian {a b : ℝ} (hb : b < 1 / 2) :
    ∫ v, Real.exp (b * v ^ 2 + a * v) ∂(gaussianReal 0 1) =
      (√(1 - 2 * b))⁻¹ * Real.exp (a ^ 2 / (2 * (1 - 2 * b))) := by
  have hq : 0 < (1 - 2 * b) / 2 := by linarith
  have h12 : 0 < 1 - 2 * b := by linarith
  rw [integral_gaussianReal_eq_integral_smul (by simp)]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, smul_eq_mul, sub_zero]
  set m : ℝ := a / (1 - 2 * b) with hm
  have key : ∀ v : ℝ, (√(2 * Real.pi))⁻¹ * Real.exp (-v ^ 2 / 2) * Real.exp (b * v ^ 2 + a * v) =
      (√(2 * Real.pi))⁻¹ * Real.exp (a ^ 2 / (2 * (1 - 2 * b))) *
        Real.exp (-((1 - 2 * b) / 2) * (v - m) ^ 2) := by
    intro v
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    rw [hm]
    field_simp
    ring
  simp only [key]
  rw [integral_const_mul, integral_sub_right_eq_self (fun v => Real.exp (-((1 - 2 * b) / 2) * v ^ 2)) m,
    integral_gaussian]
  have h2 : √(Real.pi / ((1 - 2 * b) / 2)) = √(2 * Real.pi) / √(1 - 2 * b) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  have h3 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have h4 : 0 < √(1 - 2 * b) := Real.sqrt_pos.2 h12
  rw [h2]
  field_simp

/-- The Gaussian trick: a sub-Gaussian moment generating function bound
`E exp(t S) ≤ exp(q t² / 2)` gives `E exp(c S²) ≤ (1 - 2 q c)^{-1/2}`. -/
theorem gaussian_trick {A : Type*} [Fintype A] (w S : A → ℝ) {c q : ℝ}
    (hc : 0 ≤ c) (hqc : q * c < 1 / 2)
    (hmgf : ∀ t : ℝ, ∑ a, w a * Real.exp (t * S a) ≤ Real.exp (q * t ^ 2 / 2)) :
    ∑ a, w a * Real.exp (c * S a ^ 2) ≤ (√(1 - 2 * (q * c)))⁻¹ := by
  have hqc' : q * c < 1 / 2 := hqc
  set k : ℝ := √(2 * c) with hk
  have hk2 : k ^ 2 = 2 * c := Real.sq_sqrt (by linarith)
  have h1 : ∀ a, Real.exp (c * S a ^ 2) = ∫ v, Real.exp ((k * S a) * v) ∂(gaussianReal 0 1) := by
    intro a
    rw [integral_exp_mul_gaussian]
    congr 1
    nlinarith [hk2]
  have hint : ∀ a, Integrable (fun v => w a * Real.exp ((k * S a) * v)) (gaussianReal 0 1) :=
    fun a => (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (k * S a)).const_mul _
  calc ∑ a, w a * Real.exp (c * S a ^ 2)
      = ∫ v, ∑ a, w a * Real.exp ((k * S a) * v) ∂(gaussianReal 0 1) := by
        rw [integral_finsetSum _ fun a _ => hint a]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_const_mul, h1 a]
    _ ≤ ∫ v, Real.exp ((q * c) * v ^ 2 + 0 * v) ∂(gaussianReal 0 1) := by
        refine integral_mono (integrable_finsetSum _ fun a _ => hint a)
          (integrable_exp_quad_gaussian hqc') fun v => ?_
        have := hmgf (k * v)
        have e : q * (k * v) ^ 2 / 2 = q * c * v ^ 2 + 0 * v := by
          have : (k * v) ^ 2 = 2 * c * v ^ 2 := by rw [mul_pow, hk2]
          rw [this]; ring
        rw [← e]
        refine le_trans (le_of_eq ?_) this
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 2
        ring
    _ = (√(1 - 2 * (q * c)))⁻¹ := by
        rw [integral_exp_quad_gaussian hqc']; simp

/-- The Gaussian trick with a shift: `E exp(t S) ≤ exp(q t²/2 + t κ)` gives
`E exp(c S²) ≤ (1 - 2 q c)^{-1/2} exp(c κ² / (1 - 2 q c))`. -/
theorem gaussian_trick_shift {A : Type*} [Fintype A] (w S : A → ℝ) {c q κ : ℝ}
    (hc : 0 ≤ c) (hqc : q * c < 1 / 2)
    (hmgf : ∀ t : ℝ, ∑ a, w a * Real.exp (t * S a) ≤ Real.exp (q * t ^ 2 / 2 + t * κ)) :
    ∑ a, w a * Real.exp (c * S a ^ 2) ≤
      (√(1 - 2 * (q * c)))⁻¹ * Real.exp (c * κ ^ 2 / (1 - 2 * (q * c))) := by
  have hqc' : q * c < 1 / 2 := hqc
  set k : ℝ := √(2 * c) with hk
  have hk2 : k ^ 2 = 2 * c := Real.sq_sqrt (by linarith)
  have h1 : ∀ a, Real.exp (c * S a ^ 2) = ∫ v, Real.exp ((k * S a) * v) ∂(gaussianReal 0 1) := by
    intro a
    rw [integral_exp_mul_gaussian]
    congr 1
    nlinarith [hk2]
  have hint : ∀ a, Integrable (fun v => w a * Real.exp ((k * S a) * v)) (gaussianReal 0 1) :=
    fun a => (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (k * S a)).const_mul _
  calc ∑ a, w a * Real.exp (c * S a ^ 2)
      = ∫ v, ∑ a, w a * Real.exp ((k * S a) * v) ∂(gaussianReal 0 1) := by
        rw [integral_finsetSum _ fun a _ => hint a]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_const_mul, h1 a]
    _ ≤ ∫ v, Real.exp ((q * c) * v ^ 2 + (k * κ) * v) ∂(gaussianReal 0 1) := by
        refine integral_mono (integrable_finsetSum _ fun a _ => hint a)
          (integrable_exp_quad_gaussian hqc') fun v => ?_
        have := hmgf (k * v)
        have e : q * (k * v) ^ 2 / 2 + (k * v) * κ = q * c * v ^ 2 + (k * κ) * v := by
          have : (k * v) ^ 2 = 2 * c * v ^ 2 := by rw [mul_pow, hk2]
          rw [this]; ring
        rw [← e]
        refine le_trans (le_of_eq ?_) this
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 2
        ring
    _ = (√(1 - 2 * (q * c)))⁻¹ * Real.exp (c * κ ^ 2 / (1 - 2 * (q * c))) := by
        rw [integral_exp_quad_gaussian hqc']
        congr 2
        have h12 : 1 - 2 * (q * c) ≠ 0 := by linarith
        rw [mul_pow, hk2]
        field_simp

end

end DirectedUST.Infrastructure.KMT
