module

public import DirectedUST.Infrastructure.KMT.StationaryMeasure
public import DirectedUST.Infrastructure.KMT.SubGaussian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Chatterjee's Lemma 2.2: the deviation bound (KM2c)

Source: S. Chatterjee, *A new approach to strong embeddings*, arXiv:0711.0501v3, Lemma 2.2
(`\label{devbd}`), for the rank-one matrix `A = v vᵀ` of Lemma 2.1 (`exists_stationary_lemma21`).

* `SteinIdentity v μ`: the integration by parts identity of Lemma 2.1 for the measure `μ`;
  `exists_steinIdentity` is its non-vacuity (the measure of Lemma 2.1).
* `moment_identity`: `E ℓ^{2j+2} = (2j+1) E ℓ^{2j} (ℓ ∘ v)²` for a continuous linear functional `ℓ`.
* `moment_le_of_identity`: the Young-inequality form of the Hölder step of the source,
  `E f^{2k} ≤ (2k-1)^k E g^{2k}`.
* `lintegral_exp_abs_le_of_moments`: the series step, `E exp(θ|f|) ≤ 2 E exp(2θ² g²)`.
* `lintegral_exp_abs_le`: Lemma 2.2, `E exp(θ |ℓ X|) ≤ 2 E exp(2θ² (ℓ v(X))²)`.
* `hasFDerivAt_comp_clm`, `fderiv_comp_clm`, `fderiv_fderiv_comp_clm_apply`,
  `contDiff_two_comp_clm`: first and second derivatives of `Φ ∘ ℓ`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivatives of `Φ ∘ ℓ` for a continuous linear functional `ℓ`. -/
theorem hasFDerivAt_comp_clm {Φ φ : ℝ → ℝ} (hΦ : ∀ t, HasDerivAt Φ (φ t) t)
    (ℓ : E →L[ℝ] ℝ) (x : E) :
    HasFDerivAt (fun y => Φ (ℓ y)) (φ (ℓ x) • ℓ) x :=
  HasDerivAt.comp_hasFDerivAt x (hΦ (ℓ x)) ℓ.hasFDerivAt

theorem fderiv_comp_clm {Φ φ : ℝ → ℝ} (hΦ : ∀ t, HasDerivAt Φ (φ t) t) (ℓ : E →L[ℝ] ℝ) :
    fderiv ℝ (fun y => Φ (ℓ y)) = fun x => φ (ℓ x) • ℓ :=
  funext fun x => (hasFDerivAt_comp_clm hΦ ℓ x).fderiv

theorem hasFDerivAt_fderiv_comp_clm {Φ φ φ' : ℝ → ℝ} (hΦ : ∀ t, HasDerivAt Φ (φ t) t)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (ℓ : E →L[ℝ] ℝ) (x : E) :
    HasFDerivAt (fderiv ℝ (fun y => Φ (ℓ y))) ((φ' (ℓ x) • ℓ).smulRight ℓ) x := by
  rw [fderiv_comp_clm hΦ ℓ]
  exact (HasDerivAt.comp_hasFDerivAt x (hφ (ℓ x)) ℓ.hasFDerivAt).smul_const ℓ

theorem fderiv_fderiv_comp_clm_apply {Φ φ φ' : ℝ → ℝ} (hΦ : ∀ t, HasDerivAt Φ (φ t) t)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (ℓ : E →L[ℝ] ℝ) (x w u : E) :
    fderiv ℝ (fderiv ℝ (fun y => Φ (ℓ y))) x w u = φ' (ℓ x) * ℓ w * ℓ u := by
  rw [(hasFDerivAt_fderiv_comp_clm hΦ hφ ℓ x).fderiv]
  simp [ContinuousLinearMap.smulRight_apply]

theorem contDiff_two_comp_clm {Φ φ φ' : ℝ → ℝ} (hΦ : ∀ t, HasDerivAt Φ (φ t) t)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ' : Continuous φ') (ℓ : E →L[ℝ] ℝ) :
    ContDiff ℝ 2 (fun y => Φ (ℓ y)) := by
  have h1 : ContDiff ℝ 1 φ := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hφ t).differentiableAt, ?_⟩
    have : deriv φ = φ' := funext fun t => (hφ t).deriv
    rw [this]; exact hφ'
  have h2 : ContDiff ℝ 2 Φ := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hΦ t).differentiableAt, by simp, ?_⟩
    have : deriv Φ = φ := funext fun t => (hΦ t).deriv
    rw [this]; exact h1
  exact h2.comp ℓ.contDiff

end Calculus

section Moments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem abs_pow_le_factorial_mul_exp (t : ℝ) (n : ℕ) :
    |t| ^ n ≤ n.factorial * (Real.exp t + Real.exp (-t)) := by
  have h1 := Real.pow_div_factorial_le_exp |t| (abs_nonneg t) n
  have h2 : Real.exp |t| ≤ Real.exp t + Real.exp (-t) := by
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith [Real.exp_pos (-t)]
    · rw [h]; linarith [Real.exp_pos t]
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ hf] at h1
  nlinarith

theorem integrable_pow_clm {b : ℝ} {μ : Measure E} (hμ : SubGaussianBound b μ) (ℓ : E →L[ℝ] ℝ)
    (n : ℕ) : Integrable (fun x => ℓ x ^ n) μ := by
  set d : E := (InnerProductSpace.toDual ℝ E).symm ℓ with hd
  have hℓ : ∀ x, ℓ x = ⟪d, x⟫ := fun x => by
    rw [hd, InnerProductSpace.toDual_symm_apply]
  refine ⟨(ℓ.continuous.pow n).aestronglyMeasurable, ?_⟩
  have h1 := hμ d
  have h2 := hμ (-d)
  simp only [inner_neg_left, norm_neg] at h2
  unfold HasFiniteIntegral
  calc ∫⁻ x, ‖ℓ x ^ n‖ₑ ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal n.factorial * (ENNReal.ofReal (Real.exp ⟪d, x⟫)
          + ENNReal.ofReal (Real.exp (-⟪d, x⟫))) ∂μ := by
        refine lintegral_mono fun x => ?_
        rw [Real.enorm_eq_ofReal_abs, abs_pow,
          ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hℓ]
        exact abs_pow_le_factorial_mul_exp _ n
    _ = ENNReal.ofReal n.factorial * (∫⁻ x, ENNReal.ofReal (Real.exp ⟪d, x⟫) ∂μ
          + ∫⁻ x, ENNReal.ofReal (Real.exp (-⟪d, x⟫)) ∂μ) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]
    _ < ⊤ := by
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
        · exact h1.trans_lt ENNReal.ofReal_lt_top
        · exact h2.trans_lt ENNReal.ofReal_lt_top

end Moments

section Young

theorem young_nat (k : ℕ) (hk : 1 ≤ k) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (k - 1) * y ≤ (((k : ℝ) - 1) * x ^ k + y ^ k) / k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := ((k : ℝ) - 1) / k) (w₂ := 1 / k)
    (p₁ := x ^ k) (p₂ := y ^ k)
    (div_nonneg (by have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                    linarith) hkpos.le) (by positivity) (by positivity) (by positivity)
    (by field_simp; ring)
  have e1 : (x ^ k) ^ (((k : ℝ) - 1) / k) = x ^ (k - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    have : (k : ℝ) * (((k : ℝ) - 1) / k) = ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk]; field_simp; simp
    rw [this, Real.rpow_natCast]
  have e2 : (y ^ k) ^ (1 / (k : ℝ)) = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
    have : (k : ℝ) * (1 / k) = 1 := by field_simp
    rw [this, Real.rpow_one]
  rw [e1, e2] at h
  refine h.trans (le_of_eq ?_)
  field_simp

theorem exists_pow_eq_of_pos (k : ℕ) (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    ∃ c : ℝ, 0 < c ∧ c ^ k = t := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨t ^ (1 / (k : ℝ)), Real.rpow_pos_of_pos ht _, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  have : (1 / (k : ℝ)) * k = 1 := by field_simp
  rw [this, Real.rpow_one]

/-- Young's inequality in the form used for the moment recursion. -/
theorem young_scaled (k : ℕ) (hk : 1 ≤ k) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (k - 1) * b ≤ (((k : ℝ) - 1) * a ^ k / (2 * k - 1) + (2 * k - 1) ^ (k - 1) * b ^ k) / k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (0 : ℝ) < 2 * k - 1 := by linarith
  obtain ⟨c, hc, hck⟩ := exists_pow_eq_of_pos k hk (inv_pos.2 hN)
  have hcm : 0 < c ^ (k - 1) := pow_pos hc _
  have h := young_nat k hk (x := c * a) (y := b / c ^ (k - 1)) (by positivity) (by positivity)
  have e1 : (c * a) ^ (k - 1) * (b / c ^ (k - 1)) = a ^ (k - 1) * b := by
    rw [mul_pow]; field_simp
  have e2 : (c * a) ^ k = a ^ k / (2 * k - 1) := by
    rw [mul_pow, hck]; field_simp
  have e3 : (b / c ^ (k - 1)) ^ k = (2 * k - 1) ^ (k - 1) * b ^ k := by
    rw [div_pow, ← pow_mul, mul_comm (k - 1) k, pow_mul, hck, inv_pow, div_inv_eq_mul, mul_comm]
  rw [e1, e2, e3] at h
  convert h using 3
  ring

end Young

section MomentBound

variable {α : Type*} [MeasurableSpace α]

/-- The moment recursion of Chatterjee's Lemma 2.2: if
`∫ f^{2k} = (2k-1) ∫ f^{2k-2} g²` then `∫ f^{2k} ≤ (2k-1)^k ∫ g^{2k}`. -/
theorem moment_le_of_identity {μ : Measure α} {f g : α → ℝ} (k : ℕ) (hk : 1 ≤ k)
    (hf : Integrable (fun x => f x ^ (2 * k)) μ)
    (hf' : Integrable (fun x => f x ^ (2 * k - 2) * g x ^ 2) μ)
    (hg : Integrable (fun x => g x ^ (2 * k)) μ)
    (hid : ∫ x, f x ^ (2 * k) ∂μ = (2 * (k : ℝ) - 1) * ∫ x, f x ^ (2 * k - 2) * g x ^ 2 ∂μ) :
    ∫ x, f x ^ (2 * k) ∂μ ≤ (2 * (k : ℝ) - 1) ^ k * ∫ x, g x ^ (2 * k) ∂μ := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (0 : ℝ) < 2 * k - 1 := by linarith
  set m := ∫ x, f x ^ (2 * k) ∂μ with hm
  set s := ∫ x, g x ^ (2 * k) ∂μ with hs
  have hpt : ∀ x, f x ^ (2 * k - 2) * g x ^ 2
      ≤ (((k : ℝ) - 1) * f x ^ (2 * k) / (2 * k - 1) + (2 * k - 1) ^ (k - 1) * g x ^ (2 * k)) / k := by
    intro x
    have := young_scaled k hk (a := f x ^ 2) (b := g x ^ 2) (sq_nonneg _) (sq_nonneg _)
    simp only [← pow_mul] at this
    have e : 2 * k - 2 = 2 * (k - 1) := by omega
    rw [e]
    exact this
  have hint : Integrable (fun x => (((k : ℝ) - 1) * f x ^ (2 * k) / (2 * k - 1)
      + (2 * k - 1) ^ (k - 1) * g x ^ (2 * k)) / k) μ :=
    (((hf.const_mul _).div_const _).add (hg.const_mul _)).div_const _
  have h1 := integral_mono hf' hint hpt
  rw [integral_div, integral_add ((hf.const_mul _).div_const _) (hg.const_mul _),
    integral_div, integral_const_mul, integral_const_mul] at h1
  have hkpos : (0 : ℝ) < k := by linarith
  have h2 : m ≤ (2 * (k : ℝ) - 1) * (((((k : ℝ) - 1) * m / (2 * k - 1)
      + (2 * k - 1) ^ (k - 1) * s)) / k) := by
    rw [← hm, ← hs] at h1
    calc m = (2 * (k : ℝ) - 1) * ∫ x, f x ^ (2 * k - 2) * g x ^ 2 ∂μ := hid
      _ ≤ _ := by gcongr
  have h3 : (k : ℝ) * m ≤ ((k : ℝ) - 1) * m + (2 * k - 1) ^ k * s := by
    have : (2 * (k : ℝ) - 1) * (((((k : ℝ) - 1) * m / (2 * k - 1)
      + (2 * k - 1) ^ (k - 1) * s)) / k) = (((k : ℝ) - 1) * m + (2 * k - 1) ^ k * s) / k := by
      have hpow : (2 * (k : ℝ) - 1) ^ k = (2 * k - 1) * (2 * k - 1) ^ (k - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hpow]; field_simp
    rw [this, le_div_iff₀ hkpos] at h2
    linarith
  linarith

end MomentBound

section Series

theorem coeff_le (k : ℕ) :
    (2 * (k : ℝ) - 1) ^ k / ((2 * k).factorial : ℝ) ≤ 2 ^ k / (k.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have h2f : (0 : ℝ) < ((2 * k).factorial : ℝ) := by exact_mod_cast (2 * k).factorial_pos
  have hn : (k + 1) ^ k ≤ (k + 1).ascFactorial k := Nat.pow_succ_le_ascFactorial _ _
  have hfac : k.factorial * (k + 1).ascFactorial k = (2 * k).factorial := by
    rw [Nat.factorial_mul_ascFactorial]; congr 1; ring
  have hR : (((k : ℝ) + 1) ^ k : ℝ) * k.factorial ≤ ((2 * k).factorial : ℝ) := by
    have : ((k + 1) ^ k : ℕ) * k.factorial ≤ (2 * k).factorial := by
      calc ((k + 1) ^ k) * k.factorial ≤ (k + 1).ascFactorial k * k.factorial :=
            Nat.mul_le_mul_right _ hn
        _ = _ := by rw [mul_comm, hfac]
    exact_mod_cast this
  rw [div_le_div_iff₀ h2f hkf]
  have h3 : (2 * (k : ℝ) - 1) ^ k ≤ (2 * ((k : ℝ) + 1)) ^ k :=
    pow_le_pow_left₀ (by linarith) (by linarith) k
  calc (2 * (k : ℝ) - 1) ^ k * k.factorial ≤ (2 * ((k : ℝ) + 1)) ^ k * k.factorial := by gcongr
    _ = 2 ^ k * (((k : ℝ) + 1) ^ k * k.factorial) := by rw [mul_pow]; ring
    _ ≤ 2 ^ k * ((2 * k).factorial : ℝ) := by gcongr

variable {α : Type*} [MeasurableSpace α]

theorem exp_mul_abs_le (θ y : ℝ) : Real.exp (θ * |y|) ≤ 2 * Real.cosh (θ * y) := by
  rw [Real.cosh_eq]
  rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; linarith [Real.exp_pos (-(θ * y))]
  · rw [h, mul_neg]; linarith [Real.exp_pos (θ * y)]

theorem lintegral_ofReal_const_mul_pow {μ : Measure α} {F : α → ℝ} (hF : Integrable F μ)
    (h0 : ∀ x, 0 ≤ F x) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ x, ENNReal.ofReal (c * F x) ∂μ = ENNReal.ofReal (c * ∫ x, F x ∂μ) := by
  rw [← integral_const_mul]
  exact (ofReal_integral_eq_lintegral_ofReal (hF.const_mul c)
    (Filter.Eventually.of_forall fun x => mul_nonneg hc (h0 x))).symm

/-- From the moment bounds of Lemma 2.2 to the exponential bound. -/
theorem lintegral_exp_abs_le_of_moments {μ : Measure α} {f g : α → ℝ} (hfm : Measurable f)
    (hgm : Measurable g) (hf : ∀ k : ℕ, Integrable (fun x => f x ^ (2 * k)) μ)
    (hg : ∀ k : ℕ, Integrable (fun x => g x ^ (2 * k)) μ)
    (hmom : ∀ k : ℕ, ∫ x, f x ^ (2 * k) ∂μ ≤ (2 * (k : ℝ) - 1) ^ k * ∫ x, g x ^ (2 * k) ∂μ)
    (θ : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (θ * |f x|)) ∂μ
      ≤ 2 * ∫⁻ x, ENNReal.ofReal (Real.exp (2 * θ ^ 2 * g x ^ 2)) ∂μ := by
  have hL : ∀ x, ENNReal.ofReal (Real.exp (θ * |f x|))
      ≤ 2 * ∑' n : ℕ, ENNReal.ofReal ((θ ^ (2 * n) / ((2 * n).factorial : ℝ)) * f x ^ (2 * n)) := by
    intro x
    have hs := (Real.hasSum_cosh (θ * f x))
    have hnn : ∀ n : ℕ, 0 ≤ (θ * f x) ^ (2 * n) / ((2 * n).factorial : ℝ) := fun n =>
      div_nonneg (Even.pow_nonneg (by simp) _) (by positivity)
    have := ENNReal.ofReal_tsum_of_nonneg hnn hs.summable
    rw [hs.tsum_eq] at this
    calc ENNReal.ofReal (Real.exp (θ * |f x|)) ≤ ENNReal.ofReal (2 * Real.cosh (θ * f x)) :=
          ENNReal.ofReal_le_ofReal (exp_mul_abs_le _ _)
      _ = 2 * ENNReal.ofReal (Real.cosh (θ * f x)) := by
          rw [ENNReal.ofReal_mul (by norm_num)]; simp
      _ = _ := by
          rw [this]
          congr 1
          refine tsum_congr fun n => ?_
          rw [mul_pow, mul_div_right_comm]
  have hR : ∀ x, ENNReal.ofReal (Real.exp (2 * θ ^ 2 * g x ^ 2))
      = ∑' n : ℕ, ENNReal.ofReal (((2 * θ ^ 2) ^ n / (n.factorial : ℝ)) * g x ^ (2 * n)) := by
    intro x
    have hs := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (2 * θ ^ 2 * g x ^ 2)
    have hnn : ∀ n : ℕ, 0 ≤ (2 * θ ^ 2 * g x ^ 2) ^ n / (n.factorial : ℝ) := fun n =>
      div_nonneg (pow_nonneg (by positivity) _) (by positivity)
    have := ENNReal.ofReal_tsum_of_nonneg hnn hs.summable
    rw [hs.tsum_eq, ← Real.exp_eq_exp_ℝ] at this
    rw [this]
    refine tsum_congr fun n => ?_
    congr 1
    rw [mul_pow, pow_mul, mul_div_right_comm]
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (θ * |f x|)) ∂μ
      ≤ ∫⁻ x, 2 * ∑' n : ℕ, ENNReal.ofReal ((θ ^ (2 * n) / ((2 * n).factorial : ℝ)) * f x ^ (2 * n)) ∂μ :=
        lintegral_mono hL
    _ = 2 * ∑' n : ℕ, ENNReal.ofReal ((θ ^ (2 * n) / ((2 * n).factorial : ℝ)) * ∫ x, f x ^ (2 * n) ∂μ) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_tsum (fun n => by fun_prop)]
        congr 1
        refine tsum_congr fun n => ?_
        exact lintegral_ofReal_const_mul_pow (hf n) (fun x => Even.pow_nonneg (by simp) _)
          (div_nonneg (Even.pow_nonneg (by simp) _) (by positivity))
    _ ≤ 2 * ∑' n : ℕ, ENNReal.ofReal (((2 * θ ^ 2) ^ n / (n.factorial : ℝ)) * ∫ x, g x ^ (2 * n) ∂μ) := by
        refine mul_le_mul_right (tsum_le_tsum fun n => ?_) _
        refine ENNReal.ofReal_le_ofReal ?_
        have hc : 0 ≤ θ ^ (2 * n) / ((2 * n).factorial : ℝ) :=
          div_nonneg (Even.pow_nonneg (by simp) _) (by positivity)
        calc (θ ^ (2 * n) / ((2 * n).factorial : ℝ)) * ∫ x, f x ^ (2 * n) ∂μ
            ≤ (θ ^ (2 * n) / ((2 * n).factorial : ℝ)) *
              ((2 * (n : ℝ) - 1) ^ n * ∫ x, g x ^ (2 * n) ∂μ) := by gcongr; exact hmom n
          _ = (θ ^ (2 * n) * ((2 * (n : ℝ) - 1) ^ n / ((2 * n).factorial : ℝ)))
              * ∫ x, g x ^ (2 * n) ∂μ := by ring
          _ ≤ (θ ^ (2 * n) * (2 ^ n / (n.factorial : ℝ))) * ∫ x, g x ^ (2 * n) ∂μ := by
              have h0 : 0 ≤ ∫ x, g x ^ (2 * n) ∂μ :=
                integral_nonneg fun x => Even.pow_nonneg (by simp) _
              have h1 : 0 ≤ θ ^ (2 * n) := Even.pow_nonneg (by simp) _
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (coeff_le n) h1) h0
          _ = _ := by rw [pow_mul]; ring
    _ = 2 * ∫⁻ x, ENNReal.ofReal (Real.exp (2 * θ ^ 2 * g x ^ 2)) ∂μ := by
        congr 1
        simp_rw [hR]
        rw [lintegral_tsum (fun n => by fun_prop)]
        refine tsum_congr fun n => ?_
        exact (lintegral_ofReal_const_mul_pow (hg n) (fun x => Even.pow_nonneg (by simp) _)
          (div_nonneg (pow_nonneg (by positivity) _) (by positivity))).symm

end Series

section Lemma22

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The identity of Chatterjee's Lemma 2.1 for `A = v vᵀ`, as a predicate on the measure `μ`. -/
def SteinIdentity (v : E → E) (μ : Measure E) : Prop :=
  ∀ {f : E → ℝ}, ContDiff ℝ 2 f → Integrable (fun x => f x ^ 2) μ →
    Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) μ →
    Integrable (fun x => fderiv ℝ (fderiv ℝ f) x (v x) (v x)) μ →
      Integrable (fun x => fderiv ℝ f x x) μ ∧
        ∫ x, fderiv ℝ f x x ∂μ = ∫ x, fderiv ℝ (fderiv ℝ f) x (v x) (v x) ∂μ

/-- Non-vacuity of `SteinIdentity`: the measure of Lemma 2.1. -/
theorem exists_steinIdentity {b : ℝ} (hb : 0 ≤ b) {v : E → E} (hv : Continuous v)
    (hvb : ∀ x, ‖v x‖ ^ 2 ≤ b) :
    ∃ μ : ProbabilityMeasure E, SubGaussianBound b (μ : Measure E) ∧
      SteinIdentity v (μ : Measure E) := by
  obtain ⟨μ, h1, h2⟩ := exists_stationary_lemma21 hb hv hvb
  exact ⟨μ, h1, fun hf a b c => h2 hf a b c⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem clm_comp_sq_le {b : ℝ} {v : E → E} (hvb : ∀ x, ‖v x‖ ^ 2 ≤ b) (ℓ : E →L[ℝ] ℝ) (x : E) :
    |ℓ (v x)| ^ 2 ≤ ‖ℓ‖ ^ 2 * b := by
  have h1 : |ℓ (v x)| ≤ ‖ℓ‖ * ‖v x‖ := by
    have := ℓ.le_opNorm (v x); rwa [Real.norm_eq_abs] at this
  calc |ℓ (v x)| ^ 2 ≤ (‖ℓ‖ * ‖v x‖) ^ 2 := by gcongr
    _ = ‖ℓ‖ ^ 2 * ‖v x‖ ^ 2 := by ring
    _ ≤ _ := by gcongr; exact hvb x

theorem integrable_comp_pow_mul_sq {b : ℝ} {μ : Measure E} (hμ : SubGaussianBound b μ)
    (ℓ : E →L[ℝ] ℝ) {w : E → ℝ} (hw : Continuous w) {C : ℝ} (hC : ∀ x, |w x| ≤ C) (n : ℕ) :
    Integrable (fun x => ℓ x ^ n * w x) μ :=
  (integrable_pow_clm hμ ℓ n).mul_bdd (c := C) hw.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa using hC x)

/-- The moment identity `E ℓ^{2k+2} = (2k+1) E ℓ^{2k} (ℓ ∘ v)²` from the Stein identity. -/
theorem moment_identity {b : ℝ} {μ : Measure E} (hμ : SubGaussianBound b μ) {v : E → E}
    (hv : Continuous v) (hvb : ∀ x, ‖v x‖ ^ 2 ≤ b) (hS : SteinIdentity v μ) (ℓ : E →L[ℝ] ℝ)
    (j : ℕ) :
    ∫ x, ℓ x ^ (2 * j + 2) ∂μ = (2 * (j : ℝ) + 1) * ∫ x, ℓ x ^ (2 * j) * ℓ (v x) ^ 2 ∂μ := by
  have hΦ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ (2 * j + 2)) ((2 * (j : ℝ) + 2) * t ^ (2 * j + 1)) t := by
    intro t
    have := hasDerivAt_pow (2 * j + 2) t
    simpa [Nat.add_sub_cancel] using this
  have hφ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (2 * (j : ℝ) + 2) * t ^ (2 * j + 1))
      ((2 * (j : ℝ) + 2) * ((2 * (j : ℝ) + 1) * t ^ (2 * j))) t := by
    intro t
    have := (hasDerivAt_pow (2 * j + 1) t).const_mul (2 * (j : ℝ) + 2)
    simpa [Nat.add_sub_cancel] using this
  have hφc : Continuous fun t : ℝ => (2 * (j : ℝ) + 2) * ((2 * (j : ℝ) + 1) * t ^ (2 * j)) := by
    fun_prop
  set f : E → ℝ := fun y => ℓ y ^ (2 * j + 2) with hf
  have hfd := fderiv_comp_clm (Φ := fun t : ℝ => t ^ (2 * j + 2)) hΦ ℓ
  have hfdd := fun x w u => fderiv_fderiv_comp_clm_apply (Φ := fun t : ℝ => t ^ (2 * j + 2)) hΦ hφ ℓ x w u
  have hC2 := contDiff_two_comp_clm (Φ := fun t : ℝ => t ^ (2 * j + 2)) hΦ hφ hφc ℓ
  have hbd := clm_comp_sq_le hvb ℓ
  have hw : Continuous fun x => ℓ (v x) ^ 2 := (ℓ.continuous.comp hv).pow 2
  have hwb : ∀ x, |ℓ (v x) ^ 2| ≤ ‖ℓ‖ ^ 2 * b := fun x => by
    rw [abs_pow]; exact hbd x
  have i1 : Integrable (fun x => f x ^ 2) μ := by
    simpa [hf, ← pow_mul] using integrable_pow_clm hμ ℓ ((2 * j + 2) * 2)
  have i2 : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) μ := by
    have : (fun x => ‖fderiv ℝ f x‖ ^ 2) = fun x =>
        ((2 * (j : ℝ) + 2) ^ 2 * ‖ℓ‖ ^ 2) * ℓ x ^ (2 * (2 * j + 1)) := by
      funext x
      rw [hf, hfd]
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← pow_mul]
      ring
    rw [this]
    exact (integrable_pow_clm hμ ℓ _).const_mul _
  have i3 : Integrable (fun x => fderiv ℝ (fderiv ℝ f) x (v x) (v x)) μ := by
    have : (fun x => fderiv ℝ (fderiv ℝ f) x (v x) (v x)) = fun x =>
        ((2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1)) * (ℓ x ^ (2 * j) * ℓ (v x) ^ 2) := by
      funext x
      rw [hf, hfdd]; ring
    rw [this]
    exact (integrable_comp_pow_mul_sq hμ ℓ hw hwb (2 * j)).const_mul _
  obtain ⟨_, h⟩ := hS (f := f) hC2 i1 i2 i3
  have e1 : ∀ x, fderiv ℝ f x x = (2 * (j : ℝ) + 2) * ℓ x ^ (2 * j + 2) := fun x => by
    rw [hf, hfd]; simp; ring
  have e2 : ∀ x, fderiv ℝ (fderiv ℝ f) x (v x) (v x) =
      ((2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1)) * (ℓ x ^ (2 * j) * ℓ (v x) ^ 2) := fun x => by
    rw [hf, hfdd]; ring
  simp_rw [e1, e2] at h
  rw [integral_const_mul, integral_const_mul] at h
  have hne : (2 * (j : ℝ) + 2) ≠ 0 := by positivity
  have : (2 * (j : ℝ) + 2) * ∫ x, ℓ x ^ (2 * j + 2) ∂μ =
      (2 * (j : ℝ) + 2) * ((2 * (j : ℝ) + 1) * ∫ x, ℓ x ^ (2 * j) * ℓ (v x) ^ 2 ∂μ) := by
    rw [h]; ring
  exact mul_left_cancel₀ hne this

/-- **Chatterjee, Lemma 2.2** (rank-one case `A = v vᵀ`): for the measure of Lemma 2.1 and a
continuous linear functional `ℓ` (in the source `ℓ x = x_i - x_j`, `ℓ (v x)² = v_{ij}(x)`),
`E exp(θ |ℓ X|) ≤ 2 E exp(2 θ² (ℓ v(X))²)`. -/
theorem lintegral_exp_abs_le {b : ℝ} {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : SubGaussianBound b μ) {v : E → E} (hv : Continuous v) (hvb : ∀ x, ‖v x‖ ^ 2 ≤ b)
    (hS : SteinIdentity v μ) (ℓ : E →L[ℝ] ℝ) (θ : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (θ * |ℓ x|)) ∂μ
      ≤ 2 * ∫⁻ x, ENNReal.ofReal (Real.exp (2 * θ ^ 2 * ℓ (v x) ^ 2)) ∂μ := by
  have hbd : ∀ x, |ℓ (v x)| ≤ ‖ℓ‖ * Real.sqrt b := fun x => by
    have h1 : |ℓ (v x)| ≤ ‖ℓ‖ * ‖v x‖ := by
      have := ℓ.le_opNorm (v x); rwa [Real.norm_eq_abs] at this
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact Real.le_sqrt_of_sq_le (hvb x)
  have hgm : Measurable fun x => ℓ (v x) := (ℓ.continuous.comp hv).measurable
  have hg : ∀ k : ℕ, Integrable (fun x => ℓ (v x) ^ (2 * k)) μ := fun k =>
    Integrable.of_bound (C := (‖ℓ‖ * Real.sqrt b) ^ (2 * k))
      (((ℓ.continuous.comp hv).pow _).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbd x) _)
  refine lintegral_exp_abs_le_of_moments ℓ.continuous.measurable hgm
    (fun k => integrable_pow_clm hμ ℓ _) hg (fun k => ?_) θ
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hid := moment_identity hμ hv hvb hS ℓ j
  have e : 2 * (j + 1) = 2 * j + 2 := by ring
  have e' : 2 * (j + 1) - 2 = 2 * j := by omega
  have e'' : 2 * ((j + 1 : ℕ) : ℝ) - 1 = 2 * (j : ℝ) + 1 := by push_cast; ring
  refine moment_le_of_identity (f := fun x => ℓ x) (g := fun x => ℓ (v x)) (j + 1) (by omega)
    (integrable_pow_clm hμ ℓ _) ?_ (hg _) ?_
  · rw [e']
    exact integrable_comp_pow_mul_sq hμ ℓ (w := fun x => ℓ (v x) ^ 2)
      ((ℓ.continuous.comp hv).pow 2) (C := ‖ℓ‖ ^ 2 * b) (fun x => by rw [abs_pow]; exact clm_comp_sq_le hvb ℓ x) (2 * j)
  · rw [e', e, e'']
    exact hid

end Lemma22

end

end DirectedUST.Infrastructure.KMT
