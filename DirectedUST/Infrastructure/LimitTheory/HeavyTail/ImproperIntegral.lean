module

public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Heavy-tailed FCLT: the improper integral `∫₀^∞ (e^{iu} - 1) u^{-3/2} du` (packet F2, part 1)

Integrability of `(e^{iu} - 1) u^{-3/2}` on `(0, ∞)` (dominated by `min u 2 * u^{-3/2}`), the scaling
identities under `u = t x`, and `0 < Im (tailKappa c)` for `c > 0`.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

/-- The majorant `min u 2 * u^{-3/2}`. -/
def tailMajorant (u : ℝ) : ℝ := min u 2 * u ^ (-(3 / 2 : ℝ))

theorem tailMajorant_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ tailMajorant u := by
  unfold tailMajorant
  have : 0 ≤ min u 2 := le_min hu (by norm_num)
  positivity

theorem measurable_tailMajorant : Measurable tailMajorant := by
  unfold tailMajorant
  exact (measurable_id.min measurable_const).mul (measurable_id.pow_const _)

theorem integrableOn_tailMajorant : IntegrableOn tailMajorant (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    refine h1.mono' measurable_tailMajorant.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu => ?_)
    have hu0 : 0 < u := hu.1
    rw [Real.norm_eq_abs, abs_of_nonneg (tailMajorant_nonneg hu0.le)]
    unfold tailMajorant
    have : u ^ (-(1 / 2 : ℝ)) = u * u ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_one_add' hu0.le (by norm_num)]; norm_num
    rw [this]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  · have h1 : IntegrableOn (fun u : ℝ => 2 * u ^ (-(3 / 2 : ℝ))) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul 2
    refine h1.mono' measurable_tailMajorant.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u hu => ?_)
    have hu0 : 0 < u := lt_trans one_pos hu
    rw [Real.norm_eq_abs, abs_of_nonneg (tailMajorant_nonneg hu0.le)]
    unfold tailMajorant
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)

/-- Domination by a multiple of the majorant gives integrability on `(0, ∞)`. -/
theorem integrableOn_of_le_tailMajorant {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {K : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    (h : ∀ u : ℝ, 0 < u → ‖f u‖ ≤ K * tailMajorant u) : IntegrableOn f (Ioi 0) := by
  refine (integrableOn_tailMajorant.const_mul K).mono' hf ?_
  exact (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u hu => h u hu)

theorem norm_cexp_sub_one_le (u : ℝ) (hu : 0 ≤ u) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - 1‖ ≤ min u 2 := by
  refine le_min ?_ ?_
  · simpa [abs_of_nonneg hu] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := u))
  · calc ‖Complex.exp (Complex.I * (u : ℂ)) - 1‖
        ≤ ‖Complex.exp (Complex.I * (u : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp_I_mul_ofReal]; norm_num

/-- The integrand `(e^{iu} - 1) u^{-3/2}` with real power. -/
def tailIntegrand (u : ℝ) : ℂ :=
  (Complex.exp (Complex.I * (u : ℂ)) - 1) * ((u ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)

theorem measurable_tailIntegrand : Measurable tailIntegrand := by
  unfold tailIntegrand
  fun_prop

theorem integrableOn_tailIntegrand : IntegrableOn tailIntegrand (Ioi 0) := by
  refine integrableOn_of_le_tailMajorant (K := 1) measurable_tailIntegrand.aestronglyMeasurable ?_
  intro u hu
  unfold tailIntegrand tailMajorant
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_mul]
  exact mul_le_mul_of_nonneg_right (norm_cexp_sub_one_le u hu.le) (by positivity)

/-- The real improper integral `J = ∫₀^∞ (e^{iu} - 1) u^{-3/2} du`. -/
def tailJ : ℂ := ∫ u in Ioi (0 : ℝ), tailIntegrand u

theorem tailKappa_eq (c : ℝ) : tailKappa c = -(Complex.I * (c : ℂ)) * tailJ := by
  unfold tailKappa tailJ tailIntegrand
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu0 : (0 : ℝ) ≤ u := le_of_lt hu
  rw [show (-(3 / 2 : ℂ)) = (((-(3 / 2 : ℝ)) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow hu0]

theorem rpow_half_eq {t : ℝ} (ht : 0 < t) :
    t ^ (1 / 2 : ℝ) = (t ^ (-(3 / 2 : ℝ)))⁻¹ * t⁻¹ := by
  have : t⁻¹ = t ^ (-1 : ℝ) := (Real.rpow_neg_one t).symm
  rw [this, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]; norm_num

/-- Scaling: `∫₀^∞ (e^{itx} - 1) x^{-3/2} dx = t^{1/2} J` for `t > 0`. -/
theorem integral_scaled_tailIntegrand {t : ℝ} (ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), (Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) - 1) *
        ((x ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) = ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * tailJ := by
  have h := integral_comp_mul_left_Ioi tailIntegrand 0 ht
  simp only [mul_zero] at h
  have h2 : ∀ x ∈ Ioi (0 : ℝ), tailIntegrand (t * x) =
      ((t ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * ((Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) - 1) *
        ((x ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)) := by
    intro x hx
    unfold tailIntegrand
    rw [Real.mul_rpow ht.le (le_of_lt hx)]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h2, integral_const_mul] at h
  have h3 : ((t ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos ht _).ne'
  have h4 : ∫ x in Ioi (0 : ℝ), (Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) - 1) *
        ((x ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) = ((t ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)⁻¹ * (t⁻¹ • tailJ) := by
    rw [eq_inv_mul_iff_mul_eq₀ h3, h]; rfl
  rw [h4]
  have : ((t ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)⁻¹ * (t⁻¹ • tailJ) = ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * tailJ := by
    rw [rpow_half_eq ht]; push_cast
    rw [Complex.real_smul]; push_cast; ring
  exact this

/-- Scaling of the majorant: `∫₀^∞ min(tx, 2) x^{-3/2} dx = t^{1/2} A`. -/
def tailA : ℝ := ∫ u in Ioi (0 : ℝ), tailMajorant u

theorem integral_scaled_majorant {t : ℝ} (ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), min (t * x) 2 * x ^ (-(3 / 2 : ℝ)) = t ^ (1 / 2 : ℝ) * tailA := by
  have h := integral_comp_mul_left_Ioi tailMajorant 0 ht
  simp only [mul_zero] at h
  have h2 : ∀ x ∈ Ioi (0 : ℝ), tailMajorant (t * x) =
      t ^ (-(3 / 2 : ℝ)) * (min (t * x) 2 * x ^ (-(3 / 2 : ℝ))) := by
    intro x hx
    unfold tailMajorant
    rw [Real.mul_rpow ht.le (le_of_lt hx)]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h2, integral_const_mul] at h
  have h3 : t ^ (-(3 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have h5 : ∫ x in Ioi (0 : ℝ), min (t * x) 2 * x ^ (-(3 / 2 : ℝ)) =
      (t ^ (-(3 / 2 : ℝ)))⁻¹ * (t⁻¹ * tailA) := by
    rw [eq_inv_mul_iff_mul_eq₀ h3, h, smul_eq_mul]; rfl
  rw [h5, rpow_half_eq ht, mul_assoc]

theorem tailMajorant_mul {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    tailMajorant (t * x) = t ^ (-(3 / 2 : ℝ)) * (min (t * x) 2 * x ^ (-(3 / 2 : ℝ))) := by
  unfold tailMajorant
  rw [Real.mul_rpow ht.le hx]
  ring

theorem integrableOn_scaled_majorant {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : ℝ => min (t * x) 2 * x ^ (-(3 / 2 : ℝ))) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff tailMajorant 0 ht).mpr
    (by simpa using integrableOn_tailMajorant)
  have h3 : t ^ (-(3 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  refine IntegrableOn.congr_fun (h.const_mul ((t ^ (-(3 / 2 : ℝ)))⁻¹)) (fun x hx => ?_) measurableSet_Ioi
  rw [tailMajorant_mul ht (le_of_lt hx), ← mul_assoc, inv_mul_cancel₀ h3, one_mul]

theorem one_sub_cos_ge {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : u ^ 2 / 4 ≤ 1 - Real.cos u := by
  have h := Real.cos_bound (x := u) (by rw [abs_of_nonneg h0]; exact h1)
  rw [abs_of_nonneg h0] at h
  have h2 := (abs_le.mp h).2
  have h3 : u ^ 4 ≤ u ^ 2 := by
    have : u ^ 4 = u ^ 2 * u ^ 2 := by ring
    rw [this]; exact mul_le_of_le_one_right (by positivity) (by nlinarith)
  nlinarith [sq_nonneg u]

theorem re_tailJ_eq : tailJ.re = ∫ u in Ioi (0 : ℝ), (Real.cos u - 1) * u ^ (-(3 / 2 : ℝ)) := by
  have h := integral_re (𝕜 := ℂ) integrableOn_tailIntegrand
  unfold tailJ
  rw [show (∫ u in Ioi (0 : ℝ), tailIntegrand u).re = RCLike.re (∫ u in Ioi (0 : ℝ), tailIntegrand u)
    from rfl, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  simp only [tailIntegrand, RCLike.re_to_complex]
  rw [Complex.re_mul_ofReal, Complex.sub_re, Complex.one_re]
  have : Complex.I * (u : ℂ) = (u : ℂ) * Complex.I := mul_comm _ _
  rw [this, Complex.exp_ofReal_mul_I_re]

theorem re_tailJ_neg : tailJ.re < 0 := by
  rw [re_tailJ_eq]
  have hint0 : IntegrableOn (fun u : ℝ => (Real.cos u - 1) * u ^ (-(3 / 2 : ℝ))) (Ioi 0) := by
    have h := (integrableOn_tailIntegrand).re
    refine h.congr_fun (fun u hu => ?_) measurableSet_Ioi
    simp only [tailIntegrand, RCLike.re_to_complex]
    rw [Complex.re_mul_ofReal, Complex.sub_re, Complex.one_re]
    have : Complex.I * (u : ℂ) = (u : ℂ) * Complex.I := mul_comm _ _
    rw [this, Complex.exp_ofReal_mul_I_re]
  have hint : IntegrableOn (fun u : ℝ => (1 - Real.cos u) * u ^ (-(3 / 2 : ℝ))) (Ioi 0) := by
    refine hint0.neg.congr_fun (fun u _ => ?_) measurableSet_Ioi
    simp only [Pi.neg_apply]; ring
  have hnonneg : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ (1 - Real.cos u) * u ^ (-(3 / 2 : ℝ)) := fun u hu =>
    mul_nonneg (by linarith [Real.cos_le_one u]) (Real.rpow_nonneg (le_of_lt hu) _)
  have hpos : 0 < ∫ u in Ioi (0 : ℝ), (1 - Real.cos u) * u ^ (-(3 / 2 : ℝ)) := by
    have h1 : ∫ u in Ioc (0 : ℝ) 1, (1 - Real.cos u) * u ^ (-(3 / 2 : ℝ)) ≤
        ∫ u in Ioi (0 : ℝ), (1 - Real.cos u) * u ^ (-(3 / 2 : ℝ)) :=
      setIntegral_mono_set hint ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Filter.Eventually.of_forall hnonneg))
        (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
    have hI : IntervalIntegrable (fun u : ℝ => u ^ (1 / 2 : ℝ)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 : ∫ u in Ioc (0 : ℝ) 1, (1 / 4) * u ^ (1 / 2 : ℝ) ≤
        ∫ u in Ioc (0 : ℝ) 1, (1 - Real.cos u) * u ^ (-(3 / 2 : ℝ)) := by
      refine setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        hI |>.const_mul _) (hint.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc ?_
      intro u hu
      have hu0 : 0 < u := hu.1
      have h3 := one_sub_cos_ge hu0.le hu.2
      have h4 : u ^ (1 / 2 : ℝ) = u ^ 2 * u ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hu0]; norm_num
      rw [h4]
      have := Real.rpow_pos_of_pos hu0 (-(3 / 2 : ℝ))
      nlinarith
    have h5 : 0 < ∫ u in Ioc (0 : ℝ) 1, (1 / 4) * u ^ (1 / 2 : ℝ) := by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]
      refine mul_pos (by norm_num) ?_
      exact intervalIntegral.intervalIntegral_pos_of_pos_on hI
        (fun u hu => Real.rpow_pos_of_pos hu.1 _) one_pos
    linarith
  have : ∫ u in Ioi (0 : ℝ), (Real.cos u - 1) * u ^ (-(3 / 2 : ℝ)) =
      -∫ u in Ioi (0 : ℝ), (1 - Real.cos u) * u ^ (-(3 / 2 : ℝ)) := by
    rw [← integral_neg]; congr 1; ext u; ring
  rw [this]; linarith

/-- `Im (tailKappa c) > 0` for `c > 0`. -/
theorem tailKappa_im_pos (c : ℝ) (hc : 0 < c) : 0 < (tailKappa c).im := by
  rw [tailKappa_eq]
  have : (-(Complex.I * (c : ℂ)) * tailJ).im = -(c * tailJ.re) := by
    simp [Complex.mul_im, Complex.mul_re]
  rw [this]
  nlinarith [re_tailJ_neg]

end

end

end DirectedUST.Infrastructure.HeavyTail
