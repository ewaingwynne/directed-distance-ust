module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Calculus lemmas for the rank-one Lemma 2.1 limit (KM2b)

Source-independent calculus infrastructure for Chatterjee's Lemma 2.1 (arXiv:0711.0501v3,
`\label{schauder}`):

* `taylor_remainder_le`: the second-order Taylor remainder along a segment is bounded by
  `c ‖y‖²` whenever the Hessian moves by at most `c` along the segment;
* `fderiv_mul_apply`, `hess_mul_apply`: Leibniz rules for the first and second Fréchet derivative of
  a product of two `C²` functions, evaluated on a vector;
* `dilate ψ a = x ↦ ψ (a⁻¹ x)` with its first and second derivatives (the cutoffs `f(x) g(x/a)`).
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasDerivAt_line_comp {f : E → ℝ} (hf : Differentiable ℝ f) (x y : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • y)) (fderiv ℝ f (x + t • y) y) t := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • y) y t := by
    simpa using ((hasDerivAt_id t).smul_const y).const_add x
  exact (hf (x + t • y)).hasFDerivAt.comp_hasDerivAt t h1

/-- Taylor remainder of order two along a segment. -/
theorem taylor_remainder_le {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x y : E) {c : ℝ}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ f) (x + t • y) - fderiv ℝ (fderiv ℝ f) x‖ ≤ c) :
    |f (x + y) - f x - fderiv ℝ f x y - (1 / 2) * fderiv ℝ (fderiv ℝ f) x y y|
      ≤ c * ‖y‖ ^ 2 := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf1' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hf2 : Differentiable ℝ (fderiv ℝ f) := hf1'.differentiable (by norm_num)
  set H := fderiv ℝ (fderiv ℝ f) with hH
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (x + s • y)) (fderiv ℝ f (x + t • y) y) t :=
    hasDerivAt_line_comp hf1 x y
  have hd2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • y) y) (H (x + t • y) y y) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => x + s • y) y t := by
      simpa using ((hasDerivAt_id t).smul_const y).const_add x
    have := ((hf2 (x + t • y)).hasFDerivAt.comp_hasDerivAt t h1)
    have h2 := (ContinuousLinearMap.apply ℝ ℝ y).hasFDerivAt.comp_hasDerivAt t this
    exact h2
  -- ψ t = g' t - g' 0 - t g'' 0
  set ψ : ℝ → ℝ := fun t => fderiv ℝ f (x + t • y) y - fderiv ℝ f x y - t * H x y y with hψ
  have hψd : ∀ t, HasDerivAt ψ (H (x + t • y) y y - H x y y) t := by
    intro t
    have := ((hd2 t).sub_const (fderiv ℝ f (x + (0:ℝ) • y) y)).sub
      ((hasDerivAt_id t).mul_const (H x y y))
    simp only [zero_smul, add_zero, id, one_mul] at this
    exact this
  have hψb : ∀ t ∈ Icc (0 : ℝ) 1, |ψ t| ≤ c * ‖y‖ ^ 2 := by
    intro t ht
    have key : ‖ψ t - ψ 0‖ ≤ (c * ‖y‖ ^ 2) * ‖t - 0‖ := by
      refine Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (0:ℝ) 1)
        (fun s _ => (hψd s).differentiableAt) (fun s hs => ?_) (convex_Icc 0 1)
        (left_mem_Icc.2 zero_le_one) ht
      rw [(hψd s).deriv, Real.norm_eq_abs]
      have : H (x + s • y) y y - H x y y = (H (x + s • y) - H x) y y := by simp
      rw [this]
      calc |(H (x + s • y) - H x) y y| ≤ ‖(H (x + s • y) - H x) y y‖ := le_of_eq (Real.norm_eq_abs _).symm
        _ ≤ ‖(H (x + s • y) - H x) y‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖(H (x + s • y) - H x)‖ * ‖y‖) * ‖y‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ c * ‖y‖ ^ 2 := by
          have := hc s hs
          nlinarith [norm_nonneg y, mul_le_mul_of_nonneg_right this (sq_nonneg ‖y‖)]
    have h0 : ψ 0 = 0 := by simp [hψ]
    rw [h0, sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at key
    have ht' : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
    calc |ψ t| ≤ (c * ‖y‖ ^ 2) * |t| := key
      _ ≤ c * ‖y‖ ^ 2 * 1 := by
        gcongr
        · have h0 := hc 0 ⟨le_rfl, zero_le_one⟩
          simp only [zero_smul, add_zero, sub_self] at h0
          have hc0 : 0 ≤ c := (ContinuousLinearMap.opNorm_nonneg (0 : E →L[ℝ] E →L[ℝ] ℝ)).trans h0
          positivity
      _ = _ := mul_one _
  -- φ
  set φ : ℝ → ℝ := fun t => f (x + t • y) - f x - t * fderiv ℝ f x y - t ^ 2 / 2 * H x y y with hφ
  have hφd : ∀ t, HasDerivAt φ (ψ t) t := by
    intro t
    have h3 : HasDerivAt (fun s : ℝ => s ^ 2 / 2 * H x y y) (t * H x y y) t := by
      have := ((hasDerivAt_pow 2 t).div_const 2).mul_const (H x y y)
      convert this using 1; ring
    have := (((hd1 t).sub_const (f (x + (0:ℝ) • y))).sub
      ((hasDerivAt_id t).mul_const (fderiv ℝ f x y))).sub h3
    simp only [zero_smul, add_zero, id, one_mul] at this
    convert this using 1
  have := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (0:ℝ) 1) (f := φ) (C := c * ‖y‖ ^ 2)
    (fun s _ => (hφd s).differentiableAt) (fun s hs => by
      rw [(hφd s).deriv, Real.norm_eq_abs]; exact hψb s hs) (convex_Icc 0 1)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simp only [hφ, zero_smul, add_zero, one_smul, Real.norm_eq_abs, sub_zero, mul_one,
    zero_mul, one_pow, norm_one] at this
  convert this using 2
  ring

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fderiv_mul_eq {φ f : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hf : ContDiff ℝ 2 f) :
    fderiv ℝ (fun y => φ y * f y) = fun y => φ y • fderiv ℝ f y + f y • fderiv ℝ φ y := by
  funext y
  exact (((hφ.differentiable (by norm_num)) y).hasFDerivAt.mul
    ((hf.differentiable (by norm_num)) y).hasFDerivAt).fderiv

theorem fderiv_mul_apply {φ f : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hf : ContDiff ℝ 2 f) (x w : E) :
    fderiv ℝ (fun y => φ y * f y) x w = φ x * fderiv ℝ f x w + f x * fderiv ℝ φ x w := by
  rw [fderiv_mul_eq hφ hf]; simp

theorem hess_mul_apply {φ f : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hf : ContDiff ℝ 2 f) (x w : E) :
    fderiv ℝ (fderiv ℝ (fun y => φ y * f y)) x w w
      = φ x * fderiv ℝ (fderiv ℝ f) x w w + 2 * (fderiv ℝ φ x w * fderiv ℝ f x w)
        + f x * fderiv ℝ (fderiv ℝ φ) x w w := by
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hφd := ((hφ.differentiable (by norm_num)) x).hasFDerivAt
  have hfd := ((hf.differentiable (by norm_num)) x).hasFDerivAt
  have hφ'd := ((hφ1.differentiable (by norm_num)) x).hasFDerivAt
  have hf'd := ((hf1.differentiable (by norm_num)) x).hasFDerivAt
  have h : HasFDerivAt (fun y => φ y • fderiv ℝ f y + f y • fderiv ℝ φ y) _ x :=
    (hφd.smul hf'd).add (hfd.smul hφ'd)
  rw [fderiv_mul_eq hφ hf]
  rw [h.fderiv]
  simp
  ring

end

section

section Scaled

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The dilated cutoff `x ↦ ψ (a⁻¹ x)`. -/
noncomputable def dilate (ψ : E → ℝ) (a : ℝ) (x : E) : ℝ := ψ (a⁻¹ • x)

theorem contDiff_dilate {ψ : E → ℝ} (h : ContDiff ℝ 2 ψ) (a : ℝ) : ContDiff ℝ 2 (dilate ψ a) :=
  h.comp (contDiff_const_smul a⁻¹)

theorem fderiv_dilate (ψ : E → ℝ) (a : ℝ) (x : E) :
    fderiv ℝ (dilate ψ a) x = a⁻¹ • fderiv ℝ ψ (a⁻¹ • x) :=
  fderiv_comp_smul (f := ψ) a⁻¹

theorem fderiv_dilate_apply (ψ : E → ℝ) (a : ℝ) (x w : E) :
    fderiv ℝ (dilate ψ a) x w = a⁻¹ * fderiv ℝ ψ (a⁻¹ • x) w := by
  rw [fderiv_dilate]; simp

theorem hess_dilate_apply {ψ : E → ℝ} (h : ContDiff ℝ 2 ψ) (a : ℝ) (x w : E) :
    fderiv ℝ (fderiv ℝ (dilate ψ a)) x w w
      = a⁻¹ * a⁻¹ * fderiv ℝ (fderiv ℝ ψ) (a⁻¹ • x) w w := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ ψ) := h.fderiv_right (by norm_num)
  have hd : Differentiable ℝ (fun y => fderiv ℝ ψ (a⁻¹ • y)) :=
    (h1.differentiable (by norm_num)).comp (differentiable_id.const_smul a⁻¹)
  have e1 : fderiv ℝ (dilate ψ a) = fun y => a⁻¹ • fderiv ℝ ψ (a⁻¹ • y) := funext (fderiv_dilate ψ a)
  have hd' : HasFDerivAt (fun y => fderiv ℝ ψ (a⁻¹ • y))
      (a⁻¹ • fderiv ℝ (fderiv ℝ ψ) (a⁻¹ • x)) x := by
    have := (hd x).hasFDerivAt
    rwa [show fderiv ℝ (fun y => fderiv ℝ ψ (a⁻¹ • y)) x = a⁻¹ • fderiv ℝ (fderiv ℝ ψ) (a⁻¹ • x)
      from fderiv_comp_smul (f := fderiv ℝ ψ) a⁻¹] at this
  have hd'' : HasFDerivAt (fun y => a⁻¹ • fderiv ℝ ψ (a⁻¹ • y))
      (a⁻¹ • (a⁻¹ • fderiv ℝ (fderiv ℝ ψ) (a⁻¹ • x))) x := hd'.const_smul a⁻¹
  rw [e1, hd''.fderiv]
  simp [mul_assoc]

theorem hasCompactSupport_dilate {ψ : E → ℝ} (h : HasCompactSupport ψ) {a : ℝ} (ha : a ≠ 0) :
    HasCompactSupport (dilate ψ a) :=
  h.comp_homeomorph (Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha))

end Scaled

end

end

end DirectedUST.Infrastructure.KMT
