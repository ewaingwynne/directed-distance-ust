module

public import DirectedUST.Infrastructure.KMT.Deviation
public import DirectedUST.Infrastructure.KMT.SteinKernel

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Thm 1.2 of Chatterjee for a positive continuous density (KM2c, part 1)

Source: S. Chatterjee, *A new approach to strong embeddings*, arXiv:0711.0501v3, proof of Thm 1.2
(`\label{coupling}`), first paragraph: the case where `W` has a positive continuous density.

* `IsSteinCoeff P W T`: `E[W φ(W)] = E[T φ'(W)]` for every Lipschitz `φ` (with `deriv φ`).
* `IsSteinDensity.integral_mul_comp_eq`: `h(W) = E[T | W]` in the weak form
  `E[T ψ(W)] = E[h(W) ψ(W)]` for bounded measurable `ψ` (`h = steinKernel ρ`).
* `IsSteinDensity.steinKernel_le`: a bounded Stein coefficient bounds the Stein kernel.
* `IsSteinDensity.lintegral_exp_comp_steinKernel_le`: the Jensen step `E g(h(W)) ≤ E g(T)` for
  `g(t) = exp(c (t - s)²)` (proved by the tangent line inequality, without conditional expectation).
* `steinIdentity_comp`: the Stein identity of Lemma 2.1 for test functions `Φ ∘ ℓ`.
* `exists_coupling_steinLaw`: the coupling of `steinLaw ρ` with `N(0, σ²)` from Lemma 2.1 with
  `v = (√h(x₁), σ)`, the marginals via `IsSteinDensity.hasLaw_steinLaw`, and Lemma 2.2.
* `exists_coupling_of_steinDensity`: Thm 1.2 for `W ~ steinLaw ρ`, in terms of the law of the pair.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

/-- `T` is a Stein coefficient for `W` (Chatterjee, Thm 1.2, eq. (2)). -/
def IsSteinCoeff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W T : Ω → ℝ) : Prop :=
  ∀ (φ : ℝ → ℝ) (K : ℝ≥0), LipschitzWith K φ →
    ∫ ω, W ω * φ (W ω) ∂P = ∫ ω, T ω * deriv φ (W ω) ∂P

theorem exists_lipschitz_deriv_eq {ψ : ℝ → ℝ} (hψ : Measurable ψ) {B : ℝ}
    (hB : ∀ x, |ψ x| ≤ B) :
    ∃ (K : ℝ≥0) (φ : ℝ → ℝ), LipschitzWith K φ ∧ ∀ᵐ x, deriv φ x = ψ x := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hint : ∀ a b : ℝ, IntervalIntegrable ψ volume a b := fun a b =>
    intervalIntegrable_iff.2 (Measure.integrableOn_of_bounded (M := B)
      (by simp) hψ.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa using hB x))
  refine ⟨B.toNNReal, fun x => ∫ t in (0:ℝ)..x, ψ t, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ hB0, Real.dist_eq,
      intervalIntegral.integral_interval_sub_left (hint 0 x) (hint 0 y)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := B)
      (f := ψ) (fun t _ => by simpa using hB t)
    rw [Real.norm_eq_abs] at this
    exact this.trans (by rw [abs_sub_comm])
  · have hloc : LocallyIntegrable ψ volume :=
      locallyIntegrable_iff.2 fun k hk => Measure.integrableOn_of_bounded (M := B)
        hk.measure_lt_top.ne hψ.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by simpa using hB x)
    filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hloc] with x hx
    exact (hx 0).deriv

section Key

variable {ρ : ℝ → ℝ} (hρ : IsSteinDensity ρ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {W T : Ω → ℝ}

omit [IsProbabilityMeasure P] in
include hρ in
/-- The Stein kernel is the conditional expectation of the Stein coefficient given `W`, in the
weak form `E[T ψ(W)] = E[h(W) ψ(W)]` for bounded measurable `ψ`. -/
theorem IsSteinDensity.integral_mul_comp_eq (hW : HasLaw W (steinLaw ρ) P) (hS : IsSteinCoeff P W T)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) {B : ℝ} (hB : ∀ x, |ψ x| ≤ B) :
    ∫ ω, T ω * ψ (W ω) ∂P = ∫ ω, steinKernel ρ (W ω) * ψ (W ω) ∂P := by
  obtain ⟨K, φ, hφ, hae⟩ := exists_lipschitz_deriv_eq hψ hB
  have h1 := hρ.integral_comp_steinLaw hW hφ
  have h2 := hS φ K hφ
  have hae' : ∀ᵐ ω ∂P, deriv φ (W ω) = ψ (W ω) := by
    refine ae_of_ae_map hW.aemeasurable (p := fun x => deriv φ x = ψ x) ?_
    rw [hW.map_eq]
    exact (absolutelyContinuous_steinLaw (ρ := ρ)).ae_le hae
  calc ∫ ω, T ω * ψ (W ω) ∂P = ∫ ω, T ω * deriv φ (W ω) ∂P :=
        integral_congr_ae (hae'.mono fun ω hω => by simp only [hω])
    _ = ∫ ω, W ω * φ (W ω) ∂P := h2.symm
    _ = ∫ ω, steinKernel ρ (W ω) * deriv φ (W ω) ∂P := h1
    _ = _ := integral_congr_ae (hae'.mono fun ω hω => by simp only [hω])

include hρ in
/-- If the Stein coefficient is bounded above by `M`, so is the Stein kernel (everywhere, by
continuity and full support). -/
theorem IsSteinDensity.steinKernel_le (hW : HasLaw W (steinLaw ρ) P) (hT : Measurable T)
    {M : ℝ} (hTM : ∀ ω, |T ω| ≤ M) (hS : IsSteinCoeff P W T) : ∀ x, steinKernel ρ x ≤ M := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x₀, hx₀⟩ := hcon
  set U : Set ℝ := {x | M < steinKernel ρ x} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const hρ.continuous_steinKernel
  have hUm : MeasurableSet U := hUo.measurableSet
  set ψ : ℝ → ℝ := U.indicator 1 with hψ
  have hψm : Measurable ψ := measurable_const.indicator hUm
  have hψb : ∀ x, |ψ x| ≤ 1 := by
    intro x
    by_cases hx : x ∈ U <;> simp [hψ, hx]
  have key := hρ.integral_mul_comp_eq hW hS hψm hψb
  have hψW : AEStronglyMeasurable (fun ω => ψ (W ω)) P :=
    (hψm.comp_aemeasurable hW.aemeasurable).aestronglyMeasurable
  have hψWb : ∀ ω, ‖ψ (W ω)‖ ≤ 1 := fun ω => by simpa using hψb (W ω)
  have iT : Integrable (fun ω => T ω * ψ (W ω)) P :=
    Integrable.of_bound (C := M) (hT.aestronglyMeasurable.mul hψW)
      (Filter.Eventually.of_forall fun ω => by
        rw [norm_mul, Real.norm_eq_abs]
        have hM0 : 0 ≤ M := (abs_nonneg _).trans (hTM ω)
        calc |T ω| * ‖ψ (W ω)‖ ≤ M * 1 := mul_le_mul (hTM ω) (hψWb ω) (norm_nonneg _) hM0
          _ = M := mul_one M)
  have iH : Integrable (fun ω => steinKernel ρ (W ω) * ψ (W ω)) P :=
    (hW.integrable_comp hρ.integrable_steinKernel).mul_bdd (c := 1) hψW
      (Filter.Eventually.of_forall hψWb)
  set G : Ω → ℝ := fun ω => (steinKernel ρ (W ω) - T ω) * ψ (W ω) with hG
  have hGnn : ∀ ω, 0 ≤ G ω := fun ω => by
    by_cases hx : W ω ∈ U
    · have : ψ (W ω) = 1 := by simp [hψ, hx]
      have h1 : M < steinKernel ρ (W ω) := hx
      have h2 : T ω ≤ M := (le_abs_self _).trans (hTM ω)
      simp only [hG, this]; linarith
    · have : ψ (W ω) = 0 := by simp [hψ, hx]
      simp [hG, this]
  have hGint : Integrable G P := by
    have := iH.sub iT
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [hG, Pi.sub_apply]; ring
  have hG0 : ∫ ω, G ω ∂P = 0 := by
    have : G = fun ω => steinKernel ρ (W ω) * ψ (W ω) - T ω * ψ (W ω) := by
      funext ω; simp only [hG]; ring
    rw [this, integral_sub iH iT, key, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg hGnn hGint).1 hG0
  have hP0 : P (W ⁻¹' U) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with ω hω hx
    have hx' : W ω ∈ U := hx
    have : ψ (W ω) = 1 := by simp [hψ, hx']
    have h1 : M < steinKernel ρ (W ω) := hx'
    have h2 : T ω ≤ M := (le_abs_self _).trans (hTM ω)
    have : G ω = steinKernel ρ (W ω) - T ω := by simp only [hG, this]; ring
    simp only [Pi.zero_apply] at hω
    linarith
  have hPU : P (W ⁻¹' U) = steinLaw ρ U := hW.measure_eq (p := fun x => M < steinKernel ρ x) hUm
  have hvol : volume U ≠ 0 := (hUo.measure_pos volume ⟨x₀, hx₀⟩).ne'
  rw [hPU] at hP0
  exact hvol (hρ.volume_absolutelyContinuous_steinLaw hP0)

theorem exp_tangent_le (c s a t : ℝ) (hc : 0 ≤ c) :
    Real.exp (c * (a - s) ^ 2) + 2 * c * (a - s) * Real.exp (c * (a - s) ^ 2) * (t - a)
      ≤ Real.exp (c * (t - s) ^ 2) := by
  have h1 : c * (a - s) ^ 2 + 2 * c * (a - s) * (t - a) ≤ c * (t - s) ^ 2 := by
    nlinarith [mul_nonneg hc (sq_nonneg (t - a))]
  have h2 := Real.add_one_le_exp (c * (t - s) ^ 2 - c * (a - s) ^ 2)
  have h3 : Real.exp (c * (t - s) ^ 2) = Real.exp (c * (a - s) ^ 2) *
      Real.exp (c * (t - s) ^ 2 - c * (a - s) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h3]
  have h4 := Real.exp_pos (c * (a - s) ^ 2)
  nlinarith [mul_le_mul_of_nonneg_left h2 h4.le]

include hρ in
/-- The Jensen step of Chatterjee's proof of Thm 1.2: since `h(W) = E[T | W]`,
`E g(h(W)) ≤ E g(T)` for `g(t) = exp(c (t - s)²)`. -/
theorem IsSteinDensity.lintegral_exp_comp_steinKernel_le (hW : HasLaw W (steinLaw ρ) P)
    (hT : Measurable T) {M : ℝ} (hTM : ∀ ω, |T ω| ≤ M) (hS : IsSteinCoeff P W T) {c s : ℝ}
    (hc : 0 ≤ c) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (c * (steinKernel ρ x - s) ^ 2)) ∂(steinLaw ρ)
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (c * (T ω - s) ^ 2)) ∂P := by
  have hh := hρ.steinKernel_le hW hT hTM hS
  have hM0 : 0 ≤ M := ((hρ.steinKernel_pos 0).le).trans (hh 0)
  set D : ℝ := M + |s| with hD
  set g : ℝ → ℝ := fun a => Real.exp (c * (a - s) ^ 2) with hg
  have hgc : Continuous g := by simp only [hg]; fun_prop
  have hsq : ∀ a, |a| ≤ M → (a - s) ^ 2 ≤ D ^ 2 := fun a ha => by
    have : |a - s| ≤ D := (abs_sub _ _).trans (by linarith)
    exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
  have hgb : ∀ a, |a| ≤ M → g a ≤ Real.exp (c * D ^ 2) := fun a ha =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hsq a ha) hc)
  have hg0 : ∀ a, 0 < g a := fun a => Real.exp_pos _
  have hhabs : ∀ x, |steinKernel ρ x| ≤ M := fun x => by
    rw [abs_of_pos (hρ.steinKernel_pos x)]; exact hh x
  -- the test function
  set ψ : ℝ → ℝ := fun x => 2 * c * (steinKernel ρ x - s) * g (steinKernel ρ x) with hψ
  have hψc : Continuous ψ := by
    simp only [hψ]; exact (continuous_const.mul (hρ.continuous_steinKernel.sub continuous_const)).mul
      (hgc.comp hρ.continuous_steinKernel)
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 2 * c * D * Real.exp (c * D ^ 2) := ⟨_, rfl⟩
  have hψb : ∀ x, |ψ x| ≤ B := fun x => by
    have h1 : |steinKernel ρ x - s| ≤ D := (abs_sub _ _).trans (by linarith [hhabs x])
    have h2 := hgb _ (hhabs x)
    have h3 : 0 ≤ 2 * c := by positivity
    have h4 : |ψ x| = 2 * c * |steinKernel ρ x - s| * g (steinKernel ρ x) := by
      simp only [hψ]
      rw [abs_mul, abs_mul, abs_of_nonneg h3, abs_of_pos (hg0 _)]
    rw [h4, hBdef]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 h3) h2 (hg0 _).le (by positivity)
  have key := hρ.integral_mul_comp_eq hW hS hψc.measurable hψb
  have hWm := hW.aemeasurable
  have hψW : AEStronglyMeasurable (fun ω => ψ (W ω)) P :=
    (hψc.comp_aestronglyMeasurable hWm.aestronglyMeasurable)
  have hψWb : ∀ ω, ‖ψ (W ω)‖ ≤ B := fun ω => by simpa using hψb (W ω)
  have iT : Integrable (fun ω => T ω * ψ (W ω)) P :=
    Integrable.of_bound (C := M * B) (hT.aestronglyMeasurable.mul hψW)
      (Filter.Eventually.of_forall fun ω => by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (hTM ω) (hψWb ω) (norm_nonneg _) hM0)
  have iH : Integrable (fun ω => steinKernel ρ (W ω) * ψ (W ω)) P :=
    Integrable.of_bound (C := M * B)
      ((hρ.continuous_steinKernel.comp_aestronglyMeasurable hWm.aestronglyMeasurable).mul hψW)
      (Filter.Eventually.of_forall fun ω => by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (hhabs _) (hψWb ω) (norm_nonneg _) hM0)
  have iA : Integrable (fun ω => g (steinKernel ρ (W ω))) P :=
    Integrable.of_bound (C := Real.exp (c * D ^ 2))
      ((hgc.comp hρ.continuous_steinKernel).comp_aestronglyMeasurable hWm.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (hg0 _)]; exact hgb _ (hhabs _))
  have iG : Integrable (fun ω => g (T ω)) P :=
    Integrable.of_bound (C := Real.exp (c * D ^ 2))
      (hgc.comp_aestronglyMeasurable hT.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (hg0 _)]; exact hgb _ (hTM ω))
  have hJ : ∫ ω, (ψ (W ω) * (T ω - steinKernel ρ (W ω))) ∂P = 0 := by
    have : (fun ω => ψ (W ω) * (T ω - steinKernel ρ (W ω)))
        = fun ω => T ω * ψ (W ω) - steinKernel ρ (W ω) * ψ (W ω) := by
      funext ω; ring
    rw [this, integral_sub iT iH, key, sub_self]
  have iJ : Integrable (fun ω => ψ (W ω) * (T ω - steinKernel ρ (W ω))) P := by
    refine (iT.sub iH).congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]; ring
  have hmain : ∫ ω, g (steinKernel ρ (W ω)) ∂P ≤ ∫ ω, g (T ω) ∂P := by
    have h1 : ∫ ω, (g (steinKernel ρ (W ω)) + ψ (W ω) * (T ω - steinKernel ρ (W ω))) ∂P
        ≤ ∫ ω, g (T ω) ∂P := by
      refine integral_mono (iA.add iJ) iG fun ω => ?_
      have := exp_tangent_le c s (steinKernel ρ (W ω)) (T ω) hc
      simp only [hψ, hg]
      linarith
    rwa [integral_add iA iJ, hJ, add_zero] at h1
  have e1 : ∫⁻ x, ENNReal.ofReal (g (steinKernel ρ x)) ∂(steinLaw ρ)
      = ENNReal.ofReal (∫ ω, g (steinKernel ρ (W ω)) ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal iA (Filter.Eventually.of_forall fun ω => (hg0 _).le)]
    exact (hW.lintegral_comp (f := fun x => ENNReal.ofReal (g (steinKernel ρ x)))
      (ENNReal.measurable_ofReal.comp
        (hgc.comp hρ.continuous_steinKernel).measurable).aemeasurable).symm
  have e2 : ∫⁻ ω, ENNReal.ofReal (g (T ω)) ∂P = ENNReal.ofReal (∫ ω, g (T ω) ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal iG (Filter.Eventually.of_forall fun ω => (hg0 _).le)).symm
  rw [e1, e2]
  exact ENNReal.ofReal_le_ofReal hmain

end Key

/-! ### The standard Gaussian density -/

theorem hasDerivAt_gaussianPDFReal_one (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-(x * gaussianPDFReal 0 1 x)) x := by
  have h : ∀ y, gaussianPDFReal 0 1 y = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2)) := by
    intro y; simp [gaussianPDFReal_def, neg_div]
  have e : gaussianPDFReal 0 1 = fun y => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2)) :=
    funext h
  rw [e]
  have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
    have := ((hasDerivAt_pow 2 x).div_const 2).neg
    convert this using 1; ring
  have := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  convert this using 1
  ring

theorem tendsto_gaussianPDFReal_one : Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
  have e : gaussianPDFReal 0 1 = fun y => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2)) :=
    funext fun y => by simp [gaussianPDFReal_def, neg_div]
  rw [e]
  have h1 : Tendsto (fun y : ℝ => -(y ^ 2 / 2)) atTop atBot := by
    refine tendsto_neg_atTop_atBot.comp ?_
    exact (tendsto_pow_atTop (by norm_num)).atTop_div_const (by norm_num)
  simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (Real.sqrt (2 * Real.pi))⁻¹

theorem steinKernel_gaussianPDFReal (x : ℝ) : steinKernel (gaussianPDFReal 0 1) x = 1 := by
  have hρ := isSteinDensity_gaussianPDFReal
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := x) (f := fun y => -gaussianPDFReal 0 1 y)
    (f' := fun y => y * gaussianPDFReal 0 1 y) (m := 0)
    (continuous_neg.comp hρ.continuous).continuousWithinAt
    (fun y _ => by
      have := (hasDerivAt_gaussianPDFReal_one y).neg
      rwa [neg_neg] at this)
    (hρ.integrableOn_Ioi_mul_id x) (by simpa using tendsto_gaussianPDFReal_one.neg)
  unfold steinKernel steinTail
  rw [h]
  simp [(hρ.pos x).ne']


section Plane

/-- The plane carrying the vector `X = (X₁, X₂)` of Chatterjee's proof of Thm 1.2. -/
abbrev SteinPlane := EuclideanSpace ℝ (Fin 2)

/-- The field `v(x) = (√h(x₁), σ)` with `A = v vᵀ`. -/
noncomputable def steinField (h : ℝ → ℝ) (σ : ℝ) : SteinPlane → SteinPlane :=
  fun x => !₂[Real.sqrt (h (x 0)), σ]

theorem continuous_steinField {h : ℝ → ℝ} (hh : Continuous h) (σ : ℝ) :
    Continuous (steinField h σ) := by
  unfold steinField
  fun_prop

theorem norm_sq_steinField {h : ℝ → ℝ} (hh : ∀ x, 0 ≤ h x) (σ : ℝ) (x : SteinPlane) :
    ‖steinField h σ x‖ ^ 2 = h (x 0) + σ ^ 2 := by
  simp [steinField, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (hh _)]

theorem steinIdentity_comp {b : ℝ} {μ : Measure SteinPlane} [IsProbabilityMeasure μ]
    {v : SteinPlane → SteinPlane} (hμ : SubGaussianBound b μ) (hv : Continuous v)
    (hS : SteinIdentity v μ) (ℓ : SteinPlane →L[ℝ] ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {C : ℝ}
    (hC : ∀ t, |φ t| ≤ C) {C' : ℝ} (hC' : ∀ x, |deriv φ (ℓ x) * ℓ (v x) ^ 2| ≤ C') :
    ∫ x, ℓ x * φ (ℓ x) ∂μ = ∫ x, deriv φ (ℓ x) * ℓ (v x) ^ 2 ∂μ := by
  have hφc : Continuous φ := hφ.continuous
  have hφ'c : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hΦ : ∀ t, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, φ s) (φ t) t := fun t =>
    (hφc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hφ' : ∀ t, HasDerivAt φ (deriv φ t) t := fun t =>
    ((hφ.differentiable one_ne_zero) t).hasDerivAt
  have hΦb : ∀ t, |∫ s in (0 : ℝ)..t, φ s| ≤ C * |t| := fun t => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := C)
      (f := φ) (fun s _ => by simpa using hC s)
    rw [Real.norm_eq_abs, sub_zero, mul_comm] at this
    simpa [mul_comm] using this
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set Φ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, φ s with hΦdef
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun t => (hΦ t).continuousAt
  set f : SteinPlane → ℝ := fun y => Φ (ℓ y) with hf
  have hfd := fderiv_comp_clm hΦ ℓ
  have hfdd := fun x w u => fderiv_fderiv_comp_clm_apply hΦ hφ' ℓ x w u
  have hC2 := contDiff_two_comp_clm hΦ hφ' hφ'c ℓ
  have i1 : Integrable (fun x => f x ^ 2) μ := by
    refine Integrable.mono' ((integrable_pow_clm hμ ℓ 2).const_mul (C ^ 2)) ?_
      (Filter.Eventually.of_forall fun x => ?_)
    · exact ((hΦc.comp ℓ.continuous).pow 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_pow]
      calc |f x| ^ 2 ≤ (C * |ℓ x|) ^ 2 := by
            gcongr; exact hΦb _
        _ = C ^ 2 * ℓ x ^ 2 := by rw [mul_pow, sq_abs]
  have i2 : Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) μ := by
    have : (fun x => ‖fderiv ℝ f x‖ ^ 2) = fun x => (φ (ℓ x) * ‖ℓ‖) ^ 2 := by
      funext x
      rw [hf, hfd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
    rw [this]
    refine Integrable.of_bound (C := (C * ‖ℓ‖) ^ 2)
      (((hφc.comp ℓ.continuous).mul continuous_const).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_mul, abs_of_nonneg (norm_nonneg ℓ)]
    have := hC (ℓ x)
    gcongr
  have hhe : (fun x => fderiv ℝ (fderiv ℝ f) x (v x) (v x))
      = fun x => deriv φ (ℓ x) * ℓ (v x) ^ 2 := by
    funext x; rw [hf, hfdd]; ring
  have i3 : Integrable (fun x => fderiv ℝ (fderiv ℝ f) x (v x) (v x)) μ := by
    rw [hhe]
    exact Integrable.of_bound (C := C')
      ((hφ'c.comp ℓ.continuous).mul ((ℓ.continuous.comp hv).pow 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC' x)
  obtain ⟨_, h⟩ := hS (f := f) hC2 i1 i2 i3
  rw [hhe] at h
  have e1 : ∀ x, fderiv ℝ f x x = ℓ x * φ (ℓ x) := fun x => by
    rw [hf, hfd]; simp [mul_comm]
  simp_rw [e1] at h
  exact h

end Plane

section Coupling

open scoped RealInnerProductSpace

/-- The Gaussian law `N(0, σ²)` used in Thm 1.2. -/
theorem steinLaw_gaussianPDFReal : steinLaw (gaussianPDFReal 0 1) = gaussianReal 0 1 := by
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [gaussianReal_of_var_ne_zero 0 hv]
  rfl

/-- **Positive continuous density case of Thm 1.2** (the coupling of laws).  For a Stein density
`ρ` whose Stein kernel is bounded there is a probability measure `π` on `ℝ²` with marginals
`steinLaw ρ` and `N(0, σ²)` and `E exp(θ |x₁ - x₂|) ≤ 2 E exp(2θ² (√h(W) - σ)²)`. -/
theorem exists_coupling_steinLaw {ρ : ℝ → ℝ} (hρ : IsSteinDensity ρ) {M : ℝ}
    (hM : ∀ x, steinKernel ρ x ≤ M) {σ : ℝ} (hσ : 0 < σ) :
    ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧ π.map Prod.fst = steinLaw ρ ∧
      π.map Prod.snd = gaussianReal 0 (σ ^ 2).toNNReal ∧
      ∀ θ : ℝ, ∫⁻ p, ENNReal.ofReal (Real.exp (θ * |p.1 - p.2|)) ∂π
        ≤ 2 * ∫⁻ x, ENNReal.ofReal (Real.exp (2 * θ ^ 2 * (Real.sqrt (steinKernel ρ x) - σ) ^ 2))
            ∂(steinLaw ρ) := by
  set h := steinKernel ρ with hh
  have hpos : ∀ x, 0 < h x := hρ.steinKernel_pos
  have hcont : Continuous h := hρ.continuous_steinKernel
  have hb : 0 ≤ M + σ ^ 2 := by have := hpos 0; have := hM 0; nlinarith [sq_nonneg σ]
  have hv := continuous_steinField hcont σ
  have hvb : ∀ x, ‖steinField h σ x‖ ^ 2 ≤ M + σ ^ 2 := fun x => by
    rw [norm_sq_steinField (fun x => (hpos x).le)]; linarith [hM (x 0)]
  obtain ⟨μ, hsg, hS⟩ := exists_steinIdentity hb hv hvb
  set μ' : Measure SteinPlane := (μ : Measure SteinPlane) with hμ'
  have : IsProbabilityMeasure μ' := μ.prop
  set ℓ₀ : SteinPlane →L[ℝ] ℝ := EuclideanSpace.proj 0 with hℓ₀
  set ℓ₁ : SteinPlane →L[ℝ] ℝ := EuclideanSpace.proj 1 with hℓ₁
  have hℓ₀x : ∀ x, ℓ₀ x = x 0 := fun x => by simp [hℓ₀]
  have hℓ₁x : ∀ x, ℓ₁ x = x 1 := fun x => by simp [hℓ₁]
  have hℓ₀v : ∀ x, ℓ₀ (steinField h σ x) = Real.sqrt (h (x 0)) := fun x => by
    simp [hℓ₀, steinField]
  have hℓ₁v : ∀ x, ℓ₁ (steinField h σ x) = σ := fun x => by
    simp [hℓ₁, steinField]
  -- first marginal
  have hlaw1 : HasLaw (fun x : SteinPlane => x 0) (steinLaw ρ) μ' := by
    refine hρ.hasLaw_steinLaw (by fun_prop) ?_
    intro φ hφ _ _ ⟨C₃, hC₃⟩
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ t, |φ t| ≤ C := by assumption
    have := steinIdentity_comp hsg hv hS ℓ₀ hφ hC (C' := C₃) (fun x => by
      rw [hℓ₀x, hℓ₀v, Real.sq_sqrt (hpos _).le, mul_comm]; exact hC₃ _)
    simp_rw [hℓ₀v, hℓ₀x, Real.sq_sqrt (hpos _).le] at this
    simpa [mul_comm] using this
  -- second marginal
  have hρg := isSteinDensity_gaussianPDFReal
  set ℓ : SteinPlane →L[ℝ] ℝ := σ⁻¹ • ℓ₁ with hℓ
  have hℓx : ∀ x, ℓ x = σ⁻¹ * x 1 := fun x => by simp [hℓ, hℓ₁x]
  have hℓv : ∀ x, ℓ (steinField h σ x) = 1 := fun x => by
    simp [hℓ, hℓ₁v, inv_mul_cancel₀ hσ.ne']
  have hlaw2 : HasLaw (fun x : SteinPlane => σ⁻¹ * x 1) (gaussianReal 0 1) μ' := by
    rw [← steinLaw_gaussianPDFReal]
    refine hρg.hasLaw_steinLaw (by fun_prop) ?_
    intro φ hφ ⟨C, hC⟩ _ ⟨C₃, hC₃⟩
    have := steinIdentity_comp hsg hv hS ℓ hφ hC (C' := C₃) (fun x => by
      rw [hℓv]
      simpa [steinKernel_gaussianPDFReal] using hC₃ (ℓ x))
    simp_rw [hℓv, hℓx] at this
    simpa [steinKernel_gaussianPDFReal] using this
  have hlaw2' : HasLaw (fun x : SteinPlane => x 1) (gaussianReal 0 (σ ^ 2).toNNReal) μ' := by
    have e1 : (fun x : SteinPlane => x 1) = fun x => σ * (σ⁻¹ * x 1) := by
      funext x; field_simp
    have e2 : gaussianReal 0 (σ ^ 2).toNNReal
        = gaussianReal (σ * 0) (.mk (σ ^ 2) (sq_nonneg _) * 1) := by
      congr 1
      · simp
      · rw [mul_one]; ext; simp [Real.coe_toNNReal _ (sq_nonneg σ)]
    rw [e1, e2]
    exact gaussianReal_const_mul hlaw2 σ
  -- the pair
  have hpair : Measurable fun x : SteinPlane => (x 0, x 1) := by fun_prop
  refine ⟨μ'.map fun x => (x 0, x 1), inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hpair]; exact hlaw1.map_eq
  · rw [Measure.map_map measurable_snd hpair]; exact hlaw2'.map_eq
  · intro θ
    have key := lintegral_exp_abs_le hsg hv hvb hS (ℓ₀ - ℓ₁) θ
    have hd : ∀ x, (ℓ₀ - ℓ₁) x = x 0 - x 1 := fun x => by simp [hℓ₀x, hℓ₁x]
    simp only [hd] at key
    rw [lintegral_map (by fun_prop) hpair]
    refine key.trans (le_of_eq ?_)
    congr 1
    exact hlaw1.lintegral_comp (f := fun x => ENNReal.ofReal
      (Real.exp (2 * θ ^ 2 * (Real.sqrt (h x) - σ) ^ 2)))
      (by have := hcont; fun_prop)

theorem sq_sqrt_sub_le {a : ℝ} (ha : 0 ≤ a) {σ : ℝ} (hσ : 0 < σ) :
    (Real.sqrt a - σ) ^ 2 ≤ (a - σ ^ 2) ^ 2 / σ ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have h0 := Real.sqrt_nonneg a
  have h1 := Real.sq_sqrt ha
  have : (a - σ ^ 2) ^ 2 = (Real.sqrt a - σ) ^ 2 * (Real.sqrt a + σ) ^ 2 := by
    linear_combination (-(a + Real.sqrt a ^ 2 - 2 * σ ^ 2)) * h1
  rw [this]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)

/-- **Thm 1.2 for a positive continuous density**, in terms of the laws: if `W ~ steinLaw ρ`
has a bounded Stein coefficient `T` then there is a coupling of `W` with `N(0, σ²)` with
`E exp(θ|W - Z|) ≤ 2 E exp(2θ²(T - σ²)²/σ²)`. -/
theorem exists_coupling_of_steinDensity {ρ : ℝ → ℝ} (hρ : IsSteinDensity ρ) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W T : Ω → ℝ}
    (hW : HasLaw W (steinLaw ρ) P) (hT : Measurable T) {M : ℝ} (hTM : ∀ ω, |T ω| ≤ M)
    (hS : IsSteinCoeff P W T) {σ : ℝ} (hσ : 0 < σ) :
    ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧ π.map Prod.fst = steinLaw ρ ∧
      π.map Prod.snd = gaussianReal 0 (σ ^ 2).toNNReal ∧
      ∀ θ : ℝ, ∫⁻ p, ENNReal.ofReal (Real.exp (θ * |p.1 - p.2|)) ∂π
        ≤ 2 * ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * θ ^ 2 * (T ω - σ ^ 2) ^ 2 / σ ^ 2)) ∂P := by
  obtain ⟨π, hπ, h1, h2, h3⟩ := exists_coupling_steinLaw hρ (hρ.steinKernel_le hW hT hTM hS) hσ
  refine ⟨π, hπ, h1, h2, fun θ => (h3 θ).trans ?_⟩
  gcongr
  have hc : 0 ≤ 2 * θ ^ 2 / σ ^ 2 := by positivity
  have := hρ.lintegral_exp_comp_steinKernel_le hW hT hTM hS hc (s := σ ^ 2)
  refine le_trans (lintegral_mono fun x => ?_) (this.trans (le_of_eq ?_))
  · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := sq_sqrt_sub_le (hρ.steinKernel_pos x).le hσ
    calc 2 * θ ^ 2 * (Real.sqrt (steinKernel ρ x) - σ) ^ 2
        ≤ 2 * θ ^ 2 * ((steinKernel ρ x - σ ^ 2) ^ 2 / σ ^ 2) := by gcongr
      _ = 2 * θ ^ 2 / σ ^ 2 * (steinKernel ρ x - σ ^ 2) ^ 2 := by ring
  · congr 1
    funext ω
    congr 2
    ring

/-- Non-vacuity of `IsSteinCoeff`: `T = 1` is a Stein coefficient for a standard Gaussian. -/
theorem isSteinCoeff_gaussian : IsSteinCoeff (gaussianReal 0 1) id (fun _ => (1 : ℝ)) := by
  intro φ K hφ
  have := (isSteinDensity_gaussianPDFReal.integral_mul_steinLaw hφ).2.2
  rw [steinLaw_gaussianPDFReal] at this
  simpa [steinKernel_gaussianPDFReal] using this

end Coupling

end

end DirectedUST.Infrastructure.KMT
