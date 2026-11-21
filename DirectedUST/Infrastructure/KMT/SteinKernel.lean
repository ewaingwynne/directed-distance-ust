module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Chatterjee's Lemma 2.3: the Stein kernel of a density (KM2a)

Source: S. Chatterjee, *A new approach to strong embeddings*, arXiv:0711.0501v3, Lemma 2.3
(`\label{ipartslemma}`), used in the positive-continuous-density case of the proof of Thm 1.2.

For a density `ρ` (`IsSteinDensity ρ`: continuous, everywhere positive, probability density,
mean zero, finite second moment) the Stein kernel is
`steinKernel ρ x = (∫_x^∞ y ρ(y) dy) / ρ(x)` and `steinLaw ρ` is the law with density `ρ`.

* `IsSteinDensity.integral_mul_steinLaw`: `E[X φ(X)] = E[h(X) φ'(X)]` for every Lipschitz `φ`
  (with `deriv φ`), together with the integrability of both sides; `integral_comp_steinLaw` is
  the random-variable form for any `W` with `HasLaw W (steinLaw ρ) P`.
* `steinKernel_pos`, `continuous_steinKernel`, `integrable_steinKernel`: `h > 0`, `h` continuous,
  `h ∈ L¹(ρ)`.
* `steinKernel_unique` (`steinKernel_unique_volume`): a measurable integrable `h₁` satisfying the
  identity for all Lipschitz `φ` equals `h` almost everywhere.
* `hasLaw_steinLaw`: the converse, `Y` satisfying the identity for the bounded `C¹` test functions
  has law `steinLaw ρ`.
* `isSteinDensity_gaussianPDFReal`: non-vacuity (the standard Gaussian density).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

/-- A positive continuous probability density with mean zero and finite second moment. -/
structure IsSteinDensity (ρ : ℝ → ℝ) : Prop where
  continuous : Continuous ρ
  pos : ∀ x, 0 < ρ x
  integrable : Integrable ρ
  integral_eq_one : ∫ x, ρ x = 1
  integrable_sq : Integrable (fun x => x ^ 2 * ρ x)
  integral_mean : ∫ x, x * ρ x = 0

/-- The law with density `ρ`. -/
noncomputable def steinLaw (ρ : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (ρ x))

/-- `u(x) = ∫_x^∞ y ρ(y) dy`. -/
noncomputable def steinTail (ρ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in Ioi x, y * ρ y

/-- The Stein kernel `h(x) = (∫_x^∞ y ρ(y) dy) / ρ(x)`. -/
noncomputable def steinKernel (ρ : ℝ → ℝ) (x : ℝ) : ℝ := steinTail ρ x / ρ x

namespace IsSteinDensity

variable {ρ : ℝ → ℝ} (hρ : IsSteinDensity ρ)
include hρ

theorem nonneg (x : ℝ) : 0 ≤ ρ x := (hρ.pos x).le

theorem integrable_abs_mul : Integrable (fun x => |x| * ρ x) := by
  refine (hρ.integrable.add hρ.integrable_sq).mono' (by
    have := hρ.continuous; fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  have h0 := hρ.nonneg x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have : |x| ≤ 1 + x ^ 2 := by
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  simp only [Pi.add_apply]
  nlinarith

theorem integrable_mul_id : Integrable (fun x => x * ρ x) := by
  refine hρ.integrable_abs_mul.mono' (by have := hρ.continuous; fun_prop)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ.nonneg x)]

theorem integrable_F : Integrable (fun x => (|x| + x ^ 2) * ρ x) := by
  have := hρ.integrable_abs_mul.add hρ.integrable_sq
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply]; ring


/-! ### Tails -/

theorem integrableOn_Ioi_mul_id (x : ℝ) : IntegrableOn (fun y => y * ρ y) (Ioi x) :=
  hρ.integrable_mul_id.integrableOn

theorem steinTail_eq_neg (x : ℝ) : steinTail ρ x = -∫ y in Iic x, y * ρ y := by
  have := intervalIntegral.integral_Iic_add_Ioi (f := fun y => y * ρ y) (μ := volume) (b := x)
    hρ.integrable_mul_id.integrableOn hρ.integrable_mul_id.integrableOn
  rw [hρ.integral_mean] at this
  unfold steinTail; linarith

theorem steinTail_hasDerivAt (x : ℝ) : HasDerivAt (steinTail ρ) (-(x * ρ x)) x := by
  have hg : Continuous fun y => y * ρ y := by have := hρ.continuous; fun_prop
  have h1 := (hg.integral_hasStrictDerivAt 0 x).hasDerivAt.neg
  have h2 : steinTail ρ = fun b => steinTail ρ 0 - ∫ y in (0:ℝ)..b, y * ρ y := by
    funext b
    have := intervalIntegral.integral_Ioi_sub_Ioi' (μ := volume) (f := fun y => y * ρ y)
      (a := 0) (b := b) (hρ.integrableOn_Ioi_mul_id 0) (hρ.integrableOn_Ioi_mul_id b)
    unfold steinTail; linarith
  rw [h2]
  convert h1.const_add (steinTail ρ 0) using 1

theorem continuous_steinTail : Continuous (steinTail ρ) :=
  continuous_iff_continuousAt.2 fun x => (hρ.steinTail_hasDerivAt x).continuousAt

theorem steinTail_pos (x : ℝ) : 0 < steinTail ρ x := by
  have hc : Continuous fun y => y * ρ y := by have := hρ.continuous; fun_prop
  rcases le_or_gt 0 x with hx | hx
  · unfold steinTail
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have : Function.support (fun y => y * ρ y) ∩ Ioi x = Ioi x := by
        refine inter_eq_right.2 fun y hy => ?_
        have : 0 < y := lt_of_le_of_lt hx hy
        simp [this.ne', (hρ.pos y).ne']
      rw [this]; simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have : 0 < y := lt_of_le_of_lt hx hy
      exact (mul_pos this (hρ.pos y)).le
    · exact hρ.integrableOn_Ioi_mul_id x
  · rw [steinTail_eq_neg hρ, neg_pos]
    have : 0 < ∫ y in Iic x, -(y * ρ y) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have : Function.support (fun y => -(y * ρ y)) ∩ Iic x = Iic x := by
          refine inter_eq_right.2 fun y hy => ?_
          have : y < 0 := lt_of_le_of_lt hy hx
          simp [this.ne, (hρ.pos y).ne']
        rw [this]; simp
      · filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
        have : y < 0 := lt_of_le_of_lt hy hx
        have := mul_neg_of_neg_of_pos this (hρ.pos y)
        simp only [Pi.zero_apply]; linarith
      · exact hρ.integrable_mul_id.integrableOn.neg
    rw [integral_neg] at this; linarith


/-! ### Decay of the tail -/

omit hρ in
theorem tendsto_setIntegral_Ioi {F : ℝ → ℝ} (hF : Integrable F) :
    Tendsto (fun t : ℝ => ∫ y in Ioi t, F y) atTop (𝓝 0) := by
  have := tendsto_setIntegral_of_antitone (μ := volume) (f := F) (s := fun t : ℝ => Ioi t)
    (fun _ => measurableSet_Ioi) (fun a b hab => Ioi_subset_Ioi hab) ⟨0, hF.integrableOn⟩
  have h2 : (⋂ t : ℝ, Ioi t) = ∅ := by
    ext x; simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact ⟨x, le_rfl⟩
  simpa [h2] using this

omit hρ in
theorem tendsto_setIntegral_Iic {F : ℝ → ℝ} (hF : Integrable F) :
    Tendsto (fun t : ℝ => ∫ y in Iic (-t), F y) atTop (𝓝 0) := by
  have := tendsto_setIntegral_of_antitone (μ := volume) (f := F) (s := fun t : ℝ => Iic (-t))
    (fun _ => measurableSet_Iic) (fun a b hab => Iic_subset_Iic.2 (neg_le_neg hab))
    ⟨0, hF.integrableOn⟩
  have h2 : (⋂ t : ℝ, Iic (-t)) = ∅ := by
    ext x; simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false, not_forall, not_le]
    exact ⟨-x + 1, by linarith⟩
  simpa [h2] using this

theorem tendsto_mul_steinTail_pos :
    Tendsto (fun t : ℝ => (1 + t) * steinTail ρ t) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_setIntegral_Ioi hρ.integrable_F)
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact mul_nonneg (by linarith) (hρ.steinTail_pos t).le
  · filter_upwards [eventually_ge_atTop 0] with t ht
    unfold steinTail
    rw [← integral_const_mul]
    refine setIntegral_mono_on ?_ (hρ.integrable_F.integrableOn) measurableSet_Ioi ?_
    · exact (hρ.integrableOn_Ioi_mul_id t).const_mul _
    · intro y hy
      have hy0 : 0 < y := lt_of_le_of_lt ht hy
      have := hρ.pos y
      rw [abs_of_pos hy0]
      have h3 : (1 + t) * y ≤ y + y ^ 2 := by nlinarith [mem_Ioi.1 hy]
      calc (1 + t) * (y * ρ y) = ((1 + t) * y) * ρ y := by ring
        _ ≤ (y + y ^ 2) * ρ y := by gcongr

theorem tendsto_mul_steinTail_neg :
    Tendsto (fun t : ℝ => (1 + t) * steinTail ρ (-t)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_setIntegral_Iic hρ.integrable_F)
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact mul_nonneg (by linarith) (hρ.steinTail_pos _).le
  · filter_upwards [eventually_ge_atTop 0] with t ht
    rw [steinTail_eq_neg hρ, mul_neg, ← integral_const_mul, ← integral_neg]
    refine setIntegral_mono_on ?_ (hρ.integrable_F.integrableOn) measurableSet_Iic ?_
    · exact ((hρ.integrable_mul_id.integrableOn).const_mul (1 + t)).neg
    · intro y hy
      have hy0 : y ≤ -t := mem_Iic.1 hy
      have := hρ.pos y
      have hy1 : |y| = -y := abs_of_nonpos (by linarith)
      rw [hy1]
      have h3 : (1 + t) * (-y) ≤ -y + y ^ 2 := by nlinarith
      calc -((1 + t) * (y * ρ y)) = ((1 + t) * (-y)) * ρ y := by ring
        _ ≤ (-y + y ^ 2) * ρ y := by gcongr


/-! ### Integration by parts on intervals and on the line -/

theorem deriv_steinTail (x : ℝ) : deriv (steinTail ρ) x = -(x * ρ x) :=
  (hρ.steinTail_hasDerivAt x).deriv

theorem steinTail_absolutelyContinuous (a b : ℝ) :
    AbsolutelyContinuousOnInterval (steinTail ρ) a b := by
  have hd : ContDiff ℝ 1 (steinTail ρ) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x => (hρ.steinTail_hasDerivAt x).differentiableAt, ?_⟩
    have : deriv (steinTail ρ) = fun x => -(x * ρ x) := funext hρ.deriv_steinTail
    rw [this]; have := hρ.continuous; fun_prop
  exact hd.contDiffOn.absolutelyContinuousOnInterval

/-- Integration by parts for a Lipschitz test function on `[a, b]`. -/
theorem integral_steinTail_mul_deriv {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ) (a b : ℝ) :
    ∫ x in a..b, steinTail ρ x * deriv φ x =
      steinTail ρ b * φ b - steinTail ρ a * φ a + ∫ x in a..b, (x * ρ x) * φ x := by
  have h := (hρ.steinTail_absolutelyContinuous a b).integral_mul_deriv_eq_deriv_mul
    (g := φ) (hφ.lipschitzOnWith.absolutelyContinuousOnInterval)
  rw [h]
  have : ∫ x in a..b, deriv (steinTail ρ) x * φ x = -∫ x in a..b, (x * ρ x) * φ x := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp [hρ.deriv_steinTail x]
  rw [this]; ring

omit hρ in
theorem abs_le_of_lipschitz {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ) (x : ℝ) :
    |φ x| ≤ |φ 0| + K * |x| := by
  have := hφ.dist_le_mul x 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at this
  have := abs_sub_abs_le_abs_sub (φ x) (φ 0)
  linarith

omit hρ in
theorem abs_deriv_le_of_lipschitz {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ) (x : ℝ) :
    |deriv φ x| ≤ K := by
  simpa using norm_deriv_le_of_lipschitz hφ (x₀ := x)

theorem integrable_mul_lipschitz {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ) :
    Integrable (fun x => (x * ρ x) * φ x) := by
  have hm : Continuous φ := hφ.continuous
  have hb : Integrable (fun x => |φ 0| * (|x| * ρ x) + K * (x ^ 2 * ρ x)) :=
    (hρ.integrable_abs_mul.const_mul _).add (hρ.integrable_sq.const_mul _)
  refine hb.mono' (by have := hρ.continuous; fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  have h0 := hρ.nonneg x
  have := abs_le_of_lipschitz hφ x
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h0]
  calc |x| * ρ x * |φ x| = (|x| * |φ x|) * ρ x := by ring
    _ ≤ (|x| * (|φ 0| + K * |x|)) * ρ x := by gcongr
    _ = _ := by rw [← sq_abs x]; ring

theorem integrable_steinTail : Integrable (steinTail ρ) := by
  refine integrable_of_intervalIntegral_norm_bounded
    (2 + ∫ x, x ^ 2 * ρ x) (l := atTop) (a := fun t : ℝ => -t) (b := fun t : ℝ => t)
    (fun t => (hρ.continuous_steinTail.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    tendsto_neg_atTop_atBot tendsto_id ?_
  have h1 := hρ.tendsto_mul_steinTail_pos.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  have h2 := hρ.tendsto_mul_steinTail_neg.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [h1, h2, eventually_ge_atTop 0] with t ht1 ht2 ht0
  have key := hρ.integral_steinTail_mul_deriv (φ := fun x : ℝ => x) (K := 1)
    LipschitzWith.id (-t) t
  have hd : ∀ x, deriv (fun x : ℝ => x) x = 1 := fun x => by simp
  simp only [hd, mul_one] at key
  have hn : ∫ x in (-t)..t, ‖steinTail ρ x‖ = ∫ x in (-t)..t, steinTail ρ x := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [Real.norm_eq_abs, abs_of_pos (hρ.steinTail_pos x)]
  rw [hn, key]
  have hp := hρ.steinTail_pos t
  have hn' := hρ.steinTail_pos (-t)
  have e1 : ∫ x in (-t)..t, (x * ρ x) * x ≤ ∫ x, x ^ 2 * ρ x := by
    have : ∫ x in (-t)..t, (x * ρ x) * x = ∫ x in Ioc (-t) t, x ^ 2 * ρ x := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
      ring
    rw [this]
    exact setIntegral_le_integral hρ.integrable_sq (Filter.Eventually.of_forall fun x =>
      mul_nonneg (sq_nonneg x) (hρ.nonneg x))
  nlinarith


theorem integrable_steinTail_mul_deriv {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ) :
    Integrable (fun x => steinTail ρ x * deriv φ x) := by
  refine hρ.integrable_steinTail.mul_bdd (c := K) ?_ ?_
  · exact (measurable_deriv φ).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact abs_deriv_le_of_lipschitz hφ x

theorem tendsto_steinTail_mul_lipschitz {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ) :
    Tendsto (fun t : ℝ => steinTail ρ t * φ t - steinTail ρ (-t) * φ (-t)) atTop (𝓝 0) := by
  set C : ℝ := |φ 0| + K with hC
  have h1 : Tendsto (fun t : ℝ => steinTail ρ t * φ t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hρ.tendsto_mul_steinTail_pos.const_mul C)
    filter_upwards [eventually_ge_atTop 0] with t ht
    have hp := hρ.steinTail_pos t
    have := abs_le_of_lipschitz hφ t
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp, abs_of_nonneg ht] at *
    have : |φ t| ≤ C * (1 + t) := by
      have : (K : ℝ) * t ≤ K * (1 + t) := by nlinarith [NNReal.coe_nonneg K]
      nlinarith [abs_nonneg (φ 0)]
    calc steinTail ρ t * |φ t| ≤ steinTail ρ t * (C * (1 + t)) := by gcongr
      _ = C * ((1 + t) * steinTail ρ t) := by ring
  have h2 : Tendsto (fun t : ℝ => steinTail ρ (-t) * φ (-t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hρ.tendsto_mul_steinTail_neg.const_mul C)
    filter_upwards [eventually_ge_atTop 0] with t ht
    have hp := hρ.steinTail_pos (-t)
    have := abs_le_of_lipschitz hφ (-t)
    rw [abs_neg, abs_of_nonneg ht] at this
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
    have : |φ (-t)| ≤ C * (1 + t) := by
      have : (K : ℝ) * t ≤ K * (1 + t) := by nlinarith [NNReal.coe_nonneg K]
      nlinarith [abs_nonneg (φ 0)]
    calc steinTail ρ (-t) * |φ (-t)| ≤ steinTail ρ (-t) * (C * (1 + t)) := by gcongr
      _ = C * ((1 + t) * steinTail ρ (-t)) := by ring
  simpa using h1.sub h2

/-- Integration by parts on the whole line: `∫ u φ' = ∫ x ρ φ`. -/
theorem integral_steinTail_mul_deriv_eq {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ) :
    ∫ x, steinTail ρ x * deriv φ x = ∫ x, (x * ρ x) * φ x := by
  have hL := intervalIntegral_tendsto_integral (hρ.integrable_steinTail_mul_deriv hφ)
    (l := atTop) (a := fun t : ℝ => -t) (b := fun t : ℝ => t)
    tendsto_neg_atTop_atBot tendsto_id
  have hR := intervalIntegral_tendsto_integral (hρ.integrable_mul_lipschitz hφ)
    (l := atTop) (a := fun t : ℝ => -t) (b := fun t : ℝ => t)
    tendsto_neg_atTop_atBot tendsto_id
  have hR' := (hρ.tendsto_steinTail_mul_lipschitz hφ).add hR
  rw [zero_add] at hR'
  refine tendsto_nhds_unique hL (hR'.congr fun t => ?_)
  rw [hρ.integral_steinTail_mul_deriv hφ]


/-! ### The law and the kernel -/

theorem measurable_ofReal_density : Measurable fun x => ENNReal.ofReal (ρ x) :=
  ENNReal.measurable_ofReal.comp hρ.continuous.measurable

theorem integral_steinLaw (f : ℝ → ℝ) : ∫ x, f x ∂steinLaw ρ = ∫ x, ρ x * f x := by
  unfold steinLaw
  rw [integral_withDensity_eq_integral_toReal_smul hρ.measurable_ofReal_density
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [ENNReal.toReal_ofReal (hρ.nonneg x)]

theorem integrable_steinLaw_iff (f : ℝ → ℝ) :
    Integrable f (steinLaw ρ) ↔ Integrable (fun x => ρ x * f x) := by
  unfold steinLaw
  rw [integrable_withDensity_iff_integrable_smul' hρ.measurable_ofReal_density
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun x => ?_)
  simp [ENNReal.toReal_ofReal (hρ.nonneg x)]

theorem isProbabilityMeasure_steinLaw : IsProbabilityMeasure (steinLaw ρ) := by
  refine ⟨?_⟩
  unfold steinLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hρ.integrable
      (Filter.Eventually.of_forall hρ.nonneg), hρ.integral_eq_one]
  simp

theorem steinKernel_mul (x : ℝ) : ρ x * steinKernel ρ x = steinTail ρ x := by
  unfold steinKernel; field_simp [(hρ.pos x).ne']

theorem continuous_steinKernel : Continuous (steinKernel ρ) :=
  hρ.continuous_steinTail.div hρ.continuous fun x => (hρ.pos x).ne'

theorem steinKernel_pos (x : ℝ) : 0 < steinKernel ρ x :=
  div_pos (hρ.steinTail_pos x) (hρ.pos x)

/-- Integration by parts against the Stein kernel for Lipschitz test functions
(Chatterjee, Lemma 2.3). -/
theorem integral_mul_steinLaw {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ) :
    Integrable (fun x => x * φ x) (steinLaw ρ) ∧
    Integrable (fun x => steinKernel ρ x * deriv φ x) (steinLaw ρ) ∧
    ∫ x, x * φ x ∂steinLaw ρ = ∫ x, steinKernel ρ x * deriv φ x ∂steinLaw ρ := by
  have e1 : ∀ x, ρ x * (steinKernel ρ x * deriv φ x) = steinTail ρ x * deriv φ x := fun x => by
    rw [← mul_assoc, hρ.steinKernel_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hρ.integrable_steinLaw_iff]
    exact (hρ.integrable_mul_lipschitz hφ).congr (Filter.Eventually.of_forall fun x => by
      simp only; ring)
  · rw [hρ.integrable_steinLaw_iff]
    exact (hρ.integrable_steinTail_mul_deriv hφ).congr (Filter.Eventually.of_forall fun x =>
      (e1 x).symm)
  · rw [hρ.integral_steinLaw, hρ.integral_steinLaw]
    simp_rw [e1]
    rw [hρ.integral_steinTail_mul_deriv_eq hφ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only; ring

/-- Random-variable form of the integration by parts: `E[W φ(W)] = E[h(W) φ'(W)]`. -/
theorem integral_comp_steinLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → ℝ}
    (hW : HasLaw W (steinLaw ρ) P) {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ) :
    ∫ ω, W ω * φ (W ω) ∂P = ∫ ω, steinKernel ρ (W ω) * deriv φ (W ω) ∂P := by
  have h1 := hW.integral_comp (f := fun x => x * φ x)
    (hρ.integral_mul_steinLaw hφ).1.aestronglyMeasurable
  have h2 := hW.integral_comp (f := fun x => steinKernel ρ x * deriv φ x)
    (hρ.integral_mul_steinLaw hφ).2.1.aestronglyMeasurable
  simp only [Function.comp_def] at h1 h2
  rw [h1, h2]
  exact (hρ.integral_mul_steinLaw hφ).2.2


/-! ### Uniqueness -/

theorem integrable_steinKernel : Integrable (steinKernel ρ) (steinLaw ρ) := by
  have := (hρ.integral_mul_steinLaw (φ := fun x : ℝ => x) (K := 1) LipschitzWith.id).2.1
  simpa using this

omit hρ in
theorem absolutelyContinuous_steinLaw : steinLaw ρ ≪ volume :=
  withDensity_absolutelyContinuous _ _

theorem volume_absolutelyContinuous_steinLaw : volume ≪ steinLaw ρ :=
  withDensity_absolutelyContinuous' hρ.measurable_ofReal_density.aemeasurable
    (Filter.Eventually.of_forall fun x => by simpa using hρ.pos x)

/-- The sign function used in the uniqueness argument. -/
noncomputable def signFn (d : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < d x then 1 else if d x < 0 then -1 else 0

omit hρ in
theorem measurable_signFn {d : ℝ → ℝ} (hd : Measurable d) : Measurable (signFn d) := by
  unfold signFn
  exact Measurable.ite (measurableSet_lt measurable_const hd)
    measurable_const (Measurable.ite (measurableSet_lt hd measurable_const)
      measurable_const measurable_const)

omit hρ in
theorem abs_signFn_le (d : ℝ → ℝ) (x : ℝ) : |signFn d x| ≤ 1 := by
  unfold signFn; split_ifs <;> simp

omit hρ in
theorem signFn_mul (d : ℝ → ℝ) (x : ℝ) : signFn d x * d x = |d x| := by
  unfold signFn
  split_ifs with h1 h2
  · rw [abs_of_pos h1]; ring
  · rw [abs_of_neg h2]; ring
  · have : d x = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    simp [this]

omit hρ in
theorem exists_lipschitz_deriv_eq_signFn {d : ℝ → ℝ} (hd : Measurable d) :
    ∃ φ : ℝ → ℝ, LipschitzWith 1 φ ∧ ∀ᵐ x, deriv φ x = signFn d x := by
  set s := signFn d with hs
  have hsm : Measurable s := measurable_signFn hd
  have hint : ∀ a b : ℝ, IntervalIntegrable s volume a b := fun a b =>
    intervalIntegrable_iff.2 (Measure.integrableOn_of_bounded (M := 1)
      (by simp) hsm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa using abs_signFn_le d x))
  refine ⟨fun x => ∫ t in (0:ℝ)..x, s t, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul, Real.dist_eq,
      intervalIntegral.integral_interval_sub_left (hint 0 x) (hint 0 y)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) (C := 1)
      (f := s) (fun t _ => by simpa using abs_signFn_le d t)
    rw [Real.norm_eq_abs] at this
    rw [one_mul] at this
    exact this.trans (by rw [abs_sub_comm])
  · have hloc : LocallyIntegrable s volume :=
      locallyIntegrable_iff.2 fun k hk => Measure.integrableOn_of_bounded (M := 1)
        hk.measure_lt_top.ne hsm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by simpa using abs_signFn_le d x)
    filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hloc] with x hx
    exact (hx 0).deriv


/-- Uniqueness of the Stein kernel (Chatterjee, Lemma 2.3, second assertion): a measurable,
integrable `h₁` satisfying the integration by parts identity for every Lipschitz `φ` agrees
with `steinKernel ρ` almost everywhere. -/
theorem steinKernel_unique {h₁ : ℝ → ℝ} (hm : Measurable h₁) (hi : Integrable h₁ (steinLaw ρ))
    (hid : ∀ (K : ℝ≥0) (φ : ℝ → ℝ), LipschitzWith K φ →
      ∫ x, x * φ x ∂steinLaw ρ = ∫ x, h₁ x * deriv φ x ∂steinLaw ρ) :
    h₁ =ᵐ[steinLaw ρ] steinKernel ρ := by
  set d : ℝ → ℝ := fun x => h₁ x - steinKernel ρ x with hd
  have hdm : Measurable d := hm.sub hρ.continuous_steinKernel.measurable
  obtain ⟨φ, hφ, hae⟩ := exists_lipschitz_deriv_eq_signFn hdm
  have hae' : ∀ᵐ x ∂steinLaw ρ, deriv φ x = signFn d x :=
    (absolutelyContinuous_steinLaw (ρ := ρ)).ae_le hae
  have hsm := measurable_signFn hdm
  have hb : ∀ {g : ℝ → ℝ}, Integrable g (steinLaw ρ) → Integrable (fun x => g x * signFn d x)
      (steinLaw ρ) := fun {g} hg => hg.mul_bdd (c := 1) hsm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa using abs_signFn_le d x)
  have e1 := hid 1 φ hφ
  have e2 := (hρ.integral_mul_steinLaw hφ).2.2
  have i1 := hb hi
  have i2 := hb hρ.integrable_steinKernel
  have h3 : ∫ x, h₁ x * signFn d x ∂steinLaw ρ = ∫ x, steinKernel ρ x * signFn d x ∂steinLaw ρ := by
    have c1 : ∫ x, h₁ x * deriv φ x ∂steinLaw ρ = ∫ x, h₁ x * signFn d x ∂steinLaw ρ :=
      integral_congr_ae (hae'.mono fun x hx => by simp only [hx])
    have c2 : ∫ x, steinKernel ρ x * deriv φ x ∂steinLaw ρ =
        ∫ x, steinKernel ρ x * signFn d x ∂steinLaw ρ :=
      integral_congr_ae (hae'.mono fun x hx => by simp only [hx])
    rw [← c1, ← c2, ← e1, e2]
  have h4 : ∫ x, |d x| ∂steinLaw ρ = 0 := by
    have : ∫ x, |d x| ∂steinLaw ρ =
        ∫ x, h₁ x * signFn d x ∂steinLaw ρ - ∫ x, steinKernel ρ x * signFn d x ∂steinLaw ρ := by
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change |d x| = _
      rw [← signFn_mul d x]
      simp only [hd]; ring
    rw [this, h3, sub_self]
  have hi' : Integrable (fun x => |d x|) (steinLaw ρ) :=
    (hi.sub hρ.integrable_steinKernel).abs
  have := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg (d x)) hi').1 h4
  filter_upwards [this] with x hx
  have : d x = 0 := abs_eq_zero.1 hx
  simp only [hd] at this; linarith

theorem steinKernel_unique_volume {h₁ : ℝ → ℝ} (hm : Measurable h₁)
    (hi : Integrable h₁ (steinLaw ρ))
    (hid : ∀ (K : ℝ≥0) (φ : ℝ → ℝ), LipschitzWith K φ →
      ∫ x, x * φ x ∂steinLaw ρ = ∫ x, h₁ x * deriv φ x ∂steinLaw ρ) :
    h₁ =ᵐ[volume] steinKernel ρ :=
  hρ.volume_absolutelyContinuous_steinLaw.ae_le (hρ.steinKernel_unique hm hi hid)


/-! ### The converse: the test function of Stein's equation -/

/-- `φ(x) = (1/u(x)) ∫_{-∞}^x ρ (v - m)`, the solution of `h φ' - x φ = v - m`. -/
noncomputable def steinTest (ρ v : ℝ → ℝ) (m x : ℝ) : ℝ :=
  (∫ y in Iic x, ρ y * (v y - m)) / steinTail ρ x

section Converse

variable {v : ℝ → ℝ} {m M : ℝ} (hv : Continuous v) (hM : ∀ y, |v y - m| ≤ M)
  (hm : ∫ y, ρ y * (v y - m) = 0)
include hv hM

theorem integrable_density_mul_sub : Integrable (fun y => ρ y * (v y - m)) := by
  refine hρ.integrable.mul_bdd (c := M) ?_ (Filter.Eventually.of_forall fun y => ?_)
  · exact (hv.sub continuous_const).aestronglyMeasurable
  · rw [Real.norm_eq_abs]; exact hM y

theorem steinTest_G_hasDerivAt (x : ℝ) :
    HasDerivAt (fun x => ∫ y in Iic x, ρ y * (v y - m)) (ρ x * (v x - m)) x := by
  have hc : Continuous fun y => ρ y * (v y - m) := by
    have := hρ.continuous; fun_prop
  have hI := (hρ.integrable_density_mul_sub hv hM).integrableOn (s := Iic 0)
  have h2 : (fun x => ∫ y in Iic x, ρ y * (v y - m)) =
      fun b => (∫ y in Iic 0, ρ y * (v y - m)) + ∫ y in (0:ℝ)..b, ρ y * (v y - m) := by
    funext b
    have := intervalIntegral.integral_Iic_sub_Iic (μ := volume) (f := fun y => ρ y * (v y - m))
      (a := 0) (b := b) (hρ.integrable_density_mul_sub hv hM).integrableOn
      (hρ.integrable_density_mul_sub hv hM).integrableOn
    linarith
  rw [h2]
  exact ((hc.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add _

theorem continuous_steinTest_G : Continuous fun x => ∫ y in Iic x, ρ y * (v y - m) :=
  continuous_iff_continuousAt.2 fun x => (hρ.steinTest_G_hasDerivAt hv hM x).continuousAt

/-- The derivative of `steinTest`, by the quotient rule. -/
noncomputable def steinTestDeriv (ρ v : ℝ → ℝ) (m x : ℝ) : ℝ :=
  (ρ x * (v x - m) * steinTail ρ x +
      (∫ y in Iic x, ρ y * (v y - m)) * (x * ρ x)) / steinTail ρ x ^ 2

theorem steinTest_hasDerivAt (x : ℝ) :
    HasDerivAt (steinTest ρ v m) (steinTestDeriv ρ v m x) x := by
  have h := (hρ.steinTest_G_hasDerivAt hv hM x).div (hρ.steinTail_hasDerivAt x)
    (hρ.steinTail_pos x).ne'
  unfold steinTest steinTestDeriv
  convert h using 2
  ring

theorem deriv_steinTest (x : ℝ) : deriv (steinTest ρ v m) x = steinTestDeriv ρ v m x :=
  (hρ.steinTest_hasDerivAt hv hM x).deriv

theorem continuous_steinTestDeriv : Continuous (steinTestDeriv ρ v m) := by
  have h1 := hρ.continuous
  have h2 := hρ.continuous_steinTail
  have h3 := hρ.continuous_steinTest_G hv hM
  unfold steinTestDeriv
  refine Continuous.div ?_ (by fun_prop) fun x => (pow_pos (hρ.steinTail_pos x) 2).ne'
  have : Continuous v := hv
  fun_prop

theorem contDiff_steinTest : ContDiff ℝ 1 (steinTest ρ v m) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hρ.steinTest_hasDerivAt hv hM x).differentiableAt, ?_⟩
  have : deriv (steinTest ρ v m) = steinTestDeriv ρ v m := funext (hρ.deriv_steinTest hv hM)
  rw [this]; exact hρ.continuous_steinTestDeriv hv hM

omit hv hM in
/-- Stein's equation `h φ' - x φ = v - m`. -/
theorem steinKernel_mul_steinTestDeriv (x : ℝ) :
    steinKernel ρ x * steinTestDeriv ρ v m x - x * steinTest ρ v m x = v x - m := by
  have hu := (hρ.steinTail_pos x).ne'
  have hr := (hρ.pos x).ne'
  unfold steinKernel steinTestDeriv steinTest
  field_simp
  ring

section Bounds

include hm

theorem steinTest_G_eq_neg (x : ℝ) :
    ∫ y in Iic x, ρ y * (v y - m) = -∫ y in Ioi x, ρ y * (v y - m) := by
  have := intervalIntegral.integral_Iic_add_Ioi (μ := volume) (f := fun y => ρ y * (v y - m))
    (b := x) (hρ.integrable_density_mul_sub hv hM).integrableOn
    (hρ.integrable_density_mul_sub hv hM).integrableOn
  rw [hm] at this; linarith

theorem abs_mul_steinTest_le (x : ℝ) : |x * steinTest ρ v m x| ≤ M := by
  have hu := hρ.steinTail_pos x
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have key : |x * ∫ y in Iic x, ρ y * (v y - m)| ≤ M * steinTail ρ x := by
    rcases le_or_gt 0 x with hx | hx
    · rw [hρ.steinTest_G_eq_neg hv hM hm, mul_neg, abs_neg, ← integral_const_mul]
      have := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi x))
        (f := fun y => x * (ρ y * (v y - m))) (g := fun y => M * (y * ρ y))
        ((hρ.integrableOn_Ioi_mul_id x).const_mul M) (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
          have hxy : x ≤ y := le_of_lt hy
          have hy0 : 0 ≤ y := hx.trans hxy
          have := hρ.pos y
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hx, abs_of_pos this]
          calc x * (ρ y * |v y - m|) ≤ y * (ρ y * M) := by gcongr; exact hM y
            _ = M * (y * ρ y) := by ring)
      rw [Real.norm_eq_abs] at this
      have e : ∫ y in Ioi x, M * (y * ρ y) = M * steinTail ρ x := by
        rw [integral_const_mul]; rfl
      rw [← e]; exact this
    · rw [← integral_const_mul]
      have := norm_integral_le_of_norm_le (μ := volume.restrict (Iic x))
        (f := fun y => x * (ρ y * (v y - m))) (g := fun y => M * (-(y * ρ y)))
        ((hρ.integrable_mul_id.integrableOn.neg).const_mul M) (by
          filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
          have hxy : y ≤ x := hy
          have := hρ.pos y
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_neg hx, abs_of_pos this]
          calc -x * (ρ y * |v y - m|) ≤ -y * (ρ y * M) :=
                mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left (hM y) this.le)
                  (mul_nonneg this.le (abs_nonneg _)) (by linarith)
            _ = M * -(y * ρ y) := by ring)
      rw [Real.norm_eq_abs] at this
      have e : ∫ y in Iic x, M * (-(y * ρ y)) = M * steinTail ρ x := by
        rw [integral_const_mul, integral_neg, hρ.steinTail_eq_neg]
      rw [← e]; exact this
  unfold steinTest
  rw [← mul_div_assoc, abs_div, abs_of_pos hu, div_le_iff₀ hu]
  linarith

theorem exists_abs_steinTest_le : ∃ C : ℝ, ∀ x, |steinTest ρ v m x| ≤ C := by
  have hc : Continuous (steinTest ρ v m) := (hρ.contDiff_steinTest hv hM).continuous
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := steinTest ρ v m)
    (s := Icc (-1:ℝ) 1) hc.continuousOn
  refine ⟨max C₁ M, fun x => ?_⟩
  rcases le_or_gt |x| 1 with hx | hx
  · have := hC₁ x ⟨(abs_le.1 hx).1, (abs_le.1 hx).2⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · have h1 := hρ.abs_mul_steinTest_le hv hM hm x
    rw [abs_mul] at h1
    have : |steinTest ρ v m x| ≤ |x| * |steinTest ρ v m x| := by
      nlinarith [abs_nonneg (steinTest ρ v m x)]
    exact (this.trans h1).trans (le_max_right _ _)

theorem abs_steinKernel_mul_deriv_le (x : ℝ) :
    |steinKernel ρ x * deriv (steinTest ρ v m) x| ≤ 2 * M := by
  have h := hρ.steinKernel_mul_steinTestDeriv (v := v) (m := m) x
  rw [hρ.deriv_steinTest hv hM]
  have h1 := hρ.abs_mul_steinTest_le hv hM hm x
  have h2 := hM x
  have : steinKernel ρ x * steinTestDeriv ρ v m x =
      (v x - m) + x * steinTest ρ v m x := by linarith
  rw [this]
  calc _ ≤ |v x - m| + |x * steinTest ρ v m x| := abs_add_le _ _
    _ ≤ 2 * M := by linarith

end Bounds

end Converse

/-- **Converse** (Chatterjee, Lemma 2.3, last assertion).  If `Y` satisfies the integration by
parts identity against `steinKernel ρ` for every `C¹` test function `φ` with `φ`, `x φ(x)` and
`h φ'` bounded, then `Y` has density `ρ`. -/
theorem hasLaw_steinLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hid : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
      (∃ C : ℝ, ∀ x, |x * φ x| ≤ C) → (∃ C : ℝ, ∀ x, |steinKernel ρ x * deriv φ x| ≤ C) →
      ∫ ω, Y ω * φ (Y ω) ∂P = ∫ ω, steinKernel ρ (Y ω) * deriv φ (Y ω) ∂P) :
    HasLaw Y (steinLaw ρ) P := by
  have := hρ.isProbabilityMeasure_steinLaw
  refine ⟨hY, ?_⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun v => ?_
  set m : ℝ := ∫ x, v x ∂steinLaw ρ with hmdef
  have hvc : Continuous v := v.continuous
  have hM : ∀ y, |v y - m| ≤ ‖v‖ + |m| := fun y => by
    have := v.norm_coe_le_norm y
    rw [Real.norm_eq_abs] at this
    exact (abs_sub _ _).trans (by linarith)
  have hm : ∫ y, ρ y * (v y - m) = 0 := by
    have h1 : Integrable (fun y => ρ y * v y) := by
      refine hρ.integrable.mul_bdd (c := ‖v‖) hvc.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => v.norm_coe_le_norm y)
    have h2 : ∫ y, ρ y * v y = m := by rw [hmdef, hρ.integral_steinLaw]
    simp_rw [mul_sub]
    rw [integral_sub h1 (hρ.integrable.mul_const m), integral_mul_const, h2,
      hρ.integral_eq_one]; ring
  set φ := steinTest ρ v m with hφdef
  have hid' := hid φ (hρ.contDiff_steinTest hvc hM)
    (hρ.exists_abs_steinTest_le hvc hM hm)
    ⟨‖v‖ + |m|, hρ.abs_mul_steinTest_le hvc hM hm⟩
    ⟨2 * (‖v‖ + |m|), hρ.abs_steinKernel_mul_deriv_le hvc hM hm⟩
  have hφc : Continuous φ := (hρ.contDiff_steinTest hvc hM).continuous
  have hdc : Continuous (deriv φ) := (hρ.contDiff_steinTest hvc hM).continuous_deriv le_rfl
  have iY : Integrable (fun ω => Y ω * φ (Y ω)) P := by
    refine Integrable.of_bound (C := ‖v‖ + |m|) ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact (continuous_id.mul hφc).comp_aestronglyMeasurable hY.aestronglyMeasurable
    · rw [Real.norm_eq_abs]; exact hρ.abs_mul_steinTest_le hvc hM hm (Y ω)
  have iH : Integrable (fun ω => steinKernel ρ (Y ω) * deriv φ (Y ω)) P := by
    refine Integrable.of_bound (C := 2 * (‖v‖ + |m|)) ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact ((hρ.continuous_steinKernel.mul hdc).comp_aestronglyMeasurable
        hY.aestronglyMeasurable)
    · rw [Real.norm_eq_abs]; exact hρ.abs_steinKernel_mul_deriv_le hvc hM hm (Y ω)
  have key : ∫ ω, (v (Y ω) - m) ∂P = 0 := by
    have : ∀ ω, v (Y ω) - m = steinKernel ρ (Y ω) * deriv φ (Y ω) - Y ω * φ (Y ω) := fun ω => by
      rw [hφdef, hρ.deriv_steinTest hvc hM]
      exact (hρ.steinKernel_mul_steinTestDeriv (Y ω)).symm
    simp_rw [this]
    rw [integral_sub iH iY, hid', sub_self]
  have iV : Integrable (fun ω => v (Y ω)) P :=
    Integrable.of_bound (C := ‖v‖) (hvc.comp_aestronglyMeasurable hY.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => v.norm_coe_le_norm (Y ω))
  rw [integral_sub iV (integrable_const m), integral_const] at key
  rw [integral_map hY hvc.aestronglyMeasurable]
  simp at key
  linarith

end IsSteinDensity

/-- Non-vacuity of `IsSteinDensity`: the standard Gaussian density satisfies it. -/
theorem isSteinDensity_gaussianPDFReal : IsSteinDensity (gaussianPDFReal 0 1) := by
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hG : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 hv
  have hcont : Continuous (gaussianPDFReal 0 1) := by
    simp only [gaussianPDFReal_def]; fun_prop
  have hint : ∀ f : ℝ → ℝ, Integrable f (gaussianReal 0 1) ↔
      Integrable (fun x => gaussianPDFReal 0 1 x * f x) := fun f => by
    rw [hG, integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
    refine integrable_congr (Filter.Eventually.of_forall fun x => ?_)
    simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x)]
  refine ⟨hcont, fun x => gaussianPDFReal_pos 0 1 x hv, integrable_gaussianPDFReal 0 1,
    integral_gaussianPDFReal_eq_one 0 hv, ?_, ?_⟩
  · have := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
    have := (hint _).1 this
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [id]; ring
  · have := integral_id_gaussianReal (μ := 0) (v := 1)
    rw [integral_gaussianReal_eq_integral_smul hv] at this
    simpa [mul_comm] using this

end

end DirectedUST.Infrastructure.KMT
