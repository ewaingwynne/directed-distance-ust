module

public import DirectedUST.Internal.Thm18.Quadratic
public import DirectedDistances.PaperProofs.AppendixA.TauberianAboveOne

/-!
# Thm 1.8, analytic core, part 4: the characteristic functions of `X`, `Y` and the Tauberian step

For `AnalyticData f g` let `Y = B(1) - B(0)` (pmf `g`) and `X = 1 - (B(0) - B(-1))` (pmf `f`, supported
on `x ≤ 1`, so `X ≥ 0`).  The `ℕ`-valued variables `Y⁺ = Y.toNat` and `X = (1 - x).toNat` live on the
probability space `ℤ` with the pmf measure `pmfOf`.  We prove their characteristic-function expansions
in the exact form of DLQG1 `tauberian_above_one` (`ν = 1/2`, `1 + ν = 3/2`):

* `Y_char_expansion`: `E e^{itY⁺} = 1 + c₁ i t + conj(w_F)^± |t|^{3/2} + o(|t|^{3/2})` with
  `c₁ = -Σ_{y ≤ -1} y g(y) > 0` (from `G_expansion`, `negGen_expansion`);
* `X_char_expansion`: `E e^{itX} = e^{it} conj(F(t)) = 1 + i t + conj(w_F)^± |t|^{3/2} + o(|t|^{3/2})`;
* `Y_tauberian`, `X_tauberian`: the conclusions of `tauberian_above_one` for both, with the same
  `c₂ = conj w_F`, hence the same constant `a`.
-/

@[expose] public section

open scoped ComplexConjugate Topology
open Filter Asymptotics MeasureTheory

namespace DirectedUST.Internal

/-- the probability mass function on `ℤ` with weights `p`. -/
noncomputable def pmfOf (p : ℤ → ℝ) (hn : ∀ y, 0 ≤ p y) (hs : HasSum p 1) : PMF ℤ :=
  ⟨fun y => ENNReal.ofReal (p y), by
    have h1 : ∑' y, ENNReal.ofReal (p y) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hn hs.summable, hs.tsum_eq]; simp
    rw [← h1]; exact CompleteLattice.summable.hasSum⟩

theorem pmfOf_apply (p : ℤ → ℝ) (hn : ∀ y, 0 ≤ p y) (hs : HasSum p 1) (y : ℤ) :
    (pmfOf p hn hs y).toReal = p y := by
  show (ENNReal.ofReal (p y)).toReal = p y
  exact ENNReal.toReal_ofReal (hn y)

theorem law_integral (p : ℤ → ℝ) (hn : ∀ y, 0 ≤ p y) (hs : HasSum p 1) (φ : ℤ → ℕ) (t : ℝ) :
    ∫ ω, Complex.exp ((t : ℂ) * Complex.I) ^ φ ω ∂(pmfOf p hn hs).toMeasure
      = ∑' y : ℤ, (p y : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ^ φ y := by
  have hint : Integrable (fun ω => Complex.exp ((t : ℂ) * Complex.I) ^ φ ω)
      (pmfOf p hn hs).toMeasure := by
    have := PMF.toMeasure.isProbabilityMeasure (pmfOf p hn hs)
    refine Integrable.of_bound (C := 1) (Measurable.of_discrete.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_pow, Complex.norm_exp_ofReal_mul_I]; simp
  rw [PMF.integral_eq_tsum _ _ hint]
  refine tsum_congr fun y => ?_
  rw [pmfOf_apply, Complex.real_smul]

theorem law_tail (p : ℤ → ℝ) (hn : ∀ y, 0 ≤ p y) (hs : HasSum p 1) (φ : ℤ → ℕ) (R : ℝ) :
    (pmfOf p hn hs).toMeasure.real {ω | R < (φ ω : ℝ)} = ∑' y : ℤ, if R < (φ y : ℝ) then p y else 0 := by
  rw [measureReal_def, PMF.toMeasure_apply_eq_tsum]
  rw [ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun y => ?_
    by_cases h : R < (φ y : ℝ)
    · have : y ∈ {ω | R < (φ ω : ℝ)} := h
      rw [Set.indicator_of_mem this]; simp only [h, ↓reduceIte]; exact pmfOf_apply p hn hs y
    · have : y ∉ {ω | R < (φ ω : ℝ)} := h
      rw [Set.indicator_of_notMem this]; simp only [h, ↓reduceIte]; simp
  · intro y
    exact ne_top_of_le_ne_top (PMF.apply_ne_top _ y) (Set.indicator_le_self _ _ y)


/-! ### helper estimates -/

theorem o_of_rpow_bound (e : ℝ → ℂ) (C β : ℝ) (hβ : 3 / 2 < β)
    (hb : ∀ t : ℝ, ‖e t‖ ≤ C * |t| ^ β) :
    e =o[𝓝[≠] 0] fun t : ℝ => |t| ^ (3 / 2 : ℝ) := by
  have hcont : Continuous fun s : ℝ => C * |s| ^ (β - 3 / 2) :=
    continuous_const.mul ((Real.continuous_rpow_const (by linarith)).comp continuous_abs)
  have ha : Tendsto (fun s : ℝ => C * |s| ^ (β - 3 / 2)) (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have := hcont.tendsto 0
    simpa [Real.zero_rpow (by linarith : β - 3 / 2 ≠ 0)] using this
  refine isLittleO_of_tendsto_div _ _ rpow_ne_zero_nhdsNE ?_
  refine squeeze_zero_norm' ?_ ha
  filter_upwards [eventually_ne_zero_nhdsNE] with s hs
  have hu := uu_pos hs
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu, div_le_iff₀ hu]
  have h3 : |s| ^ β = |s| ^ (β - 3 / 2) * |s| ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add (abs_pos.2 hs)]; congr 1; ring
  calc _ ≤ C * |s| ^ β := hb s
    _ = _ := by rw [h3]; ring

theorem isLittleO_unit_mul (a φ : ℝ → ℂ) (ha : ∀ t, ‖a t‖ = 1)
    (hφ : φ =o[𝓝[≠] 0] fun t : ℝ => |t| ^ (3 / 2 : ℝ)) :
    (fun t => a t * φ t) =o[𝓝[≠] 0] fun t : ℝ => |t| ^ (3 / 2 : ℝ) := by
  refine isLittleO_norm_left.1 ?_
  have := isLittleO_norm_left.2 hφ
  simpa [norm_mul, ha] using this

theorem exp_pow_eq (t : ℝ) (n : ℕ) : Complex.exp ((t : ℂ) * Complex.I) ^ n = expI t (n : ℤ) := by
  unfold expI
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring


/-! ### `Y = B(1)-B(0)` positive part -/

variable {f g : ℤ → ℝ}

theorem exp_pow_toNat (t : ℝ) (y : ℤ) :
    Complex.exp ((t : ℂ) * Complex.I) ^ y.toNat = if 0 ≤ y then expI t y else 1 := by
  rw [exp_pow_eq]
  by_cases hy : 0 ≤ y
  · simp [hy, Int.toNat_of_nonneg hy]
  · have : y.toNat = 0 := by omega
    simp [hy, this]

theorem negGen_zero (p : ℤ → ℝ) : negGen p 0 = ((∑' y, lowPart p y : ℝ) : ℂ) := by
  unfold negGen; rw [genFun_zero]

theorem charY_eq (hp : Summable g) (t : ℝ) :
    ∑' y : ℤ, (g y : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ^ y.toNat
      = genFun g t - negGen g t + negGen g 0 := by
  have e1 : ∀ y : ℤ, (g y : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ^ y.toNat
      = (highPart g y : ℂ) * expI t y + (lowPart g y : ℂ) := by
    intro y
    rw [exp_pow_toNat]
    unfold highPart lowPart
    by_cases hy : 0 ≤ y
    · simp [hy, show ¬ (y ≤ -1) by omega]
    · simp [hy, show y ≤ -1 by omega]
  rw [tsum_congr e1, (summable_genFun _ (summable_highPart hp) t).tsum_add
    (Complex.summable_ofReal.2 (summable_lowPart hp)), ← Complex.ofReal_tsum, genFun_split hp t,
    negGen_zero]
  change _ = _
  unfold negGen genFun; ring

theorem Y_char_expansion (h : AnalyticData f g) :
    (fun t : ℝ => (∑' y : ℤ, (g y : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ^ y.toNat) - 1 -
      ((-(mom (lowPart g) 1) : ℝ) : ℂ) * Complex.I * (t : ℂ) -
      (if 0 < t then conj (wF f g) else starRingEnd ℂ (conj (wF f g))) * (((|t| : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ))
      =o[𝓝[≠] (0 : ℝ)] (fun t : ℝ => (|t| : ℝ) ^ (3 / 2 : ℝ)) := by
  refine ((G_expansion h).sub (negGen_expansion h)).congr_left (fun t => ?_)
  rw [charY_eq h.g_sum.summable]
  by_cases ht : 0 < t
  · simp only [ht, ↓reduceIte]; push_cast; ring
  · simp only [ht, ↓reduceIte, Complex.conj_conj]; push_cast; ring


/-! ### `X = 1 - (B(0)-B(-1))` -/

theorem charX_eq (hsupp : ∀ x : ℤ, 1 < x → f x = 0) (t : ℝ) :
    ∑' x : ℤ, (f x : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ^ (1 - x).toNat
      = expI t 1 * genFun f (-t) := by
  unfold genFun
  rw [← tsum_mul_left]
  refine tsum_congr fun x => ?_
  by_cases hx : f x = 0
  · simp [hx]
  · have hx1 : x ≤ 1 := by
      by_contra hc; exact hx (hsupp x (by omega))
    rw [exp_pow_eq, Int.toNat_of_nonneg (by omega)]
    have : expI t (1 - x) = expI t 1 * expI (-t) x := by
      unfold expI; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; ring

theorem eventually_cmp_norm (c : ℂ) (t : ℝ) : ‖(if 0 < t then c else starRingEnd ℂ c)‖ = ‖c‖ := by
  split_ifs <;> simp

theorem X_char_expansion (h : AnalyticData f g) :
    (fun t : ℝ => (∑' x : ℤ, (f x : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ^ (1 - x).toNat) - 1 -
      ((1 : ℝ) : ℂ) * Complex.I * (t : ℂ) -
      (if 0 < t then conj (wF f g) else starRingEnd ℂ (conj (wF f g))) * (((|t| : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ))
      =o[𝓝[≠] (0 : ℝ)] (fun t : ℝ => (|t| : ℝ) ^ (3 / 2 : ℝ)) := by
  set u : ℝ → ℝ := fun t => |t| ^ (3 / 2 : ℝ) with hu
  set c : ℝ → ℂ := fun t => if 0 < t then conj (wF f g) else wF f g with hc
  have hφ : (fun t : ℝ => genFun f (-t) - 1 - c t * (u t : ℂ)) =o[𝓝[≠] 0] u := by
    have := isLittleO_norm_left.2 (F_expansion h)
    refine isLittleO_norm_left.1 ?_
    refine this.congr_left (fun t => ?_)
    have e : genFun f (-t) - 1 - c t * (u t : ℂ)
        = conj (genFun f t - 1 - (if 0 < t then wF f g else conj (wF f g)) * (u t : ℂ)) := by
      rw [genFun_neg]
      simp only [map_sub, map_mul, map_one, Complex.conj_ofReal]
      by_cases ht : 0 < t
      · simp [hc, ht]
      · simp [hc, ht]
    rw [e, RCLike.norm_conj]
  obtain ⟨K1, hK1, hb1⟩ := taylorRem_bound 1
  obtain ⟨K0, hK0, hb0⟩ := taylorRem_bound 0
  have hT2 : ∀ t : ℝ, expI t 1 - 1 - Complex.I * (t : ℂ) = taylorRem 1 t := by
    intro t; unfold taylorRem expI; simp [Finset.sum_range_succ]; ring
  have hT3 : ∀ t : ℝ, expI t 1 - 1 = taylorRem 0 t := by
    intro t; unfold taylorRem expI; simp
  have o2 : (fun t : ℝ => expI t 1 - 1 - Complex.I * (t : ℂ)) =o[𝓝[≠] 0] u := by
    refine o_of_rpow_bound _ K1 2 (by norm_num) (fun t => ?_)
    rw [hT2, Real.rpow_two]
    exact (hb1 t).2
  have o3 : (fun t : ℝ => c t * (u t : ℂ) * (expI t 1 - 1)) =o[𝓝[≠] 0] u := by
    refine o_of_rpow_bound _ (‖wF f g‖ * K0) (5 / 2) (by norm_num) (fun t => ?_)
    rw [norm_mul, norm_mul, hT3, Complex.norm_real, Real.norm_eq_abs]
    have hct : ‖c t‖ = ‖wF f g‖ := by
      simp only [hc]; split_ifs <;> simp
    have hut : |u t| = |t| ^ (3 / 2 : ℝ) := abs_of_nonneg (by simp only [hu]; positivity)
    have h5 : |t| ^ (5 / 2 : ℝ) = |t| ^ (3 / 2 : ℝ) * |t| := by
      have := Real.rpow_add' (abs_nonneg t) (show (3 / 2 : ℝ) + 1 ≠ 0 by norm_num)
      rw [Real.rpow_one] at this
      rw [← this]; norm_num
    rw [hct, hut, h5]
    have hb := (hb0 t).2
    simp only [zero_add, pow_one] at hb
    calc ‖wF f g‖ * |t| ^ (3 / 2 : ℝ) * ‖taylorRem 0 t‖
        ≤ ‖wF f g‖ * |t| ^ (3 / 2 : ℝ) * (K0 * |t|) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring
  refine (((isLittleO_unit_mul _ _ (fun t => norm_expI t 1) hφ).add o2).add o3).congr_left (fun t => ?_)
  rw [charX_eq h.f_supp]
  simp only [hc]
  by_cases ht : 0 < t
  · simp only [ht, ↓reduceIte, hu]; push_cast; ring
  · simp only [ht, ↓reduceIte, Complex.conj_conj, hu]; push_cast; ring


/-! ### Application of the Tauberian theorem -/

theorem im_conj_wF_ne (h : AnalyticData f g) : (conj (wF f g)).im < 0 := by
  unfold wF
  simp
  exact r₃_pos h

theorem Y_tauberian (h : AnalyticData f g) :
    (conj (wF f g)).im < 0 ∧
    0 < -((1 / 2 : ℝ) / Real.Gamma (1 - 1 / 2)) / Real.cos (Real.pi * (1 / 2) / 2) * (conj (wF f g)).im ∧
    (fun R : ℝ => (pmfOf g h.g_nonneg h.g_sum).toMeasure.real {ω | R < ((ω.toNat : ℕ) : ℝ)} -
        (-((1 / 2 : ℝ) / Real.Gamma (1 - 1 / 2)) / Real.cos (Real.pi * (1 / 2) / 2) * (conj (wF f g)).im)
          * R ^ (-(1 / 2 : ℝ) - 1))
      =o[atTop] (fun R : ℝ => R ^ (-(1 / 2 : ℝ) - 1)) := by
  have hc1 : 0 < -(mom (lowPart g) 1) := by have := mom_low_one_neg h; linarith
  have e : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  have := DirectedDistances.PaperProofs.AppendixA.tauberian_above_one ℤ
    (pmfOf g h.g_nonneg h.g_sum).toMeasure (fun y : ℤ => y.toNat) Measurable.of_discrete
    (-(mom (lowPart g) 1)) hc1 (conj (wF f g)) (im_conj_wF_ne h).ne (1 / 2) (by norm_num) (by norm_num)
    (by
      simp only [law_integral, e]
      exact Y_char_expansion h)
  exact this


theorem X_tauberian (h : AnalyticData f g) :
    (fun R : ℝ => (pmfOf f h.f_nonneg h.f_sum).toMeasure.real {ω | R < (((1 - ω).toNat : ℕ) : ℝ)} -
        (-((1 / 2 : ℝ) / Real.Gamma (1 - 1 / 2)) / Real.cos (Real.pi * (1 / 2) / 2) * (conj (wF f g)).im)
          * R ^ (-(1 / 2 : ℝ) - 1))
      =o[atTop] (fun R : ℝ => R ^ (-(1 / 2 : ℝ) - 1)) := by
  have e : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  have := DirectedDistances.PaperProofs.AppendixA.tauberian_above_one ℤ
    (pmfOf f h.f_nonneg h.f_sum).toMeasure (fun x : ℤ => (1 - x).toNat) Measurable.of_discrete
    1 one_pos (conj (wF f g)) (im_conj_wF_ne h).ne (1 / 2) (by norm_num) (by norm_num)
    (by
      simp only [law_integral, e]
      exact X_char_expansion h)
  exact this.2.2

end DirectedUST.Internal
