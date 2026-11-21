module

public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.Basic
public import Mathlib.Probability.Distributions.Gaussian.CharFun

/-!
# Heavy-tailed FCLT: tail bounds from asymptotic tails (packet F2, part 2)

`powerTailBound_of_tails` and the elementary upper bounds on `P[x ≤ Y]` and `P[Y ≤ -x]` used by the
characteristic-function expansion.
-/

open MeasureTheory Filter Asymptotics Set
open scoped Topology

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An asymptotic upper tail `P[x ≤ Y] = c x^{-3/2} + o(x^{-3/2})` gives a global power bound
on `x ≥ 1`. -/
theorem upperTail_le_of_isLittleO (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (c : ℝ)
    (hup : (fun x : ℝ => P.real {ω | x ≤ Y ω} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x → P.real {ω | x ≤ Y ω} ≤ K * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hup.def (c := 1) one_pos)
  set T' := max T 1 with hT'
  have hT1 : 1 ≤ T' := le_max_right _ _
  have hTpos : 0 < T' := lt_of_lt_of_le one_pos hT1
  refine ⟨max (|c| + 1) (T' ^ (3 / 2 : ℝ)), lt_max_of_lt_left (by positivity), fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have hxp : 0 < x ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
  by_cases hxT : T' ≤ x
  · have h := hT x (le_trans (le_max_left _ _) hxT)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_pos hxp] at h
    have h2 := (abs_le.mp h).2
    have h3 : c * x ^ (-(3 / 2 : ℝ)) ≤ |c| * x ^ (-(3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_abs_self c) hxp.le
    have h4 : (|c| + 1) * x ^ (-(3 / 2 : ℝ)) ≤
        max (|c| + 1) (T' ^ (3 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hxp.le
    nlinarith
  · push Not at hxT
    have h1 : P.real {ω | x ≤ Y ω} ≤ 1 := measureReal_le_one
    have h2 : 1 ≤ T' ^ (3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)) := by
      rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hx0 _)]
      exact Real.rpow_le_rpow hx0.le hxT.le (by norm_num)
    have h3 : T' ^ (3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)) ≤
        max (|c| + 1) (T' ^ (3 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hxp.le
    linarith

/-- An exponential lower tail gives a power bound on `x ≥ 1`. -/
theorem lowerTail_le_of_exp (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (hlow : ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ x : ℝ, 0 ≤ x → P.real {ω | Y ω ≤ -x} ≤ C * Real.exp (-(c₁ * x))) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x → P.real {ω | Y ω ≤ -x} ≤ K * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C, c₁, hC, hc₁, h⟩ := hlow
  refine ⟨C * (2 / c₁ ^ 2), by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  refine (h x hx0.le).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have h1 : (c₁ * x) ^ 2 / 2 ≤ Real.exp (c₁ * x) := by
    have := Real.quadratic_le_exp_of_nonneg (x := c₁ * x) (by positivity)
    have := mul_pos hc₁ hx0
    linarith
  have h2 : x ^ (3 / 2 : ℝ) ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  rw [Real.exp_neg, Real.rpow_neg hx0.le]
  have h3 : 0 < x ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have h4 : x ^ (2 : ℝ) = x ^ 2 := by norm_cast
  rw [h4] at h2
  have h5 : 0 < (c₁ * x) ^ 2 / 2 := by positivity
  calc (Real.exp (c₁ * x))⁻¹ ≤ ((c₁ * x) ^ 2 / 2)⁻¹ := inv_anti₀ h5 h1
    _ = 2 / c₁ ^ 2 * (x ^ 2)⁻¹ := by field_simp
    _ ≤ 2 / c₁ ^ 2 * (x ^ (3 / 2 : ℝ))⁻¹ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact inv_anti₀ h3 h2

/-- A bound `G x ≤ K x^{-3/2}` for `x ≥ 1`, together with `G ≤ 1`, extends to all `x > 0`. -/
theorem tailBound_extend {G : ℝ → ℝ} (hG1 : ∀ x, G x ≤ 1) {K : ℝ}
    (h : ∀ x : ℝ, 1 ≤ x → G x ≤ K * x ^ (-(3 / 2 : ℝ))) :
    ∀ x : ℝ, 0 < x → G x ≤ max K 1 * x ^ (-(3 / 2 : ℝ)) := by
  intro x hx
  have hxp : 0 < x ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hx _
  by_cases h1 : 1 ≤ x
  · exact (h x h1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hxp.le)
  · push Not at h1
    have : 1 ≤ x ^ (-(3 / 2 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx h1.le (by norm_num)
    calc G x ≤ 1 := hG1 x
      _ ≤ 1 * x ^ (-(3 / 2 : ℝ)) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hxp.le

/-- The upper tail bound extends to all `x > 0` after enlarging the constant. -/
theorem upperTail_le_all (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (c : ℝ)
    (hup : (fun x : ℝ => P.real {ω | x ≤ Y ω} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 < x → P.real {ω | x ≤ Y ω} ≤ K * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨K, hK, h⟩ := upperTail_le_of_isLittleO P Y c hup
  exact ⟨max K 1, lt_max_of_lt_left hK,
    tailBound_extend (fun _ => measureReal_le_one) h⟩

/-- The lower tail bound extends to all `x > 0` after enlarging the constant. -/
theorem lowerTail_le_all (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (hlow : ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ x : ℝ, 0 ≤ x → P.real {ω | Y ω ≤ -x} ≤ C * Real.exp (-(c₁ * x))) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 < x → P.real {ω | Y ω ≤ -x} ≤ K * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨K, hK, h⟩ := lowerTail_le_of_exp P Y hlow
  exact ⟨max K 1, lt_max_of_lt_left hK,
    tailBound_extend (fun _ => measureReal_le_one) h⟩

/-- Power-tail bound from the asymptotic tail (feeds DLQG1 tightness and the maximal inequality).
The sandwich `x < |Y|` versus `x ≤ Y`, `Y ≤ -x` is a union bound. -/
theorem powerTailBound_of_tails (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ)
    (_hY : Measurable Y) (c : ℝ)
    (hup : (fun x : ℝ => P.real {ω | x ≤ Y ω} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    (hlow : ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧
      ∀ x : ℝ, 0 ≤ x → P.real {ω | Y ω ≤ -x} ≤ C * Real.exp (-(c₁ * x))) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → P.real {ω | x < |Y ω|} ≤ C * x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨K₁, hK₁, h₁⟩ := upperTail_le_of_isLittleO P Y c hup
  obtain ⟨K₂, hK₂, h₂⟩ := lowerTail_le_of_exp P Y hlow
  refine ⟨K₁ + K₂, by positivity, fun x hx => ?_⟩
  have hsub : {ω | x < |Y ω|} ⊆ {ω | x ≤ Y ω} ∪ {ω | Y ω ≤ -x} := by
    intro ω hω
    have hω' : x < |Y ω| := hω
    rcases lt_abs.mp hω' with h | h
    · exact Or.inl (show x ≤ Y ω from h.le)
    · exact Or.inr (show Y ω ≤ -x by linarith)
  calc P.real {ω | x < |Y ω|} ≤ P.real ({ω | x ≤ Y ω} ∪ {ω | Y ω ≤ -x}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | x ≤ Y ω} + P.real {ω | Y ω ≤ -x} := measureReal_union_le _ _
    _ ≤ K₁ * x ^ (-(3 / 2 : ℝ)) + K₂ * x ^ (-(3 / 2 : ℝ)) := add_le_add (h₁ x hx) (h₂ x hx)
    _ = _ := by ring

end

end

end DirectedUST.Infrastructure.HeavyTail
