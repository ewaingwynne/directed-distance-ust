module

public import DirectedUST.Infrastructure.LimitTheory.Concentration

/-!
# Truncated moments of a variable with a `3/2`-power tail (packet S6-I1)

Source-independent.  If `P[|D| > x] ≤ K x^{-3/2}` for `x ≥ 1`, then for `y ≥ 1`

* `E[|D| 1{|D| > y}] ≤ 3 K y^{-1/2}` (`first_moment_tail`),
* `E[(D 1{|D| ≤ y})²] ≤ 1 + 4 K y^{1/2}` (`second_moment_trunc`).

Both are layer-cake bounds through `layer_bound`.
-/

open MeasureTheory ProbabilityTheory Set Real

universe u

namespace DirectedUST.Infrastructure.LimitTheory

@[expose] public section

variable {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem tail_const_nonneg {D : Ω → ℝ} {K : ℝ}
    (htail : ∀ x : ℝ, 1 ≤ x → μ.real {ω | x < |D ω|} ≤ K * x ^ (-(3 / 2 : ℝ))) : 0 ≤ K := by
  have := htail 1 le_rfl
  simp only [Real.one_rpow, mul_one] at this
  exact le_trans measureReal_nonneg this

/-- First truncated moment: `E[|D| 1{|D| > y}] ≤ 3 K y^{-1/2}`. -/
theorem first_moment_tail {D : Ω → ℝ} (hD : Measurable D) {K : ℝ}
    (htail : ∀ x : ℝ, 1 ≤ x → μ.real {ω | x < |D ω|} ≤ K * x ^ (-(3 / 2 : ℝ)))
    {y : ℝ} (hy : 1 ≤ y) :
    Integrable ({ω | y < |D ω|}.indicator (fun ω => |D ω|)) μ ∧
    ∫ ω, {ω | y < |D ω|}.indicator (fun ω => |D ω|) ω ∂μ ≤ 3 * K * y ^ (-(1 / 2 : ℝ)) := by
  have hK := tail_const_nonneg μ htail
  have hy0 : 0 < y := by linarith
  have habs : Measurable (fun ω => |D ω|) := continuous_abs.measurable.comp hD
  have hS : MeasurableSet {ω | y < |D ω|} := measurableSet_lt measurable_const habs
  set g : ℝ → ℝ := (Ioc (0:ℝ) y).indicator (fun _ => K * y ^ (-(3 / 2 : ℝ))) +
    (Ioi y).indicator (fun t => K * t ^ (-(3 / 2 : ℝ))) with hg
  have hg0 : ∀ t, 0 ≤ g t := by
    intro t
    simp only [hg, Pi.add_apply]
    refine add_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _) ?_
    refine Set.indicator_nonneg (fun s hs => ?_) _
    have : (0:ℝ) < s := lt_trans hy0 hs
    positivity
  have hgi : Integrable g := by
    refine Integrable.add ?_ ?_
    · exact (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
    · exact (integrable_indicator_iff measurableSet_Ioi).2
        ((integrableOn_Ioi_rpow_of_lt (by norm_num) hy0).const_mul K)
  have key := layer_bound μ (f := {ω | y < |D ω|}.indicator (fun ω => |D ω|))
    (habs.indicator hS) (fun ω => Set.indicator_nonneg (fun _ _ => abs_nonneg _) _) hg0
    hgi.integrableOn (g := g) (by
      intro t ht
      by_cases h1 : t ≤ y
      · have : g t = K * y ^ (-(3 / 2 : ℝ)) := by
          simp [hg, Set.indicator, ht, h1, not_lt.2 h1]
        rw [this]
        refine le_trans (measureReal_mono ?_) (htail y hy)
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        by_contra hc
        have : {ω | y < |D ω|}.indicator (fun ω => |D ω|) ω = 0 :=
          Set.indicator_of_notMem (by simpa using hc) _
        rw [this] at hω; linarith
      · replace h1 := not_le.1 h1
        have : g t = K * t ^ (-(3 / 2 : ℝ)) := by
          simp [hg, Set.indicator, h1]
        rw [this]
        refine le_trans (measureReal_mono ?_) (htail t (by linarith))
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        by_contra hc
        have hc' : ¬ y < |D ω| ∨ |D ω| ≤ t := by
          by_cases h : y < |D ω|
          · exact Or.inr (not_lt.1 hc)
          · exact Or.inl h
        rcases hc' with h | h
        · have : {ω | y < |D ω|}.indicator (fun ω => |D ω|) ω = 0 :=
            Set.indicator_of_notMem (by simpa using h) _
          rw [this] at hω; linarith
        · have : {ω | y < |D ω|}.indicator (fun ω => |D ω|) ω ≤ |D ω| :=
            Set.indicator_le_self' (fun _ _ => abs_nonneg _) ω
          linarith)
  refine ⟨key.1, key.2.trans ?_⟩
  have hgi1 : IntegrableOn ((Ioc (0:ℝ) y).indicator (fun _ => K * y ^ (-(3 / 2 : ℝ)))) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))).integrableOn
  have hgi2 : IntegrableOn ((Ioi y).indicator (fun t => K * t ^ (-(3 / 2 : ℝ)))) (Ioi 0) :=
    (((integrable_indicator_iff measurableSet_Ioi).2
        ((integrableOn_Ioi_rpow_of_lt (by norm_num) hy0).const_mul K))).integrableOn
  have hI1 : ∫ t in Ioi (0:ℝ), (Ioc (0:ℝ) y).indicator (fun _ => K * y ^ (-(3 / 2 : ℝ))) t =
      K * y ^ (-(1 / 2 : ℝ)) := by
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_comm, Set.Ioc_inter_Ioi,
      max_eq_left le_rfl, setIntegral_const]
    simp only [Real.volume_real_Ioc, smul_eq_mul]
    rw [max_eq_left (by linarith : (0:ℝ) ≤ y - 0)]
    have : y ^ (-(1 / 2 : ℝ)) = y * y ^ (-(3 / 2 : ℝ)) := by
      conv_lhs => rw [show (-(1 / 2 : ℝ)) = 1 + (-(3 / 2 : ℝ)) by norm_num,
        Real.rpow_add hy0, Real.rpow_one]
    rw [this]; ring
  have hI2 : ∫ t in Ioi (0:ℝ), (Ioi y).indicator (fun t => K * t ^ (-(3 / 2 : ℝ))) t =
      2 * K * y ^ (-(1 / 2 : ℝ)) := by
    rw [setIntegral_indicator measurableSet_Ioi, Set.inter_comm, Set.Ioi_inter_Ioi,
      max_eq_left hy0.le, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hy0]
    norm_num
    ring
  have : ∫ t in Ioi (0:ℝ), g t = 3 * K * y ^ (-(1 / 2 : ℝ)) := by
    simp only [hg, Pi.add_apply]
    rw [integral_add hgi1 hgi2, hI1, hI2]; ring
  exact this.le

/-- Second truncated moment: `E[(D 1{|D| ≤ y})²] ≤ 1 + 4 K y^{1/2}`. -/
theorem second_moment_trunc {D : Ω → ℝ} (hD : Measurable D) {K : ℝ}
    (htail : ∀ x : ℝ, 1 ≤ x → μ.real {ω | x < |D ω|} ≤ K * x ^ (-(3 / 2 : ℝ)))
    {y : ℝ} (hy : 1 ≤ y) :
    Integrable ({ω | |D ω| ≤ y}.indicator (fun ω => D ω ^ 2)) μ ∧
    ∫ ω, {ω | |D ω| ≤ y}.indicator (fun ω => D ω ^ 2) ω ∂μ ≤ 1 + 4 * K * y ^ (1 / 2 : ℝ) := by
  have hK := tail_const_nonneg μ htail
  have hy0 : 0 < y := by linarith
  have hy2 : 1 ≤ y ^ 2 := by nlinarith
  have habs : Measurable (fun ω => |D ω|) := continuous_abs.measurable.comp hD
  have hS : MeasurableSet {ω | |D ω| ≤ y} := measurableSet_le habs measurable_const
  set g : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) +
    (Ioc (1:ℝ) (y ^ 2)).indicator (fun t => K * t ^ (-(3 / 4 : ℝ))) with hg
  have hg0 : ∀ t, 0 ≤ g t := by
    intro t
    simp only [hg, Pi.add_apply]
    refine add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) ?_
    refine Set.indicator_nonneg (fun s hs => ?_) _
    have : (0:ℝ) < s := lt_trans zero_lt_one hs.1
    positivity
  have hint2 : IntegrableOn (fun t : ℝ => K * t ^ (-(3 / 4 : ℝ))) (Ioc 1 (y ^ 2)) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := y ^ 2)
      (r := -(3 / 4 : ℝ)) (by norm_num)).1
    exact this.const_mul K
  have hgi1 : Integrable ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  have hgi2 : Integrable ((Ioc (1:ℝ) (y ^ 2)).indicator (fun t => K * t ^ (-(3 / 4 : ℝ)))) :=
    (integrable_indicator_iff measurableSet_Ioc).2 hint2
  have hgi : Integrable g := hgi1.add hgi2
  have hfm : Measurable ({ω | |D ω| ≤ y}.indicator (fun ω => D ω ^ 2)) :=
    (hD.pow_const 2).indicator hS
  have key := layer_bound μ (f := {ω | |D ω| ≤ y}.indicator (fun ω => D ω ^ 2))
    hfm (fun ω => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _) hg0
    hgi.integrableOn (g := g) (by
      intro t ht
      by_cases h1 : t ≤ 1
      · have : g t = 1 := by simp [hg, Set.indicator, ht, h1]
        rw [this]; exact measureReal_le_one
      · replace h1 := not_le.1 h1
        by_cases h2 : t ≤ y ^ 2
        · have : g t = K * t ^ (-(3 / 4 : ℝ)) := by
            simp [hg, Set.indicator, ht, h2, not_le.2 h1]
          rw [this]
          have hsq : 1 ≤ Real.sqrt t := by
            rw [Real.one_le_sqrt]; exact h1.le
          have hb := htail (Real.sqrt t) hsq
          have : (Real.sqrt t) ^ (-(3 / 2 : ℝ)) = t ^ (-(3 / 4 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; norm_num
          rw [this] at hb
          refine le_trans (measureReal_mono ?_) hb
          intro ω hω
          simp only [Set.mem_ofPred_eq] at hω ⊢
          by_contra hc
          have hc' : |D ω| ≤ Real.sqrt t := not_lt.1 hc
          by_cases hin : |D ω| ≤ y
          · have e : {ω | |D ω| ≤ y}.indicator (fun ω => D ω ^ 2) ω = D ω ^ 2 :=
              Set.indicator_of_mem (by simpa using hin) _
            rw [e] at hω
            have : D ω ^ 2 = |D ω| ^ 2 := (sq_abs _).symm
            have h3 : |D ω| ^ 2 ≤ Real.sqrt t ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hc' 2
            rw [Real.sq_sqrt (by linarith)] at h3
            linarith
          · have e : {ω | |D ω| ≤ y}.indicator (fun ω => D ω ^ 2) ω = 0 :=
              Set.indicator_of_notMem (by simpa using hin) _
            rw [e] at hω; linarith
        · have : g t = 0 := by
            simp [hg, Set.indicator, ht, h2, not_le.2 h1]
          rw [this]
          have hemp : {ω | t < {ω | |D ω| ≤ y}.indicator (fun ω => D ω ^ 2) ω} = ∅ := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
            by_cases hin : |D ω| ≤ y
            · rw [Set.indicator_of_mem (by simpa using hin)]
              have : D ω ^ 2 = |D ω| ^ 2 := (sq_abs _).symm
              rw [this]
              have := pow_le_pow_left₀ (abs_nonneg _) hin 2
              linarith [not_le.1 h2]
            · rw [Set.indicator_of_notMem (by simpa using hin)]
              linarith [h1]
          rw [hemp]; simp)
  refine ⟨key.1, key.2.trans ?_⟩
  have hI1 : ∫ t in Ioi (0:ℝ), (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) t = 1 := by
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_comm, Set.Ioc_inter_Ioi,
      max_eq_left le_rfl, setIntegral_const]
    simp
  have hI2 : ∫ t in Ioi (0:ℝ), (Ioc (1:ℝ) (y ^ 2)).indicator
      (fun t => K * t ^ (-(3 / 4 : ℝ))) t = 4 * K * (y ^ (1 / 2 : ℝ) - 1) := by
    rw [setIntegral_indicator measurableSet_Ioc]
    have : Ioc (1:ℝ) (y ^ 2) ∩ Ioi 0 = Ioc 1 (y ^ 2) := by
      ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]; constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, by linarith [h.1]⟩
    rw [Set.inter_comm, this, ← intervalIntegral.integral_of_le hy2, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num))]
    have e : (y ^ 2) ^ (-(3 / 4 : ℝ) + 1) = y ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
    rw [e, Real.one_rpow]
    norm_num
    ring
  have : ∫ t in Ioi (0:ℝ), g t = 1 + 4 * K * (y ^ (1 / 2 : ℝ) - 1) := by
    simp only [hg, Pi.add_apply]
    rw [integral_add hgi1.integrableOn hgi2.integrableOn, hI1, hI2]
  rw [this]
  nlinarith

end
end DirectedUST.Infrastructure.LimitTheory
