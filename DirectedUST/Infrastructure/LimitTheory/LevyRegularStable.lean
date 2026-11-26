module

public import DirectedUST.Infrastructure.LimitTheory.LevyRegular
public import DirectedUST.Infrastructure.LimitTheory.HeavyTail.LevyFields

/-!
# Regularity of `0` for the strictly stable upward Lévy law (packet S6-I2, part (a))

For a law `μ` with `IsStrictStableUpwardLevyLaw α μ` (`α > 0`): `μ`-almost surely there is a rational time
`q ∈ (0, t)` with `x(q) < 0`, for every `t > 0`.  This is the germ zero-one law
(`germ_prob_one`) applied to `evalAt`, using `μ[x(1) < 0] > 0` (mean zero and non-degeneracy) and strict
stability to get `μ[x(s) < 0] = μ[x(1) < 0]`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
open DirectedDistances.Probability

namespace DirectedUST.Infrastructure.LevyRegular

@[expose] public section

noncomputable section

theorem evalAt_max_zero (s : ℝ) (x : CadlagLocalZero) :
    DirectedUST.evalAt (max s 0) x = DirectedUST.evalAt s x := by
  simp [DirectedUST.evalAt]

/-- `evalAt` has independent increments over every monotone real partition. -/
theorem hasIndepIncrements_evalAt {α : ℝ} {μ : Measure CadlagLocalZero}
    (h : DirectedUST.IsStrictStableUpwardLevyLaw α μ) :
    HasIndepIncrements (fun t x => DirectedUST.evalAt t x) μ := by
  intro n t ht
  have := h.indepIncr n (fun j => max (t j) 0) (le_max_right _ _)
    (fun i j hij => max_le_max (ht hij) le_rfl)
  simpa only [evalAt_max_zero] using this

theorem evalAt_tendsto_zero (x : CadlagLocalZero) :
    Tendsto (fun N : ℕ => DirectedUST.evalAt (1 / ((N : ℝ) + 1)) x) atTop (𝓝 0) := by
  have h := (x.1.2.isRightContinuous (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ))).tendsto
  rw [x.2] at h
  have hs : Tendsto (fun N : ℕ => (⟨1 / ((N : ℝ) + 1), Set.mem_Ici.2 (by positivity)⟩ : Set.Ici (0 : ℝ))) atTop
      (𝓝[>] (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · refine (tendsto_subtype_rng).2 ?_
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    · refine Eventually.of_forall fun N => ?_
      show (0 : ℝ) < 1 / ((N : ℝ) + 1)
      positivity
  have := h.comp hs
  refine this.congr fun N => ?_
  have : max (1 / ((N : ℝ) + 1)) 0 = 1 / ((N : ℝ) + 1) := max_eq_left (by positivity)
  simp only [Function.comp_apply, DirectedUST.evalAt, this]

theorem measure_evalAt_one_neg_pos {α : ℝ} {μ : Measure CadlagLocalZero}
    (h : DirectedUST.IsStrictStableUpwardLevyLaw α μ) :
    0 < μ {x | DirectedUST.evalAt 1 x < 0} := by
  have := h.isProb
  by_contra hz
  have hz' : μ {x | DirectedUST.evalAt 1 x < 0} = 0 := le_antisymm (not_lt.mp hz) bot_le
  have hnn : 0 ≤ᵐ[μ] DirectedUST.evalAt 1 := by
    rw [Filter.EventuallyLE, ae_iff]
    simpa using hz'
  have h0 := (integral_eq_zero_iff_of_nonneg_ae hnn h.meanZero.1).1 h.meanZero.2
  apply h.nondegenerate
  simpa using ae_iff.1 h0

theorem measure_evalAt_neg_eq {α : ℝ} {μ : Measure CadlagLocalZero}
    (h : DirectedUST.IsStrictStableUpwardLevyLaw α μ) {t : ℝ} (ht : 0 < t) :
    μ {x | DirectedUST.evalAt t x < 0} = μ {x | DirectedUST.evalAt 1 x < 0} := by
  have hpos : 0 < t ^ (1 / α) := Real.rpow_pos_of_pos ht _
  have hm := h.strictlyStable t ht
  have hmeas : Measurable (fun x => t ^ (1 / α) * DirectedUST.evalAt 1 x) :=
    (Infrastructure.HeavyTail.measurable_evalAt 1).const_mul _
  have h1 : μ {x | DirectedUST.evalAt t x < 0} =
      (μ.map (DirectedUST.evalAt t)) (Set.Iio 0) := by
    rw [Measure.map_apply (Infrastructure.HeavyTail.measurable_evalAt t) measurableSet_Iio]
    rfl
  rw [h1, hm, Measure.map_apply hmeas measurableSet_Iio]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_ofPred_eq]
  constructor
  · intro hx
    by_contra hy
    rw [not_lt] at hy
    exact absurd (mul_nonneg hpos.le hy) (not_le.mpr hx)
  · exact fun hx => mul_neg_of_pos_of_neg hpos hx

/-- **Regularity of `0`.** -/
theorem levy_exists_neg_rational {α : ℝ} {μ : Measure CadlagLocalZero}
    (h : DirectedUST.IsStrictStableUpwardLevyLaw α μ) {t : ℝ} (ht : 0 < t) :
    μ {x | ∃ q : ℚ, 0 < q ∧ (q : ℝ) < t ∧ DirectedUST.evalAt q x < 0} = 1 := by
  have := h.isProb
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt ht
  have hα : ∀ N : ℕ, μ {x | DirectedUST.evalAt (1 / ((N : ℝ) + 1)) x < 0} =
      μ {x | DirectedUST.evalAt 1 x < 0} := fun N => measure_evalAt_neg_eq h (by positivity)
  have hgerm := germ_prob_one (fun t x => DirectedUST.evalAt t x) μ
    Infrastructure.HeavyTail.measurable_evalAt (hasIndepIncrements_evalAt h)
    Infrastructure.HeavyTail.evalAt_zero_eq evalAt_tendsto_zero
    (μ {x | DirectedUST.evalAt 1 x < 0}) (measure_evalAt_one_neg_pos h)
    (fun N => (hα N).ge) N
  refine le_antisymm prob_le_one ?_
  rw [← hgerm]
  refine measure_mono ?_
  rintro x ⟨q, hq0, hq, hx⟩
  exact ⟨q, hq0, hq.trans hN, hx⟩

end

end

end DirectedUST.Infrastructure.LevyRegular
