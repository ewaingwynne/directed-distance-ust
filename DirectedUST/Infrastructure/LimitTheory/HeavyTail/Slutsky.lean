module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Slutsky's lemma for metric targets (packet F7a)

Mathlib's `tendstoInDistribution_of_tendstoInMeasure_sub` needs a normed group.  Here the
target is only a metric space, and the closeness hypothesis is a pointwise bound
`dist (Y k ω) (X k ω) ≤ δ k ω` with `∫ min 1 (δ k) → 0`.  The proof follows the bounded
Lipschitz test function pattern of Mathlib.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

/-- **Slutsky's lemma for metric targets.**  If `X k → Z` in distribution and
`dist (Y k) (X k) ≤ δ k` pointwise with `∫ min 1 (δ k) dP → 0`, then `Y k → Z` in distribution. -/
theorem tendstoInDistribution_of_dist_le {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure Ω') [IsProbabilityMeasure ν]
    (X Y : ℕ → Ω → E) (Z : Ω' → E)
    (hXZ : TendstoInDistribution X atTop Z (fun _ => P) ν) (hY : ∀ k, AEMeasurable (Y k) P)
    (δ : ℕ → Ω → ℝ) (hδ : ∀ k ω, dist (Y k ω) (X k ω) ≤ δ k ω)
    (hδm : ∀ k, AEMeasurable (δ k) P)
    (hδ0 : Tendsto (fun k => ∫ ω, min 1 (δ k ω) ∂P) atTop (𝓝 0)) :
    TendstoInDistribution Y atTop Z (fun _ => P) ν := by
  rcases isEmpty_or_nonempty E with hE | hE
  · simp
  refine ⟨hY, hXZ.aemeasurable_limit, ?_⟩
  let x₀ : E := hE.some
  suffices ∀ (F : E → ℝ) (_ : ∃ (C : ℝ), ∀ x y, dist (F x) (F y) ≤ C)
      (_ : ∃ L, LipschitzWith L F),
      Tendsto (fun n ↦ ∫ ω, F ω ∂(P.map (Y n))) atTop (𝓝 (∫ ω, F ω ∂(ν.map Z))) by
    have key : Tendsto (fun n => ((P.map (Y n)).toProbabilityMeasure :
        ProbabilityMeasure E)) atTop
        (𝓝 ((ν.map Z).toProbabilityMeasure : ProbabilityMeasure E)) := by
      rw [tendsto_iff_forall_lipschitz_integral_tendsto]
      exact this
    exact key
  rintro F ⟨M, hM⟩ ⟨L, hL⟩
  have hFc : Continuous F := hL.continuous
  have hM0 : 0 ≤ M := (dist_nonneg).trans (hM x₀ x₀)
  set C : ℝ := max M L with hC
  have hXlim : Tendsto (fun n ↦ ∫ ω, F ω ∂(P.map (X n))) atTop (𝓝 (∫ ω, F ω ∂(ν.map Z))) := by
    have h : Tendsto (fun n => ((P.map (X n)).toProbabilityMeasure :
        ProbabilityMeasure E)) atTop
        (𝓝 ((ν.map Z).toProbabilityMeasure : ProbabilityMeasure E)) :=
      hXZ.tendsto
    rw [tendsto_iff_forall_lipschitz_integral_tendsto] at h
    exact h F ⟨M, hM⟩ ⟨L, hL⟩
  have hint : ∀ (W : ℕ → Ω → E), (∀ k, AEMeasurable (W k) P) → ∀ k,
      Integrable (fun ω => F (W k ω)) P := fun W hW k => by
    refine Integrable.of_bound (hFc.measurable.comp_aemeasurable (hW k)).aestronglyMeasurable
      (‖F x₀‖ + M) (ae_of_all _ fun a => ?_)
    have := hM (W k a) x₀
    rw [← sub_le_iff_le_add']
    exact (abs_sub_abs_le_abs_sub (F (W k a)) (F x₀)).trans this
  have hdnn : ∀ k ω, 0 ≤ δ k ω := fun k ω => (dist_nonneg).trans (hδ k ω)
  have hintδ : ∀ k, Integrable (fun ω => min 1 (δ k ω)) P := fun k => by
    refine Integrable.of_bound ((aemeasurable_const.min (hδm k)).aestronglyMeasurable) 1
      (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by norm_num) (hdnn k a))]
    exact min_le_left _ _
  have hpt : ∀ k ω, ‖F (Y k ω) - F (X k ω)‖ ≤ C * min 1 (δ k ω) := fun k ω => by
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    by_cases h1 : 1 ≤ δ k ω
    · rw [min_eq_left h1, mul_one]
      exact (hM _ _).trans (le_max_left _ _)
    · push Not at h1
      rw [min_eq_right h1.le]
      calc dist (F (Y k ω)) (F (X k ω)) ≤ L * dist (Y k ω) (X k ω) := hL.dist_le_mul _ _
        _ ≤ C * δ k ω := by
          refine mul_le_mul (le_max_right _ _) (hδ k ω) dist_nonneg ((hM0.trans (le_max_left _ _)))
  have hdiff : Tendsto (fun k => ∫ ω, F (Y k ω) ∂P - ∫ ω, F (X k ω) ∂P) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) (by simpa using hδ0.const_mul C)
    rw [← integral_sub (hint Y hY k) (hint X hXZ.forall_aemeasurable k)]
    refine (norm_integral_le_of_norm_le ((hintδ k).const_mul C) (ae_of_all _ (hpt k))).trans ?_
    rw [integral_const_mul]
  have hX' : Tendsto (fun k => ∫ ω, F (X k ω) ∂P) atTop (𝓝 (∫ ω, F ω ∂(ν.map Z))) := by
    refine hXlim.congr fun k => ?_
    rw [integral_map (hXZ.forall_aemeasurable k) hFc.aestronglyMeasurable]
  have := hdiff.add hX'
  rw [zero_add] at this
  refine this.congr fun k => ?_
  rw [integral_map (hY k) hFc.aestronglyMeasurable]
  ring

end

end DirectedUST.Infrastructure.HeavyTail
