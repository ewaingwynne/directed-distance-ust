module

public import DirectedDistances.Probability.SkorokhodJ1LocalLawCriterionFinal
public import DirectedDistances.Probability.SkorokhodJ1WindowDEvalInterior
public import DirectedDistances.Probability.WholeLineGlueLaw
public import DirectedUST.Frozen.Probability.EvalAt

/-!
# Measurability of evaluation on the local J1 carrier

Source-independent limit-theory infrastructure for Theorem 1.6
(design `review/plans/FCLT-design.md`, §3.2 F4/F6b; AUTO-14).  Evaluation `x ↦ x t` on `CadlagLocal` is Borel measurable: for `t ≤ N` it
factors through the `N`-th cutoff window, where the Billingsley cutoff equals `1`.
-/

open MeasureTheory
open DirectedDistances.Probability

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

/-- The cutoff window coordinate `N` of `finiteCutoffWindows N x` evaluates to `x t` for `t ≤ N`. -/
theorem finiteCutoffWindows_apply_of_le (N : ℕ) (x : CadlagLocal) (t : ℝ) (ht0 : 0 ≤ t)
    (htN : t ≤ N) :
    (finiteCutoffWindows N x ⟨N, by omega⟩).path.1
        ⟨t, ht0, by simpa using (by linarith : t ≤ (N : ℝ) + 1)⟩ = x.1 ⟨t, ht0⟩ := by
  have h1 : localCutoff N ⟨t, ht0⟩ = 1 := by
    unfold localCutoff
    have : (1 : ℝ) ≤ (N : ℝ) + 1 - t := by linarith
    simp [min_eq_left this]
  simp [finiteCutoffWindows, toJ1WindowD, cutoffWindow, localWindowTime, h1]

/-- Evaluation of a path in the local J1 carrier at a fixed time is Borel measurable. -/
theorem measurable_cadlagLocal_eval (t : Set.Ici (0 : ℝ)) :
    Measurable (fun x : CadlagLocal => x.1 t) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
  have hc : Continuous (fun x : CadlagLocal => finiteCutoffWindows N x ⟨N, by omega⟩) :=
    (continuous_apply _).comp (finiteCutoffWindows_continuous N)
  have hm := (measurable_j1WindowD_eval (T := ((N : ℕ) : ℝ) + 1) (by positivity)
    ⟨(t : ℝ), t.2, by linarith⟩).comp hc.measurable
  convert hm using 1
  funext x
  exact (finiteCutoffWindows_apply_of_le N x t t.2 hN).symm

/-- Evaluation of a path in the zero-at-zero local J1 carrier is Borel measurable. -/
theorem measurable_evalAt (t : ℝ) : Measurable (DirectedUST.evalAt t) :=
  (measurable_cadlagLocal_eval ⟨max t 0, le_max_right _ _⟩).comp measurable_subtype_coe

end

end

end DirectedUST.Infrastructure.HeavyTail
