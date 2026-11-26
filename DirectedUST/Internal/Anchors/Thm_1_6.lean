/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Internal.Section4.StageCISealed
public import DirectedUST.Internal.Thm18.Thm16

/-!
# Provider for `DirectedUST.thm_1_6`

Implementation module for the frozen anchor `DirectedUST/Frozen/Anchors/Thm_1_6.lean`.

Theorem 1.6: `thm_1_6_of_CI` (`Internal/Thm18/Thm16.lean`: the two-sided heavy-tailed FCLT applied
to the increments, with independence (Thm 1.7 (1)), stationarity (Thm 1.7 (2)), the tails (Thm
1.8)), with `Lemma219CI` discharged by the sealed `lemma_2_19`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST.Internal

theorem thm_1_6 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    ∃ μ : ProbabilityMeasure DirectedDistances.Probability.CadlagLocalZero,
      IsStrictStableUpwardLevyLaw (3 / 2) (μ : Measure DirectedDistances.Probability.CadlagLocalZero) ∧
      TendstoInDistribution (fun (k : ℕ) (ω : ℕ → Step) => scalingPath (X ω) k) atTop
        DirectedDistances.Probability.wholeLineGlueZero (fun _ => walkLaw)
        ((μ : Measure DirectedDistances.Probability.CadlagLocalZero).prod
          (μ : Measure DirectedDistances.Probability.CadlagLocalZero)) :=
  thm_1_6_of_CI lemma219CI X hX hB

end DirectedUST.Internal

end

end
