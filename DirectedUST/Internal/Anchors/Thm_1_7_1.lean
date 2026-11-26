/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Internal.Section4.StageCISealed

/-!
# Provider for `DirectedUST.thm_1_7_1`

Implementation module for the frozen anchor `DirectedUST/Frozen/Anchors/Thm_1_7_1.lean`.

Theorem 1.7 (1): `thm_1_7_1_of_CI` (`Internal/Section4/StageCI.lean`: stage conditional
independence from the conditional independence of the cut maps, then
`thm_1_7_1_of_stageCondIndep`), with `Lemma219CI` discharged by the sealed `lemma_2_19`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST.Internal

theorem thm_1_7_1 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    iIndepFun (fun (k : ℤ) (ω : ℕ → Step) => X ω k - X ω (k - 1)) walkLaw :=
  thm_1_7_1_of_CI lemma219CI X hX hB

end DirectedUST.Internal

end

end
