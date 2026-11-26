/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Internal.Section4.StageCI
public import DirectedUST.Frozen.Anchors.Lemma_2_19

/-!
# The hypothesis `Lemma219CI` from the sealed Lemma 2.19

The conditional independence of the encoding walks of the two geodesic cut maps (the second
conjunct of the sealed anchor `lemma_2_19`), in the form `Lemma219CI` consumed by the conditional
helpers `thm_1_7_1_of_CI`, `lemma_5_2_of_CI`, `fpm_gpm_mean_of_CI`, `thm_1_8_of_CI`,
`thm_1_6_of_CI`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST.Internal

/-- the second conjunct of the sealed Lemma 2.19, as the hypothesis `Lemma219CI` -/
theorem lemma219CI : Lemma219CI := fun ℓ r s => (DirectedUST.lemma_2_19 ℓ r s).2

end DirectedUST.Internal

end

end
