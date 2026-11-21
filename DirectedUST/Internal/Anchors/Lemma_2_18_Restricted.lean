/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Internal.Lemma218.Core
public import DirectedUST.Frozen.Boltzmann.TauOf
public import DirectedUST.Frozen.Boltzmann.EEvent
public import DirectedUST.Frozen.Boltzmann.FirstPassageWeight
public import DirectedUST.Frozen.Boltzmann.BoltzmannLawFirst
public import DirectedUST.Frozen.Probability.WalkLaw

/-!
# Provider for `DirectedUST.lemma_2_18_restricted`

Implementation module for the frozen anchor `DirectedUST/Frozen/Anchors/Lemma_2_18_Restricted.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

The restricted (candidate (B)) form of Lemma 2.18 for all `ℓ, r`: `E_{ℓ,r}` is the disjoint union
of the cylinders of `w ++ [n1]` over first-passage walks `w` (`Lemma218/Tau.lean`), whence
`4 P[E_{ℓ,r}] = ∑_w 4^{-|w|}` and the conditional law of `Z|[0,τ-1]` is the normalised weight
(`Lemma218.restricted_core`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST.Internal

theorem lemma_2_18_restricted (ℓ r : ℕ) :
    walkLaw (EEvent ℓ r) ≠ 0 ∧
    (walkLaw[| EEvent ℓ r]).map (fun ω => prefixList ω ((tauOf ω).toNat - 1)) =
      boltzmannLawFirst ℓ r ∧
    4 * walkLaw (EEvent ℓ r) = ∑' w : List Step, firstPassageWeight ℓ r w :=
  Lemma218.restricted_core ℓ r

end DirectedUST.Internal

end

end
