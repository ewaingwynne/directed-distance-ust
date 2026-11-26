/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Range
public import Mathlib.Data.List.Sort
public import Mathlib.Data.ENat.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.UniformOn
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import DirectedDistances.DirectedPath.Extremal
public import DirectedDistances.Probability.WholeLineGlueLaw
public import DirectedDistances.Probability.SkorokhodFloorStep
public import DirectedUST.Frozen.Walk.Step
public import DirectedUST.Frozen.Triangulation.MDart
public import DirectedUST.Frozen.MullinMap.MMap_encodingWalk
public import DirectedUST.Frozen.MullinMap.MMap_orient
public import DirectedUST.Frozen.Geodesic.LeftmostGeodesic
public import DirectedUST.Frozen.Geodesic.LeftGeodesicMap
public import DirectedUST.Frozen.Geodesic.RightGeodesicMap
public import DirectedUST.Frozen.Boltzmann.IsA
public import DirectedUST.Frozen.Boltzmann.InstMeasurableSpaceListStep
public import DirectedUST.Frozen.Boltzmann.BoltzmannLaw
public import DirectedUST.Frozen.Geodesic.LeftRestrictedOrient
public import DirectedUST.Frozen.Geodesic.RightRestrictedOrient
import DirectedUST.Internal.Anchors.Lemma_2_19

/-!
# Lemma 2.19 (`paper.txt:L1643-1680`; on the encoding walks of the cut maps, ruling AUTO-1): for the Boltzmann M
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- Lemma 2.19 (`paper.txt:L1643-1680`; on the encoding walks of the cut maps, ruling AUTO-1): for the Boltzmann Mullin map
with parameter `(ℓ, r)`, whose leftmost directed geodesic `P` (literal boundary arc, Definition 2.14; `|P|` is the length
of `leftmostGeodesic w`) cuts it into the left and right geodesic maps (Definition 2.15): the intrinsic orientation of
each cut map is the restriction `E^L`, `E^R` (so `m^L` determines `E^L` and `m^R` determines `E^R`), and the encoding
walks of `m^L` and `m^R` are conditionally independent given `|P| = s`. -/
theorem lemma_2_19 (ℓ r s : ℕ) :
    (∀ w : List Step, IsA ℓ r w →
      (∀ d, d ∈ (leftGeodesicMap w).orient ↔ d ∈ leftRestrictedOrient w) ∧
      (∀ d, d ∈ (rightGeodesicMap w).orient ↔ d ∈ rightRestrictedOrient w)) ∧
    (∀ a b : List Step,
      (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
          {w | (leftGeodesicMap w).encodingWalk = a ∧ (rightGeodesicMap w).encodingWalk = b} =
        (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
            {w | (leftGeodesicMap w).encodingWalk = a} *
          (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
            {w | (rightGeodesicMap w).encodingWalk = b}) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact DirectedUST.Internal.lemma_2_19 ℓ r s
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end DirectedUST

end

end
-- FROZEN_ANCHOR_SUFFIX_END
