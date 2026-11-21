/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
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
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_ofWalk
public import DirectedUST.Frozen.Triangulation.MDart
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_alp
public import DirectedUST.Frozen.MullinMap.MData
public import DirectedUST.Frozen.MullinMap.MMap
public import DirectedUST.Frozen.MullinMap.Orientation
public import DirectedUST.Frozen.Geodesic.LeftmostGeodesic
public import DirectedUST.Frozen.Geodesic.RightGeodesicMap
public import DirectedUST.Frozen.Geodesic.LeftRestrictedOrient

/-!
# The orientation `E^R` of the right geodesic map, as a set of darts of the right map: the restriction to the ri
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The orientation `E^R` of the right geodesic map, as a set of darts of the right map: the restriction to the
right map of `E_m`, except that every edge of the leftmost directed geodesic `P` is singly oriented along `P`
(Definition 2.15, `paper.txt:L1470-1530`); for `leftmostGeodesic xs = none` (which never occurs) the
geodesic is taken empty. -/
def rightRestrictedOrient (xs : List Step) : List MDart :=
  match rightGeodesicMap xs with
  | .point => []
  | .proper m => m.dom.filter fun d =>
    let P := (leftmostGeodesic xs).getD []
    if d ∈ P ∨ (MullinTriangulation.ofWalk xs).alp d ∈ P then d ∈ P else d ∈ orientation xs

end DirectedUST

end

end
