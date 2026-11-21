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
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_tailM
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_headM
public import DirectedUST.Frozen.MullinMap.Orientation

/-!
# The arrows of `E_m` lying on some directed geodesic from vertex `x` to vertex `y`, for a distance function `di
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The arrows of `E_m` lying on some directed geodesic from vertex `x` to vertex `y`, for a
distance function `dist` (`none` = infinite; instantiated with `MullinVertex.dist` for the
definition): arrows `a` with `dist x (tail a) + 1 + dist (head a) y = dist x y`, all finite
(Definition 2.14, `paper.txt:L1450-1470`). -/
def geodesicArrows (dist : ℕ → ℕ → Option ℕ) (xs : List Step) (x y : ℕ) : List MDart :=
  (orientation xs).filter fun a =>
    match dist x ((MullinTriangulation.ofWalk xs).tailM a), dist ((MullinTriangulation.ofWalk xs).headM a) y,
        dist x y with
    | some p, some q, some c => decide (p + 1 + q = c)
    | _, _, _ => false

end DirectedUST

end

end
