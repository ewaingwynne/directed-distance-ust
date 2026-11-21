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
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_dualEdge
public import DirectedUST.Frozen.MatedMeandric.MatedVertex

/-!
# The (directed) induced discrete mated map `t*_{lo,hi}` of the walk `xs` (`paper.txt:L4187-4240, L4400-4425`): 
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The (directed) induced discrete mated map `t*_{lo,hi}` of the walk `xs` (`paper.txt:L4187-4240, L4400-4425`):
a multigraph with one arrow `i* → j*` (`i < j`) for every edge of the dual cubic map of `t_n` shared
by the triangles `Δ_i`, `Δ_j` (so it has parallel arrows when two triangles share two edges,
D1A-10).  For `lo = 0`, `hi = n = |xs|` this is `t*_{0,n}` and its orientation; for `lo < hi ≤ n` it is the
subgraph induced on `{lo+1, …, hi}`.  Equations (7.4)-(7.6) describe its arrows by the walk. -/
instance instQuiverMatedVertex (xs : List Step) (lo hi : ℕ) : Quiver (MatedVertex xs lo hi) where
  Hom a b := {k : ℕ // (MullinTriangulation.ofWalk xs).dualEdge k = some (a.val, b.val) ∧ a.val < b.val}

end DirectedUST

end

end
