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

/-!
# The data of a Mullin map `(M̄, T, C¹, C², v̄, ē)` (Definition 2.4, `paper.txt:L985-1013`) in intrinsic form (D
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The data of a Mullin map `(M̄, T, C¹, C², v̄, ē)` (Definition 2.4, `paper.txt:L985-1013`) in
intrinsic form (Definition 2.5): a finite set `dom` of darts with the edge involution `alp` (fixed
points are the half edges), the clockwise rotation `sig` with inverse `sigInv`, the spanning tree
`tree` (a set of darts closed under `alp`), the corners `c1`, `c2` of the external face named by the
dart following the corner clockwise, the marked vertex `v̄` given by its index `vidx` along the arc
`ba` (so `v̄` is canonical, D1A-7) and the marked half edge `ē` (`none` = empty).  The laws are
collected in `MData.IsMullin`, not in the structure. -/
structure MData (D : Type) where
  dom : List D
  alp : D → D
  sig : D → D
  sigInv : D → D
  tree : D → Bool
  c1 : D
  c2 : D
  vidx : ℕ
  ebar : Option D

end DirectedUST

end

end
