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
public import DirectedUST.Frozen.MullinMap.MullinVertex

/-!
# The directed Mullin map `(m_n, E_{m_n})` (Definition 2.9) as a quiver on its vertices: one arrow for each orie
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The directed Mullin map `(m_n, E_{m_n})` (Definition 2.9) as a quiver on its vertices: one arrow
for each oriented dart (doubly oriented edges give two arrows, half edges give none).  The shortest
directed path distance `DirectedDistances.sdp` of this quiver is `SDP` of Definition 1.3
(`paper.txt:L1157-1204`). -/
instance instQuiverMullinVertex (xs : List Step) : Quiver (MullinVertex xs) where
  Hom a b := {x : MDart // x ∈ orientation xs ∧ (MullinTriangulation.ofWalk xs).tailM x = a.1 ∧
    (MullinTriangulation.ofWalk xs).headM x = b.1}

end DirectedUST

end

end
