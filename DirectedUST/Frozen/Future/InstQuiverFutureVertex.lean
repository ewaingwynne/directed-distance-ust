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
public import DirectedUST.Frozen.Walk.PrefixList
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_ofWalk
public import DirectedUST.Frozen.Triangulation.MDart
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_tailM
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_headM
public import DirectedUST.Frozen.MullinMap.Orientation
public import DirectedUST.Frozen.Future.FutureVertex

/-!
# The directed FUI Mullin map `(m_{0,∞}, E_{0,∞})` as a quiver (`paper.txt:L1880-1950`): the orientation `E_{0,∞
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The directed FUI Mullin map `(m_{0,∞}, E_{0,∞})` as a quiver (`paper.txt:L1880-1950`): the
orientation `E_{0,∞}` is the increasing union of the orientations `E_{0,n}` (stable dart ids); one
arrow for each oriented dart. -/
instance instQuiverFutureVertex (Z : ℕ → Step) : Quiver (FutureVertex Z) where
  Hom a b := {x : MDart // ∃ n, x ∈ orientation (prefixList Z n) ∧
    (MullinTriangulation.ofWalk (prefixList Z n)).tailM x = a.val ∧
    (MullinTriangulation.ofWalk (prefixList Z n)).headM x = b.val}

end DirectedUST

end

end
