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
public import DirectedUST.Frozen.Triangulation.TTri
public import DirectedUST.Frozen.Triangulation.MullinTriangulation
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_triOf
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_phi
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_rotCW
public import DirectedUST.Frozen.Triangulation.MDart
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_isRY
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_isBlueTri

/-!
# The next dart of `M̄` clockwise around the tail of the dart `e` of `t`, after `e`: green darts are skipped and
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The next dart of `M̄` clockwise around the tail of the dart `e` of `t`, after `e`: green darts
are skipped and a corner inside a blue/purple triangle yields the half-edge dart of that triangle.
The first argument is a recursion fuel (at least the vertex degree). Source: `paper.txt:L985-1013`. -/
def MullinTriangulation.nextFromAux (s : MullinTriangulation) : ℕ → ℕ → MDart
  | 0, _ => Sum.inl 0
  | fuel + 1, e =>
    let e1 := s.rotCW e
    match s.triOf e1 with
    | some t =>
      if s.isBlueTri t then Sum.inr t.birth
      else if s.isRY e1 then Sum.inl e1 else s.nextFromAux fuel e1
    | none => if s.isRY e1 then Sum.inl e1 else s.nextFromAux fuel e1

end DirectedUST

end

end
