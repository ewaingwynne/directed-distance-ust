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
public import DirectedUST.Frozen.Triangulation.MullinTriangulation
public import DirectedUST.Frozen.Triangulation.MDart
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_sig
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_mdarts
public import DirectedUST.Frozen.Triangulation.IterList

/-!
# The first dart of the list `S` met by `z, σ̂ z, σ̂² z, …` (the first element of `S` clockwise at or after `z` 
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The first dart of the list `S` met by `z, σ̂ z, σ̂² z, …` (the first element of `S` clockwise at or
after `z` around its vertex). Source: `paper.txt:L1450-1470`. -/
def MullinTriangulation.firstIn (s : MullinTriangulation) (S : List MDart) (z : MDart) : Option MDart :=
  (iterList s.sig (s.mdarts.length + 2) z).find? fun d => S.contains d

end DirectedUST

end

end
