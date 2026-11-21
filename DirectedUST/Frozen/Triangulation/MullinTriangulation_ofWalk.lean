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
public import DirectedUST.Frozen.Triangulation.MullinTriangulation
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_init
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_step

/-!
# The Mullin triangulation `t_n` encoded by the walk with increments `xs` (`f₁` of Proposition 2.7; Definition 2
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The Mullin triangulation `t_n` encoded by the walk with increments `xs` (`f₁` of
Proposition 2.7; Definition 2.1): `t_0` followed by the steps `1, …, n`. Source: `paper.txt:L792-860`. -/
def MullinTriangulation.ofWalk (xs : List Step) : MullinTriangulation :=
  (xs.foldl (fun (p : MullinTriangulation × ℕ) x => (p.1.step (p.2 + 1) x, p.2 + 1))
    (MullinTriangulation.init, 0)).1

end DirectedUST

end

end
