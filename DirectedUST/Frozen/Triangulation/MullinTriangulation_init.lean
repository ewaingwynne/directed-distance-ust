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
public import DirectedUST.Frozen.Triangulation.EdgeColor
public import DirectedUST.Frozen.Triangulation.TEdge
public import DirectedUST.Frozen.Triangulation.TTri
public import DirectedUST.Frozen.Triangulation.MullinTriangulation

/-!
# The triangulation `t_0`: one green edge `λ_0` from the red vertex `u_0` to the blue vertex `v_0`, which is the
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The triangulation `t_0`: one green edge `λ_0` from the red vertex `u_0` to the blue vertex
`v_0`, which is the active edge (Definition 2.1, `paper.txt:L797-800`). -/
def MullinTriangulation.init : MullinTriangulation :=
  { vred := [true, false], edges := [⟨.green, 0, 1, 0⟩], tris := [], act := 0, lst := [], rst := [] }

end DirectedUST

end

end
