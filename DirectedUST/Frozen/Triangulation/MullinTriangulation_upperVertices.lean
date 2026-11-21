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
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_tailM
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_headM
public import DirectedUST.Frozen.MullinMap.MData
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_toData
public import DirectedUST.Frozen.MullinMap.MData_upperLeft
public import DirectedUST.Frozen.MullinMap.MData_upperRight

/-!
# The set `V̄(m)` of vertices (`UV` in the paper's notation `V̄(m)`, `paper.txt:L1278-1300`): `x²` together with
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The set `V̄(m)` of vertices (`UV` in the paper's notation `V̄(m)`, `paper.txt:L1278-1300`): `x²`
together with the vertices incident to an edge of `∂^L m` or a half edge of `∂^R m`. -/
def MullinTriangulation.upperVertices (s : MullinTriangulation) : List ℕ :=
  let m := s.toData
  ([s.tailM m.c2] ++ m.upperLeft.flatMap (fun x => [s.tailM x, s.headM x]) ++
    m.upperRight.map s.tailM).eraseDups

end DirectedUST

end

end
