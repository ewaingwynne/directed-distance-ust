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
public import DirectedUST.Frozen.Triangulation.DartRev
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_triOf
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_phi
public import DirectedUST.Frozen.Triangulation.MDart
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_ng
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_tri
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_sig

/-!
# The edge involution `α̂` of `M̄`: red/yellow darts are reversed, the half edges of two blue/purple triangles s
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The edge involution `α̂` of `M̄`: red/yellow darts are reversed, the half edges of two
blue/purple triangles sharing their blue/purple edge are paired into a black edge, all other half
edges are fixed points (Definition 2.4). Source: `paper.txt:L985-1013`. -/
def MullinTriangulation.alp (s : MullinTriangulation) : MDart → MDart
  | .inl d => .inl (dartRev d)
  | .inr j =>
    match s.triOf (dartRev (s.ng (s.tri j))) with
    | some t' => .inr t'.birth
    | none => .inr j

end DirectedUST

end

end
