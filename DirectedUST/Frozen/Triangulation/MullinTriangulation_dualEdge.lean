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
public import DirectedUST.Frozen.Geodesic.GeodesicArrows

/-!
# The triangles `Δ_a, Δ_b` (`a < b`) incident to the two darts of edge `k` of a Mullin triangulation, if both da
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The triangles `Δ_a, Δ_b` (`a < b`) incident to the two darts of edge `k` of a Mullin
triangulation, if both darts lie in a triangle (edge `k` is then an edge of the dual cubic map
`t*` minus the external face; `paper.txt:L4187-4240, L4400-4425`). -/
def MullinTriangulation.dualEdge (s : MullinTriangulation) (k : ℕ) : Option (ℕ × ℕ) :=
  match s.triOf (2 * k), s.triOf (2 * k + 1) with
  | some t₁, some t₂ => some (min t₁.birth t₂.birth, max t₁.birth t₂.birth)
  | _, _ => none

end DirectedUST

end

end
