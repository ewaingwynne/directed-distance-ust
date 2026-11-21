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
public import DirectedUST.Frozen.Triangulation.TEdge
public import DirectedUST.Frozen.Triangulation.TTri

/-!
# A finite Mullin triangulation `t_n` (Definition 2.1, `paper.txt:L792-940`) as an append-only dart structure: t
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- A finite Mullin triangulation `t_n` (Definition 2.1, `paper.txt:L792-940`) as an append-only dart
structure: the colour of each vertex (`true` = red; vertex `0` is `u_0`, vertex `1` is `v_0`), the
edges and the triangles in order of creation, the active dart `u_n → v_n`, and the two boundary
stacks of darts (`lst`: left, nearest the active edge first, yellow at the bottom; `rst`: right,
nearest the active edge first, purple at the bottom).  Boundary darts have the external face on
their left, so the boundary cycle is `λ_0` (dart `1`), `lst.reverse`, the active dart, `rst`. -/
structure MullinTriangulation where
  vred : List Bool
  edges : List TEdge
  tris : List TTri
  act : ℕ
  lst : List ℕ
  rst : List ℕ
  deriving Repr, Inhabited

end DirectedUST

end

end
