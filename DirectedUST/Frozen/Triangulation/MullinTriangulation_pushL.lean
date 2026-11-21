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
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_dtail
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_dhead

/-!
# Cases `(1,0)` and `(-1,0)`(ii) of Definition 2.1: add a red vertex `w`, an edge `u → w` of colour `c` (red or 
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- Cases `(1,0)` and `(-1,0)`(ii) of Definition 2.1: add a red vertex `w`, an edge `u → w` of
colour `c` (red or yellow) pushed on the left stack, and the new active green edge `w → v`. Source: `paper.txt:L792-860`. -/
def MullinTriangulation.pushL (s : MullinTriangulation) (j : ℕ) (c : EdgeColor) : MullinTriangulation :=
  let a := s.act
  let u := s.dtail a
  let v := s.dhead a
  let w := s.vred.length
  let k1 := s.edges.length
  { s with
    vred := s.vred ++ [true]
    edges := s.edges ++ [⟨c, u, w, j⟩, ⟨.green, w, v, j⟩]
    tris := s.tris ++ [⟨a, 2 * (k1 + 1) + 1, 2 * k1 + 1, j⟩]
    act := 2 * (k1 + 1)
    lst := (2 * k1) :: s.lst }

end DirectedUST

end

end
