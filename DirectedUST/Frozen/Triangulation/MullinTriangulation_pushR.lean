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
# Cases `(0,1)` and `(0,-1)`(ii) of Definition 2.1: add a blue vertex `w`, an edge `w → v` of colour `c` (blue o
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- Cases `(0,1)` and `(0,-1)`(ii) of Definition 2.1: add a blue vertex `w`, an edge `w → v` of
colour `c` (blue or purple) pushed on the right stack, and the new active green edge `u → w`. Source: `paper.txt:L792-860`. -/
def MullinTriangulation.pushR (s : MullinTriangulation) (j : ℕ) (c : EdgeColor) : MullinTriangulation :=
  let a := s.act
  let u := s.dtail a
  let v := s.dhead a
  let w := s.vred.length
  let k1 := s.edges.length
  { s with
    vred := s.vred ++ [false]
    edges := s.edges ++ [⟨c, w, v, j⟩, ⟨.green, u, w, j⟩]
    tris := s.tris ++ [⟨a, 2 * k1 + 1, 2 * (k1 + 1) + 1, j⟩]
    act := 2 * (k1 + 1)
    rst := (2 * k1) :: s.rst }

end DirectedUST

end

end
