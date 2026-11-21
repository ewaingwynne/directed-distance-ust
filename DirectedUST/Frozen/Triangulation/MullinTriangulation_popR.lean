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
# Case `(0,-1)`(i) of Definition 2.1: the following boundary edge `q` is blue with endpoints `y`, `v`; add the g
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- Case `(0,-1)`(i) of Definition 2.1: the following boundary edge `q` is blue with endpoints
`y`, `v`; add the green edge `u → y` closing a triangle and pop `q` from the right stack. Source: `paper.txt:L792-860`. -/
def MullinTriangulation.popR (s : MullinTriangulation) (j q : ℕ) (rest : List ℕ) :
    MullinTriangulation :=
  let a := s.act
  let u := s.dtail a
  let y := s.dhead q
  let k := s.edges.length
  { s with
    edges := s.edges ++ [⟨.green, u, y, j⟩]
    tris := s.tris ++ [⟨a, q, 2 * k + 1, j⟩]
    act := 2 * k
    rst := rest }

end DirectedUST

end

end
