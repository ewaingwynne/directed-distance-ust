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
# Case `(-1,0)`(i) of Definition 2.1: the preceding boundary edge `p` is red with endpoints `x`, `u`; add the gr
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- Case `(-1,0)`(i) of Definition 2.1: the preceding boundary edge `p` is red with endpoints
`x`, `u`; add the green edge `x → v` closing a triangle and pop `p` from the left stack. Source: `paper.txt:L792-860`. -/
def MullinTriangulation.popL (s : MullinTriangulation) (j p : ℕ) (rest : List ℕ) :
    MullinTriangulation :=
  let a := s.act
  let x := s.dtail p
  let v := s.dhead a
  let k := s.edges.length
  { s with
    edges := s.edges ++ [⟨.green, x, v, j⟩]
    tris := s.tris ++ [⟨p, a, 2 * k + 1, j⟩]
    act := 2 * k
    lst := rest }

end DirectedUST

end

end
