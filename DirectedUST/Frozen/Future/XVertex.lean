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
public import DirectedUST.Frozen.Walk.PrefixList
public import DirectedUST.Frozen.Triangulation.MullinTriangulation
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_ofWalk
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_u
public import DirectedUST.Frozen.Future.HitTimeL
public import DirectedUST.Frozen.Future.HitTimeR
public import DirectedUST.Frozen.Future.FutureVertex

/-!
# The vertex `x_k` of the directed FUI Mullin map as an element of `FutureVertex`, for `k ∈ ℤ` (`none` iff it do
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The vertex `x_k` of the directed FUI Mullin map as an element of `FutureVertex`, for `k ∈ ℤ`
(`none` iff it does not exist, i.e. the hitting time is infinite; `paper.txt:L378-416`). -/
def xVertex (Z : ℕ → Step) (k : ℤ) : Option (FutureVertex Z) :=
  match k with
  | .ofNat j =>
    if j = 0 then some ⟨0, Or.inl rfl⟩ else
    (hitTimeR Z j).bind fun n =>
      if h : (MullinTriangulation.ofWalk (prefixList Z n)).vred[(MullinTriangulation.ofWalk
          (prefixList Z n)).u]? = some true then some ⟨_, Or.inr ⟨n, h⟩⟩ else none
  | .negSucc j =>
    (hitTimeL Z (j + 1)).bind fun n =>
      if h : (MullinTriangulation.ofWalk (prefixList Z n)).vred[(MullinTriangulation.ofWalk
          (prefixList Z n)).u]? = some true then some ⟨_, Or.inr ⟨n, h⟩⟩ else none

end DirectedUST

end

end
