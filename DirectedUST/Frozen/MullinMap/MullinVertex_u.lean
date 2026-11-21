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
public import DirectedUST.Frozen.Triangulation.MullinTriangulation
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_ofWalk
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_u
public import DirectedUST.Frozen.MullinMap.MullinVertex

/-!
# The vertex `u_t` of `m_n`, `0 ≤ t ≤ n`: the red endpoint of the `t`-th active edge `λ_t` (`paper.txt:L797-830`
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The vertex `u_t` of `m_n`, `0 ≤ t ≤ n`: the red endpoint of the `t`-th active edge `λ_t`
(`paper.txt:L797-830`); the index is a `Fin (n+1)`, so no out-of-range value is observable.  (The
fallback `u_0` in the proof field is never used: `u_t` is a red vertex of `t_t`, a lemma.) -/
def MullinVertex.u (xs : List Step) (t : Fin (xs.length + 1)) : MullinVertex xs :=
  if h : (MullinTriangulation.ofWalk xs).vred[(MullinTriangulation.ofWalk (xs.take t.val)).u]? = some true
  then ⟨_, Or.inr h⟩ else ⟨0, Or.inl rfl⟩

end DirectedUST

end

end
