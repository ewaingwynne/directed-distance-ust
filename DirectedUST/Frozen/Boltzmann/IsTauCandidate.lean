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
public import DirectedUST.Frozen.Walk.WalkAt
public import DirectedUST.Frozen.Boltzmann.IsMinOver

/-!
# The time `n ≥ 1` satisfies condition (2.20) of Lemma 2.18: `L(n) = min_{0≤j≤n-1} L(j) - 1` and `R(n) = min_{0≤
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The time `n ≥ 1` satisfies condition (2.20) of Lemma 2.18: `L(n) = min_{0≤j≤n-1} L(j) - 1` and
`R(n) = min_{0≤j≤n} R(j)` (`paper.txt:L1603-1640`). -/
def IsTauCandidate (ω : ℕ → Step) (n : ℕ) : Prop :=
  1 ≤ n ∧ IsMinOver (fun j => (walkAt ω j).1) (n - 1) ((walkAt ω n).1 + 1) ∧
    IsMinOver (fun j => (walkAt ω j).2) n (walkAt ω n).2

end DirectedUST

end

end
