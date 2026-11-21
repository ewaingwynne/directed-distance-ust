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

/-!
# The position at time `k ∈ ℤ` of the simple random walk on `ℤ` with steps `±1` given by `ε` (`+1` for `true`; e
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The position at time `k ∈ ℤ` of the simple random walk on `ℤ` with steps `±1` given by `ε`
(`+1` for `true`; empty sum, `0`, for `k ≤ 0`): the coordinate walks `Z̃ = (Z̃¹, Z̃²)` of Proposition 7.2
(`paper.txt:L4455-4485`, `L4506-4530`). -/
def signWalk {n : ℕ} (ε : Fin n → Bool) (k : ℤ) : ℤ :=
  ∑ j : Fin n with (j.val : ℤ) < k, (if ε j then 1 else -1)

end DirectedUST

end

end
