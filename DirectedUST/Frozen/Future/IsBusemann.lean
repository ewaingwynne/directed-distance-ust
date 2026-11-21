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
public import DirectedUST.Frozen.Future.FutureVertex
public import DirectedUST.Frozen.Future.InstQuiverFutureVertex
public import DirectedUST.Frozen.Future.XVertex

/-!
# The predicate of Theorem 1.5 on a function `X : ℤ → ℤ` (`paper.txt:L436-445`): `X 0 = 0`, and for all `k, k' ∈
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- The predicate of Theorem 1.5 on a function `X : ℤ → ℤ` (`paper.txt:L436-445`): `X 0 = 0`, and for all
`k, k' ∈ ℤ` and every sequence `(w_j)` of distinct vertices of `M_{0,∞}` such that each of `x_k`, `x_{k'}` can
be joined to each `w_j` by a directed path, `X k' - X k = sdp(x_{k'}, w_j) - sdp(x_k, w_j)` for all large `j`.
(A non-existing `x_k` imposes no condition; the almost sure uniqueness in `thm_1_5` forces all `x_k` to exist.) -/
def IsBusemann (ω : ℕ → Step) (X : ℤ → ℤ) : Prop :=
  X 0 = 0 ∧ ∀ (k k' : ℤ) (a b : FutureVertex ω), xVertex ω k = some a → xVertex ω k' = some b →
    ∀ w : ℕ → FutureVertex ω, Function.Injective w →
      (∀ j, DirectedDistances.sdp a (w j) ≠ ⊤ ∧ DirectedDistances.sdp b (w j) ≠ ⊤) →
      ∃ J : ℕ, ∀ j ≥ J,
        X k' - X k = ((DirectedDistances.sdp b (w j)).toNat : ℤ) - ((DirectedDistances.sdp a (w j)).toNat : ℤ)

end DirectedUST

end

end
