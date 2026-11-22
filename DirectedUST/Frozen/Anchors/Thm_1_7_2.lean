/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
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
public import DirectedUST.Frozen.Walk.InstMeasurableSpaceStep
public import DirectedUST.Frozen.Probability.WalkLaw
public import DirectedUST.Frozen.Future.IsBusemann
import DirectedUST.Internal.Anchors.Thm_1_7_2

/-!
# Theorem 1.7(2) (`paper.txt:L464-491`; ruling AUTO-8): the increments for `k ≥ 1` have the same distribution, a
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- Theorem 1.7(2) (`paper.txt:L464-491`; ruling AUTO-8): the increments for `k ≥ 1` have the same distribution, and the
increments for `k ≤ 0` have the same distribution. -/
theorem thm_1_7_2 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    (∀ k : ℤ, 1 ≤ k →
      IdentDistrib (fun ω => X ω k - X ω (k - 1)) (fun ω => X ω 1 - X ω 0) walkLaw walkLaw) ∧
    (∀ k : ℤ, k ≤ 0 →
      IdentDistrib (fun ω => X ω k - X ω (k - 1)) (fun ω => X ω 0 - X ω (-1)) walkLaw walkLaw) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact DirectedUST.Internal.thm_1_7_2 X hX hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end DirectedUST

end

end
-- FROZEN_ANCHOR_SUFFIX_END
