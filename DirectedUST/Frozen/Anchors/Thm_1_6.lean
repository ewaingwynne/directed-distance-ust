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
public import DirectedUST.Frozen.Probability.InstIsProbabilityMeasureWalkLaw
public import DirectedUST.Frozen.Future.IsBusemann
public import DirectedUST.Frozen.Probability.IsStrictStableUpwardLevyLaw
public import DirectedUST.Frozen.Probability.ScalingPath
import DirectedUST.Internal.Anchors.Thm_1_6

/-!
# Theorem 1.6 (`paper.txt:L454-462`; ruling AUTO-8): for every measurable almost sure Busemann function `X`, the
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- Theorem 1.6 (`paper.txt:L454-462`; ruling AUTO-8): for every measurable almost sure Busemann function `X`, the
rescaled paths `k^{-2/3} X(⌊k ·⌋)` converge in law, in the local Skorokhod J1 topology, to the whole-line path obtained
by gluing two independent copies, with the left-limit reversal of `wholeLineGlueZero`, of a strictly `3/2`-stable mean
zero Lévy process `μ` with only upward jumps. -/
theorem thm_1_6 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    ∃ μ : ProbabilityMeasure DirectedDistances.Probability.CadlagLocalZero,
      IsStrictStableUpwardLevyLaw (3 / 2) (μ : Measure DirectedDistances.Probability.CadlagLocalZero) ∧
      TendstoInDistribution (fun (k : ℕ) (ω : ℕ → Step) => scalingPath (X ω) k) atTop
        DirectedDistances.Probability.wholeLineGlueZero (fun _ => walkLaw)
        ((μ : Measure DirectedDistances.Probability.CadlagLocalZero).prod
          (μ : Measure DirectedDistances.Probability.CadlagLocalZero)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact DirectedUST.Internal.thm_1_6 X hX hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end DirectedUST

end

end
-- FROZEN_ANCHOR_SUFFIX_END
