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
public import DirectedUST.Frozen.Walk.PrefixList
public import DirectedUST.Frozen.MullinMap.MullinVertex
public import DirectedUST.Frozen.MullinMap.InstQuiverMullinVertex
public import DirectedUST.Frozen.MullinMap.MullinVertex_u
public import DirectedUST.Frozen.Walk.InstMeasurableSpaceStep
public import DirectedUST.Frozen.Probability.WalkLaw
public import DirectedUST.Frozen.Probability.SdpE
import DirectedUST.Internal.Anchors.Thm_6_1

/-!
# Theorem 6.1 (`paper.txt:L3626-3640`): there are `c₃, c₄ > 0` such that for all `n ≥ 2` and `C > 0`, for the di
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- Theorem 6.1 (`paper.txt:L3626-3640`): there are `c₃, c₄ > 0` such that for all `n ≥ 2` and `C > 0`, for the directed
uniform Mullin map of size `n`, `P[max_{0≤i≤j≤n} sdp(u_i, u_j) ≥ C n^{1/3} (log n)²] ≤ c₃ exp(-c₄ C^{3/4})`. -/
theorem thm_6_1 : ∃ c₃ c₄ : ℝ, 0 < c₃ ∧ 0 < c₄ ∧ ∀ n : ℕ, 2 ≤ n → ∀ C : ℝ, 0 < C →
    walkLaw.real {ω | ∃ i j : Fin ((prefixList ω n).length + 1), i ≤ j ∧
        ENNReal.ofReal (C * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2) ≤
          sdpE (MullinVertex.u (prefixList ω n) i) (MullinVertex.u (prefixList ω n) j)} ≤
      c₃ * Real.exp (-(c₄ * C ^ (3 / 4 : ℝ))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact DirectedUST.Internal.thm_6_1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end DirectedUST

end

end
-- FROZEN_ANCHOR_SUFFIX_END
