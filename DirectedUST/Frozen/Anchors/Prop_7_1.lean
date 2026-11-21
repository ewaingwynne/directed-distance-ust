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
public import DirectedUST.Frozen.MatedMeandric.MatedVertex
public import DirectedUST.Frozen.MatedMeandric.InstQuiverMatedVertex
public import DirectedUST.Frozen.Walk.InstMeasurableSpaceStep
public import DirectedUST.Frozen.Probability.WalkLaw
public import DirectedUST.Frozen.Probability.SdpE
import DirectedUST.Internal.Anchors.Prop_7_1

/-!
# Proposition 7.1 (`paper.txt:L4242-4260`): for every `p ≥ 0` there is `c_pd > 0` such that with probability `1 
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- Proposition 7.1 (`paper.txt:L4242-4260`): for every `p ≥ 0` there is `c_pd > 0` such that with probability
`1 - O_n(n^{-p})`: `sdp_{DM_{0,n}}(i*, j*) ≥ sdp_{m_{0,n}}(u_i, u_j)` for all `1 ≤ i < j ≤ n`, and
`sdp_{DM_{0,n}}(1*, n*) ≤ c_pd log n (sdp_{m_{0,n}}(u_0, u_n) + 1)`. -/
theorem prop_7_1 (p : ℝ) (hp : 0 ≤ p) : ∃ c : ℝ, 0 < c ∧
    (fun n : ℕ => walkLaw.real {ω | ¬ (
      (∀ a b : MatedVertex (prefixList ω n) 0 (prefixList ω n).length, a.val < b.val →
        sdpE (MullinVertex.u (prefixList ω n) ⟨a.val, Nat.lt_succ_of_le a.le_hi⟩)
            (MullinVertex.u (prefixList ω n) ⟨b.val, Nat.lt_succ_of_le b.le_hi⟩) ≤ sdpE a b) ∧
      (∀ a b : MatedVertex (prefixList ω n) 0 (prefixList ω n).length,
        a.val = 1 → b.val = (prefixList ω n).length →
          sdpE a b ≤ ENNReal.ofReal (c * Real.log n) *
            (sdpE (MullinVertex.u (prefixList ω n) 0)
              (MullinVertex.u (prefixList ω n) (Fin.last (prefixList ω n).length)) + 1)))})
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact DirectedUST.Internal.prop_7_1 p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end DirectedUST

end

end
-- FROZEN_ANCHOR_SUFFIX_END
