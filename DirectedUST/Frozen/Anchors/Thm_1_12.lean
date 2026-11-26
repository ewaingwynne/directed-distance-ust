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
public import DirectedUST.Frozen.Probability.SdpE
public import DirectedUST.Frozen.MatedMeandric.MatedCRTVertex
public import DirectedUST.Frozen.MatedMeandric.InstQuiverMatedCRTVertex
public import DirectedUST.Frozen.Brownian.IsTwoSidedPlanarBM
import DirectedUST.Internal.Anchors.Thm_1_12

/-!
# Theorem 1.12 (`paper.txt:L637-650`): for the induced `√2`-mated-CRT map `(G_{0,n}, E_{G_{0,n}})` of a two-side
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- Theorem 1.12 (`paper.txt:L637-650`): for the induced `√2`-mated-CRT map `(G_{0,n}, E_{G_{0,n}})` of a two-sided planar
Brownian motion `(L, R)`, for every `p > 0`, `P[n^{1/3} (log n)^{-5} ≤ max_{i ≤ j} sdp(i,j) ≤ n^{1/3} (log n)^8] =
1 - O_n(n^{-p})`. -/
theorem thm_1_12 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L R : ℝ → Ω → ℝ) (hB : IsTwoSidedPlanarBM L R P) (p : ℝ) (hp : 0 < p) :
    (fun n : ℕ => P.real {ω | ¬ (
        (∃ a b : MatedCRTVertex (L · ω) (R · ω) 0 n, a.val ≤ b.val ∧
          ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5) ≤ sdpE a b) ∧
        (∀ a b : MatedCRTVertex (L · ω) (R · ω) 0 n, a.val ≤ b.val →
          sdpE a b ≤ ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8)))})
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact DirectedUST.Internal.thm_1_12 P L R hB p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end DirectedUST

end

end
-- FROZEN_ANCHOR_SUFFIX_END
