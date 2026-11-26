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
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_ofWalk
public import DirectedUST.Frozen.MullinMap.MullinVertex
public import DirectedUST.Frozen.MullinMap.InstQuiverMullinVertex
public import DirectedUST.Frozen.MullinMap.MullinVertex_u
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_lowerVertices
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_upperVertices
public import DirectedUST.Frozen.Walk.InstMeasurableSpaceStep
public import DirectedUST.Frozen.Probability.WalkLaw
public import DirectedUST.Frozen.Probability.SdpE
import DirectedUST.Internal.Anchors.Thm_6_4

/-!
# Theorem 6.4 (`paper.txt:L3898-3910`; joint): for each `δ ∈ (0,1)` there are `A > 1` and `N` such that for all 
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST

/-- Theorem 6.4 (`paper.txt:L3898-3910`; joint): for each `δ ∈ (0,1)` there are `A > 1` and `N` such that for all `n ≥ N`,
with probability at least `1 - δ` for the directed uniform Mullin map of size `n`: (1) every vertex of `V(m)` is within
directed distance `A n^{1/3}` of some vertex of `V̄(m)`, and (2) some vertex of `V(m)` has directed distance at least
`A⁻¹ n^{1/3}` from `u_0`. -/
theorem thm_6_4 : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ A : ℝ, 1 < A ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    walkLaw.real {ω | ¬ (
      (∀ v : MullinVertex (prefixList ω n),
        v.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).lowerVertices →
          ∃ w : MullinVertex (prefixList ω n),
            w.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).upperVertices ∧
              sdpE v w ≤ ENNReal.ofReal (A * (n : ℝ) ^ (1 / 3 : ℝ))) ∧
      (∃ v : MullinVertex (prefixList ω n),
        v.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).lowerVertices ∧
          ENNReal.ofReal (A⁻¹ * (n : ℝ) ^ (1 / 3 : ℝ)) ≤ sdpE (MullinVertex.u (prefixList ω n) 0) v))} ≤ δ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact DirectedUST.Internal.thm_6_4
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end DirectedUST

end

end
-- FROZEN_ANCHOR_SUFFIX_END
