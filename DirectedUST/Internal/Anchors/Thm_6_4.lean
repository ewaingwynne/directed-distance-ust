/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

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
public import DirectedUST.Internal.Section6.Thm64

/-!
# Provider for `DirectedUST.thm_6_4`

Implementation module for the frozen anchor `DirectedUST/Frozen/Anchors/Thm_6_4.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

Proof: `sec6_thm_6_4` (`Internal/Section6/Thm64.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace DirectedUST.Internal

theorem thm_6_4 : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ A : ℝ, 1 < A ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    walkLaw.real {ω | ¬ (
      (∀ v : MullinVertex (prefixList ω n),
        v.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).lowerVertices →
          ∃ w : MullinVertex (prefixList ω n),
            w.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).upperVertices ∧
              sdpE v w ≤ ENNReal.ofReal (A * (n : ℝ) ^ (1 / 3 : ℝ))) ∧
      (∃ v : MullinVertex (prefixList ω n),
        v.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).lowerVertices ∧
          ENNReal.ofReal (A⁻¹ * (n : ℝ) ^ (1 / 3 : ℝ)) ≤
            sdpE (MullinVertex.u (prefixList ω n) 0) v))} ≤ δ :=
  sec6_thm_6_4

end DirectedUST.Internal

end
