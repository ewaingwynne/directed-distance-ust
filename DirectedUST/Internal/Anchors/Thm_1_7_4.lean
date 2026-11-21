/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Internal.Thm17.LChain
public import DirectedUST.Frozen.Walk.Step
public import DirectedUST.Frozen.Walk.InstMeasurableSpaceStep
public import DirectedUST.Frozen.Probability.WalkLaw
public import DirectedUST.Frozen.Future.IsBusemann

/-!
# Provider for `DirectedUST.thm_1_7_4`

Implementation module for the frozen anchor `DirectedUST/Frozen/Anchors/Thm_1_7_4.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

The proof is the a.s. deterministic argument of `Thm17/LChain.lean`: arrows `x_k ⟶ x_{k-1}` for
`k ≤ 0` plus `busemann_path_bound`; the measurability hypothesis `hX` is not used.
-/

public section

open MeasureTheory DirectedUST

namespace DirectedUST.Internal

/-- Theorem 1.7(4) (`paper.txt:L464-491`; ruling AUTO-8): almost surely
`X(k) - X(k-1) ≤ 1` for all `k ≤ 0`. -/
theorem thm_1_7_4 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    ∀ᵐ ω ∂walkLaw, ∀ k : ℤ, k ≤ 0 → X ω k - X ω (k - 1) ≤ 1 := by
  filter_upwards [hB, ae_busemann_left_increment] with ω h1 h2 k hk using h2 (X ω) h1 k hk

end DirectedUST.Internal
