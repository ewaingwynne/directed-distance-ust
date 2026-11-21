/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Internal.Thm17.RChain
public import DirectedUST.Frozen.Walk.Step
public import DirectedUST.Frozen.Walk.InstMeasurableSpaceStep
public import DirectedUST.Frozen.Probability.WalkLaw
public import DirectedUST.Frozen.Future.IsBusemann

/-!
# Provider for `DirectedUST.thm_1_7_3`

Implementation module for the frozen anchor `DirectedUST/Frozen/Anchors/Thm_1_7_3.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

The proof is the a.s. deterministic bound `X 1 - X 0 ≥ -(N - 1)` of `Thm17/RChain.lean`
(`exists_path_x0_x1` plus `busemann_path_bound`) fed into the geometric tail of `N` of
`Thm17/GeomTail.lean` (`exp_tail_of_pathBound`); the measurability hypothesis `hX` is not used.
-/

public section

open MeasureTheory DirectedUST

namespace DirectedUST.Internal

/-- Theorem 1.7(3) (`paper.txt:L464-491`; ruling AUTO-8): there is `c₁ > 0` with
`P[X(1) - X(0) ≤ -x] ≤ exp(-c₁ x)` for all `x ≥ 0`. -/
theorem thm_1_7_3 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x → walkLaw.real {ω | ((X ω 1 - X ω 0 : ℤ) : ℝ) ≤ -x} ≤ Real.exp (-(c * x)) :=
  exp_tail_of_pathBound X (by
    filter_upwards [hB, ae_busemann_right_increment] with ω h1 h2 using h2 (X ω) h1)

end DirectedUST.Internal
