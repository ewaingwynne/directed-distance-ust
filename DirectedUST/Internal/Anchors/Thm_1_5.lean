/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Frozen.Anchors.Prop_3_5
public import DirectedUST.Frozen.Future.IsBusemann
public import DirectedUST.Frozen.Probability.WalkLaw
public import DirectedUST.Internal.Thm15.Hit
public import DirectedUST.Internal.Thm15.Busemann

/-!
# Provider for `DirectedUST.thm_1_5`

Implementation module for the frozen anchor `DirectedUST/Frozen/Anchors/Thm_1_5.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

Assembly (design `INF-design.md` Appendix A): almost surely `prop_3_5` gives infinitely many
simultaneous running-minimum times and `ae_xVertex_isSome` gives all `x_k`; existence and uniqueness
of the Busemann function are `exists_isBusemann`, `isBusemann_unique`, and the measurable version is
`busemannFn`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open DirectedUST

namespace DirectedUST.Internal

/-- Theorem 1.5 (`paper.txt:L436-445`; ruling AUTO-8): almost surely there is a unique `X : ℤ → ℤ` satisfying the
Busemann predicate `IsBusemann`, and there is a measurable version `ω ↦ X ω` of it. -/
theorem thm_1_5 :
    (∀ᵐ ω ∂walkLaw, ∃! X : ℤ → ℤ, IsBusemann ω X) ∧
    ∃ X : (ℕ → Step) → ℤ → ℤ, Measurable X ∧ ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω) := by
  have h1 := DirectedUST.prop_3_5
  have h2 := ae_xVertex_isSome
  refine ⟨?_, busemannFn, measurable_busemannFn, ?_⟩
  · filter_upwards [h1, h2] with ω hS hx
    obtain ⟨X, hX⟩ := exists_isBusemann ω hS hx
    exact ⟨X, hX, fun Y hY => isBusemann_unique ω hS hx hY hX⟩
  · filter_upwards [h1, h2] with ω hS hx
    exact isBusemann_busemannFn ω hS hx

end DirectedUST.Internal

end

end
