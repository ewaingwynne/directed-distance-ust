/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Internal.Prop35.Infinite

/-!
# Provider for `DirectedUST.prop_3_5`

Implementation module for the frozen anchor `DirectedUST/Frozen/Anchors/Prop_3_5.lean`.
Quarantined while that anchor is `DRAFT_SORRY`: only the anchor itself may import it.

Proof (the ballot route of `ERRATA.md` AUTO-5, with the renewal step done at deterministic times):
`P[n ∈ S] ≥ 1/(n+2)` (`DirectedUST.Internal.Prop35.one_le_walkLaw_sufLE`), the renewal identity at
the first simultaneous running minimum time, hence `P[T₁ < ∞] = 1`
(`DirectedUST.Internal.Prop35.ae_exists_srm`), and then `#S = ∞` by shift invariance
(`DirectedUST.Internal.Prop35.ae_srm_infinite`).
-/

public section

open MeasureTheory DirectedUST

namespace DirectedUST.Internal

theorem prop_3_5 : ∀ᵐ ω ∂walkLaw, (simultaneousRunningMinTimes ω).Infinite :=
  Prop35.ae_srm_infinite

end DirectedUST.Internal
