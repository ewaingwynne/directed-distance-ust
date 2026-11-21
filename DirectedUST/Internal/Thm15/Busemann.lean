/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import DirectedUST.Internal.Thm15.Core
public import DirectedUST.Infrastructure.Mullin.Infinite.Monotone
public import DirectedUST.Infrastructure.Mullin.Infinite.MonotoneCritical

/-!
# Unconditional Busemann results for Theorem 1.5 (brief TH15)

Discharges the orientation-stability hypotheses `hmono`, `hrestr` of `Thm15/Core.lean` with
`arr_prefix_mono` and `arr_restrict_critical`:

* `sdp_stage_eq`: at a critical stage the finite and infinite directed distances agree;
* `isBusemann_busemannFn`: the measurable version `busemannFn Z` is a Busemann function.
-/

@[expose] public section

open DirectedUST DirectedUST.Mullin

namespace DirectedUST.Internal

/-- Stage distance equals infinite distance at a critical stage. -/
theorem sdp_stage_eq (Z : ℕ → Step) {n : ℕ} (hn : IsCriticalAt (prefixList Z n))
    (a b : MullinVertex (prefixList Z n)) :
    DirectedDistances.sdp (stageEmb Z n a) (stageEmb Z n b) = DirectedDistances.sdp a b :=
  sdp_stage_eq_of_mono Z hn (fun h _ _ hab => arr_prefix_mono Z h hab)
    (fun hnN hab ha hb hne => arr_restrict_critical Z hn hnN hab ha hb hne) a b

/-- `busemannFn` is a Busemann function. -/
theorem isBusemann_busemannFn (Z : ℕ → Step)
    (hS : (simultaneousRunningMinTimes Z).Infinite) (hx : ∀ k, (xVertex Z k).isSome) :
    IsBusemann Z (busemannFn Z) :=
  isBusemann_busemannFn_of_mono Z hS hx (fun h _ _ hab => arr_prefix_mono Z h hab)
    (fun hn hnN hab ha hb hne => arr_restrict_critical Z hn hnN hab ha hb hne)

end DirectedUST.Internal
