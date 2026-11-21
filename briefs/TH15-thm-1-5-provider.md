# Brief TH15: provider of the frozen anchor `thm_1_5` (INF-A8 assembly)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-8, AUTO-18), the design
`P/review/plans/INF-design.md` §2.1 and Appendix A (the assembly `thm_1_5_assembled`, ~line 320, already closed in a probe from sorried ingredients).
Target: the frozen anchor (read-only) `P/DirectedUST/Frozen/Anchors/Thm_1_5.lean`, `theorem DirectedUST.thm_1_5`; the manifest entry `thm.thm_1_5.v1`
registers the implementation `DirectedUST.Internal.thm_1_5` in `DirectedUST.Internal.Anchors.Thm_1_5` (a stub now). All ingredients are landed (read-only;
import): the **SEALED** anchor `DirectedUST.prop_3_5`; `P/DirectedUST/Internal/Thm15/{Hit,Measurable,Core}.lean` (`ae_xVertex_isSome`,
`exists_isBusemann`, `isBusemann_unique`, `busemannFn`, `measurable_busemannFn`, `isBusemann_busemannFn_of_mono` with hypotheses `hmono`, `hrestr`);
`P/DirectedUST/Infrastructure/Mullin/Infinite/{Monotone,MonotoneCritical}.lean` (`arr_prefix_mono`, `arr_restrict_critical`, which discharge `hmono`,
`hrestr`). Do not spawn subagents.

## Goal (bounded, ≈150 lines)

1. `isBusemann_busemannFn (Z) (hS : (simultaneousRunningMinTimes Z).Infinite) (hx : ∀ k, (xVertex Z k).isSome) : IsBusemann Z (busemannFn Z)`
   (unconditional), from `isBusemann_busemannFn_of_mono` with `arr_prefix_mono Z` and `arr_restrict_critical Z` (file
   `P/DirectedUST/Internal/Thm15/Busemann.lean`). Likewise the unconditional `sdp_stage_eq` from `sdp_stage_eq_of_mono` (later results consume it).
2. The provider `DirectedUST.Internal.thm_1_5` with the anchor's statement **verbatim**, in the stub `P/DirectedUST/Internal/Anchors/Thm_1_5.lean` (keep its
   module docstring), following the Appendix A assembly. Seal probe in `P/.lake/probes/TH15/Seal.lean`: restate the anchor's statement under a fresh name,
   prove it by `exact DirectedUST.Internal.thm_1_5`.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Internal.Anchors.Thm_1_5`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Internal.Anchors.Thm_1_5 DirectedUST.Internal.thm_1_5` (and the new public theorems);
`tools/check.sh --quick`.

## Ownership and rules

You own `P/DirectedUST/Internal/Anchors/Thm_1_5.lean` and the new file `P/DirectedUST/Internal/Thm15/Busemann.lean`. The provider must not import any
`DRAFT_SORRY` anchor or another provider (the sealed `prop_3_5` anchor is fine). Another worker is concurrently writing `P/DirectedUST/Internal/Lemma210/`
and `P/DirectedUST/Internal/Anchors/Lemma_2_10.lean`; do not touch them. Hard rules: `P/briefs/_hard_rules.md`, verbatim. **Draft exclusively in
`P/.lake/probes/TH15/`; copy into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit any other
existing file; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`, the manifest. Stop condition: report the exact obstruction.

## Handoff

Files; the provider's statement (verbatim) and the seal probe output; for each graph node in the closure of `thm:1.5`, the Lean declaration that proves
it (one line each); build/axiom/gate outputs.
