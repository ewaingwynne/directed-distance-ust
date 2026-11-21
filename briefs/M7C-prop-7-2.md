# Brief M7C: §7 packet P72b — Prop 7.2 step 4, `compEvent_of_goodEvent`, and the `prop_7_2` provider

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-10, AUTO-11, AUTO-20), the source
`P/source/paper.txt` §7 (Prop 7.2, step (4), (7.20); formulas in `P/source/arxiv-2609.22514v1/Universality.tex`), and the design `P/review/plans/SEC7-design.md`
§2.3 (row 4: `step4_dm_to_crt`), §2.4 (the wiring of `compEvent_of_goodEvent` and the assembly block, which compiled in the design probe), §5 row P72b. Target
(read-only): the frozen anchor `P/DirectedUST/Frozen/Anchors/Prop_7_2.lean` (`prop_7_2`) and `P/DirectedUST/Frozen/Probability/{CompEvent,GoodEvent,IsCouplingSeq,
KMTMoment}.lean`; the manifest entry `thm.prop_7_2.v1` registers `DirectedUST.Internal.prop_7_2` in `DirectedUST.Internal.Anchors.Prop_7_2` (a stub). Build on
(read-only; import): the **SEALED** anchor `DirectedUST.lemma_7_3`; `P/DirectedUST/Infrastructure/KMT/Planar.lean` (`exists_kmt_coupling`);
`P/DirectedUST/Infrastructure/Mated/*.lean` (`openEquiv`, `crtEquiv`, `sdpE_le_mul_of_adj` (needs `K ≠ 0`), `two_sided_of_stretch`, window lemmas,
`sdpE_crt_le_levelSet(')`, `cellInf`, `matedVertex_nonempty_hom_iff`, `sdpE_matedVertex_eq_open` (needs `n ≤ |xs|`)); `P/DirectedUST/Internal/Prop72/{LevelCore,Steps13}.lean`
(`step1_ims_to_dm(_mated)`, `step2_dm_to_ims(_mated)`, `step3_crt_to_dm(_mated)`, `p72_exists_cell`, `p72_exists_lower_nat`, `goodEvent_walk`, `goodEvent_osc`,
`finish_open`). Do not spawn subagents.

## Goal (bounded, ≈900 lines)

1. `step4_dm_to_crt` (`P/DirectedUST/Internal/Prop72/Step4.lean`): design §2.3 row 4 (Brownian level-set lemma at the real level `bl'(i₁) + 3cλ`; the `BddBelow`
   side condition from `GoodEvent` (2)).
2. `compEvent_of_goodEvent (hn : 3 ≤ n) (hc : 1 ≤ c) (h : GoodEvent n c z s bl br) : CompEvent n (c ^ 3) z s bl br` (`.../Prop72/Assembly.lean`): read the frozen
   `CompEvent` first and match its exact content; four applications of `sdpE_le_mul_of_adj` with the equivs, `two_sided_of_stretch`, steps 1–4 (via
   `sdpE_matedVertex_eq_open` for the mated-vertex form).
3. The provider `DirectedUST.Internal.prop_7_2` with the anchor's statement **verbatim** (stub `P/DirectedUST/Internal/Anchors/Prop_7_2.lean`; keep its docstring), by
   the design's assembly block (`exists_kmt_coupling`, `lemma_7_3`, `IsBigO.of_bound`, `measureReal_mono`). Seal probe in `P/.lake/probes/M7C/Seal.lean` (fresh name,
   `exact DirectedUST.Internal.prop_7_2`).

Statements of the design are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Internal.Anchors.Prop_7_2`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Internal.Anchors.Prop_7_2 DirectedUST.Internal.prop_7_2` (and every new public theorem); `tools/check.sh --quick`.

## Ownership and rules

You own the stub `P/DirectedUST/Internal/Anchors/Prop_7_2.lean` and new files under `P/DirectedUST/Internal/Prop72/` (≤ 1500 lines each). The provider must not
import any `DRAFT_SORRY` anchor or another provider (the sealed `lemma_7_3` is fine). Another worker is concurrently writing
`P/DirectedUST/Infrastructure/Mullin/Orientation/` and `P/DirectedUST/Internal/Thm17/`; do not touch them. Hard rules: `P/briefs/_hard_rules.md`, verbatim. **Draft
exclusively in `P/.lake/probes/M7C/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit any
other existing file; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`, the manifest. Stop condition: land what is sorry-free and report the exact
obstruction.

## Handoff

Files; the provider's statement (verbatim) and seal probe output; for each graph node of the closure of `prop:7.2`, the Lean declaration; deviations;
build/axiom/gate outputs.
