# Brief IA5: infinite maps, packet INF-A4 (orientation monotonicity across prefixes; `arr_prefix_mono`; the AUTO-4 window)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-4 window rule: `c ≤ a` for
red and `c < a` for black darts; AUTO-18), the source `P/source/paper.txt` §2.3 (Def 2.9 orientation, time pairs) and §2.7 (the maps `m_{a,b}`,
`E_{a,b}`, L1817-1961; formulas in `P/source/arxiv-2609.22514v1/*.tex`), the carrier design `P/review/plans/carriers.md` Q3(b) (window rule), and the
design `P/review/plans/INF-design.md` §1, §2.1 (row `sdp_stage_eq`), §3 row INF-A4, and Appendix A (`orientation_prefix_mono`,
`tailM_prefix_stable`, `headM_prefix_stable`, `arr_prefix_mono`, verbatim, ~line 225). Frozen (read-only; import):
`P/DirectedUST/Frozen/MullinMap/{Orientation,MData_orient,MData_contour,…}.lean`, `P/DirectedUST/Frozen/Triangulation/*.lean`,
`P/DirectedUST/Frozen/Future/*.lean`. Landed (read-only; import): `P/DirectedUST/Infrastructure/Mullin/Procedure/*.lean` — in particular
`Contour.lean` (`contour_ofWalk_append`: `contour m_{j+1} = contour m_j ++ [contourDart s x]`), `EncodingWalk.lean`, the surgery lemmas
(`AppendOnly`, `pushL/pushR/popL/popR_toData`: old darts keep their `alp`, `tree`; `sig` changes only at the redirected preimage of `c2`),
`SurgeryDict.lean` (`ofWalk_baSeg`) — and `P/DirectedUST/Infrastructure/Mullin/Infinite/{Prefix,CutVertex}.lean` (`Arr`, `nonempty_hom_iff`,
`vred_prefix_mono`). Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): Tier A of Thm 1.5 (discharges the hypothesis of the conditional helpers `sdp_stage_eq_of_mono`,
`isBusemann_busemannFn_of_mono` being written in `P/DirectedUST/Internal/Thm15/Core*.lean`), below the draft anchor `thm_1_5`.

## Goal (bounded, ≈900 lines)

New file(s) `P/DirectedUST/Infrastructure/Mullin/Infinite/Monotone.lean` (+ splits; namespace `DirectedUST.Mullin`):
1. `orientation_prefix_mono`, `tailM_prefix_stable`, `headM_prefix_stable`, `arr_prefix_mono` (Appendix A statements). Route: the orientation
   (Def 2.9) is read off positions in the contour; by `contour_ofWalk_append` the contour of a longer prefix extends the shorter one, the labels of old
   positions are stable (`EncodingWalk.lean`), and `ba` changes only at the active end (`ofWalk_baSeg`) — so an oriented dart stays oriented, and its
   tail/head (computed from `sig`/`alp` of old darts, unchanged by the surgery lemmas) are stable. Check the exact frozen definition of
   `orientation` first and test the claims by `#eval` on small walks.
2. If it follows with modest work: `E_{c,d} ⊆ E_{0,d}` in the AUTO-4 window form (the orientation of the window map `m_{c,d}` vs that of `m_{0,d}`),
   which §4 and Tier B need — check whether a frozen definition of the window orientation exists; if not, leave it and say so.

Statements of Appendix A are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.Mullin.Infinite.Monotone`;
`python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only under `P/DirectedUST/Infrastructure/Mullin/Infinite/` (≤ 1500 lines each). Another worker is concurrently writing
`P/DirectedUST/Internal/Thm15/`; do not touch it. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors
is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/IA5/`; copy a file into `DirectedUST/`
only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`,
`P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction for the rest.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs.
