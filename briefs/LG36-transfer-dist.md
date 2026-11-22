# Brief LG36: Lemma 2.19 packets LG3 (transfer lemma TR, restricted orientations) and LG6 (frozen distance ⇄ `IsGeo12`, geodesic arrows)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-22), the source `P/source/paper.txt` §2.5–2.6 (Defs 2.14, 2.15,
Lemma 2.16, Lemma 2.19; ~L1440-1704), and the design `P/review/plans/L219-design.md` §2 (five ideas), §3 rows TR, ORI (the `restrict_orient_left/right` part), A0, §5 rows LG3, LG6, and
Appendix A (verbatim elaborated statements: `isCW_transfer` with its hypothesis `hext` = (H1), the `FReach` API, `restrict_orient_left`, `restrict_orient_right`; `dist ⇄ IsGeo12`,
`geodesicArrows`, layers). Landed (read-only; import): `P/DirectedUST/Infrastructure/Mullin/Geodesic/{Restrict,Classes}.lean` (`restrict`, `sigOn`, `restrict_closed`,
`phi_restrict_fan`, `phi_restrict_freach`, `IsGeo12`, `DirPath`, `IsPath12`, `ccwArc`; audited faithful, `P/review/audits/AU-LG2-classes.md`),
`P/DirectedUST/Infrastructure/Mullin/Orientation/*.lean` (`IsSimpleCycle`, `FReach`, `LHat`, `RHat`, `IsCW`, `jordan_*`, `no_cw_cycle`, `isCW_of_left_face_ext`, `IsOrientationL212`,
`orient_unique`), `P/DirectedUST/Infrastructure/Mullin/Generic/*.lean`. Frozen (read-only): `P/DirectedUST/Frozen/{MullinMap,Geodesic}/*.lean` (`MullinVertex.dist`, the frozen quiver,
`GeodesicArrows`). DLQG1 (import only): `DirectedDistances.DirectedPath.*` (`sdp`, `IsShortest`). Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): infrastructure below the draft anchor `lemma_2_19`.

## Goal (bounded, ≈2.0k lines; land in order)

1. **LG3** (`P/DirectedUST/Infrastructure/Mullin/Geodesic/{Transfer,Orient}.lean`, namespace `DirectedUST.Mullin`): the `FReach` API (`symm`, `trans`, monotonicity), **TR** `isCW_transfer`
   (a clockwise simple cycle of the restricted map is clockwise in the ambient map, under (H1)), and `restrict_orient_left`, `restrict_orient_right` in the generic form of Appendix A (the
   instances for the cut maps come in LG14/LG15).
2. **LG6** (`P/DirectedUST/Internal/Lemma219/Dist.lean`, namespace `DirectedUST.Internal`): the bridge between the frozen `MullinVertex.dist` / DLQG1 `sdp` on the frozen quiver and the list-level
   `IsGeo12` (lists of darts ↔ `Quiver.Path`), `geodesicArrows`, and the layer function `d(0, ·)` (AU-LG2 checked BFS on the frozen quiver = shortest `IsPath12` on all walks ≤ 6).

Statements of the design are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem;
`tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only (`Geodesic/{Transfer,Orient}.lean`, `Internal/Lemma219/Dist.lean`, + splits; ≤ 1500 lines each). Another worker is concurrently writing `P/DirectedUST/Infrastructure/Mullin/
Infinite/{TimeModel,DartSplit}.lean` and `P/DirectedUST/Internal/Section4/`; do not touch them. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED
anchors is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/LG36/`; copy a file into `DirectedUST/` only once it compiles with no
`sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free
and report the exact obstruction.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs.
