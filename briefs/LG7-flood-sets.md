# Brief LG7: Lemma 2.19 packet LG7 (adequacy of `floodFaces`, the dart sets `DL`/`DR`, the bridge `geodesicCutMaps_eq`) and the frozen vertex correspondence

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-22), the source `P/source/paper.txt` §2.5 (Def 2.15 left/right sets,
~L1500-1540), the carrier design `P/review/plans/carriers.md` Q4 (the corrected left/right sets D1A-2), and the design `P/review/plans/L219-design.md` §1.1 (rows `floodFaces`, `firstIn`,
`geodesicCutMaps`), §3 rows B1, T1, T2, §5 row LG7, and Appendix A (verbatim: `geodesicCutMaps_eq`, `leftDarts`, `rightDarts`, `floodFaces_iff` with `DualReach`, `darts_cover`, `darts_inter`,
closure under `α̂`, half edges ∈ `DR`). Frozen (read-only; import): `P/DirectedUST/Frozen/{Geodesic,Triangulation,MullinMap}/*.lean` (`floodFaces`, `faceId`, `geodesicCutMaps`, `firstIn`,
`sigOn`, `leftGeodesicMap`, `rightGeodesicMap`, `leftmostGeodesic`, `MullinTriangulation.toData`). Landed (read-only; import): `P/DirectedUST/Infrastructure/Mullin/Geodesic/*.lean` (`restrict`,
`sigOn_toData`, `firstOn_toData`, `RFaces`, `leftDartSet`, `rightDartSet`, `left_of_P_not_R`, `right_of_P_in_R_all`, `PSimple`), `P/DirectedUST/Internal/Lemma219/Dist.lean`
(`isGeo12_iff_dist` — it takes the vertex correspondence `hτ` as a hypothesis), `P/DirectedUST/Infrastructure/Mullin/{Generic,Procedure,Orientation}/*.lean` (faces, `fc`, `phi_spec`,
`WF` lookups, `blue_tri_spec`, `nextFrom_cases`). Do not spawn subagents.

## Goal (bounded, ≈1.2k lines)

New files `P/DirectedUST/Internal/Lemma219/{Flood,Sets}.lean` (namespace `DirectedUST.Internal`):
1. **Vertex correspondence** for frozen maps: `SameVtx (ofWalk xs).toData x y ↔ tailM x = tailM y` on `mdarts` (for `xs ≠ []`; AU-LG2 checked it on all walks ≤ 6), then the unconditional
   `isGeo12_iff_dist`.
2. **T1** `floodFaces_iff`: the frozen flood (fuel `|mdarts| + 2` rounds) computes exactly the dual reachability `DualReach` / `RFaces` (monotone saturating iteration; number of faces ≤ darts).
3. **T2** `darts_cover`, `darts_inter` (`DL ∪ DR = dom`, `DL ∩ DR` = darts of `P`'s edges), closure of `DL`, `DR` under `α̂`, half edges in `DR`; `DR` excludes `ba ∖ P` (the `hbaS`
   hypothesis of `restrict_orient_right`).
4. **B1** `geodesicCutMaps_eq`: the frozen cut maps are `restrict (toData) DL …` / `restrict (toData) DR …` with the right marks (the design's probe left one goal of this unclosed; diagnose it).

Statements of the design are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form). Check each by `#eval` on small walks first.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem;
`tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only under `P/DirectedUST/Internal/Lemma219/` (≤ 1500 lines each). Another worker is concurrently writing `P/DirectedUST/Internal/Section4/{Stages,Additivity,Tail}.lean`; do not touch
them. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft
exclusively in `P/.lake/probes/LG7/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch
`P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what LG8 and LG12 can now consume.
