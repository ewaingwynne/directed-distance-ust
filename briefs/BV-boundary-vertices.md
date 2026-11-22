# Brief BV: boundary-vertex dictionary — the stage vertices `xStage w (−i)`, `xStage w j` are the boundary vertices of the Mullin map of `w`

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-21, AUTO-22), the CM handoff summary in `P/STATUS.md` (obstruction (3): there is no lemma
saying that the stage vertex `xStage w (−i)` — the `u` of the prefix triangulation at `lHit w i` — is a vertex of `ba`, nor that `xStage w j` is a vertex of the counterclockwise/right boundary arc, in `w` and in the
cut-map encoding walks), and the definitions in `P/DirectedUST/Internal/Section4/CondExp.lean` (`lHit`, `rHit`, `xStage`, `dStage`). Source: `P/source/paper.txt` §2.2 (Lemma 2.8 boundary lengths), §2.6 (the vertices
`x_{−i}`, `x_j` of a Boltzmann map in Lemma 2.19's proof; formulas in `P/source/arxiv-2609.22514v1/*.tex`). Landed (read-only; import): `P/DirectedUST/Infrastructure/Mullin/Procedure/*.lean` (`lemma_2_3`, the
stack invariants `ofWalk_lst_inv`, `ofWalk_rst_inv`, `ofWalk_baSeg` = `lst.reverse.map inl`, `ofWalk_halves`, `ofWalk_faceInv`, surgery lemmas), `P/DirectedUST/Infrastructure/Mullin/Orientation/{IncreasingDict,
IncreasingGeneral,Increasing,TimePairs}.lean` (`lowerRight_recordLowR`, `upperVertices_timeTarget`, `uAt`, `RecordLow`, `RecordLowR`, `ofWalk_rstInv`, `ofWalk_redInv`), `P/DirectedUST/Infrastructure/Mullin/Infinite/
{Prefix,CutVertex,CutPaths}.lean` (`xVertex_neg_eq_uVert`, `vred_prefix_mono`, `u_eq_of_lmin`), `P/DirectedUST/Internal/Prop71/{Vertex,Level}.lean` (`uIdx`, `u_eq_level`), `P/DirectedUST/Internal/Section4/IncrStage.lean`
(`xVertex_stage_left/right` — matching `xVertex` with `xStage`; reuse its discrete intermediate-value lemma), `P/DirectedUST/Internal/Lemma219/*.lean` (`leftmostGeodesic_*`, `geodesicCutMaps_eq`). Frozen (read-only):
`P/DirectedUST/Frozen/{Triangulation,MullinMap,Boltzmann}/*.lean` (`tailM`, `headM`, `lowerLeft`, `upperRight`, `lst`, `rst`, `IsA`). Do not spawn subagents.

## Goal (bounded, ≈1–1.5k lines)

New file(s) `P/DirectedUST/Internal/Section4/StageBoundary*.lean` (namespace `DirectedUST.Internal`). For `w` with `IsA ℓ r w` (and more generally any `w` where it holds — evaluate first):
1. **Left:** for `i ≤ ℓ`, `xStage w (−i)` is the tail (`tailM`) of the appropriate dart of `ba = baSeg` (yellow arc from `x¹`), with the explicit index (`i`-th vertex from `x¹`, or from the other end — determine by
   `#eval`), and these are pairwise distinct.
2. **Right:** for `j ≤ r`, `xStage w j` is the `j`-th vertex of the right boundary (the purple arc / `lowerRight` half-edge tails / ccw arc — determine which frozen object by `#eval`), with explicit index.
3. A form usable for the cut maps: the same statements for an arbitrary walk `v` in `A_{ℓ',r'}` (so that, once LG14 proves `m^L`, `m^R` are Mullin and LG15 gives their orientations, applying this to
   `v = (leftGeodesicMap w).encodingWalk` identifies the stage vertices of the cut-map walks with the boundary vertices of `m^L`, `m^R`).

Check every claim by `#eval` on all `A`-walks of length ≤ 7 first; report the exact indexing found.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight: 13 GB).

## Ownership and rules

New files only under `P/DirectedUST/Internal/Section4/` (`StageBoundary*.lean`; ≤ 1500 lines each). Another worker is concurrently writing `P/DirectedUST/Infrastructure/Mullin/Geodesic/EulerAdd.lean`,
`P/DirectedUST/Infrastructure/Mullin/Generic/EulerConn.lean` and `P/DirectedUST/Internal/Lemma219/CutSplit.lean`; do not touch them. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files
and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/BV/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the
probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Evaluation results (exact indexing); files; main statements (verbatim); deviations; build/axiom/gate outputs.
