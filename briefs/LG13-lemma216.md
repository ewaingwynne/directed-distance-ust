# Brief LG13: Lemma 2.19 packet LG13 — Lemma 2.16 (the trees `T^L`, `T^R` are spanning trees of the cut maps)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-22), the source `P/source/paper.txt` §2.5 (Lemma 2.16 and its proof, ~L1537-1600: `T^L` is
a subforest, no half edge, its vertices are those of the left set; connectivity: a branch from `x²` leaving `m^L` has a segment `S` outside `P` that is doubly oriented (not on `ba`), and `P[x, x'] ∪ S` is a simple
cycle all of whose darts are in `E_m`, clockwise by (H1) + the transfer lemma, contradicting Lemma 2.11; `T^R` from `T^L`; formulas in `P/source/arxiv-2609.22514v1/*.tex`), the carrier design `P/review/plans/carriers.md`
Q4 row 2.16, and the design `P/review/plans/L219-design.md` §3 row 216 (`lemma_2_16_left`: `T^L` spanning tree, α-closed without half edges, `treeReach`, `|T|/2 + 1 = V`; and the same for `T^R`), §5 row LG13, Appendix
A (verbatim statements). Landed (read-only; import): `P/DirectedUST/Internal/Lemma219/*.lean` (`Sep`: `sep_lr`, `vertex_corr_left/right`, `sig_glue`; `Sets`: `geodesicCutMaps_eq`, `leftDarts`, `rightDarts`,
`darts_cover/inter`, `*_alp_closed`, `half_mem_rightDarts_ofWalk`, `rightDarts_ba_subset_ofWalk`; `Vertex`; `Arc*`: `leftmostGeodesic_isGeo/_mem/_sector`; `CutLocality*`), `P/DirectedUST/Infrastructure/Mullin/
Geodesic/*.lean` (`restrict`, `orbit_sigOn`, `Transfer` (`isCW_transfer`, `FReach` API), `Lens*` (`left_of_P_not_R`, `right_of_P_in_R_all`, `hext_left/right`, `freach_P_all`, `PSimple`), `EulerAdd`, `Classes`),
`P/DirectedUST/Infrastructure/Mullin/{Orientation,Generic}/*.lean` (`IsSimpleCycle`, `IsCW`, `no_cw_cycle`, `isCW_of_left_face_ext`, `Tree` (`treeGraph_isTree`, `treeReach_iff`, `TConn`), `Laws`). Do not spawn
subagents.

## Goal (bounded, ≈1.6k lines)

New file `P/DirectedUST/Internal/Lemma219/Lemma216.lean` (+ split; namespace `DirectedUST.Internal`): `lemma_2_16_left` and `lemma_2_16_right` (Appendix A statements: the tree darts of `m^L` (resp. `m^R`, whose
tree is `inT ∨ edge ∈ P`) are α-closed, contain no half edge, every dart is tree-reachable from `c1` of the cut map (`treeReach`), and `|T|/2 + 1 = #vertices`), stated on the frozen `leftGeodesicMap w` /
`rightGeodesicMap w` (via `geodesicCutMaps_eq`) for `w ∈ A_{ℓ,r}` with `P ≠ []`. Also export the connectivity `RConn` of the two cut maps (LG5's `isMullin_euler_of_add` needs it). Check the claims on all `A`-walks ≤ 7
first.

Statements of the design are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight: 13 GB).

## Ownership and rules

New files only under `P/DirectedUST/Internal/Lemma219/` (`Lemma216*.lean`; ≤ 1500 lines each). Another worker is concurrently writing `P/DirectedUST/Internal/Section4/StageBoundary*.lean`; do not touch them. Hard rules:
`P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/LG13/`; copy a file
into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what
is sorry-free and report the exact obstruction.

## Handoff

Evaluation results; files; main statements (verbatim); deviations; build/axiom/gate outputs; what LG14 can now consume.
