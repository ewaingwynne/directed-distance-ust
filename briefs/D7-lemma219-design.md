# Brief D7: design spike for the Lemma 2.19 / Lemma 2.16 provider (geodesic cut maps, the bijection Φ, size additivity, conditional independence)

You are a Sonnet design agent for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-1 route (b), AUTO-3, AUTO-12 leftmost geodesic
literal, AUTO-15, AUTO-17 (iv) transport for cut maps, AUTO-19, AUTO-21 (iv)), `P/STATUS.md` (sealed: `prop_2_7`, `lemma_2_10`, `lemma_2_18(_restricted)`, …; landed generic
Mullin layer — contour, dual tree, non-crossing, reconstruction `iso_of_encodingWalk_eq`, transport `Transport`; orientation layer — Jordan, Lemma 2.11 `no_cw_cycle`, Lemma 2.12
`orient_unique`, interface lemma; all generic over `m : MData D` with `h : m.IsMullin`), the M1 carrier design `P/review/plans/carriers.md` Q4 (left/right sets, corrected D1A-2),
Q5 (geodesics), §4 (Lemma 2.19 on encoding walks), the topology design `P/review/plans/TOPO-design.md` §5.1 (exports to Lemma 2.19; the transfer lemma TR), the §4–§5 design
`P/review/plans/SEC45-design.md` (packet CM `cut_locality` and STG need from this provider: the separation of left/right vertex classes (SEP-LR) and the vertex correspondence), and
the source `P/source/paper.txt` §2.5–2.6 (Defs 2.14, 2.15, Lemma 2.16, Def 2.17, Lemma 2.19 with (2.25) and its proof, ~L1440-1700; formulas in `P/source/arxiv-2609.22514v1/*.tex`).
Frozen (read-only): the anchor `P/DirectedUST/Frozen/Anchors/Lemma_2_19.lean` and its definitions `P/DirectedUST/Frozen/Geodesic/*.lean` (`leftmostGeodesic`, `leftmostBoundaryArcWith`,
`geodesicCutMaps`, `leftGeodesicMap`, `rightGeodesicMap`, `leftRestrictedOrient`, `rightRestrictedOrient`, `GeodesicArrows`, …), `P/DirectedUST/Frozen/Triangulation/*`
(`floodFaces`, `firstIn`, `sigOn`, `lowerVertices`, `upperVertices`), `P/DirectedUST/Frozen/Boltzmann/*`. Published graph `P/DEPGRAPH.md` (read-only): closure of `lem:2.19`
(61 nodes) and of `lem:2.16`. Python oracle `P/tools/ref/geodesic.py` (D1A checked 9 109 Φ-instances). Do not spawn subagents.

## Goal

A design document `P/review/plans/L219-design.md` fixing, before any code:

1. **Frozen-definition reconnaissance** for the geodesic side: what each frozen definition computes (flood windows, `firstIn`, the restricted rotations, the literal leftmost geodesic),
   the adequacy lemma each forces first, and **evaluation on all walks of length ≤ 7** (and random longer ones) that each behaves as the paper's object — in particular that
   `leftGeodesicMap w` / `rightGeodesicMap w` are intrinsic Mullin maps (`IsMullin`) whose orientations are the restricted ones (conjunct 1 of the anchor), that the cut/glue bijection Φ
   with (2.25) holds, and the conditional-independence identity (conjunct 2) numerically. Report any defect precisely with a counterexample (needs an author ruling — must be found now).
2. **Lemma chain** for `lemma_2_19` (both conjuncts): Lemma 2.16 (spanning trees in the left and right sets), `IsMullin` of the two cut maps (reuse the generic Mullin layer: the cut maps
   are `MData` over a sub-dart-type; which conjuncts of `IsMullin` need a new argument), orientation = restricted orientation (via `orient_unique` / Lemma 2.12 on the cut map, or
   directly), the bijection Φ between `{w ∈ A_{ℓ,r} : |leftmost geodesic| = s}` and pairs of encoding walks, size additivity (2.25), and the product formula for the Boltzmann law;
   exact Lean statements elaborated in probes (`sorry` only in probes), mapped to graph nodes. Also the exports CM needs (SEP-LR, vertex correspondence) and the transfer lemma TR
   (a clockwise cycle in a cut map is clockwise in the full map).
3. **Packet plan** (S < 500, M < 3000) with dependencies, owned files (`P/DirectedUST/Infrastructure/Mullin/Geodesic/…`, `P/DirectedUST/Internal/Lemma219/…`), two-worker parallelism,
   risks (riskiest first), size estimates (carriers.md estimated 6–9k for Glue/Phi).

## Method

Elaborate every proposed statement in transient module probes under `P/.lake/probes/D7/` (`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/D7/X.lean`;
`sorry` only in these untracked probes; delete the directory at the end). Check `df -h ~` before building anything.

## Ownership and rules

Create only `P/review/plans/L219-design.md` and transient files in `P/.lake/probes/D7/`. Hard rules: `P/briefs/_hard_rules.md`, verbatim. Do not touch `P/graph/`, `P/DEPGRAPH*.md`,
`P/DirectedUST/` (another worker is writing `P/DirectedUST/Infrastructure/Mullin/Orientation/`).

## Handoff

Path; 15-line summary (frozen-definition findings — especially any defect —, lemma chain, packet plan with sizes, biggest risks); open questions.
