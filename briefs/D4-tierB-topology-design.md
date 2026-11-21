# Brief D4: design spike for Tier B — orientation topology (Lemmas 2.11–2.13), time pairs (Lemma 2.21), the §4 setup, and Thm 1.7 (3), (4)

You are a Sonnet design agent for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-4, AUTO-6, AUTO-7,
AUTO-12, AUTO-15, AUTO-17, AUTO-18), `P/STATUS.md` (what is landed and sealed: prop_2_7, lemma_2_10, prop_3_5, thm_1_5, lemma_7_3; the Mullin layers
`P/DirectedUST/Infrastructure/Mullin/{Generic,Procedure,Infinite}/*` — contour, dual tree, non-crossing `ntpair_nested`/`ntpair_no_half`/`tpair_nested`/
`tpair_no_ba`, faces, transport, surgery, `contour_ofWalk_append`, Lemma 3.2 `CutInv`/`arr_ends`, `arr_prefix_mono`, `arr_restrict_critical`), the M1 carrier
design `P/review/plans/carriers.md` Q3, Q4 (per-lemma routes for 2.11, 2.12, 2.13 without the Jordan curve theorem; the combinatorial Jordan lemma (J);
the interface lemma (S)), Q5, Q7, and the infinite-maps design `P/review/plans/INF-design.md` §2.7 and Appendix C (Tier B statements: `tpair`, `InWindow`,
`lemma_2_21`, `lemma_2_13`, …, verbatim elaborated). Source: `P/source/paper.txt` §2.3–2.5 (L1216-1600: Lemmas 2.11–2.13, 2.16, Def 2.14), §2.7 (Lemma 2.21),
§4 setup and Thm 1.7 (3), (4) proofs (L2274-2420 and the proofs of 1.7(3), (4)); formulas in `P/source/arxiv-2609.22514v1/*.tex`. Frozen anchors (read-only):
`P/DirectedUST/Frozen/Anchors/{Thm_1_7_3,Thm_1_7_4}.lean` and their definitions. The published graph `P/DEPGRAPH.md` (read-only): closures of `thm:1.7.3`,
`thm:1.7.4` (remaining nodes: `lem:2.11*`, `lem:2.12*`, `lem:2.13*`, `def:time-pair*`, `def:fui-mullin-map#topological-lemmas`,
`sec4#boundary-arcs-directed`, `sec4#fuist-vs-fui-mullin-map`, `thm:1.7.3#*`, `thm:1.7.4#proof`) and, for what else Tier B must export, of `lem:2.19`,
`thm:1.7.1`, `thm:1.7.2`. Python oracles `P/tools/ref/*.py`. Do not spawn subagents.

## Goal

A design document `P/review/plans/TOPO-design.md` fixing, before any code:

1. **Planar topology on the frozen carriers.** Using what is landed (faces, dual tree, non-crossing of the contour), the exact Lean statements and proof
   routes of: the combinatorial Jordan lemma (J) if still needed (or a route that avoids it via the dual tree / contour crossing parity — carriers Q4
   mentions both); Lemma 2.11 (no clockwise directed simple cycle; first-crossing argument); Lemma 2.12 (orientation characterized by (1)–(4); ccw arc
   directed); time pairs and Lemma 2.21; the interface lemma (S) and Lemma 2.13; and their infinite-map versions (`def:fui-mullin-map#topological-lemmas`).
   State what "clockwise" means on the frozen data (`MData`, faces), with a faithfulness check by evaluation (as C0/D3 did; report any defect of a frozen
   definition precisely — that needs an author ruling).
2. **Thm 1.7 (3), (4)**: lemma chain from the above + the landed Thm 1.5 core (`busemannFn`, `isBusemann_busemannFn`, `sdp_stage_eq`) to the frozen
   statements (AUTO-8 shape: for every measurable a.s.-Busemann `X`), elaborated in probes (`sorry` only in probes).
3. **Packet plan** (S < 500, M < 3000) with dependencies, owned files (`P/DirectedUST/Infrastructure/Mullin/Orientation/…`, `P/DirectedUST/Internal/Thm17/…`),
   two-worker parallelism, risks (riskiest first), and the exports Lemma 2.19 (cut maps, Lemma 2.16) and Thm 1.7 (1), (2) (§4: Def 4.1, Lemmas 4.2–4.7,
   Prop 4.4) will need. Size estimates; compare with `carriers.md` Q4 and `INF-design.md` Tier B (~10k).

## Method

Elaborate every proposed statement in transient module probes under `P/.lake/probes/D4/` (`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" &&
lake env lean .lake/probes/D4/X.lean`; `sorry` only in these untracked probes; delete the directory at the end). Check `df -h ~` before building anything.

## Ownership and rules

Create only `P/review/plans/TOPO-design.md` and transient files in `P/.lake/probes/D4/`. Hard rules: `P/briefs/_hard_rules.md`, verbatim. Do not touch
`P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/` (another worker is writing `P/DirectedUST/Internal/Lemma218/` and two provider stubs).

## Handoff

Path; 15-line summary (frozen-definition findings — especially any defect —, the topology route, Thm 1.7 (3)/(4) chain, packet plan with sizes, biggest
risks); open questions.
