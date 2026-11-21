# Brief D3: design spike for the infinite maps (§2.4–2.7) and §3 up to Thm 1.5 (Busemann function) on the frozen carriers

You are a Sonnet design agent for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (R1, AUTO-4 window
rule, AUTO-6, AUTO-8, AUTO-12, AUTO-15, AUTO-16, AUTO-17, E1), the M1 carrier design `P/review/plans/carriers.md` Q3 (orientation, time pairs,
window rule), Q4 (planar topology without Jordan: Lemmas 2.11, 2.12, 2.13, 2.16, 3.2, 3.11, 4.2 per-lemma routes), Q5 (geodesics), Q7 (infinite
maps), the combinatorial design `P/review/plans/COMB-design.md` (what the Prop 2.7 packets deliver), and `P/STATUS.md` (what is landed: the generic
Mullin layer `P/DirectedUST/Infrastructure/Mullin/Generic/*` — contour, dual tree, non-crossing, reconstruction, transport —, the procedure layer
`.../Mullin/Procedure/*` — `WF`, Lemma 2.3, surgery in progress —, Lemma 3.4 `P/DirectedUST/Internal/Section3/Lemma34.lean`, Prop 3.5 sealed).
Source: `P/source/paper.txt` §2.4–2.7 (L1216-1961) and §3 (L1962-2273); formulas in `P/source/arxiv-2609.22514v1/*.tex`. Frozen anchor (read-only):
`P/DirectedUST/Frozen/Anchors/Thm_1_5.lean` and its definitions `P/DirectedUST/Frozen/Future/*.lean` (`FutureVertex`, `xVertex`, `hitTimeL/R`,
`IsBusemann`, the quiver instance), `P/DirectedUST/Frozen/Geodesic/*.lean`, `P/DirectedUST/Frozen/MullinMap/{Orientation,MullinVertex*}.lean`; the
published graph `P/DEPGRAPH.md` (closure of `thm:1.5`, 84 nodes, and of `lem:2.19`, `thm:1.7.*` for what §3 must export). Do not spawn subagents.

Why now: after Prop 2.7 (in progress), almost every remaining root goes through the infinite map `m_{0,∞}` built from prefixes, its orientation,
directed geodesics and the Busemann function (Thm 1.5); Thms 1.6–1.8, 6.x, 1.10, 1.12 all consume it.

## Goal

A design document `P/review/plans/INF-design.md` fixing, before any code:

1. **Frozen-definition reconnaissance** for the infinite side: how `FutureVertex`, its quiver (arrows of `m_{0,∞}`), `xVertex`, `hitTimeL/R`,
   `DirectedDistances.sdp` (DLQG1's shortest directed path length on a quiver) and the geodesic definitions are computed; which monotonicity /
   stability lemmas each forces first (e.g. vertex ids and arrows stable under extending the prefix, the AUTO-4 window rule `E_{c,d} ⊆ E_{0,n}`),
   and **check by evaluation on prefixes of random/enumerated walks that each frozen definition behaves as the paper's object** (as C0 did) —
   report any defect precisely with a counterexample (that needs an author ruling and must be found now).
2. **Lemma chain** to `thm_1_5` (both conjuncts: a.s. unique Busemann function; a measurable a.s.-Busemann version), via the graph's route:
   Lemmas 2.11–2.13 (no clockwise directed cycle; orientation uniqueness; `a_j, b_j` increasing), 2.16, 2.20, 2.21, Lemma 3.2 (boundary cut
   vertices at critical times = simultaneous running minima, purely graph-theoretic), Def 3.7 (leftmost infinite geodesic, `def:3.7#leftmost-
   well-defined`), Cors 3.8–3.10 (with the general leftmost geodesic node `def:2.14#leftmost-general`, AUTO-15), Lemma 3.11, then Thm 1.5 —
   exact Lean statements of the key intermediate lemmas, elaborated in probes (`sorry` only in probes), each mapped to its graph node(s).
3. **Packet plan** (S < 500, M < 3000 lines) with dependencies, owned files (`P/DirectedUST/Infrastructure/Mullin/{Orientation,Infinite,Geodesic}/…`
   for source-independent facts, `P/DirectedUST/Internal/Thm15/…` for the provider), what can run in parallel with two workers alongside the
   Prop 2.7 procedure packets, risks (riskiest first), and what Thm 1.7 / Lemma 2.19 / §4 will need exported. Compare with `carriers.md` Q4/Q5/Q7.

## Method

Elaborate every proposed statement in transient module probes under `P/.lake/probes/D3/`
(`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/D3/X.lean`; `sorry` only in these untracked probes;
delete the directory at the end). Python oracles in `P/tools/ref/{mullin,geodesic,busemann}.py` (read-only) may help. Check `df -h ~` before
building anything.

## Ownership and rules

Create only `P/review/plans/INF-design.md` and transient files in `P/.lake/probes/D3/`. Hard rules: `P/briefs/_hard_rules.md`, verbatim. Do not
touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/` (another worker is writing `P/DirectedUST/Infrastructure/Mullin/Procedure/`).

## Handoff

Path; 15-line summary (frozen-definition findings — especially any defect —, lemma chain, packet plan with sizes, biggest risks); open questions.
