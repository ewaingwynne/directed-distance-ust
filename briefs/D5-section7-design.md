# Brief D5: design spike for §7 — discrete mated maps, meandric systems, the mated-CRT map; Props 7.1 and 7.2 on the frozen carriers

You are a Sonnet design agent for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-9 Prop 7.1 degree bound
counted among Δ_j, AUTO-10, AUTO-11 KMT via Chatterjee, R2, R4 Q3), `P/STATUS.md` (landed: sealed `lemma_7_3`, `prop_2_7`, `prop_3_5`, `thm_1_5`; KMT
`P/DirectedUST/Infrastructure/KMT/Planar.lean` `exists_kmt_coupling`; Brownian layer `P/DirectedUST/Infrastructure/Brownian/*`; Mullin layers
`P/DirectedUST/Infrastructure/Mullin/{Generic,Procedure,Infinite}/*`), the carrier design `P/review/plans/carriers.md` Q8 (discrete mated map `t*`,
(7.4)–(7.6)), the source audit `P/review/source-audit/S5.md` (Props 7.1, 7.2, Thms 1.10, 1.12; S5-P4, S5-B.5, S5-Q3/Q4/Q6, S5-T1/T3/T4), and the source
`P/source/paper.txt` §1.3 (Def 1.9 meandric systems, Def 1.11 mated-CRT map, Thms 1.10, 1.12 statements) and §7 (L4174-4822; formulas in
`P/source/arxiv-2609.22514v1/Universality.tex`), plus GHS20 (`P/source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex`, Lemma 3.4 `lem-8-deg`
~L1159-1171) for Prop 7.1. Frozen anchors (read-only): `P/DirectedUST/Frozen/Anchors/{Prop_7_1,Prop_7_2}.lean` and their definitions
(`P/DirectedUST/Frozen/MatedMeandric/*`, `MatedVertex`, `sdpE`, `CompEvent`, `IsCouplingSeq`, `GoodEvent`, …). Published graph `P/DEPGRAPH.md` (read-only):
closures of `prop:7.1` (89 nodes; two routes for `#degree-bound`: GHS20 and AUTO-9) and `prop:7.2` (56 nodes; steps (1)–(4), `#coupling-glue`,
`#apply-lemma-7.3`, `#path-substitution`). Python oracle `P/tools/ref/mated.py`. Do not spawn subagents.

Why now: Props 7.1 and 7.2 do not need the planar topology of Lemmas 2.11–2.13 (being designed separately), so §7 can proceed in parallel; they feed
Thms 1.10 and 1.12.

## Goal

A design document `P/review/plans/SEC7-design.md` fixing, before any code:

1. **Frozen-definition reconnaissance** for §7: how `MatedVertex`, the discrete mated map `t*_{lo,hi}` and its orientation, the meandric system objects,
   the mated-CRT vertices/edges (`matedCond` (1.11)), `sdpE`, `CompEvent`, `GoodEvent` are computed; the adequacy/characterization lemma each forces first
   ((7.4)–(7.6) adjacency criteria, (7.7) arc criterion, window determination); **check by evaluation (`#eval` on enumerated/random walks, or `tools/ref/mated.py`)
   that each frozen definition behaves as the paper's object** — report any defect precisely with a counterexample (that needs an author ruling).
2. **Lemma chain** for `prop_7_2` (coupling existence from `exists_kmt_coupling`; the good event from the sealed `lemma_7_3`; the four deterministic
   comparison steps on `E^n(C₀)`; `CompEvent`'s exact content) and for `prop_7_1` (the identification of `t*` vertices with Mullin vertices `u_i`, the AUTO-9
   degree-bound route vs the GHS20 route — choose one and say why; constants), each with exact Lean statements elaborated in probes (`sorry` only in probes),
   mapped to graph nodes.
3. **Packet plan** (S < 500, M < 3000) with dependencies, owned files (`P/DirectedUST/Infrastructure/Mated/…`, `P/DirectedUST/Internal/{Prop71,Prop72}/…`),
   two-worker parallelism, risks (riskiest first), and what Thms 1.10 and 1.12 will need exported.

## Method

Elaborate every proposed statement in transient module probes under `P/.lake/probes/D5/` (`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" &&
lake env lean .lake/probes/D5/X.lean`; `sorry` only in these untracked probes; delete the directory at the end). Check `df -h ~` before building anything.

## Ownership and rules

Create only `P/review/plans/SEC7-design.md` and transient files in `P/.lake/probes/D5/`. Hard rules: `P/briefs/_hard_rules.md`, verbatim. Do not touch
`P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/`.

## Handoff

Path; 15-line summary (frozen-definition findings — especially any defect —, lemma chains, packet plan with sizes, biggest risks); open questions.
