# Brief D6: design spike for §4–§5 — Thm 1.7 (1), (2) (independence and stationarity of increments), Thm 1.8 (mean zero and the x^{-3/2} tails), and the Thm 1.6 provider

You are a Sonnet design agent for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-6 Thm 1.7(1) mutual independence,
AUTO-7 Def 4.1 refinement, AUTO-8, AUTO-12, AUTO-14 heavy-tailed FCLT, AUTO-18/19/20; the open global-review Q2 on `def:4.1#Pj-determined-by-map`), `P/STATUS.md` (sealed:
`prop_2_7`, `lemma_2_10`, `prop_3_5`, `thm_1_5`, `lemma_2_18(_restricted)`, `thm_1_7_3`, `thm_1_7_4`, `prop_7_2`, `lemma_7_3`; landed infrastructure: Mullin
`Generic/Procedure/Infinite/Orientation` (time pairs, window theorem `window_tpairSet`, Lemma 2.21, `arr_prefix_mono`, `arr_restrict_critical`, Lemma 3.2), Thm 1.5 core
(`busemannFn`, `sdp_stage_eq`, `isBusemann_unique`), Lemma 3.4 (`exc`, i.i.d. excursions), strong Markov (`strongMarkov_inter`, `iIndepFun_block`), the generic heavy-tailed
FCLT `heavyTail_twoSided_fclt` and its `scalingPath` corollary (`P/DirectedUST/Infrastructure/LimitTheory/HeavyTail/TwoSided.lean`), DLQG1's Tauberian `tauberian_above_one`
(survey `P/review/M0-dlqg1-api.md`), the Jordan lemma / Lemma 2.11 in progress), the source audits `P/review/source-audit/S3.md`, `S4.md`, `S5.md` (§4–§5 items), the H0 design
`P/review/plans/FCLT-design.md` §2.2 (Thm 1.6 provider shape), and the source `P/source/paper.txt` §4 (L2274-3093: Def 4.1, Lemmas 4.2–4.7, Prop 4.4, Hewitt–Savage, proofs of
Thm 1.7 (1), (2)) and §5 (L3094-3587: Lemmas 5.1–5.5, the functional equation, the Tauberian step, proof of Thm 1.8); formulas in `P/source/arxiv-2609.22514v1/*.tex`. Frozen anchors
(read-only): `P/DirectedUST/Frozen/Anchors/{Thm_1_7_1,Thm_1_7_2,Thm_1_8,Thm_1_6}.lean` and their definitions. Published graph `P/DEPGRAPH.md` (read-only): closures of `thm:1.7.1`
(204 nodes), `thm:1.7.2`, `thm:1.8` (276), `thm:1.6` (284) — compute what remains after subtracting the closures of the sealed roots. Python oracles `P/tools/ref/*.py` (in
particular `busemann.py`, `exponent.py`). Do not spawn subagents.

## Goal

A design document `P/review/plans/SEC45-design.md` fixing, before any code:

1. **Remaining-closure analysis**: which graph nodes of the four closures are not yet covered by landed Lean, grouped by topic (the §4 map decompositions at `τ_k`, `η_k`; Def 4.1
   and its refinement; Lemmas 4.2–4.7; Prop 4.4; Hewitt–Savage / the shift-invariance arguments; §5 generating functions; the Tauberian step; Thm 1.8's two tails with one
   common constant). For each, whether it needs Lemma 2.13 / the planar topology (Tier B in progress) or only the walk-level dictionary (as Thm 1.7 (3), (4) did — AUTO-19 (i)).
2. **Lemma chains** for `thm_1_7_1`, `thm_1_7_2` (AUTO-8 shape: for every measurable a.s.-Busemann `X`; uniqueness from `thm_1_5` reduces everything to the canonical
   `busemannFn`), `thm_1_8` (mean zero, integrability, `P[X(1)−X(0) ≥ x] ~ c x^{-3/2}` and `P[X(0)−X(−1) ≤ −x] ~ c x^{-3/2}` with the **same** `c`), and the `thm_1_6` provider
   (from `heavyTail_twoSided_fclt_scalingPath_of_increments` + the sealed Thms 1.7, 1.8). Exact Lean statements of the key intermediate lemmas, elaborated in probes (`sorry`
   only in probes), mapped to graph nodes. Look for walk-level shortcuts (the Busemann increments as explicit functionals of the excursions of Lemma 3.4?) and say what is
   gained; check every new claim by evaluation on random walks against `tools/ref/busemann.py` before relying on it.
3. **Frozen-definition / statement check**: anything in the four frozen statements or their definitions that looks inconsistent with the source (report precisely with evidence;
   that needs an author ruling and must be found now); settle global-review Q2 (whether `P_j`, `j < k−1`, is determined by the map) if the route needs it.
4. **Packet plan** (S < 500, M < 3000) with dependencies, owned files, two-worker parallelism alongside the Tier B topology packets, risks (riskiest first), size estimates.

## Method

Elaborate every proposed statement in transient module probes under `P/.lake/probes/D6/` (`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean
.lake/probes/D6/X.lean`; `sorry` only in these untracked probes; delete the directory at the end). Check `df -h ~` before building anything.

## Ownership and rules

Create only `P/review/plans/SEC45-design.md` and transient files in `P/.lake/probes/D6/`. Hard rules: `P/briefs/_hard_rules.md`, verbatim. Do not touch `P/graph/`,
`P/DEPGRAPH*.md`, `P/DirectedUST/` (another worker is writing `P/DirectedUST/Infrastructure/Mullin/Orientation/`).

## Handoff

Path; 15-line summary (remaining-closure analysis, routes and shortcuts, any frozen-statement concern, packet plan with sizes, biggest risks); open questions.
