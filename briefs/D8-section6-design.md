# Brief D8: design spike for §6 (Theorems 6.1, 6.2, 6.4: directed distances in finite Mullin maps and UST maps)

You are a Sonnet design agent for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (all rulings; in particular AUTO-8, AUTO-9, AUTO-20), `P/PLAN.md` (rows for §6 and the external
inputs I9 [GM21a, Lemma 5.4] concentration and I10 the ST-map count (6.19)), `P/STATUS.md` (what is sealed and landed — sealed: `lemma_2_10`, `lemma_2_18(_restricted)`, `prop_2_7`, `thm_1_5`, `thm_1_7_2/3/4`,
`prop_7_1`, `prop_7_2`, `lemma_7_3`, …; landed conditional on `Lemma219CI`: `thm_1_7_1_of_CI`, `lemma_5_2_of_CI`; landed infrastructure: `Infrastructure/LimitTheory/{Concentration,HeavyTail/*}`, `Infrastructure/Walk/*`,
`Infrastructure/Mullin/{Generic,Procedure,Infinite,Orientation,Geodesic}/*`, `Internal/Section3`, `Internal/Section4`), the source `P/source/paper.txt:L3588-4186` (§6 in full: Thm 6.1 with (6.2)-(6.17), Thm 6.2 with
(6.18)-(6.20), Remark 6.3, Thm 6.4(1), (2) with Figure 25) and the TeX source `P/source/arxiv-2609.22514v1/*.tex` (authoritative for formulas), the source audit `P/review/source-audit/S4.md`/`S5.md` (whichever covers §6).
Frozen (read-only): `P/DirectedUST/Frozen/Anchors/{Thm_6_1,Thm_6_2,Thm_6_4}.lean` and their definition closures (`sdpE`, `MullinVertex`, `prefixList`, `ustWalkLaw`, `lowerVertices`, `upperVertices`, …). Published graph
`P/DEPGRAPH.md` (read-only): closures of `thm:6.1`, `thm:6.2`, `thm:6.4`. Do not spawn subagents.

## Goal

A design document `P/review/plans/SEC6-design.md` fixing, before any code:

1. **Frozen-definition reconnaissance:** what each frozen statement says on the real objects (in particular `ustWalkLaw n` and how Thm 6.2's event over `MullinVertex (List.ofFn w)` relates to the uniform Mullin map of
   Thm 6.1; the `n ≥ 2`, `C > 0` quantifier order; `lowerVertices`/`upperVertices` = `V(m)`, `V̄(m)` of Thm 6.4), and a numerical sanity check of the events on small `n` where feasible. Report any defect precisely
   with a counterexample (it needs an author ruling, so it must be found now).
2. **Lemma chain** for each theorem with exact Lean statements elaborated in probes (`sorry` only in probes), mapped to graph nodes, and the exact consumption of sealed anchors and landed lemmas (which of
   Thm 1.7(1)–(4), 1.8, Lemma 2.10, Prop 7.x, the heavy-tail FCLT, `Concentration.lean` each step uses; whether anything needs the not-yet-sealed `lemma_2_19` — if so, state it `_of_CI` with `Lemma219CI` from
   `Internal/Section4/StageCI.lean`). For Thm 6.1: the contour-exploration argument (6.2)-(6.17), the [GM21a, Lemma 5.4] concentration input (in-project: check `Concentration.lean`), union bounds over `i ≤ j`. For Thm 6.2:
   the UST ↔ walk-conditioned-to-be-an-excursion law, the count (6.19) (only a polynomial lower bound is consumed), Stirling (6.20). For Thm 6.4: (1) leftmost infinite geodesics (Figure 25) and (2), with the
   `Xn` convention of the proofs; which pieces of §3/§4 infrastructure (Busemann function, infinite map, FCLT) are reused.
3. **Packet plan** (S < 500, M < 3000 lines) with dependencies, owned files (`P/DirectedUST/Internal/Section6/…`, reusable parts under `P/DirectedUST/Infrastructure/…`), two-worker parallelism, risks (riskiest first),
   size estimates.

## Method

Elaborate every proposed statement in transient module probes under `P/.lake/probes/D8/` (`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/D8/X.lean`; `sorry` only in these
untracked probes; delete the directory at the end). Check `df -h ~` before building anything.

## Ownership and rules

Create only `P/review/plans/SEC6-design.md` and transient files in `P/.lake/probes/D8/`. Hard rules: `P/briefs/_hard_rules.md`, verbatim. Do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/` (other workers are writing
there).

## Handoff

Path; 15-line summary (frozen-definition findings — especially any defect —, lemma chain, packet plan with sizes, biggest risks); open questions.
