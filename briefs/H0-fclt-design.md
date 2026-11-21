# Brief H0: design spike for the heavy-tailed functional limit theorem behind Thm 1.6

You are a Sonnet design agent for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md`
(AUTO-8, AUTO-13, R4 Q1), `P/review/M0-dlqg1-api.md` §D (DLQG1's heavy-tailed pieces), and the frozen anchor
`P/DirectedUST/Frozen/Anchors/Thm_1_6.lean` with its definitions `P/DirectedUST/Frozen/Probability/{IsStrictStableUpwardLevyLaw,
ScalingPath,EvalAt}.lean` (read-only). Source: `P/source/paper.txt` L454-462 (Thm 1.6), L526-528 (its proof from Thms 1.7, 1.8 via
[Whi02]), and §5 (`Exponent.tex`: the expansions of F, G near 0 established in Lemmas 5.4–5.5 and the proof of Thm 1.8). The
graph nodes `thm:1.6#positive-half`, `#negative-half`, `#joint-gluing` in `P/DEPGRAPH.md` describe the route. Do not spawn
subagents.

Off-frontier reason (recorded in STATUS.md): source-independent limit-theory infrastructure (an i.i.d. heavy-tailed FCLT in the
local J1 topology with a constructed limit law satisfying `IsStrictStableUpwardLevyLaw`), the largest unknown of fronts A/B.

## Goal

A design document `P/review/plans/FCLT-design.md` fixing, before any code:

1. **The generic theorem** to prove (exact Lean statement, elaborated in a probe): for i.i.d. ℤ-valued (or real) increments on each
   side with the hypotheses Thm 1.6's proof can supply from Thms 1.7, 1.8 (mean zero, tail `P[ξ ≥ x] ~ c x^{-3/2}` for k ≥ 1 with
   exponential negative tail; `ξ ≤ 1` for k ≤ 0 with `P[ξ ≤ −x] ~ c x^{-3/2}`; independence of the whole two-sided family) —
   or, if better, from the characteristic-function expansions §5 actually proves — the rescaled two-sided path
   `k^{-2/3} X(⌊k·⌋)` converges in distribution (Mathlib `TendstoInDistribution`, DLQG1's `WholeLineCadlag` local J1 topology,
   `wholeLineGlueZero` with the AUTO-13 left-limit convention) to `(μ ⊗ μ).map wholeLineGlueZero` for some `μ` with
   `IsStrictStableUpwardLevyLaw (3/2) μ`. Decide which hypotheses (tails vs. characteristic-function expansion) are cheaper
   given what §5 / Thm 1.8 deliver and what DLQG1's `tendsto_skewStable_processVector_law` consumes (`hexp`).
2. **Route** with packets: DLQG1 tightness `scaledPartialSumWindow_isTight_gt_one`, fdd convergence
   `tendsto_skewStable_processVector_law`, `tendsto_of_tight_of_fdd`, `tendsto_of_tendsto_finiteCutoffWindows`, two-sided gluing;
   then the **limit-law properties** demanded by the frozen predicate: independent and stationary increments over every finite
   partition (from fdd limits), strict stability `X_t =d t^{2/3} X_1` (from the scaling of the limit), nondegeneracy, integrability
   and mean zero, and a.s. no negative jump (the J1 limit of paths whose negative jumps are `O(k^{-2/3})`, cf. DLQG1's
   `isClosed_j1Window_jump_lower_bound`; check its closure size before planning to import it — the survey says DLQG1's own
   no-negative-jump lemma sits in a 1226-module closure). List every DLQG1 declaration you would import with its module and the
   closure size of the union (use the survey's closure script, `P/review/M0-dlqg1-api.md` §H).
3. Size estimate per packet (S < 500, M < 3000, L < 10000), risks, and what Thm 1.6's provider would look like once Thms 1.5,
   1.7, 1.8 are proved (the AUTO-8 shape: for every measurable a.s.-Busemann `X`).

## Method

Elaborate every proposed statement in transient module probes under `P/.lake/probes/H0/`
(`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/H0/X.lean`; `sorry` allowed only in
these untracked probes; delete the directory at the end). If you need DLQG1 modules outside the already-built UNION-B set, check
their closure size first and report it; build at most a closure under ~200 modules (`lake build DirectedDistances.<Module>`), and
check `df -h ~` before building.

## Output

`P/review/plans/FCLT-design.md`: summary and recommendation; exact statements (verbatim elaborated); route and packet plan
with sizes; DLQG1 imports and closure sizes; risks; open questions.

## Ownership and rules

Create only `P/review/plans/FCLT-design.md` and transient files in `P/.lake/probes/H0/`. Hard rules: `P/briefs/_hard_rules.md`,
verbatim. Do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/`.

## Handoff

Path; 15-line summary (generic theorem, route, size, biggest risks); open questions.
