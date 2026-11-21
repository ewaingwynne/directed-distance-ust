# Brief HT3: heavy-tailed FCLT, packet F3 (window tightness, fdd, pair limit on windows, stochastic continuity)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md`
(AUTO-14), and the design `P/review/plans/FCLT-design.md` §3.1 (dependency picture), §3.2 (packet F3: `halfWindow_tight`,
`halfWindow_fdd`, `halfWindow_tendsto_pair`, the stochastic-continuity lemma; and how F5/F6a will consume them), §3.5, §4.1,
§5 risk 3. Build on the landed modules (read-only): `P/DirectedUST/Infrastructure/LimitTheory/HeavyTail/{Basic,TailBounds,
TailExpansion,ImproperIntegral}.lean` (`tailKappa`, `powerTailBound_of_tails`, `charFun_expansion_of_tails`,
`tailKappa_im_pos`). DLQG1 (read-only, import only; modules of design §4.1, all already built):
`scaledPartialSumWindow_isTight_gt_one`, `tendsto_skewStable_processVector_law`, `tendsto_of_tight_of_fdd`,
`measure_ext_of_fdd'`, the window carrier `J1WindowD`, and the `sdp_window_tendsto_exists` pattern (read it for the compactness
argument; do not import a module outside the §4.1 set without checking its closure size — the survey's closure script is in
`P/review/M0-dlqg1-api.md` §H; stay below ~200 modules). Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): source-independent limit-theory infrastructure for Thm 1.6 (AUTO-14).

## Goal (bounded)

New module(s) under `P/DirectedUST/Infrastructure/LimitTheory/HeavyTail/` (e.g. `WindowTight.lean`, `WindowLimit.lean`):

1. `halfWindow_tight` (design B1a) from the **tail** hypotheses (via `powerTailBound_of_tails`).
2. `halfWindow_fdd` with a useful conclusion (not `True`): for monotone times `t` in the set `S` where the DLQG1 theorem
   applies, the process vectors converge in law to the vector with partition characteristic function
   `∏ exp(−(t_{j+1} − t_j) ψ_κ(u_j))`, `κ = tailKappa c` (state the limit explicitly in terms of `psiKappa`, so that F6a can
   read the partition characteristic function of the window limit off it). Check exactly what DLQG1's
   `tendsto_skewStable_processVector_law` asserts and expose it in that form.
3. `halfWindow_tendsto_pair` as in the design, but with the tail hypotheses (derive `hexp` and tightness inside via
   HT2's lemmas) — or keep the design's `hexp`/`htight` form plus a tails-form corollary; either way, both sequences
   converge to **one** `ν` (fdd uniqueness `measure_ext_of_fdd'` on the window), and record the partition characteristic
   function of `ν` at the times of `S` as a conjunct.
4. The stochastic-continuity lemma (design §5 risk 3): the window limit `ν` has no fixed discontinuity at any `t ∈ (0, T)`
   (`ν {x | x is discontinuous at t} = 0`), from the fdd formula (`x(t) − x(s) →d 0` as `s ↑ t`) and càdlàg paths — so that
   every time is a continuity time and `S` can be taken to be all of `[0, T]` downstream. If this needs more than ~300 lines,
   land 1–3 and report.

Keep statements at least as strong as the design's; if a hypothesis has to change, say exactly why.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.LimitTheory.HeavyTail.<Module>`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Infrastructure.LimitTheory.HeavyTail.<Module> <FullDeclName>` for every public
theorem; `tools/check.sh --quick`. Check `df -h ~` before building (disk is tight: ~13 GB free).

## Ownership and rules

New files only, under `P/DirectedUST/Infrastructure/LimitTheory/HeavyTail/` (≤ 1500 lines each). Namespace
`DirectedUST.Infrastructure.HeavyTail`. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files is
allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/HT3/`; copy into
`DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not
touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact
obstruction for the rest.

## Handoff

Files; main statements (verbatim); deviations from the design; build/axiom/gate outputs; what F5/F6a can now consume.
