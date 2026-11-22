# Brief T18 (+F8): Theorem 1.8 assembly and the Theorem 1.6 provider, conditional on `Lemma219CI`

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-8, AUTO-13), the frozen anchors `P/DirectedUST/Frozen/Anchors/{Thm_1_8,Thm_1_6}.lean`
(exact statements; **they are `DRAFT_SORRY`: never import them**), the design `P/review/plans/SEC45-design.md` §2.7 item 6, §2.8, rows T18 and F8, Appendix D (`tails_of_pmf`, `thm_1_8_busemannFn`) and Appendix E (probe F8,
verbatim: the Thm 1.6 proof from stand-ins for 1.7(1), 1.7(2), 1.8 — it was elaborated against the real definitions).

Landed (read-only; import): `P/DirectedUST/Internal/Thm18/*.lean` (`AnalyticData`, **`analytic_core`**), `P/DirectedUST/Internal/Section5/{StepRelations,Deep,RecursionLaws,Recursion}.lean` (`fpm`, `gpm`, `gpm_deep`,
`hasSum_fpm/gpm`, `fpm/gpm_nonneg`, `fpm_eq_zero_of_one_lt`, **`lemma_5_2_of_CI`**), `P/DirectedUST/Internal/Section5/FiniteMean*.lean` (**`fpm_gpm_mean_of_CI`** — being landed by another worker (FM) right now; if absent
when you need it, take its exact conclusion as an explicit hypothesis under a `_of_mean` name and report), `P/DirectedUST/Internal/Section4/{StageCI,ShiftLeft,Stationary}.lean` (`Lemma219CI`, **`thm_1_7_1_of_CI`**,
`ae_eq_busemannFn`), `P/DirectedUST/Internal/Thm15/*` (`busemannFn`, `measurable_busemannFn`, `isBusemann_busemannFn`), the sealed anchors `thm_1_7_2`, `thm_1_7_3`, `thm_1_7_4`,
`P/DirectedUST/Infrastructure/LimitTheory/HeavyTail/TwoSided*.lean` (`heavyTail_twoSided_fclt_scalingPath_of_increments`). Do not spawn subagents.

## Goal (bounded, ≈700 lines)

New file(s) `P/DirectedUST/Internal/Thm18/Assembly*.lean` (namespace `DirectedUST.Internal`):

1. **`analyticData_of_CI (CI : Lemma219CI) : AnalyticData fpm gpm`** — the non-vacuity lemma of the `AnalyticData` package (hard rule 3), field by field: `f/g_nonneg`, `f/g_sum`, `f_supp` (L52), `g_low` from `thm_1_7_3`
   (applied to `busemannFn`; turn the real-`x` bound into the `tsum` over `y ≤ −n` form), `recursion` (`lemma_5_2_of_CI`), `f_mean`, `g_mean` (`fpm_gpm_mean_of_CI`), `g_deep` (`gpm_deep`).
2. **`tails_of_pmf`** (Appendix D, verbatim; CI-free): the real-`x` tail probabilities as `tsum`s of the pmfs.
3. **`thm_1_8_busemannFn_of_CI`** (Appendix D statement with the `CI` hypothesis): integrability and mean zero (from `Summable (|x| f x)` and `∑ x f x = 0`: integer-valued variable, `integral` as a `tsum` over the
   level sets), and the tails from `analytic_core` + `tails_of_pmf`.
4. **`thm_1_8_of_CI`**: the frozen `thm_1_8` statement verbatim for every measurable a.s.-Busemann `X`, with the extra hypothesis `CI`, via `ae_eq_busemannFn` (all quantities depend only on the law).
5. **`thm_1_6_of_CI`** (packet F8): the frozen `thm_1_6` statement verbatim with the extra hypothesis `CI`, by the probe-F8 proof with the stand-ins replaced by `thm_1_7_1_of_CI CI`, the sealed `thm_1_7_2`, and
   `thm_1_8_of_CI CI`. File `P/DirectedUST/Internal/Thm18/Thm16*.lean` if separate.

The orchestrator discharges `CI` with the sealed `lemma_2_19` and writes the providers; do not write `Internal/Anchors/*` and do not try to prove `Lemma219CI`. Statements of the design are binding (strengthen if needed,
never weaken; if one is false, give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight).

## Ownership and rules

New files only (`Internal/Thm18/Assembly*.lean`, `Internal/Thm18/Thm16*.lean`; ≤ 1500 lines each). Other workers are writing `Internal/Lemma219/PhiSurj*.lean`, `Infrastructure/Mullin/Geodesic/GlueCut*`,
`Internal/Section5/FiniteMean*.lean`; do not touch them (importing a landed one is fine). Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a
DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/T18/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not touch
`P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; the exact one-line provider bodies for `thm_1_8` and `thm_1_6` once `lemma_2_19` is sealed.
