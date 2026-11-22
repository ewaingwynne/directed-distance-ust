# Brief AN1: Thm 1.8 packet AN1 — the analytic core, part 1: `AnalyticData`, generating functions, (5.14), Lemma 5.4, `r₃ > 0`, branch selection

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-21 (ii): Thm 1.8 = an analytic core over the `Prop` package `AnalyticData`, whose
non-vacuity for the real objects is the named lemma of the assembly packet T18), `P/review/source-audit/S4.md` (§5 items: S4-P1, S4-P2 branch selection `|F| ≤ 1` ⇒ `Re w_F < 0`, the S4 corollary
`r₁ + 6 r₃ = Σ_{y≤−1} g(y)(y − y³) ≥ 0`), the source `P/source/paper.txt` §5 (L3094-3587: the recursion (5.13), the generating-function identity (5.14), Lemmas 5.4, 5.5, the proof of Thm 1.8; formulas in
`P/source/arxiv-2609.22514v1/Exponent.tex`), and the design `P/review/plans/SEC45-design.md` §1 item 6, §2.7 items 5–6 (`analytic_core`, AN1), §4 row AN1, and Appendix D (probe S4: the elaborated statements of
`AnalyticData`, the recursion `Rec513`, the generating functions, `analytic_core`, verbatim). Python oracle `P/tools/ref/exponent.py` (`rhs_513`, numerical checks of (5.14), `r₁`, `r₂`, `r₃`). Mathlib only (plus
what the design names); DLQG1 is not needed for AN1. Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): pure analysis, independent of the Mullin construction, below the draft anchor `thm_1_8`.

## Goal (bounded, ≈2.2k lines)

New files `P/DirectedUST/Internal/Thm18/{GenFun,Quadratic,Expansion}.lean` (namespace `DirectedUST.Internal`):
1. `AnalyticData f g` exactly as in Appendix D (pmfs on `ℤ`, `f = 0` on `x > 1`, exponential lower tail of `g`, the recursion (5.13), finite means, `g y > 0` for some `y ≤ −2`, …), with a docstring stating that its
   non-vacuity lemma for the real `(fpm, gpm)` is proved in T18 (hard rule 3; do not add a toy instance unless trivial).
2. `F(t) = Σ f(x) e^{itx}`, `G(s)`, absolute convergence, the identity (5.14), the two specialisations and `R`, the Taylor expansion of `R` at 0 via Mathlib's `contDiff_charFun` (or the finite-moment Taylor
   lemmas), `r₁ = r₂ = 0` (Lemma 5.4), `r₃ > 0` (from `g_deep` and the S4 corollary), and the branch selection (`Re w_F < 0`), in the forms AN2 needs (read design §2.7 item 5: AN2 then writes the
   characteristic-function expansions of `X = (B(−1)+1).toNat`, `Y = (B(1)).toNat` in the exact form of DLQG1 `tauberian_above_one`).

Check each identity numerically against `tools/ref/exponent.py` first. Statements of the design are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected
form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`.
Check `df -h ~` before building.

## Ownership and rules

New files only under `P/DirectedUST/Internal/Thm18/` (≤ 1500 lines each). Another worker is concurrently writing `P/DirectedUST/Internal/Lemma219/{Sector,Sep}.lean`; do not touch them. Hard rules:
`P/briefs/_hard_rules.md`, verbatim. **Draft exclusively in `P/.lake/probes/AN1/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing
files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim), in particular the exact `AnalyticData`; deviations; build/axiom/gate outputs; what AN2 can now consume.
