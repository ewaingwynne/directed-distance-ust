# Brief AN2: Thm 1.8 packet AN2 — characteristic-function expansions of X, Y, DLQG1's Tauberian theorem, the common constant, and `analytic_core`

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-21 (ii)), `P/review/source-audit/S4.md` (§5 items), the source `P/source/paper.txt` §5 (the
proof of Thm 1.8 from the expansions; formulas in `P/source/arxiv-2609.22514v1/Exponent.tex`), the DLQG1 survey `P/review/M0-dlqg1-api.md` (the Tauberian theorem `tauberian_above_one`: hypotheses, the constant
`a = −(ν/Γ(1−ν))/cos(πν/2)·Im c₂`), and the design `P/review/plans/SEC45-design.md` §2.7 item 5 (AN2: expansions of the characteristic functions of `X = (B(−1)+1).toNat` and `Y = (B(1)).toNat` in the exact form of
`tauberian_above_one` (ν = 1/2, `c₁ = 1` resp. `−E[B(1)1{B(1) ≤ −1}] > 0`; needs `E[B(1)² 1{B(1) ≤ −1}] < ∞` from the exponential tail), apply it (signature checked in design probe T1), the **same constant**
because `a(c₂)` is linear in `Im c₂` and `w_G = conj w_F`, the real-`x` transfer by ceilings `tails_of_pmf`), §4 row AN2, Appendix D (`analytic_core`, `tails_of_pmf`, verbatim). Landed (read-only; import):
`P/DirectedUST/Internal/Thm18/{GenFun,Expansion,Quadratic}.lean` (`AnalyticData`, `genFun`, `F_expansion`, `G_expansion`, `negGen_expansion`, `wF`, `wF_sq`, `wF_re`, `lemma_5_4`, `r₃_pos`,
`mom_low_one_neg`, `high_mean`, `genFun_neg`, `genFun_first_order`), DLQG1 `PaperProofs.AppendixA.TauberianAboveOne` (built; check the module name, import only). Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): pure analysis below the draft anchor `thm_1_8`.

## Goal (bounded, ≈1.8k lines)

New files `P/DirectedUST/Internal/Thm18/{Tauberian,Transfer}.lean` (namespace `DirectedUST.Internal`):
1. The characteristic-function expansions of the ℕ-valued `X`, `Y` (shifted/truncated versions of the pmfs `f`, `g` of `AnalyticData`) in the exact hypothesis form of `tauberian_above_one` (mind `(3/2) = 1 + 1/2`
   and the `ℂ` casts the AN1 handoff mentions).
2. Apply `tauberian_above_one` to both; show the two resulting constants are equal (`a(c₂)` linear in `Im c₂`, `Im(conj w) = −Im w`, signs).
3. `tails_of_pmf` (integer-tail asymptotics ⇒ the real-`x` statements `P[x ≤ ·] − c x^{−3/2} = o(x^{−3/2})` of the frozen `thm_1_8` form, by ceilings).
4. `analytic_core : AnalyticData f g → (means 0) ∧ ∃ c > 0, (upper tail of f-side ~ c x^{−3/2}) ∧ (lower tail of g-side ~ c x^{−3/2})` — the Appendix D statement verbatim (read the frozen
   `P/DirectedUST/Frozen/Anchors/Thm_1_8.lean` so that the final shapes match what T18 needs).

Statements of the design are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check
`df -h ~` before building (disk is tight).

## Ownership and rules

New files only under `P/DirectedUST/Internal/Thm18/` (≤ 1500 lines each). Another worker is concurrently writing `P/DirectedUST/Internal/Lemma219/{Sector,Sep}.lean`; do not touch them. Hard rules:
`P/briefs/_hard_rules.md`, verbatim. **Draft exclusively in `P/.lake/probes/AN2/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing
files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what T18 needs.
