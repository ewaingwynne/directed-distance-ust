# Brief K9: Chatterjee's Theorems 3.1 and 3.2 (binomial and conditional couplings) for the KMT layer

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`,
`P/review/plans/KMT-design.md` §§2.3 (`tusnady_top`, `tusnady_cond`, `walkSum`, `uniformBool`, `sgn`), 4 (KM1), 7, and the
source: Chatterjee arXiv:0711.0501v3, `P/source/secondary/chatterjee-arxiv-0711.0501v3/embedding10.tex`, §3 "Elaborations
on Example 3" (lines ~643–953: Thm 3.1 `\label{coupling3}`, Thm 3.2 `\label{coupling2}`, Lemmas 3.3 `intparts`, 3.4
`momentbd`, 3.5 `moment2`). Build on the landed `P/DirectedUST/Infrastructure/KMT/SteinCoupling.lean` (`stein_coupling`,
`IsSteinCoeff` in `SteinCouplingDensity.lean`) — read-only for you. Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): source-independent KMT infrastructure (R2, AUTO-11).

## Goal (bounded)

1. **Lemmas 3.3–3.5** as stated in the source (Rademacher integration by parts with a uniform smoother `Y` on `[−1,1]`;
   the exchangeable-pair moment bound `E exp(θ W_k/√k) ≤ exp(θ²)`; the quadratic exponential moment bound).
2. **Theorem 3.1** = `tusnady_top` exactly as in KMT-design §2.3: Stein coefficient `T = n − S Y + (1 − Y²)/2` for
   `S + Y`, the bound `(T − n)²/n ≤ (2S² + 12)/n`, `E exp(4θ² S²/n) ≤ (1 − 16θ²)^{-1/2}` (Gaussian trick, `cosh x ≤ exp(x²)`),
   then `stein_coupling` with `σ² = n` and the triangle inequality `|S − Z| ≤ |S + Y − Z| + 1`.
3. **Theorem 3.2** = `tusnady_cond` exactly as in KMT-design §2.3 (uniform random permutation of a fixed ±1 sequence `e`
   with total `walkSum e n`; Stein coefficient `(1/n) Σ a_ij + (1 − Y²)/2`; the constants `c > 1`, `θ₀ > 0` are universal
   and come before `n, e, k`; the range `n/3 ≤ k ≤ 2n/3`).

If a design statement is wrong in a detail (constants, ranges, the `Equiv.Perm` measurable space `⊤`), stop on that
point and report precisely; do not weaken it silently. If Theorem 3.2 does not close within a reasonable effort,
land Lemmas 3.3–3.5 and Theorem 3.1 and report the exact obstruction.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.KMT.<Module>`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Infrastructure.KMT.<Module> <FullDeclName>`; `tools/check.sh --quick`.
Check `df -h ~` before building.

## Ownership and rules

New file(s) only, under `P/DirectedUST/Infrastructure/KMT/` (e.g. `Rademacher.lean`, `TusnadyTop.lean`,
`TusnadyCond.lean`; ≤ 1500 lines each). Namespace `DirectedUST.Infrastructure.KMT`. Hard rules: `P/briefs/_hard_rules.md`,
verbatim. **Draft exclusively in `P/.lake/probes/K9/`; copy into `DirectedUST/` only once it compiles with no `sorry`.**
Delete the probe directory at the end. Do not edit existing files; do not touch `P/.lake/probes/surface*/` or
`P/.lake/probes/AU-*/`. Stop condition: land what is sorry-free and report the exact obstruction for the rest.

## Handoff

Files; main statements (verbatim) with the source items they correspond to; deviations; build/axiom/gate outputs.
