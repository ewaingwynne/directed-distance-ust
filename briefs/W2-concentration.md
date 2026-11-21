# Brief W2: the concentration lemma behind Thm 6.1 (in-project repair of [GM21a, Lemma 5.4], S5-P1)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/review/source-audit/S5.md`
(item S5-P1 and §B.1 item 5), the source `P/source/paper.txt` §6.1 (the proof of Thm 6.1 where [GM21a, Lemma 5.4] is cited; formulas
in `P/source/arxiv-2609.22514v1/Finite.tex`), and the graph records `thm:6.1#concentration-lemma`, `thm:6.1#route-mgf`,
`thm:6.1#mgf-bound`, `thm:6.1#doob-optimise` in `P/DEPGRAPH.md` (read-only). Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): a source-independent probability lemma (no Mullin combinatorics), consumed by Thm 6.1.

## Goal (bounded)

New file(s) under `P/DirectedUST/Infrastructure/LimitTheory/Concentration.lean` (namespace `DirectedUST.Infrastructure.LimitTheory`):

1. **`mgf_bound`** (`thm:6.1#mgf-bound`): for a real random variable `D` with `E D = 0`, `D ≤ 1` a.s., and
   `P[D ≤ −x] ≤ K x^{-3/2}` for all `x ≥ 1` (it is integrable — derive it or assume `Integrable D`, whichever is honest: the tail
   bound plus `D ≤ 1` implies integrability, so prove it), there is `K' = K'(K) > 0` such that `E e^{θD} ≤ exp(K' θ^{3/2})` for all
   `θ ∈ (0, 1]`. Route: `e^y ≤ 1 + y + y²` for `y ≤ 1` on `{D ≥ 0}` (here `θD ≤ 1`), `e^{-y} ≤ 1 − y + min(y²/2, y)` on `{D < 0}`,
   `E D = 0`, and `E[min(θ²D², θ|D|) 1_{D<0}] ≤ C(K) θ^{3/2}` by the layer-cake formula with the tail bound.
2. **`concentration_max_partialSum`** (`thm:6.1#concentration-lemma` via `#doob-optimise`): for `D_i` i.i.d. with the hypotheses of 1,
   there are `c_a, c_b > 0` depending only on `K` such that for all `m ≥ 1` and `λ > 0`,
   `P[max_{0 ≤ j ≤ m} Σ_{i < j} D_i ≥ λ m^{2/3}] ≤ c_a exp(−c_b λ)`. Route: `exp(θ S_j)` is a nonnegative submartingale (or use the
   product of i.i.d. mgfs directly with Mathlib's Doob maximal inequality `MeasureTheory.maximal_ineq`, or a stopping-time union
   argument), `θ = m^{-1/3} ∈ (0,1]`, giving `exp(−λ + m K' m^{-1/2}) `— check the exponent arithmetic: with `θ = m^{-1/3}`,
   `m K' θ^{3/2} = K' m^{1/2}`, which is **not** bounded; choose `θ` correctly (e.g. `θ = t m^{-2/3}`… work it out so that the
   bound is `c_a e^{−c_b λ}` uniformly in `m`; S5-P1 records that the statement is true, even with `exp(−c λ³)` in the main regime).
   Constants are quantified before `m` and `λ`. Index conventions: state it for `D : ℕ → Ω → ℝ` and `S_j = Σ_{i ∈ range j} D_i`;
   the consumer uses `S_j = X(0) − X(−j)`, a reindexing it will do itself.

Keep the statements as strong as described (constants depending only on `K`). If the exponent arithmetic shows the claimed form
needs an extra hypothesis, stop and report exactly what fails.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.LimitTheory.Concentration`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Infrastructure.LimitTheory.Concentration <FullDeclName>` for every public theorem;
`tools/check.sh --quick`. Check `df -h ~` before building (~13 GB free).

## Ownership and rules

New file(s) only under `P/DirectedUST/Infrastructure/LimitTheory/` (not inside `HeavyTail/`), ≤ 1500 lines each. Hard rules:
`P/briefs/_hard_rules.md`, verbatim. **Draft exclusively in `P/.lake/probes/W2/`; copy into `DirectedUST/` only once it compiles with
no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`,
`P/DirectedUST/Frozen/`, `P/DirectedUST/Internal/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim) with the constants' dependence; deviations; build/axiom/gate outputs.
