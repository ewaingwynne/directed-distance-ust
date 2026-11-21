# Brief K13: Chatterjee's Theorem 4.1 (pinned walk vs Brownian bridge, by induction) for the KMT layer

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`,
`P/review/plans/KMT-design.md` §§4 (KM3), 7, 8 (risk 2: gluing), and the source: Chatterjee arXiv:0711.0501v3,
`P/source/secondary/chatterjee-arxiv-0711.0501v3/embedding10.tex`, §4 "The induction step" (lines ~954–1124; Theorem 4.1
`\label{maincoupling}`, constants (`consts`), the sets `\ma^n_a`, the gluing at `k = ⌊n/2⌋`, the three covariance cases,
the final estimate). Build on the landed modules (read-only for you): `P/DirectedUST/Infrastructure/KMT/TusnadyCond.lean`
(`tusnady_cond`, Thm 3.2), `PermMoment.lean`, `Rademacher.lean` (`walkSum`, `uniformBool`, `sgn`), `TusnadyTop.lean`,
`SteinCoupling.lean`. Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): source-independent KMT infrastructure (R2, AUTO-11).

## Goal (bounded)

1. **A standalone gluing lemma** (KMT-design risk 2): for countable/discrete index sets, given a probability measure on
   `X × Y` and, for each value of the middle coordinate, couplings of the two halves, construct the glued coupling with
   the right marginals and conditional independence of the halves given the middle value (`Measure.bind`/`compProd`
   with discrete index; measurability is free on countable types). State it once, generally, and prove it.
2. **Theorem 4.1** in the form of KMT-design KM3: for every `n ≥ 2` and every allowed value `a` of `S_n`, a probability
   measure `ρ^n_a` on `(Fin (n+1) → ℤ) × (Fin (n+1) → ℝ)` whose first marginal is uniform on pinned walks `\ma^n_a`
   (equivalently: the walk of a uniform random permutation of a ±1 sequence with total `a`, matching `tusnady_cond`'s
   carrier), whose second marginal is the centered Gaussian vector with covariance `(i ∧ j)(n − (i ∨ j))/n` (the Brownian
   bridge skeleton), and `∫ exp(λ max_i |s_i − i a/n − z_i|) dρ ≤ exp(C log n + K λ² a²/n)` for `λ ∈ (0, λ₀)`, with
   universal constants `C, K, λ₀` chosen as in (`consts`) and quantified before `n` and `a`. Write the exact statement
   first in a probe and keep it; if KMT-design's sketch and the source disagree, follow the source and say so.
   Induction on `n` with the split `k = ⌊n/2⌋` (base cases by an independent coupling, as the source does).

If Theorem 4.1 does not close within a reasonable effort, land the gluing lemma and every sorry-free intermediate
(e.g. the covariance identity of the glued Gaussian, the max-decomposition inequality) and report the exact obstruction
and what remains, with a size estimate — this packet is the designated Fable fallback if a Sonnet attempt fails.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.KMT.<Module>`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Infrastructure.KMT.<Module> <FullDeclName>`; `tools/check.sh --quick`.
Check `df -h ~` before building.

## Ownership and rules

New file(s) only, under `P/DirectedUST/Infrastructure/KMT/` (e.g. `Glue.lean`, `BridgeGaussian.lean`, `BridgeCoupling.lean`;
≤ 1500 lines each). Namespace `DirectedUST.Infrastructure.KMT`. Hard rules: `P/briefs/_hard_rules.md`, verbatim.
**Draft exclusively in `P/.lake/probes/K13/`; copy into `DirectedUST/` only once it compiles with no `sorry`.** Delete the
probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`.
Stop condition: land what is sorry-free and report the exact obstruction for the rest.

## Handoff

Files; main statements (verbatim) with the source items they correspond to; deviations; build/axiom/gate outputs.
