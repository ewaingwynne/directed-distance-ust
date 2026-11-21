# Brief K47: rotation invariance of planar Brownian motion and the Brownian oscillation tail

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`,
`P/review/plans/KMT-design.md` §§2.1, 2.2, 5, 6, 7 (packets K4 and K7), and the landed modules
`P/DirectedUST/Infrastructure/Brownian/*.lean` (read-only for you; reuse `hasLaw_projectiveFamily_of_covariance`,
`hasLaw_of_ae_tendsto` etc.). Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): source-independent infrastructure (ruling R2) consumed by the planar KMT
corollaries (K15) and by Lemma 7.3 (condition (7.11)).

## Goal (bounded)

1. **K4 `isBrownianReal_rotate`** exactly as in KMT-design §2.1 (B3): for independent Brownian motions `X, Y`
   (`IndepFun` of the path-valued maps), `(X+Y)/√2` and `(X−Y)/√2` are Brownian motions and are independent. Route:
   jointly Gaussian finite-dimensional laws, covariance computation, independence from zero cross-covariance (find the
   Mathlib lemma for Gaussian vectors / `IsGaussianProcess.indepFun_of_covariance_eq_zero` or the lemma Mathlib uses
   for `IsPreBrownianReal.indepFun_shift`; adapt it), continuity is pathwise.
2. **K7 `bm_oscillation_tail`** exactly as in KMT-design §2.2:
   `P {ω | ∃ s t, u ≤ s ≤ u+1, u ≤ t ≤ u+1, x < |B s ω − B t ω|} ≤ ofReal (4 * exp (−x²/8))` for every Brownian motion
   `B` (any probability space), `u : ℝ≥0`, `x ≥ 0`. Route (design §5): reduce to `sup_{[0,1]} |W|` for
   `W = B(u+·) − B u` (`IsBrownianReal.shift`), use a.s. continuity to replace the sup by a sup over dyadic times,
   Doob's maximal inequality (`MeasureTheory.maximal_ineq`, discrete time) for the submartingale `exp(λ W_{k2^{-m}})`
   (exponential martingale of a Gaussian random walk with independent increments), `mgf_gaussianReal`, optimize `λ`,
   symmetric bound for `−W`, and the triangle inequality `|B s − B t| ≤ 2 sup |W|`. Any constant pair that gives a bound
   of the form `C exp(−c x²)` is acceptable if you document it and it still makes the union bound in Lemma 7.3 work
   (`n · C exp(−c (log n)²) = O(n^{-p})` for every p) — but the stated `4 exp(−x²/8)` is preferred.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.Brownian.<Module>`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Infrastructure.Brownian.<Module> <FullDeclName>` for every main
theorem; `tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only: `P/DirectedUST/Infrastructure/Brownian/Rotation.lean`, `.../Oscillation.lean` (split further if needed,
≤ 1500 lines each). Namespace `DirectedUST.Infrastructure.Brownian`. Hard rules: `P/briefs/_hard_rules.md`, verbatim.
**Draft exclusively in `P/.lake/probes/K47/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.**
Delete the probe directory at the end. Do not edit existing files; do not touch `P/.lake/probes/surface/` or
`Infrastructure/KMT/`. Stop condition: land what is sorry-free and report the exact obstruction for the rest.

## Handoff

Files; main statements (verbatim); build/axiom/gate outputs; deviations.
