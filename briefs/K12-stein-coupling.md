# Brief K12: Chatterjee's Lemma 2.2 and Theorem 1.2 (`stein_coupling`) — the abstract coupling of the KMT layer

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`,
`P/review/plans/KMT-design.md` §§2.3 (`IsSteinCoeff`, `stein_coupling`), 4 (KM2c), 7, 8, the source (Chatterjee
arXiv:0711.0501v3, `P/source/secondary/chatterjee-arxiv-0711.0501v3/embedding10.tex`: Thm 1.2 `\label{coupling}` ~line 151,
Lemma 2.2 `\label{devbd}` ~line 451, the proof of Thm 1.2 ~lines 579–640), and the landed modules you build on
(read-only for you): `P/DirectedUST/Infrastructure/KMT/SteinKernel.lean` (K10: Lemma 2.3 for positive continuous densities,
`IsSteinDensity`, `steinLaw`, `integral_comp_steinLaw`, `steinKernel_unique`, `hasLaw_steinLaw`, `steinKernel_pos`, …),
`StationaryMeasure.lean` (K11: `exists_stationary_lemma21(_plane)`, Lemma 2.1 for `A = v vᵀ`, full C² class),
`SubGaussian.lean`, `KrylovBogolyubov.lean` (tightness / Prokhorov / weak-limit lower semicontinuity tools).
Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): source-independent KMT infrastructure (R2, AUTO-11).

## Goal (bounded)

1. **Lemma 2.2** for the rank-one `A = v vᵀ` on ℝ² (that is all Thm 1.2 needs: `v = (√h(x₁), σ)`, so
   `v₁₂ = (√h − σ)²`): for the measure `μ` of Lemma 2.1, `E exp(θ|X₁ − X₂|) ≤ 2 E exp(2θ² v₁₂(X))`, via the moment
   bounds `E(X₁−X₂)^{2k} ≤ (2k−1)^k E v₁₂(X)^k` (identity of Lemma 2.1 applied to `f = (x₁−x₂)^{2k}`, Hölder) and the
   series `Σ θ^{2k}/(2k)! …` as in the source.
2. **Theorem 1.2** `stein_coupling` exactly as stated in KMT-design §2.3 (with `IsSteinCoeff` as defined there: Lipschitz
   `φ`, `deriv φ`). Route as in the source: (a) the case where `W` has a positive continuous density (K10 gives
   `h(w) = E(T | W = w)` via `steinKernel_unique`; `A(x) = v(x) v(x)ᵀ` with `v = (√h(x₁), σ)`; K11 gives `X`; K10's
   converse `hasLaw_steinLaw` with test function `f(x₁,x₂) = Φ(x₁)` shows `X₁ ~ W`; similarly `X₂ ~ N(0,σ²)` (Gaussian
   Stein characterization — prove or find it; K10's `hasLaw_steinLaw` applied to the Gaussian density with `h ≡ σ²` may
   give it directly); Lemma 2.2 and Jensen finish); (b) the general case by smoothing `W_ε = W + εY` (show its density is
   positive, continuous, and satisfies `IsSteinDensity`; `T + ε²` is a Stein coefficient), tightness of the coupled laws
   on ℝ², a weak cluster point as `ε → 0`, marginals by continuity, and the exponential bound by lower semicontinuity
   (no Skorokhod representation needed: `lintegral` of a nonnegative continuous function is lsc under weak convergence —
   the K-S1/K11 files have such lemmas).

If `stein_coupling`'s design statement turns out to be wrong in some detail (e.g. measurability or the `deriv φ` form of
the Stein coefficient at the smoothing step), stop on that point and report precisely; do not weaken it silently.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.KMT.<Module>`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Infrastructure.KMT.<Module> <FullDeclName>`; `tools/check.sh --quick`.
Check `df -h ~` before building.

## Ownership and rules

New file(s) only, under `P/DirectedUST/Infrastructure/KMT/` (e.g. `Deviation.lean`, `SteinCouplingDensity.lean`,
`SteinCoupling.lean`; ≤ 1500 lines each). Namespace `DirectedUST.Infrastructure.KMT`. Hard rules:
`P/briefs/_hard_rules.md`, verbatim. **Draft exclusively in `P/.lake/probes/K12/`; copy into `DirectedUST/` only once it
compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch
`P/.lake/probes/surface*/`. Stop condition: land what is sorry-free and report the exact obstruction for the rest.

## Handoff

Files; main statements (verbatim); deviations from the design statement (with reasons); build/axiom/gate outputs.
