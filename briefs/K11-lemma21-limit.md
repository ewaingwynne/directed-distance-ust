# Brief K11: Chatterjee's Lemma 2.1 — the ε → 0 limit (KMT layer)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`,
`P/review/plans/KMT-design.md` §§3, 4 (KM2b), 7, 8, the source lemma and its proof: Chatterjee arXiv:0711.0501v3,
`P/source/secondary/chatterjee-arxiv-0711.0501v3/embedding10.tex`, `\label{schauder}` (Lemma 2.1, lines ~362–450), and the
landed spike `P/DirectedUST/Infrastructure/KMT/{KrylovBogolyubov,SubGaussian,FellerChain}.lean` (read-only for you):
it already gives, for every `e ∈ [0,1]`, an invariant law `μ_e` of the chain `X' = (1−e)X + √(2e)·g·v(X)` with the
uniform sub-Gaussian bound `SubGaussianBound b μ_e` (`exists_invariant_subGaussianBound_rankOne`, `_plane`).
Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): source-independent KMT infrastructure (R2, AUTO-11).

## Goal (bounded)

Prove Chatterjee's Lemma 2.1 in the **rank-one** case `A(x) = v(x) v(x)ᵀ` (continuous `v`, `‖v x‖² ≤ b`) on a
finite-dimensional real inner product space `E` (at least `EuclideanSpace ℝ (Fin 2)`): there is a probability measure
`μ` with (i) `∫ exp⟪θ,x⟫ dμ ≤ exp(b‖θ‖²)` for all `θ` (the `SubGaussianBound` already defined) and (ii) the identity
`E⟪X, ∇f(X)⟫ = E ⟪v(X), Hess f(X) v(X)⟫` (= `E tr(A(X) Hess f(X))` for `A = v vᵀ`) for
  (a) every `f ∈ C²` with `∇f`, `Hess f` bounded and uniformly continuous (the core: Taylor remainder bound
      `|R_e| ≤ ‖Y_e‖² δ(‖Y_e‖)`, uniform moment bounds from the sub-Gaussian bound, a weak cluster point of `μ_e` as
      `e → 0` by tightness/Prokhorov — the same `isTightMeasureSet_of_subGaussianBound` + `SubGaussianBound.of_tendsto`
      machinery — and uniform integrability to pass to the limit; mean zero of `μ_e` if you need it);
  (b) the general `f ∈ C²` with `E|f(X)|², E‖∇f(X)‖², E|⟪v, Hess f v⟫(X)| < ∞`, via the cutoff `f_a(x) = f(x) g(x/a)`
      and dominated convergence — or, if the Thm 1.2 assembly (KMT-design KM2c) only needs a smaller class of test
      functions, prove exactly that class and justify it by quoting where Thm 1.2's proof uses Lemma 2.1 (source lines).
Use Mathlib's Fréchet derivatives (`fderiv`, `iteratedFDeriv`/`fderiv ℝ (fderiv ℝ f)`) or, for `E = ℝ²`, partial
derivatives — choose whichever K12 can consume most easily and document it.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.KMT.<Module>`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Infrastructure.KMT.<Module> <FullDeclName>`; `tools/check.sh --quick`.
Check `df -h ~` before building.

## Ownership and rules

New file(s) only: `P/DirectedUST/Infrastructure/KMT/StationaryMeasure.lean` (+ `StationaryTaylor.lean` etc. if needed;
≤ 1500 lines each). Namespace `DirectedUST.Infrastructure.KMT`. Hard rules: `P/briefs/_hard_rules.md`, verbatim.
**Draft exclusively in `P/.lake/probes/K11/`; copy into `DirectedUST/` only once it compiles with no `sorry`.** Delete the
probe directory at the end. Do not edit existing files; do not touch `P/.lake/probes/surface*/`. Stop condition: land
what is sorry-free and report the exact obstruction for the rest.

## Handoff

Files; main statements (verbatim) with the source lemma they correspond to; which test-function class is proved and why
it suffices; build/axiom/gate outputs.
