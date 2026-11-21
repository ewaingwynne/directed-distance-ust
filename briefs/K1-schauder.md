# Brief K1: Schauder functions and the Lévy–Ciesielski partial sums (Brownian layer, part 1)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`
and `P/review/plans/KMT-design.md` §§2.1, 5, 7 (packets K1–K3). Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): source-independent infrastructure (ruling R2: planar Brownian
motion is constructed in-project; Mathlib 9d581dff has `IsBrownianReal` but no existence theorem).

## Goal (bounded)

Land, sorry-free, under `P/DirectedUST/Infrastructure/Brownian/`, the deterministic and the elementary
probabilistic part of the Lévy–Ciesielski construction on `[0,1]`:

1. **Schauder functions** `s_{n,k}` (n ≥ 0, 0 ≤ k < 2^n, plus the level −1 function `s(t) = t`), as functions
   `ℝ → ℝ` supported on the dyadic interval `[k 2^{-n}, (k+1) 2^{-n}]`, with `0 ≤ s_{n,k} ≤ 2^{-n/2-1}`, disjoint
   supports at each level (so `Σ_k |a_k| s_{n,k}(t) ≤ 2^{-n/2-1} max_k |a_k|`), continuity.
2. **The interpolation identity** of KMT-design §5: with `I_m(s,t)` the bilinear interpolation of `min(s,t)` on the
   level-`m` dyadic grid of `[0,1]²`, `t·s + Σ_{n<m} Σ_k s_{n,k}(s) s_{n,k}(t) = I_m(s,t)`, and `I_m → min` uniformly on
   `[0,1]²` (so the partial-sum covariance converges to `min(s,t)` without the completeness of the Haar system).
   You may instead prove the covariance identity directly in the form K2 will consume:
   `Σ_{n<m} Σ_k s_{n,k}(s) s_{n,k}(t) + s t → min(s,t)` for all `s, t ∈ [0,1]`; say which form you proved.
3. **Gaussian maxima**: for i.i.d. standard Gaussians `ξ_{n,k}` (on any probability space, `HasLaw … (gaussianReal 0 1)`
   and `iIndepFun`), almost surely `max_{k<2^n} |ξ_{n,k}| ≤ 2·√(n+1)` for all large `n` (any bound `o(2^{n/2})`
   summable in the form needed for uniform convergence is fine; use `measure_ge_le_exp_mul_mgf`/`mgf_gaussianReal`
   and Borel–Cantelli `measure_limsup_atTop_eq_zero` or whatever Mathlib provides), and consequently almost surely
   the partial sums `B^m_t = ξ_{-1} t + Σ_{n<m} Σ_k ξ_{n,k} s_{n,k}(t)` converge **uniformly** on `[0,1]`, with a
   continuous limit (`TendstoUniformly.continuous`).

Not in this packet (K2): Gaussianity of the finite-dimensional laws of the limit and `IsBrownianReal`.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.Brownian.<Module>`
for each module; `python3 -I tools/leanprobe.py axioms DirectedUST.Infrastructure.Brownian.<Module> <FullDeclName>` for
every main theorem (standard three axioms only); `tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

Files: `P/DirectedUST/Infrastructure/Brownian/Schauder.lean`, `.../SchauderCovariance.lean`, `.../GaussianMax.lean`
(split further if needed, ≤ 1500 lines per file, all under `Infrastructure/Brownian/`). Namespace
`DirectedUST.Infrastructure.Brownian`. Hard rules: `P/briefs/_hard_rules.md`, verbatim (module files with
`@[expose] public section` for definitions; no `sorry` ever in tracked files — draft in `P/.lake/probes/K1/` and delete
it at the end; check global names first). Another agent is writing files in `P/.lake/probes/surface/` — do not touch
them. Stop condition: if a component does not close within a reasonable effort, land what is sorry-free and report
the exact obstruction.

## Handoff

Files; main statements (verbatim); build/axiom/gate outputs; what K2 must still do.
