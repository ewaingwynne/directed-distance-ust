# Brief K-S1: go/no-go spike — invariant measures of Feller kernels (Krylov–Bogolyubov) for the KMT route

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`
and `P/review/plans/KMT-design.md` (§§1, 3, 4 item KM2b, 7, 8). Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): source-independent infrastructure for the KMT coupling
(ruling R2); this spike decides between KMT route (b) (Chatterjee 2012) and the fallback route (a).

## Goal (bounded)

Land, sorry-free, in `P/DirectedUST/Infrastructure/KMT/`:

1. **Krylov–Bogolyubov for Feller Markov kernels** on a Polish (or at least `ℝ^d`-like, e.g.
   `EuclideanSpace ℝ (Fin 2)` or `ℝ × ℝ`) space: if `κ : Kernel E E` is a Markov kernel whose map
   `x ↦ κ x` is continuous into `ProbabilityMeasure E` (weak topology), and for some `x₀` the Cesàro averages
   `(1/N) Σ_{n<N} (κ^n)(x₀)` form a tight family, then there exists a probability measure `μ` with
   `μ.bind κ = μ` (state it with Mathlib's kernel/measure API: `Measure.bind`, `Kernel.comp`, `ProbabilityMeasure`,
   Prokhorov `isCompact_closure_of_isTightMeasureSet` or whatever the exact Mathlib names are — search Mathlib
   first). Also: the invariant measure can be taken as a weak limit point of the Cesàro averages.
2. **The concrete chain of KMT-design KM2b**: for `e ∈ (0,1)` and a continuous bounded positive-semidefinite
   `A : ℝ² → Matrix (Fin 2) (Fin 2) ℝ`, the kernel `x ↦ law of (1−e)x + √(2e A(x)) g` with `g` standard
   Gaussian on ℝ² is Feller, and if `A ≤ b·I` then the sub-Gaussian bound
   `∫ exp⟪θ, x⟫ dν ≤ exp(B|θ|²)` (for a suitable `B` depending on `b`) is preserved by one step, hence holds for
   all iterates and Cesàro averages from `x₀ = 0`, which gives tightness and (by lower semicontinuity of
   `ν ↦ ∫ exp⟪θ,x⟫ dν` under weak convergence) the bound for the invariant measure.

Item 2 may use a simpler special case if that is all KM2b needs (the design notes that `A = v vᵀ` has rank
one in the uses); say exactly what you proved and how it maps onto KM2b.

## Stop condition

Budget: one focused attempt (roughly the size estimate, ~800–1500 lines). If item 1 does not close, stop and
write down precisely which Mathlib facts are missing or which step fails (this is the "no-go" evidence);
land only sorry-free files, and keep unfinished drafts out of `DirectedUST/` (put nothing tracked that does
not compile without `sorry`).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.KMT.<Module>`
for each module you create; `python3 -I tools/leanprobe.py axioms DirectedUST.Infrastructure.KMT.<Module> <Decl>`
for every main theorem (only `propext`, `Classical.choice`, `Quot.sound` allowed); `tools/check.sh --quick`.
Check `df -h ~` before building; stop if less than 5 GB would remain.

## Ownership and rules

Files: `P/DirectedUST/Infrastructure/KMT/KrylovBogolyubov.lean`, `P/DirectedUST/Infrastructure/KMT/FellerChain.lean`
(split further if a file would exceed 1500 lines; any new file must stay under `Infrastructure/KMT/`). Hard
rules: `P/briefs/_hard_rules.md`, verbatim (module files; no `sorry` ever in tracked files; check global names
against Mathlib/DLQG1/project before defining). Another agent is writing files in `P/.lake/probes/surface/` —
do not touch them.

## Handoff

Files; main theorem statements (verbatim); build/axiom/gate outputs; GO or NO-GO verdict for route (b) with
the reasons; what remains of KM2b after this spike, with sizes.
