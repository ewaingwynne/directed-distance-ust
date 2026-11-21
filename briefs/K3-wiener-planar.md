# Brief K3: Wiener measure on ℝ≥0 and two-sided planar Brownian motion (Brownian layer, part 3)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`,
`P/review/plans/KMT-design.md` §§2.1, 5, 7, `P/review/plans/statements.md` §2.3 (the premise
`IsTwoSidedPlanarBM` and the non-vacuity theorem `exists_twoSidedPlanarBM`), and the landed modules
`P/DirectedUST/Infrastructure/Brownian/*.lean` (read-only for you). Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): source-independent infrastructure (ruling R2); it supplies the
non-vacuity witness for Thm 1.12 and the Brownian motion of the KMT coupling.

## Goal (bounded)

1. **Gluing.** From countably many independent copies of the K2 process on `[0,1]` (product of copies of
   `lcMeasure` indexed by `ℕ`, or one `infinitePi` over `ℕ × (ℕ × ℕ ⊕ Unit)`), define
   `B_{k+u} = Σ_{j<k} W^{(j)}_1 + W^{(k)}_u` for `u ∈ [0,1]`, prove its paths are continuous on `ℝ≥0` (every path, if
   possible), the covariance `min s t`, the Gaussian finite-dimensional laws, and conclude Mathlib's
   `IsBrownianReal` (use `IsGaussianProcess.isPreBrownianReal_of_covariance` from `Mathlib/Probability/BrownianMotion/Basic.lean`
   now that the covariance is `min s t` on all of `ℝ≥0`).
2. **`exists_wiener`** in the form of KMT-design §2.1: `∃ μ : Measure (ℝ≥0 → ℝ), IsProbabilityMeasure μ ∧
   IsBrownianReal (fun t ω => ω t) μ ∧ ∀ᵐ ω ∂μ, ω 0 = 0 ∧ Continuous ω` (state the exact form you prove; if the
   design's form is awkward, propose the closest faithful variant and say why).
3. **Two-sided planar Brownian motion**: define `IsTwoSidedPlanarBM` exactly as in statements.md §2.3 / KMT-design §2.1
   (four independent one-sided Brownian motions `L(t), L(−t), R(t), R(−t)` for `t ≥ 0`, as one `iIndepFun` over
   `Bool × Bool`), and prove `exists_twoSidedPlanarBM` (a probability space with `L R : ℝ → Ω → ℝ` satisfying it; continuity
   of `L, R` on all of ℝ with `L 0 = R 0 = 0` as an extra conjunct is welcome). **Important:** this predicate and
   theorem will later be frozen as anchors; write them as clean final declarations with docstrings, in their own file
   `Brownian/Planar.lean`, and do not change the predicate's shape without explaining why in the handoff.
4. `IsBrownianRealOn` (KMT-design §2.1) and `IsBrownianReal.isBrownianRealOn`, if they fit naturally; otherwise leave
   them out and say so.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.Brownian.<Module>`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Infrastructure.Brownian.<Module> <FullDeclName>` for every main
theorem; `tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only under `P/DirectedUST/Infrastructure/Brownian/` (e.g. `Wiener.lean`, `Planar.lean`; ≤ 1500 lines each).
Namespace `DirectedUST.Infrastructure.Brownian`. Hard rules: `P/briefs/_hard_rules.md`, verbatim. **Draft exclusively in
`P/.lake/probes/K3/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory
at the end. Do not edit the K1/K2 files or `Infrastructure/KMT/`, and do not touch `P/.lake/probes/surface/`.
Stop condition: land what is sorry-free and report the exact obstruction for anything that does not close.

## Handoff

Files; main statements (verbatim); build/axiom/gate outputs; anything deviating from the design.
