# Brief K14: Chatterjee's Lemma 5.1 and the 1-D KMT theorem (measure and kernel forms)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`,
`P/review/plans/KMT-design.md` §§2.3 (`IsKMTCoupling1`, `kmt_1d`, `kmt_1d_kernel`), 4 (KM4), 6, 7, and the source: Chatterjee
arXiv:0711.0501v3, `P/source/secondary/chatterjee-arxiv-0711.0501v3/embedding10.tex`, §5 (Lemma 5.1 `\label{mainlmm}`, ~line
1127, and its proof). Build on the landed modules (read-only for you): `P/DirectedUST/Infrastructure/KMT/{TusnadyTop,BridgeCoupling,
Glue,BridgeGaussian,PinnedWalk,Rademacher}.lean` (`tusnady_top`, `bridge_coupling`, `IsBridgeLaw`, gluing) and
`P/DirectedUST/Infrastructure/Brownian/{Wiener,Planar}.lean` (`exists_wiener` on the continuous-path subtype `ContPath`,
`isBrownianReal_wB`, Mathlib's `IsBrownianReal`). Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): source-independent KMT infrastructure (R2, AUTO-11), consumed by Prop 7.2
(couplings with the exponential moment (7.9)) and the non-vacuity theorem `exists_kmt_coupling` (K15).

## Goal (bounded)

1. **Lemma 5.1** (skeleton form): universal `B > 1`, `λ > 0` such that for every `n ≥ 1` there is a probability space
   carrying i.i.d. symmetric ±1 steps `ε` and a centered Gaussian vector `(Z_0..Z_n)` with covariance `i ∧ j` with
   `E exp(λ|S_n − Z_n|) ≤ B` and `E exp(λ max_{k≤n} |S_k − Z_k|) ≤ B exp(B log n)`. Route as in the source: couple `S_n` with
   `Z_n` (Thm 3.1 = `tusnady_top`), then given `S_n = a` glue the bridge coupling of Thm 4.1 (`bridge_coupling`), and use
   `Y_i = Z_i + (i/n) Z` with the identity that a Brownian-bridge skeleton plus `(i/n)·` an independent `N(0,n)` is a
   Brownian-motion skeleton (covariance `i ∧ j`).
2. **`kmt_1d`** (measure form, KMT-design §2.3): constants `b₀ > 0, b₁ ≥ 0, K > 0` first, then for every `n ≥ 1` a coupling of
   the steps with a **Brownian motion `B` on `ℝ≥0`** (not just its skeleton), with
   `E exp(b₀ max_{j ≤ n} |S_j − B_j|) ≤ K n^{b₁}`: extend the Gaussian skeleton to a path by sampling the Brownian path from its
   values at integer times (Brownian bridges between integers, or `condKernel` of the Wiener measure given the skeleton —
   choose whichever closes with the landed Wiener construction) and state `IsBrownianReal` for the path process.
3. **`kmt_1d_kernel`** (kernel form: the walk is a Markov-kernel image of the Brownian path, so that several walks can be
   glued over one Brownian motion in K15). **Carrier correction:** the design states it for a measure on `ℝ≥0 → ℝ` with the
   product σ-algebra, but `IsBrownianReal` there is unsatisfiable (a.e. continuity is not product-measurable; see the K3
   handoff: `exists_wiener` is stated on `ContPath`). State the kernel form on `ContPath` (or for an arbitrary probability
   space carrying a Brownian motion `B` with continuous paths, with the kernel taking the skeleton `(B_0, …, B_n)` as input),
   prove it, and prove its premise is satisfiable by the landed Wiener measure. Document the exact form.

If a design statement is wrong, follow the source and the landed carriers and say so. If item 3 does not close, land items
1–2 and report the obstruction precisely.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.KMT.<Module>`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Infrastructure.KMT.<Module> <FullDeclName>`; `tools/check.sh --quick`.
Check `df -h ~` before building.

## Ownership and rules

New file(s) only, under `P/DirectedUST/Infrastructure/KMT/` (e.g. `Skeleton.lean`, `OneDim.lean`, `OneDimKernel.lean`;
≤ 1500 lines each). Namespace `DirectedUST.Infrastructure.KMT`. Hard rules: `P/briefs/_hard_rules.md`, verbatim. **Draft
exclusively in `P/.lake/probes/K14/`; copy into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe
directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`.
Stop condition: land what is sorry-free and report the exact obstruction for the rest.

## Handoff

Files; main statements (verbatim) with the source items they correspond to; deviations (especially the carrier of item 3);
build/axiom/gate outputs.
