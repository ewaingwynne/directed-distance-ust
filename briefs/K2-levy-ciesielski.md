# Brief K2: the Lévy–Ciesielski limit is a Brownian motion on [0,1] (Brownian layer, part 2)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`,
`P/review/plans/KMT-design.md` §§2.1, 5, 7, and the landed K1 modules
`P/DirectedUST/Infrastructure/Brownian/{Schauder,SchauderCovariance,GaussianMax}.lean` (read-only for you;
do not edit them — if you need a small extra lemma about Schauder functions, put it in your own file).
Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): source-independent infrastructure (ruling R2).

## Goal (bounded)

On the product space `Ω₀ := ℕ × ℕ ⊕ Unit → ℝ` (or `ℕ → ℝ` with a pairing; your choice, documented) with
`Measure.infinitePi (fun _ => gaussianReal 0 1)`, define the Lévy–Ciesielski process on `[0,1]`
(`B t ω := lim_m lcPartialSum (ξ₋₁ ω) (ξ · · ω) m t` on the a.s. event of `ae_exists_continuous_tendstoUniformly`,
with a measurable modification off it — e.g. `0` there, as a measurable `if` on a measurable event; prove the event
measurable) and prove:

1. **measurability**: each `B t` is measurable, and `ω ↦ (t ↦ B t ω)` is measurable into the path space you choose
   (`ℝ → ℝ` with the product σ-algebra is enough for `IsBrownianReal`);
2. **Gaussian finite-dimensional laws**: for every finite `I ⊆ [0,1]`, `(B t)_{t∈I}` is a centered Gaussian vector
   with covariance `min s t` — via: each partial sum vector is a centered Gaussian vector (finite linear image of
   independent standard Gaussians), covariances converge (`schauder_covariance_tendsto`), a.s. convergence of the
   vectors, and a "limits of centered Gaussian vectors with converging covariance are Gaussian" lemma (characteristic
   functions; prove it if Mathlib lacks it — about 300 lines per KMT-design §8.3);
3. **`IsBrownianReal` on `[0,1]`**: in the form KMT-design §2.1 calls `IsBrownianRealOn 1` for the process
   `t ↦ B (min t 1)` indexed by `ℝ≥0`, i.e. finite-dimensional laws equal to Mathlib's
   `BrownianReal.projectiveFamily I` for `I ⊆ [0,1]`, and a.s. continuous paths (use
   `IsGaussianProcess.isPreBrownianReal_of_covariance` or the `HasLaw`/projective-family characterization Mathlib
   provides — read `Mathlib/Probability/BrownianMotion/*.lean` first and match its exact definitions).

Not in this packet (K3): gluing to `ℝ≥0`, `exists_wiener`, two-sided and planar versions.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.Brownian.<Module>`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Infrastructure.Brownian.<Module> <FullDeclName>` for every main
theorem (standard three axioms only); `tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only under `P/DirectedUST/Infrastructure/Brownian/` (e.g. `GaussianLimit.lean`, `LevyCiesielski.lean`;
≤ 1500 lines each). Namespace `DirectedUST.Infrastructure.Brownian`. Hard rules: `P/briefs/_hard_rules.md`, verbatim.
**Draft exclusively in `P/.lake/probes/K2/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`. A
`sorry` in a tracked path — even for one build — violates hard rule 2.** Delete `P/.lake/probes/K2/` at the end. Do not
touch `P/.lake/probes/surface/` or `Infrastructure/KMT/`. Stop condition: if a component does not close within a
reasonable effort, land what is sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim); build/axiom/gate outputs; what K3 must still do.
