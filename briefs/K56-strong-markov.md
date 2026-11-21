# Brief K56: hitting times and the fixed-lag strong Markov increment for Brownian motion

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`,
`P/review/plans/KMT-design.md` §§2.1 (B5), 2.2, 5 ("Strong Markov"), 6, 7 (packets K5, K6, K8), and the landed
modules `P/DirectedUST/Infrastructure/Brownian/*.lean` (read-only for you). Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): source-independent infrastructure (ruling R2), consumed by
`bm_bad_cell` (K8) → Lemma 7.3 (= [GHS20, Lemma 2.2], `lem-bm-bad-cell` in
`P/source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex`).

## Goal (bounded)

1. **K5.** `hitLE B a s` (first time `t ≥ s` with `B t ≤ a`, `⊤` if none) and `isStoppingTime_hitLE` for the natural
   filtration of a process with continuous paths, as in KMT-design §2.1 (B5); also the recursive form `lem-bm-bad-cell`
   needs: `τ_0 = 0`, `τ_k = hitLE B (c r) (τ_{k-1} + r²)` is a stopping time (the start time is itself a stopping time:
   state and prove the version `hitLE` started at a stopping time `σ` plus a constant, or show how the design's
   statement covers it). Also `F_τ` facts you need (Mathlib: `IsStoppingTime.measurableSpace`), and the dyadic
   approximation `τ_m := ⌈2^m τ⌉ / 2^m` (stopping times taking countably many values, `τ_m ↓ τ`).
2. **K6 `strongMarkov_increment`** exactly as in KMT-design §2.1 (B5): for Brownian `B` with continuous paths and
   `τ` an a.s.-finite (or everywhere finite, as stated) stopping time of the natural filtration, `A ∈ F_τ`, `s ≥ 0`,
   `G` Borel: `P (A ∩ {B(τ+s) − B τ ∈ G}) = P A · N(0,s)(G)`. Route: for countably-valued `τ_m` this is the weak Markov
   property (`IsPreBrownianReal.indepFun_shift`/`IsBrownianReal.shift`) summed over values; pass `m → ∞` using
   path continuity (first for `G` replaced by bounded continuous test functions, then a π-λ / regularity argument
   back to Borel `G`, or state the result for closed/open sets first if that is easier and then extend).
   If `hfin : ∀ ω, τ ω ≠ ⊤` is too strong for the consumer (K8 needs τ_k that are finite a.s., since Brownian motion
   hits every level a.s.), additionally prove the version with `∀ᵐ ω, τ ω ≠ ⊤` or with the event intersected with
   `{τ < ⊤}`; document which.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.Brownian.<Module>`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Infrastructure.Brownian.<Module> <FullDeclName>` for every main
theorem; `tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only: `P/DirectedUST/Infrastructure/Brownian/Stopping.lean`, `.../StrongMarkov.lean` (split further if
needed, ≤ 1500 lines each). Namespace `DirectedUST.Infrastructure.Brownian`. Hard rules: `P/briefs/_hard_rules.md`,
verbatim. **Draft exclusively in `P/.lake/probes/K56/`; copy a file into `DirectedUST/` only once it compiles with no
`sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/.lake/probes/surface/` or
`Infrastructure/KMT/`. Stop condition: land what is sorry-free and report the exact obstruction for the rest.

## Handoff

Files; main statements (verbatim); build/axiom/gate outputs; deviations; what K8 can use.
