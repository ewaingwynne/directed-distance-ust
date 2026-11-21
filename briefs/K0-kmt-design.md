# Brief K0: design spike for planar Brownian motion and the 1-D KMT coupling (front C)

You are a Sonnet design agent for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read
`P/CLAUDE.md`, `P/PLAN.md` (§§5, 7: I11–I13, phase M10), `P/ERRATA.md` (R2, AUTO-9, AUTO-10),
`P/review/source-audit/S5.md` (§7 audit: what Prop 7.2, Lemma 7.3 and Thm 1.12 consume),
`P/review/plans/statements.md` §§2.3, 3.9, 3.10, 4.1 (the proposed Brownian premise
`IsTwoSidedPlanarBM`, the coupling package `IsCouplingSeq`, Lemma 7.3's reading), and the relevant
source: `P/source/paper.txt` L4390-4693 (`Universality.tex`) and the [GHS20] proof of its Lemma 2.2
(`P/source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex`, `lem-sg-map-event`,
`lem-bm-bad-cell`). Do not spawn subagents.

Off-frontier reason (recorded): Brownian motion and KMT are source-independent infrastructure needed by
Def 1.11, Prop 7.2, Lemma 7.3 and Thm 1.12, they are the largest single risk of the campaign (PLAN §9.3),
and they do not depend on any frozen declaration.

## Goal

A design document `P/review/plans/KMT-design.md` that fixes, before any code is written:

1. **Exact infrastructure statements** (elaborated in transient probes) for: existence of standard
   1-D Brownian motion with continuous paths on ℝ≥0 as a probability measure on `C(ℝ≥0, ℝ)` satisfying
   Mathlib's `IsBrownianReal`; two-sided and planar versions (two independent two-sided BMs L, R) matching
   `IsTwoSidedPlanarBM` of statements.md (propose corrections to that predicate if needed); the Markov and
   strong Markov property at stopping times in the form [GHS20, `lem-bm-bad-cell`] needs; Brownian scaling;
   the reflection principle / Gaussian tail bound for `sup_{[0,1]} |B|`; and **the 1-D KMT theorem for the
   simple ±1 walk** in the form Prop 7.2 consumes ((7.9): a coupling of S|[0,n] and B|[0,n] with
   `E exp(b₀ max_{j ≤ n} |S_j − B_j|) = O(n^{b₁})`, constants depending only on the law), and the planar
   corollaries obtained by the 45° rotation (√2·Z vs a planar BM; Z̃ vs a planar BM; S5 §Prop 7.2).
2. **The proof route for KMT** with a packet breakdown. Compare at least (a) the classical dyadic
   construction with a Tusnády-type quantile coupling of the symmetric binomial with the Gaussian
   (KMT 1975/76; Bretagnolle–Massart 1989; the exposition in Lawler–Limic, *Random Walk: A Modern
   Introduction*, Ch. 7, which GHS20 cites as "[Theorem 7.1.1] for the precise version which we use"),
   (b) Chatterjee's Stein's-method proof for the simple random walk (2012), (c) any route that produces the
   walk *from* the Brownian motion (so BM existence is needed once). Choose the route with the least
   unavailable machinery given Mathlib 9d581dff (check what exists: `gaussianReal`, `Measure.infinitePi`,
   `IsBrownianReal`, Kolmogorov-condition processes, conditional distributions/kernels, binomial PMFs,
   Stirling, local CLT — read the Mathlib sources in `P/.lake/packages/mathlib/Mathlib/Probability/`), and
   state every lemma of the route with a size estimate (S < 500 lines, M < 3000, L < 10000).
3. **Brownian motion construction**: Lévy–Ciesielski (Schauder basis + i.i.d. Gaussians, uniform convergence
   a.s. gives continuity directly) vs Kolmogorov–Chentsov (not in Mathlib); show how `IsBrownianReal`
   (Gaussian process with covariance min(s,t), a.s. continuous) is verified; the strong Markov property by
   dyadic approximation of stopping times; the reflection principle (or a cruder maximal inequality that
   suffices for (7.11) and `lem-bm-bad-cell`: say exactly which bounds are consumed).
4. **What Lemma 7.3 and Prop 7.2 need from this layer**, item by item (the event E^n (7.10)-(7.13), the
   argument of `lem-bm-bad-cell`), so no unneeded generality is built.
5. A packet plan (K1, K2, …) with dependencies, owned files under `DirectedUST/Infrastructure/Brownian/`
   and `DirectedUST/Infrastructure/KMT/`, sizes, and which packets are Fable candidates (only if a Sonnet
   attempt is likely to fail; justify).

## Method

Elaborate every proposed statement in transient module probes under `P/.lake/probes/K0/`
(`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/K0/X.lean`;
`sorry` allowed only in these untracked probes; delete the directory at the end). Numerics (optional but
encouraged for the quantile coupling constants): `~/.local/micromamba/envs/num/bin/python -I`.

## Output

`P/review/plans/KMT-design.md` with: summary and recommendation; exact statements (verbatim elaborated);
route comparison; lemma-by-lemma plan with sizes; packet plan; risks; open questions.

## Ownership and rules

Create only `P/review/plans/KMT-design.md` and transient files in `P/.lake/probes/K0/`. Hard rules:
`P/briefs/_hard_rules.md`, verbatim. Another agent is concurrently writing files in
`P/.lake/probes/surface/` — do not touch them.

## Handoff

Path; 15-line summary (route, total size, biggest risks); open questions.
