# Rulings and errata

Author rulings `R*`, orchestrator auto-approvals `AUTO-*` (retroactive veto), and source errata.

## Rulings

Author answered Q1–Q3 of PLAN.md §11 on 2026-11-20, choosing the recommended option each time.

- **R1 (Q1, map definitions).** Walk-built. The FUIST map (Def 1.4) is the FUI Mullin map of a
  one-sided simple random walk with its half edges deleted (§2.7, L1879-1905). The directed UST map
  with n edges is the Mullin construction (Thm 2.2) of a uniform quadrant excursion of length 2n.
  Mullin triangulations and maps are built literally as planar combinatorial maps. Prop 2.7 is
  formalized as injectivity of the construction plus "the contour exploration recovers the walk".
  The Benjamini–Schramm identification [She16, Che17] and surjectivity onto abstract ST maps are
  cited, not formalized (reported as coverage gaps in RESULTS.md).
- **R2 (Q2, KMT).** Prove the 1-D KMT theorem for the simple ±1 walk in-project, together with
  planar Brownian motion, its strong Markov property and the reflection principle. Prop 7.2 and
  Thms 1.10/1.12 are unconditional. No EXTERNAL inputs in this project.
- **R3 (Q3, disk).** Delete the rebuildable `.lake/build` folders of the five finished projects
  (skew-brownian-semiclassical, meander-sublinear-crossings, higher-dim-confluence, complex-sle,
  higher-dim-strong-confluence). Sources, git history and shared Mathlib builds stay untouched.
- **R0 (standing instructions, 2026-11-20).** No `sorry` in the final code; at most two Sonnet
  subagents at once; audits by Sonnet; Fable only for especially hard code; follow the
  lean-orchestrator and build-proof-dependency-graph skills; reuse of DLQG1 allowed; batch approvals
  and auto-approve obvious decisions (policy in CLAUDE.md "Approvals").

## AUTO approvals

(none yet)

## Source errata

(none yet)
