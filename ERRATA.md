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

- **AUTO-1 (2026-11-20, D1 OQ1).** Prop 2.7 is formalized in full for intrinsic Mullin maps (Def 2.5 on
  dart structures, with the S1-P2 repair "the arc ∂M(C¹,C²) is a simple path"): f1, f2, f3 are
  bijections, including surjectivity f2∘f1∘f3 = id up to isomorphism. Reason: this is Prop 2.7 as
  printed, and the proofs of Lemmas 2.10 (first claim), 2.16 and 2.19 need it
  (`review/plans/carriers.md` §4, route (b)). R1 excluded only abstract ST maps (Def 1.1 up to
  isomorphism) and the local limit; those stay out. Lemma 2.19 is stated on the encoding walks
  f3(m^L), f3(m^R) (canonical representatives); the exact declaration goes to the statement packet.
  Def 2.1's loop-freeness is a lemma, not an anchor (OQ4).

## Source errata

(none yet)
