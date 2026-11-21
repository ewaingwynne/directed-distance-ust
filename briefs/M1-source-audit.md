# Brief M1-S<k>: refute-first source audit of one slice

You are a Sonnet auditor for the Lean formalization in `P = ~/directed-distance-ust` (read its
`CLAUDE.md`, `PLAN.md` §§1–2, 5–6, and `ERRATA.md` rulings R0–R3). Do not spawn subagents. You edit no
source and no Lean file.

## Source

`P/source/arxiv-2609.22514v1.pdf` (89 pp.), its transcript `P/source/paper.txt` (cite `paper.txt:Lx-Ly`),
and the TeX source `P/source/arxiv-2609.22514v1/*.tex`. The transcript garbles formulas: **read every
formula from the TeX** (or the PDF pages via the Read tool with `pages`), and use `paper.txt` only for
line locators. The paper is an unrefereed arXiv preprint: assume nothing is right until you have
checked it. Cited works are not available locally except [GHS20] (`P/source/secondary/`); judge other
cited claims on their mathematical merit and say so. [BG25] has a Lean formalization at
`P/.lake/packages/DirectedDistances` (read-only; `CORRESPONDENCE.md` maps its paper items).

## Slice

Given in the launch message: slice ID `S<k>`, line ranges, the context you must read, and the
numerical checks you must run.

## Method (refute-first)

1. For every numbered result and every unnumbered claim used later: record premises, conclusion,
   quantifier order, which constants depend on what, and the scope of every "a.s." (one event for all
   parameters, or one per parameter?) and of every limit/asymptotic (which variables are fixed, which
   are uniform).
2. Re-derive every displayed formula and every "follows from the definition / by induction / clearly"
   step by hand. Try to break it: degenerate cases (empty arcs, n = 0, x1 = x2, ℓ = 0 or r = 0, a walk
   that never leaves an axis), off-by-one in time indices (step j builds triangle Δ_j from t_{j−1}),
   color conventions (yellow/purple recolored to red/blue in infinite maps), orientation conventions
   (clockwise/counterclockwise, "left of"), half edges vs edges, circularity, quantifier swaps.
3. **Numerical checks.** Use `~/.local/micromamba/envs/num/bin/python -I` (numpy, scipy, mpmath, sympy)
   for every explicit count, identity or probability in your slice: exhaustive enumeration for small n,
   Monte Carlo for asymptotics. Scratch scripts go in `P/.lake/probes/S<k>/`; put the decisive ones
   (abbreviated) in an appendix and delete the directory at the end. If your launch message gives you a
   tracked deliverable script, it is the only tracked file you create.
4. Classify each finding with IDs `S<k>-T*` (typo/notation, unambiguous fix), `S<k>-P*` (mathematical
   gap: say whether the numbered statement can still be true, and give a concrete repair route a Lean
   proof can follow), `S<k>-Q*` (modeling or interpretation choice a formalizer must make: recommend a
   reading and say why), `S<k>-F*` (a statement that is FALSE as written, with a counterexample or a
   decisive numerical refutation; reserve this for real refutations).
5. List every step a Lean proof must supply that the paper leaves implicit (planar topology used
   implicitly, measurability, a.s. events, limits/unions of maps, uniformity, interchange of limits),
   with an honest size guess (S < 500 lines, M < 3000, L < 10000, XL beyond).

## Output

Write `P/review/source-audit/S<k>.md` with:

- **Verdict in brief** (5–15 bullets): per numbered result TRUE / TRUE-WITH-REPAIRS / FALSE / UNCLEAR,
  and the biggest risks.
- **A. Statement records** (one per result/claim, with `paper.txt:Lx-Ly`).
- **B. Step verification** (per proof, step by step; what you re-derived, what failed).
- **C. Findings** (T/P/Q/F items, each with lines, explanation, repair).
- **D. Lean-facing notes**: recommended exact readings for anything in your slice that PLAN.md §6 may
  freeze (binders, quantifier order, carriers, what "a.s.", "converges in law", "with probability
  1 − O_n(n^{-p})" should mean formally), and the implicit steps of item 5.
- **Appendix**: numerical checks (inputs, outputs, tolerance).

## Ownership and rules

Create only `P/review/source-audit/S<k>.md`, the deliverable named in your launch message (if any), and
transient files in `P/.lake/probes/S<k>/`. Hard rules: `P/briefs/_hard_rules.md` (they apply to you
verbatim).

## Handoff

Path of the report; the verdict list; counts of T/P/Q/F findings; anything you could not check.
