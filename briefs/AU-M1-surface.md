# Brief AU-M1-surface-<X>: refute-first statement audit of the frozen-candidate surface (part <X>)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/directed-distance-ust`. You wrote none of the
code under review. Follow the skill `~/.claude/skills/lean-statement-audit/SKILL.md` (read it fully first: the five-bin
binder test, the definition verdict block, semantic closure, fail-closed posture). Do not spawn subagents. You edit no
source and no Lean file.

## Under audit

The exact candidate bytes `P/.lake/probes/surface2/Surface.lean` (sha256 given in the launch message; recompute it
first and stop on mismatch). It contains every declaration that will be frozen: 171 definitions and 21 theorem anchors
(theorem bodies are `sorry` — only the statements are under audit). Supporting material (evidence only, never
authority): `P/review/plans/surface-statements.md` (author's table), `P/review/plans/statements.md` (D2 design),
`P/review/plans/carriers.md` (D1), `P/review/plans/surface-carriers.md` (F0a), the oracle validations described there.

## Authority

The source: `P/source/arxiv-2609.22514v1/*.tex` (formulas), `P/source/paper.txt` (locators), the PDF for figures; and the
adopted rulings `P/ERRATA.md` (R0–R3, AUTO-1…AUTO-12, E1). Anything not justified by source, standing typing, or a
ruling is EXCESS / FAIL. Prior audits (`P/review/source-audit/S1–S5.md`, `P/review/audits/D1A.md`) are evidence of known
source issues, not authority.

## What to do

1. **Theorem anchors in your part** (launch message): for each, reconstruct the source statement independently from the
   TeX (premises, quantifier order, constant scope, conclusion, normalizations), then the **five-bin binder table**
   (SOURCE/STANDING/TYPING/RULED/EXCESS) with one row per expanded binder (expand project predicates such as
   `IsBusemann`, `IsCouplingSeq`, `KMTMoment`, `IsStrictStableUpwardLevyLaw`, `MData.IsMullin`, …), and the comparison of
   conclusion, quantifiers, constants, exponents, windows. Verdict PASS/FAIL per anchor.
2. **Definitions in your part**: for each (group trivial helpers, but every definition must be covered), the definition
   verdict block (BODY_MATCH / PUBLIC_CARRIER / WELL_DEFINEDNESS / CHARACTERIZATION / CHOICE_INDEPENDENCE /
   DEFINITION_VERDICT). Look hard for: default/junk branches observable on the public carrier (AUTO-12 requires
   bounded indices where the source index is bounded); characterizations used as definitions (forbidden unless the
   ∃! is proved — e.g. "leftmost" must be the literal boundary arc, AUTO-12); choice without a proved ∃!; invented
   semantics outside the source domain; off-by-one in time indices (step j builds Δ_j from t_{j−1}); clockwise/left
   conventions; recoloring in infinite maps; the corrected window rule (AUTO-4); the walk-built carriers of R1.
3. **Exact-type checks**: for at least the theorem anchors of your part, write a transient module probe in
   `P/.lake/probes/AU-<X>/` that copies `Surface.lean` and appends `example : <your independently reconstructed type> :=
   DirectedUST.<anchor>` (or the converse direction) for the anchors where your reconstruction differs syntactically,
   to confirm (in)equivalence; run `cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean
   .lake/probes/AU-<X>/T.lean`. Small `#eval` sanity checks of definitions on concrete walks are welcome. Delete the
   probe directory at the end.
4. **Non-vacuity**: for each premise-carrying anchor, is the premise satisfiable by the real objects (cite the landed or
   planned witness: `exists_twoSidedPlanarBM` in `P/DirectedUST/Infrastructure/Brownian/Planar.lean`, measurable
   Busemann version in Thm 1.5, `exists_kmt_coupling` planned, etc.)? A vacuous anchor is a FAIL.

## Output

`P/review/audits/AU-M1-surface-<X>.md`: header with the sha256 you verified; per-anchor sections (source
reconstruction, binder table, verdict); definition verdict blocks; findings numbered `<X>-1, <X>-2, …` with severity
BLOCKER / MAJOR / MINOR, exact Lean line numbers, source locator, and a concrete correction; a summary table
(anchors PASS/FAIL, definitions PASS/FAIL, counts of EXCESS binders); author-decision items you think are genuinely
open (with a recommendation).

## Ownership and rules

Create only `P/review/audits/AU-M1-surface-<X>.md` and transient files in `P/.lake/probes/AU-<X>/`. Hard rules:
`P/briefs/_hard_rules.md`, verbatim. Never edit `Surface.lean` or anything in `P/.lake/probes/surface*/`.

## Handoff

Path; sha256 verified; verdict counts; BLOCKER/MAJOR findings one line each; what you could not check.
