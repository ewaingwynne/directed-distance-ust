# Audit brief AU-LG2: the internal class predicates `IsLeftClass`, `IsRightClass` (and `IsGeo12`, `ccwArc`, `DirPath`, `IsPath12`) against the paper

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/directed-distance-ust`. You did not write the code you audit. Follow the **definition audit** part of the skill
`~/.claude/skills/lean-statement-audit/SKILL.md` (read it in full first: literal definition vs characterization-defined object; body and carrier checks; fail-closed). Read `P/CLAUDE.md`,
`P/ERRATA.md` (AUTO-12, AUTO-15, AUTO-22). Do not spawn subagents.

Target: `P/DirectedUST/Infrastructure/Mullin/Geodesic/Classes.lean` (`SameVtx`, `DirPath`, `IsPath12`, `IsGeo12`, `ccwArc`, `IsLeftClass`, `IsRightClass`; its module docstring documents
the transcription) and the restriction layer it relies on, `.../Geodesic/Restrict.lean`. These are not frozen anchors, but the Lemma 2.19 provider will use them to state the bijection Φ
between `{w ∈ A_{ℓ,r} : |leftmost geodesic| = s}` and pairs of encoding walks in `M^L_{ℓ,s} × M^R_{s,r}`; an unfaithful class would make that bijection prove the wrong thing. Source:
`P/source/paper.txt` §2.6, Lemma 2.19 and the definitions of `M^L_{ℓ,s}`, `M^R_{s,r}` (~L1682-1704), Defs 2.14, 2.15 (~L1440-1540); formulas in `P/source/arxiv-2609.22514v1/*.tex`;
design `P/review/plans/L219-design.md` §1–§3 (in particular the role of the classes in the chain) and the frozen definitions they use (`P/DirectedUST/Frozen/{MullinMap,Boltzmann,Geodesic}/*`:
`mullinMap`, `MData.orient`, `restSeg`, `baSeg`, `IsA`).

## Tasks

1. Reconstruct the paper's classes `M^L_{ℓ,s}` and `M^R_{s,r}` (all four conditions, including which marks the maps carry and the "the ccw arc is the unique geodesic" clause), then check
   each Lean predicate clause by clause: carriers (walks vs maps, the `mullinMap` encoding), boundary counts (`IsA ℓ 0`, `IsA s r`), the geodesic notion (`IsGeo12` = shortest directed
   path from `x¹` to `x²` in `E_m = m.orient`, with tails/heads as `σ`-orbits), `ccwArc` (= the counterclockwise boundary arc from `x¹` to `x²`), uniqueness, `1 ≤ s`, and the extra
   conjunct `m.baSeg.length = s` in `IsRightClass` (is it implied, and is it faithful?).
2. Check that `IsGeo12` and `DirPath` agree with the frozen notion of distance used by the anchor (`MullinVertex.dist` / DLQG1 `sdp` on the frozen quiver), at least by a transient Lean
   example on a small map or a precise argument.
3. Non-vacuity: the four instance lemmas `isLeftClass_one/two`, `isRightClass_one_zero/one_one` are real `mullinMap` instances (check by reading them).
4. Evaluation: by `#eval` on all walks of length ≤ 6, compare the Lean predicates (made decidable in a transient probe if needed) with the paper's classes as computed by
   `P/tools/ref/geodesic.py` (or your own independent implementation).

Transient Lean checks go in `P/.lake/probes/AU-LG2/` (delete afterwards).

## Output

Write `P/review/audits/AU-LG2-classes.md`: per predicate a verdict `FAITHFUL | FAIL: reason`, the evidence, and any recommended correction (exact Lean text). Do not edit any other file;
do not commit. Hard rules: `P/briefs/_hard_rules.md`. Final message: the verdicts and any finding.
