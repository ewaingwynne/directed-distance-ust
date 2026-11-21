# Audit brief AU-P2: sealed anchor `DirectedUST.prop_3_5` (Prop 3.5: a.s. infinitely many simultaneous running minima)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/directed-distance-ust`. You did not write any of the code
you audit. Follow the skill `~/.claude/skills/lean-statement-audit/SKILL.md` exactly (read it in full first), for a **sealed
theorem**. Read `P/CLAUDE.md` and `P/ERRATA.md` (AUTO-5, AUTO-16, R4). Do not spawn subagents.

## Target and baseline

- Manifest entry `thm.prop_3_5.v1` in `P/frozen-anchor-manifest.json` (state `SEALED`, ABI hash, implementation
  `DirectedUST.Internal.prop_3_5` in `DirectedUST.Internal.Anchors.Prop_3_5`).
- Frozen file `P/DirectedUST/Frozen/Anchors/Prop_3_5.lean`; its approved `DRAFT_SORRY` baseline is the version at commit
  `d7c2a47` (`git -C P show d7c2a47:DirectedUST/Frozen/Anchors/Prop_3_5.lean`). The seal commit is `bb26f4a`.
- Source: `P/source/paper.txt` §3 (Def 3.3, Prop 3.5 and its proof (3.4)–(3.5); formulas in `P/source/arxiv-2609.22514v1/*.tex`).
  Source audit: `P/review/source-audit/S3.md` (Prop 3.5 items). The statement surface was approved by the author (R4); the
  definitions `walkLaw`, `uniformStep`, `Step`, `walkAt`, `simultaneousRunningMinTimes`, `IsSimultaneousRunningMin` were audited at M1
  (`P/review/audits/AU-M1-surface-{A,B,C}.md`) — bind to those audits if the definition bytes are unchanged since the freeze
  (check `git -C P log --oneline -- <file>`), otherwise audit them.

## Tasks (skill: pin → reconstruct → verify bytes → five-bin table → semantic closure → seal/axioms)

1. Pin identity: path, export, kind, ABI (`python3 -I tools/leanprobe.py abi DirectedUST.Frozen.Anchors.Prop_3_5 DirectedUST.prop_3_5`
   against the manifest).
2. Reconstruct Prop 3.5 independently from the source, then the five-bin binder table for the frozen statement (the statement
   has no binders; check that `walkLaw` is the law of the one-sided simple random walk and that the set is exactly the source's S of
   simultaneous running minimum times, including whether time 0 counts); fail on EXCESS.
3. Inhabitation: `walkLaw` is a probability measure (transient check of its instance); the conclusion is not vacuous.
4. Seal: the only change from the baseline is the proof body `by exact DirectedUST.Internal.prop_3_5`
   (`git -C P diff d7c2a47 bb26f4a -- DirectedUST/Frozen/Anchors/Prop_3_5.lean` and the import line the seal adds); compile
   `lake build DirectedUST.Frozen.Anchors.Prop_3_5` and `python3 -I tools/leanprobe.py axioms DirectedUST.Frozen.Anchors.Prop_3_5 DirectedUST.prop_3_5`.
5. Provider sanity (no smuggling): read `P/DirectedUST/Internal/Anchors/Prop_3_5.lean`, `P/DirectedUST/Internal/Prop35/*.lean` and
   `P/DirectedUST/Infrastructure/Walk/IIDShift.lean`; confirm no hypothesis is assumed that the source proves, no `Prop` package
   without a non-vacuity lemma, no draft anchor or other provider imported; check the deterministic-time Markov lemma
   `prob_inter_shiftN` and the renewal inequality are sound (AUTO-16).

Transient Lean checks go in `P/.lake/probes/AU-P2/` (delete afterwards). Build commands:
`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/AU-P2/X.lean`.

## Output

Write `P/review/audits/AU-P2-prop-3-5.md`: the verdict lines of the skill (`DECLARATION_FIDELITY`, five-bin table, inhabitation,
`SEAL`, `AXIOMS`, final `STATUS: PROVED | FAIL`), each with the commands and outputs that support it, and any finding. Do not edit
any other file; do not commit. Hard rules: `P/briefs/_hard_rules.md`. Final message: the verdict lines and any finding.
