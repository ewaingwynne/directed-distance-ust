# Audit brief AU-P3: sealed anchor `DirectedUST.prop_2_7` (Prop 2.7: the Mullin bijection)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/directed-distance-ust`. You did not write any of the code
you audit. Follow the skill `~/.claude/skills/lean-statement-audit/SKILL.md` exactly (read it in full first), for a **sealed
theorem**. Read `P/CLAUDE.md` and `P/ERRATA.md` (R1, AUTO-1, AUTO-2, AUTO-3, AUTO-17, R4). Do not spawn subagents.

## Target and baseline

- Manifest entry `thm.prop_2_7.v1` in `P/frozen-anchor-manifest.json` (state `SEALED`, ABI hash, implementation
  `DirectedUST.Internal.prop_2_7` in `DirectedUST.Internal.Anchors.Prop_2_7`).
- Frozen file `P/DirectedUST/Frozen/Anchors/Prop_2_7.lean`; its approved `DRAFT_SORRY` baseline is the version at commit
  `96fbbf5` (`git -C P show 96fbbf5:DirectedUST/Frozen/Anchors/Prop_2_7.lean`). The seal commit is `3bb8ba0`.
- Source: `P/source/paper.txt` §2.1–2.2 (Def 2.1 the Mullin procedure, Defs 2.4–2.6, Prop 2.7; formulas in `P/source/arxiv-2609.22514v1/*.tex`).
  Source audit: `P/review/source-audit/S1.md`, `S2.md` (Prop 2.7 items). The statement surface was approved by the author (R4; AUTO-1: the full
  bijection for intrinsic Mullin maps, three conjuncts; AUTO-3: `ba` a simple path in Def 2.5). The definitions `mullinMap`, `MMap`, `MMap.IsMullin`,
  `MData.IsMullin`, `MMap.size`, `MMap.encodingWalk`, `MMap.Iso` and their `MData` helpers were audited at M1 (`P/review/audits/AU-M1-surface-{A,B,C}.md`)
  — bind to those audits if the definition bytes are unchanged since the freeze (check `git -C P log --oneline -- <file>`), otherwise audit them.
  The design `P/review/plans/COMB-design.md` §1.3 records exhaustive evaluation evidence for the frozen definitions.

## Tasks (skill: pin → reconstruct → verify bytes → five-bin table → semantic closure → seal/axioms)

1. Pin identity: path, export, kind, ABI (`python3 -I tools/leanprobe.py abi DirectedUST.Frozen.Anchors.Prop_2_7 DirectedUST.prop_2_7`
   against the manifest).
2. Reconstruct Prop 2.7 independently from the source and AUTO-1/AUTO-3, then the five-bin binder table for each of the three conjuncts
   (universe/`Type` of `D`, `DecidableEq` instances, the `MMap.point` size-0 case, which isomorphism notion); fail on EXCESS.
3. Inhabitation: `MMap.IsMullin` is satisfiable (e.g. `mullinMap xs` for a short `xs`, by a transient example using the sealed theorem), and conjunct 2's
   hypothesis covers maps over an arbitrary dart type `D`, not only `MDart`.
4. Seal: the only change from the baseline is the proof body `by exact DirectedUST.Internal.prop_2_7`
   (`git -C P diff 96fbbf5 3bb8ba0 -- DirectedUST/Frozen/Anchors/Prop_2_7.lean` and the import line the seal adds); compile
   `lake build DirectedUST.Frozen.Anchors.Prop_2_7` and `python3 -I tools/leanprobe.py axioms DirectedUST.Frozen.Anchors.Prop_2_7 DirectedUST.prop_2_7`.
5. Provider sanity (no smuggling): read `P/DirectedUST/Internal/Anchors/Prop_2_7.lean` and `P/DirectedUST/Internal/Prop27/Assembly.lean`, and
   skim the infrastructure they rest on (`P/DirectedUST/Infrastructure/Mullin/{Generic,Procedure}/*.lean`, ≈15.8k lines: check the headline theorems
   `iso_of_encodingWalk_eq`, `mullinMap_isMullin`, `mullinMap_size`, `mullinMap_encodingWalk`, `mmap_encodingWalk_iso_invariant` and that no
   hypothesis is assumed that the source proves; note any unused/dead conditional helper — STATUS records `iso_of_encodingWalk_eq_of_props` as dead
   code with unsatisfiable hypotheses); confirm no draft anchor or other provider is imported.

Transient Lean checks go in `P/.lake/probes/AU-P3/` (delete afterwards). Build commands:
`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/AU-P3/X.lean`.

## Output

Write `P/review/audits/AU-P3-prop-2-7.md`: the verdict lines of the skill (`DECLARATION_FIDELITY`, five-bin table, inhabitation,
`SEAL`, `AXIOMS`, final `STATUS: PROVED | FAIL`), each with the commands and outputs that support it, and any finding. Do not edit
any other file; do not commit. Hard rules: `P/briefs/_hard_rules.md`. Final message: the verdict lines and any finding.
