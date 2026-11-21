# Audit brief AU-P4: sealed anchor `DirectedUST.lemma_2_10` (Lemma 2.10: orientation invariance; uniform law of the marks)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/directed-distance-ust`. You did not write any of the code
you audit. Follow the skill `~/.claude/skills/lean-statement-audit/SKILL.md` exactly (read it in full first), for a **sealed
theorem**. Read `P/CLAUDE.md` and `P/ERRATA.md` (R1, AUTO-1, AUTO-2, AUTO-17, R4). Do not spawn subagents.

## Target and baseline

- Manifest entry `thm.lemma_2_10.v1` in `P/frozen-anchor-manifest.json` (state `SEALED`, ABI hash, implementation
  `DirectedUST.Internal.lemma_2_10` in `DirectedUST.Internal.Anchors.Lemma_2_10`).
- Frozen file `P/DirectedUST/Frozen/Anchors/Lemma_2_10.lean`; its approved `DRAFT_SORRY` baseline is the version at commit
  `1013c03` (`git -C P show 1013c03:DirectedUST/Frozen/Anchors/Lemma_2_10.lean`). The seal commit is `e94f1e1`.
- Source: `P/source/paper.txt` §2.3 (Def 2.9 orientation, Lemma 2.10 and its proof; formulas in `P/source/arxiv-2609.22514v1/*.tex`). Source audit:
  `P/review/source-audit/S1.md`, `S2.md` (Lemma 2.10 items). The statement surface was approved by the author (R4); the M1 statement design
  strengthened the source's separate uniformity of `v̄` and `ē` to joint uniformity (check it is recorded and correct). The definitions `uniformWalk`,
  `MMap.UnmarkedIso`, `MData.IsUnmarkedIso`, `MMap.vIdx`, `MMap.eIdx`, `MMap.arcLen`, `MMap.halfCount`, `MData.orient` were audited at M1
  (`P/review/audits/AU-M1-surface-{A,B,C}.md`) — bind to those audits if the definition bytes are unchanged since the freeze, otherwise audit them.
  The sealed `prop_2_7` (audit `P/review/audits/AU-P4-lemma-2-10.md`) is consumed.

## Tasks (skill: pin → reconstruct → verify bytes → five-bin table → semantic closure → seal/axioms)

1. Pin identity: path, export, kind, ABI (`python3 -I tools/leanprobe.py abi DirectedUST.Frozen.Anchors.Lemma_2_10 DirectedUST.lemma_2_10`
   against the manifest).
2. Reconstruct Lemma 2.10 independently from the source, then the five-bin binder table for both conjuncts (the conditioning event = the unmarked
   isomorphism class of `mullinMap w₀`, the ranges `i ≤ arcLen`, `j ≤ halfCount`, the `ℝ≥0∞` value `((arcLen+1)(halfCount+1))⁻¹`); fail on EXCESS.
3. Inhabitation: the conditioning event has positive `uniformWalk n` mass (it contains `w₀`), so the conditional probability is meaningful; the range
   hypotheses are satisfiable (e.g. `i = j = 0`); check by a transient example.
4. Seal: the only change from the baseline is the proof body `by exact DirectedUST.Internal.lemma_2_10 n`
   (`git -C P diff 1013c03 e94f1e1 -- DirectedUST/Frozen/Anchors/Lemma_2_10.lean` and the import line the seal adds); compile
   `lake build DirectedUST.Frozen.Anchors.Lemma_2_10` and `python3 -I tools/leanprobe.py axioms DirectedUST.Frozen.Anchors.Lemma_2_10 DirectedUST.lemma_2_10`.
5. Provider sanity (no smuggling): read `P/DirectedUST/Internal/Anchors/Lemma_2_10.lean` and `P/DirectedUST/Internal/Lemma210/{Marks,Measure}.lean`
   (402 lines) and the transport lemmas they use; confirm no hypothesis is assumed that the source proves (note: `remark_isMullin` carries an extra
   `hnd : m.halves.Nodup`, discharged for walk maps by `ofWalk_halves_nodup` — check it is discharged at every use), and that only the sealed
   `prop_2_7` anchor (no draft anchor, no other provider) is imported.

Transient Lean checks go in `P/.lake/probes/AU-P4/` (delete afterwards). Build commands:
`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/AU-P4/X.lean`.

## Output

Write `P/review/audits/AU-P4-lemma-2-10.md`: the verdict lines of the skill (`DECLARATION_FIDELITY`, five-bin table, inhabitation,
`SEAL`, `AXIOMS`, final `STATUS: PROVED | FAIL`), each with the commands and outputs that support it, and any finding. Do not edit
any other file; do not commit. Hard rules: `P/briefs/_hard_rules.md`. Final message: the verdict lines and any finding.
