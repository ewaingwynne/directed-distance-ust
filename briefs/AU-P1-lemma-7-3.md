# Audit brief AU-P1: sealed anchor `DirectedUST.lemma_7_3` (Lemma 7.3 = [GHS20, Lemma 2.2])

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/directed-distance-ust`. You did not write any of the code
you audit. Follow the skill `~/.claude/skills/lean-statement-audit/SKILL.md` exactly (read it in full first), for a **sealed
theorem**. Read `P/CLAUDE.md` and `P/ERRATA.md` (AUTO-10, AUTO-11, R2, R4). Do not spawn subagents.

## Target and baseline

- Manifest entry `thm.lemma_7_3.v1` in `P/frozen-anchor-manifest.json` (state `SEALED`, ABI hash, implementation
  `DirectedUST.Internal.lemma_7_3` in `DirectedUST.Internal.Anchors.Lemma_7_3`).
- Frozen file `P/DirectedUST/Frozen/Anchors/Lemma_7_3.lean`; its approved `DRAFT_SORRY` baseline is the version at commit
  `9336a88` (`git -C P show 9336a88:DirectedUST/Frozen/Anchors/Lemma_7_3.lean`). The seal commit is `cb7c7c5`.
- Source: `P/source/paper.txt` (Lemma 7.3, the event E^n (7.10)–(7.13), the coupling setting and (7.9); formulas in
  `P/source/arxiv-2609.22514v1/Universality.tex`) and `P/source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex`
  (`lem-sg-map-event`). Source audit: `P/review/source-audit/S5.md` (Lemma 7.3 items). The statement surface was approved by the
  author (R4); the definitions `GoodEvent`, `Cond3`, `IsCouplingSeq`, `KMTMoment` were audited at M1
  (`P/review/audits/AU-M1-surface-{A,B,C}.md`) — bind to those audits if the definition bytes are unchanged since the freeze
  (check `git -C P log --oneline -- <file>`), otherwise audit them.

## Tasks (skill: pin → reconstruct → verify bytes → five-bin table → semantic closure → seal/axioms)

1. Pin identity: path, export, kind, ABI (`python3 -I tools/leanprobe.py abi DirectedUST.Frozen.Anchors.Lemma_7_3 DirectedUST.lemma_7_3`
   against the manifest).
2. Reconstruct Lemma 7.3 independently from the source (and AUTO-10), then the five-bin binder table for the frozen statement;
   fail on EXCESS (any hypothesis not in the source or a ruling).
3. Inhabitation: the premises `IsCouplingSeq P Z S L R` and `KMTMoment P Z S L R b₀ b₁` are satisfiable for the real objects —
   check `DirectedUST.Infrastructure.KMT.exists_kmt_coupling` (`P/DirectedUST/Infrastructure/KMT/Planar.lean`) by a transient
   example, and that `GoodEvent`'s three conditions are the source's (7.11)–(7.13).
4. Seal: the only change from the baseline is the proof body `by exact DirectedUST.Internal.lemma_7_3 b₀ b₁ hb₀ p hp`
   (`git -C P diff 9336a88 cb7c7c5 -- DirectedUST/Frozen/Anchors/Lemma_7_3.lean` and the import line the seal adds); compile
   `lake build DirectedUST.Frozen.Anchors.Lemma_7_3` and `python3 -I tools/leanprobe.py axioms DirectedUST.Frozen.Anchors.Lemma_7_3 DirectedUST.lemma_7_3`.
5. Provider sanity (no smuggling): read `P/DirectedUST/Internal/Anchors/Lemma_7_3.lean` and `P/DirectedUST/Internal/Lemma73/*.lean`;
   confirm no hypothesis is assumed that the source proves, no `Prop` package without a non-vacuity lemma, no draft anchor or other
   provider imported, and that the bridge `extB` (extension of a Brownian motion on `[0, n]` by an independent Wiener path) is
   used soundly (the transfer `measure_le_prod_preimage_fst` and the locality lemma `cond3_congr`).

Transient Lean checks go in `P/.lake/probes/AU-P1/` (delete afterwards). Build commands:
`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/AU-P1/X.lean`.

## Output

Write `P/review/audits/AU-P1-lemma-7-3.md`: the verdict lines of the skill (`DECLARATION_FIDELITY`, five-bin table, inhabitation,
`SEAL`, `AXIOMS`, final `STATUS: PROVED | FAIL`), each with the commands and outputs that support it, and any finding. Do not edit
any other file; do not commit. Hard rules: `P/briefs/_hard_rules.md`. Final message: the verdict lines and any finding.
