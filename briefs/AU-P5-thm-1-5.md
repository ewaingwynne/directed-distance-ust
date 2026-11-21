# Audit brief AU-P5: sealed anchor `DirectedUST.thm_1_5` (Thm 1.5: the Busemann function)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/directed-distance-ust`. You did not write any of the code
you audit. Follow the skill `~/.claude/skills/lean-statement-audit/SKILL.md` exactly (read it in full first), for a **sealed
theorem**. Read `P/CLAUDE.md` and `P/ERRATA.md` (R1, AUTO-4, AUTO-8, AUTO-18, R4). Do not spawn subagents.

## Target and baseline

- Manifest entry `thm.thm_1_5.v1` in `P/frozen-anchor-manifest.json` (state `SEALED`, ABI hash, implementation
  `DirectedUST.Internal.thm_1_5` in `DirectedUST.Internal.Anchors.Thm_1_5`).
- Frozen file `P/DirectedUST/Frozen/Anchors/Thm_1_5.lean`; its approved `DRAFT_SORRY` baseline is the version at commit
  `e94f1e1` (`git -C P show e94f1e1:DirectedUST/Frozen/Anchors/Thm_1_5.lean`). The seal commit is `18da145`.
- Source: `P/source/paper.txt` §1 (Def 1.4 / (1.5) the Busemann property, Thm 1.5, footnote 3) and §3 (proof of Thm 1.5); formulas in
  `P/source/arxiv-2609.22514v1/*.tex`. Source audit: `P/review/source-audit/S3.md`. The statement surface was approved by the author (R4; AUTO-8: the
  second conjunct asks for one measurable `X` that is a.s. Busemann). The definitions `IsBusemann`, `FutureVertex` and its quiver, `xVertex`,
  `hitTimeL/R`, `walkLaw` and DLQG1's `sdp` were audited at M1 (`P/review/audits/AU-M1-surface-{A,B,C}.md`) — bind to those audits if the definition
  bytes are unchanged since the freeze, otherwise audit them. The sealed `prop_3_5` (audit `P/review/audits/AU-P2-prop-3-5.md`) is consumed.

## Tasks (skill: pin → reconstruct → verify bytes → five-bin table → semantic closure → seal/axioms)

1. Pin identity: path, export, kind, ABI (`python3 -I tools/leanprobe.py abi DirectedUST.Frozen.Anchors.Thm_1_5 DirectedUST.thm_1_5`
   against the manifest).
2. Reconstruct Thm 1.5 independently from the source and AUTO-8, then the five-bin binder table for both conjuncts (`∃!` vs the paper's uniqueness,
   the measurability notion: `Measurable X` into `ℤ → ℤ` with the product σ-algebra, and the a.s. quantifier placement); check in particular that
   `IsBusemann`'s quantifier over admissible sequences `w` is not vacuous (footnote 3; the provider proves `exists_admissible`); fail on EXCESS.
3. Inhabitation: a transient example applying `thm_1_5` and extracting the measurable `X`; check that `IsBusemann ω X` is not trivially satisfiable by any
   `X` (e.g. two different `X` cannot both be Busemann a.s. — that is the uniqueness conjunct, so cite it).
4. Seal: the only change from the baseline is the proof body `by exact DirectedUST.Internal.thm_1_5`
   (`git -C P diff e94f1e1 18da145 -- DirectedUST/Frozen/Anchors/Thm_1_5.lean` and the import line the seal adds); compile
   `lake build DirectedUST.Frozen.Anchors.Thm_1_5` and `python3 -I tools/leanprobe.py axioms DirectedUST.Frozen.Anchors.Thm_1_5 DirectedUST.thm_1_5`.
5. Provider sanity (no smuggling): read `P/DirectedUST/Internal/Anchors/Thm_1_5.lean`, `P/DirectedUST/Internal/Thm15/{Hit,Measurable,Core,Busemann}.lean`,
   and the headline lemmas of `P/DirectedUST/Infrastructure/Mullin/Infinite/*.lean` they use (`lemma_3_2_arrow`, `reachable_cut`, `exists_admissible`,
   `arr_prefix_mono`, `arr_restrict_critical`); confirm no hypothesis is assumed that the source proves (the conditional `_of_mono` helpers must be
   discharged), the measurable `busemannFn` is defined without random choice, and only the sealed `prop_3_5` anchor (no draft anchor, no other provider)
   is imported.

Transient Lean checks go in `P/.lake/probes/AU-P5/` (delete afterwards). Build commands:
`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/AU-P5/X.lean`.

## Output

Write `P/review/audits/AU-P5-thm-1-5.md`: the verdict lines of the skill (`DECLARATION_FIDELITY`, five-bin table, inhabitation,
`SEAL`, `AXIOMS`, final `STATUS: PROVED | FAIL`), each with the commands and outputs that support it, and any finding. Do not edit
any other file; do not commit. Hard rules: `P/briefs/_hard_rules.md`. Final message: the verdict lines and any finding.
