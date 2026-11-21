# Audit brief AU-P6: sealed anchors `DirectedUST.lemma_2_18` and `DirectedUST.lemma_2_18_restricted` (corrected Lemma 2.18, E1)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/directed-distance-ust`. You did not write any of the code you audit. Follow the skill
`~/.claude/skills/lean-statement-audit/SKILL.md` exactly (read it in full first), for **two sealed theorems**. Read `P/CLAUDE.md` and `P/ERRATA.md`
(**E1**: the printed Lemma 2.18 is false for ℓ ≥ 1; the frozen statements are the author-approved corrected forms, R4 Q2 "Both"). Do not spawn subagents.

## Targets and baseline

- Manifest entries `thm.lemma_2_18.v1`, `thm.lemma_2_18_restricted.v1` in `P/frozen-anchor-manifest.json` (state `SEALED`, ABI hashes, implementations
  `DirectedUST.Internal.lemma_2_18`, `DirectedUST.Internal.lemma_2_18_restricted`).
- Frozen files `P/DirectedUST/Frozen/Anchors/{Lemma_2_18,Lemma_2_18_Restricted}.lean`; approved `DRAFT_SORRY` baseline at commit `b1215a4`; seal commit `e178e74`.
- Source: `P/source/paper.txt` §2.6 (Def 2.17, Lemma 2.18 and its proof, ~L1600-1645); formulas in `P/source/arxiv-2609.22514v1/*.tex`. Source audit:
  `P/review/source-audit/S2.md` (S2-F1, the counterexample C₁,₀ ≈ 0.419 vs 4P[E₁,₀] ≈ 0.053), `P/review/audits/D1A.md` (D1A-1). The definitions
  `boltzC`, `boltzmannLaw`, `boltzmannLawFirst`, `firstPassageWeight`, `EEvent`, `tauOf`, `walkLaw`, `prefixList` (under `P/DirectedUST/Frozen/`) were audited
  at M1 (`P/review/audits/AU-M1-surface-{A,B,C}.md`) — bind to those audits if the definition bytes are unchanged since the freeze, otherwise audit them.

## Tasks (skill: pin → reconstruct → verify bytes → five-bin table → semantic closure → seal/axioms), for each anchor

1. Pin identity (ABI via `python3 -I tools/leanprobe.py abi <Module> <Decl>` against the manifest; definition-closure hashes).
2. Reconstruct the corrected Lemma 2.18 independently (E1, R4): (i) `0 < C_{ℓ,r} < ∞` for all ℓ, r; (ii) at ℓ = 0: `P[E_{0,r}] > 0`, `C_{0,r} = 4P[E_{0,r}]`,
   and the conditional law of `Z|[0,τ−1]` given `E_{0,r}` is the Boltzmann law; restricted form for all ℓ, r: the conditional law is the Boltzmann law
   restricted to first-passage walks and `4P[E_{ℓ,r}]` = its total mass. Five-bin table; fail on EXCESS. Check that `boltzmannLaw` is the paper's (2.18) law on
   `A_{ℓ,r}` (Def 2.17) and that `τ`/`E_{ℓ,r}` match the source's definitions (including the `−1` in the prefix length).
3. Inhabitation / non-vacuity: transient examples applying both theorems; the conditioning events have positive mass (proved conjuncts).
4. Seal: only the proof bodies changed from the baseline (`git -C P diff b1215a4 e178e74 -- DirectedUST/Frozen/Anchors/`); `lake build` both anchor modules;
   `python3 -I tools/leanprobe.py axioms` on both.
5. Provider sanity: read `P/DirectedUST/Internal/Anchors/{Lemma_2_18,Lemma_2_18_Restricted}.lean` and `P/DirectedUST/Internal/Lemma218/*.lean` (832 lines);
   no hypothesis assumed that the source proves, no `Prop` package without non-vacuity, no draft anchor or other provider imported.

Transient Lean checks go in `P/.lake/probes/AU-P6/` (delete afterwards): `cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/AU-P6/X.lean`.

## Output

Write `P/review/audits/AU-P6-lemma-2-18.md`: the skill's verdict lines for each anchor (`DECLARATION_FIDELITY`, five-bin table, inhabitation, `SEAL`,
`AXIOMS`, final `STATUS: PROVED | FAIL`), each with supporting commands and outputs, and any finding. Do not edit any other file; do not commit. Hard rules:
`P/briefs/_hard_rules.md`. Final message: the verdict lines and any finding.
