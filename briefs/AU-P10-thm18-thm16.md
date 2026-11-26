# Audit brief AU-P10: sealed anchors `thm_1_8` (Thm 1.8) and `thm_1_6` (Thm 1.6)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/directed-distance-ust`. You did not write any of the code you audit. Follow the skill
`~/.claude/skills/lean-statement-audit/SKILL.md` exactly (read it in full first), for **two sealed theorems**. Read `P/CLAUDE.md` and `P/ERRATA.md` (AUTO-1: Lemma 2.19 on the encoding walks of the
cut maps; AUTO-8: Thms 1.6–1.8 are stated for every measurable a.s.-Busemann `X`; AUTO-12: literal leftmost geodesic; AUTO-21, AUTO-22, AUTO-23; R4). Do not spawn subagents.

## Targets

| anchor | frozen file | manifest id | provider | seal commit |
|---|---|---|---|---|
| `DirectedUST.thm_1_8` | `P/DirectedUST/Frozen/Anchors/Thm_1_8.lean` | `thm.thm_1_8.v1` | `DirectedUST.Internal.thm_1_8` | `11543f0` |
| `DirectedUST.thm_1_6` | `P/DirectedUST/Frozen/Anchors/Thm_1_6.lean` | `thm.thm_1_6.v1` | `DirectedUST.Internal.thm_1_6` | `11543f0` |

The approved `DRAFT_SORRY` baseline of every anchor is the freeze commit `473c0c8`; the only allowed change since then is the proof body (`git -C P diff 473c0c8 HEAD -- <frozen file>`). Source: `P/source/paper.txt`
(Thm 1.6 statement and its proof `L526-…` from Thms 1.7, 1.8 via the heavy-tailed FCLT, AUTO-13 glue convention; Thm 1.8 `L495-…`; §5 `L3094-3587`: Lemmas 5.1–5.5 and the proof of Thm 1.8 `L3518-…`; formulas in `P/source/arxiv-2609.22514v1/*.tex`); source audits `P/review/source-audit/S*.md`.
The definitions in each statement's closure (`IsBusemann`, `walkLaw`, `scalingPath`, `IsStrictStableUpwardLevyLaw`, `wholeLineGlueZero`, `CadlagLocalZero`, …) were audited at M1 (`P/review/audits/AU-M1-surface-{A,B,C}.md`) — bind to those audits if their bytes are unchanged since `473c0c8` (manifest `definition_closure` hashes), otherwise audit them.

## Tasks (per anchor; skill: pin → reconstruct → verify bytes → five-bin table → semantic closure → seal/axioms)

1. Pin identity (ABI via `python3 -I tools/leanprobe.py abi <Module> <Decl>` against the manifest; closure hashes).
2. Reconstruct each statement independently from the source and the rulings; five-bin table; fail on EXCESS. Points to check: Thm 1.8 — integrability and mean zero of both increments, one constant `c > 0` for both tails, the `x^{-3/2}` tails as
   `=o[atTop]` statements, the tail events `x ≤ X(1) − X(0)` and `X(0) − X(−1) ≤ −x`; Thm 1.6 — the strict stable 3/2 law of the limit, joint convergence of the two-sided rescaled path to the glued product law (AUTO-13),
   for every measurable a.s.-Busemann `X` (AUTO-8).
3. Inhabitation: transient examples applying each theorem (both with the measurable Busemann function of the sealed `thm_1_5`; check the tail statements are not vacuous, e.g. that `c` is not forced by a trivially zero probability).
4. Seal: proof-body-only diffs; `lake build` the anchor modules; `python3 -I tools/leanprobe.py axioms` on each.
5. Provider sanity: read the providers and skim the modules they rest on (`P/DirectedUST/Internal/Thm18/*.lean`, `P/DirectedUST/Internal/Section5/*.lean`, `P/DirectedUST/Internal/Section4/{StageCI,StageCISealed,Stationary,ShiftLeft}.lean`,
   `P/DirectedUST/Infrastructure/LimitTheory/HeavyTail/*.lean`; the DLQG1 `tauberian_above_one` consumption); no hypothesis assumed that the source proves (every
   conditional helper — `_of_CI`, `_of_surj`, `_of_leftmost`, `_of_halves`, `_of_stageCondIndep` — must be discharged on the path to the provider), no draft anchor or other provider imported (sealed anchors are fine).

Transient Lean checks go in `P/.lake/probes/AU-P10/` (delete afterwards): `cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/AU-P10/X.lean`.

## Output

Write `P/review/audits/AU-P10-batch.md`: the skill's verdict lines for each anchor (`DECLARATION_FIDELITY`, five-bin table, inhabitation, `SEAL`, `AXIOMS`, final `STATUS: PROVED | FAIL`), each with supporting commands and
outputs, and any finding. Do not edit any other file; do not commit. Hard rules: `P/briefs/_hard_rules.md`. Final message: the verdict lines per anchor and any finding.
