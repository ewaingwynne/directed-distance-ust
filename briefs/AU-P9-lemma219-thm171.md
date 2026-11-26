# Audit brief AU-P9: sealed anchors `lemma_2_19` (Lemma 2.19) and `thm_1_7_1` (Thm 1.7 (1))

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/directed-distance-ust`. You did not write any of the code you audit. Follow the skill
`~/.claude/skills/lean-statement-audit/SKILL.md` exactly (read it in full first), for **two sealed theorems**. Read `P/CLAUDE.md` and `P/ERRATA.md` (AUTO-1: Lemma 2.19 on the encoding walks of the
cut maps; AUTO-8: Thms 1.6–1.8 are stated for every measurable a.s.-Busemann `X`; AUTO-12: literal leftmost geodesic; AUTO-21, AUTO-22, AUTO-23; R4). Do not spawn subagents.

## Targets

| anchor | frozen file | manifest id | provider | seal commit |
|---|---|---|---|---|
| `DirectedUST.lemma_2_19` | `P/DirectedUST/Frozen/Anchors/Lemma_2_19.lean` | `thm.lemma_2_19.v1` | `DirectedUST.Internal.lemma_2_19` | `e1a5ff0` |
| `DirectedUST.thm_1_7_1` | `P/DirectedUST/Frozen/Anchors/Thm_1_7_1.lean` | `thm.thm_1_7_1.v1` | `DirectedUST.Internal.thm_1_7_1` | `11543f0` |

The approved `DRAFT_SORRY` baseline of every anchor is the freeze commit `473c0c8`; the only allowed change since then is the proof body (`git -C P diff 473c0c8 HEAD -- <frozen file>`). Source: `P/source/paper.txt`
(Lemma 2.19 `L1643-1680` with Defs 2.14–2.17 and the proof of Lemma 2.19; Thm 1.7 `L464-491` and the §4 proof of (1); formulas in `P/source/arxiv-2609.22514v1/*.tex`); source audits `P/review/source-audit/S*.md`.
The definitions in each statement's closure (`leftmostGeodesic`, `leftGeodesicMap`, `rightGeodesicMap`, `leftRestrictedOrient`, `rightRestrictedOrient`, `boltzmannLaw`, `IsA`, `MMap.encodingWalk`, `MMap.orient`,
`IsBusemann`, `walkLaw`, …) were audited at M1 (`P/review/audits/AU-M1-surface-{A,B,C}.md`) — bind to those audits if their bytes are unchanged since `473c0c8` (manifest `definition_closure` hashes), otherwise audit them.

## Tasks (per anchor; skill: pin → reconstruct → verify bytes → five-bin table → semantic closure → seal/axioms)

1. Pin identity (ABI via `python3 -I tools/leanprobe.py abi <Module> <Decl>` against the manifest; closure hashes).
2. Reconstruct each statement independently from the source and the rulings; five-bin table; fail on EXCESS. Points to check: Lemma 2.19 — the two orientation conjuncts (intrinsic orientation of each cut map =
   restricted orientation) for every `w ∈ A_{ℓ,r}`; conditional independence given `|P| = s` as a product of conditional probabilities of atoms of the two encoding walks, for every `s` including `s = 0` and
   null conditioning events (the `μ[|S]` convention); Thm 1.7 (1) — `iIndepFun` of the whole family `X(k) − X(k−1)`, `k ∈ ℤ`, under `walkLaw`, for every measurable a.s.-Busemann `X` (AUTO-8).
3. Inhabitation: transient examples applying each theorem (Lemma 2.19 at small `ℓ, r, s` with a concrete walk; Thm 1.7 (1) with the measurable Busemann function of the sealed `thm_1_5`).
4. Seal: proof-body-only diffs; `lake build` the anchor modules; `python3 -I tools/leanprobe.py axioms` on each.
5. Provider sanity: read the providers and skim the modules they rest on (`P/DirectedUST/Internal/Lemma219/*.lean` — especially `Assembly*`, `PhiInj*`, `PhiSurj*`, `CutOrient`, `CutClasses*`;
   `P/DirectedUST/Infrastructure/Mullin/Geodesic/*.lean`; `P/DirectedUST/Internal/Section4/{StageCI,StageCISealed,CutAll,CondExp*,StageBridge,CutLocality*}.lean`); no hypothesis assumed that the source proves (every
   conditional helper — `_of_CI`, `_of_surj`, `_of_leftmost`, `_of_halves`, `_of_stageCondIndep` — must be discharged on the path to the provider), no draft anchor or other provider imported (sealed anchors are fine).

Transient Lean checks go in `P/.lake/probes/AU-P9/` (delete afterwards): `cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/AU-P9/X.lean`.

## Output

Write `P/review/audits/AU-P9-batch.md`: the skill's verdict lines for each anchor (`DECLARATION_FIDELITY`, five-bin table, inhabitation, `SEAL`, `AXIOMS`, final `STATUS: PROVED | FAIL`), each with supporting commands and
outputs, and any finding. Do not edit any other file; do not commit. Hard rules: `P/briefs/_hard_rules.md`. Final message: the verdict lines per anchor and any finding.
