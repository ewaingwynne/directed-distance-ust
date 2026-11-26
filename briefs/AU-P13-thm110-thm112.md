# Audit brief AU-P13: sealed anchors `thm_1_10` (Thm 1.10) and `thm_1_12` (Thm 1.12)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/directed-distance-ust`. You did not write any of the code you audit. Follow the skill
`~/.claude/skills/lean-statement-audit/SKILL.md` exactly (read it in full first), for **two sealed theorems**. Read `P/CLAUDE.md` and `P/ERRATA.md` (AUTO-25: outer-measure reading of Thm 1.12 and the §7.3 source-gap repairs; AUTO-26; AUTO-9, AUTO-20; R4). Do not spawn subagents.

## Targets

| anchor | frozen file | manifest id | provider | seal commit |
|---|---|---|---|---|
| `DirectedUST.thm_1_10` | `P/DirectedUST/Frozen/Anchors/Thm_1_10.lean` | `thm.thm_1_10.v1` | `DirectedUST.Internal.thm_1_10` | `1117e4a` |
| `DirectedUST.thm_1_12` | `P/DirectedUST/Frozen/Anchors/Thm_1_12.lean` | `thm.thm_1_12.v1` | `DirectedUST.Internal.thm_1_12` | `1117e4a` |

The approved `DRAFT_SORRY` baseline of every anchor is the freeze commit `473c0c8`; the only allowed change since then is the proof body (`git -C P diff 473c0c8 HEAD -- <frozen file>`). Source: `P/source/paper.txt` (Defs 1.9, 1.11, Thms 1.10, 1.12 `L556-650`; §7.3 proofs `L4693-4825`; formulas in `P/source/arxiv-2609.22514v1/*.tex`); designs `P/review/plans/{SEC7-design,T110-design}.md`.
The definitions in each statement's closure (`uniformMeandricSystem`, `MeandricSystem`, `MeandricPoint`, `ArcDiagram`, `MatedCRTVertex`, `IsTwoSidedPlanarBM`, `sdpE`, …) were audited at M1 (`P/review/audits/AU-M1-surface-{A,B,C}.md`) — bind to those audits if their bytes are unchanged since `473c0c8` (manifest `definition_closure` hashes), otherwise audit them.

## Tasks (per anchor; skill: pin → reconstruct → verify bytes → five-bin table → semantic closure → seal/axioms)

1. Pin identity (ABI via `python3 -I tools/leanprobe.py abi <Module> <Decl>` against the manifest; closure hashes).
2. Reconstruct each statement independently from the source and the rulings; five-bin table; fail on EXCESS. Points to check: both as `1 − P[good] = O(n^{-p})` for every `p > 0` (`=O[atTop] n^{-p}` of the probability of the complement), the two-sided event `n^{1/3}(log n)^{-5} ≤ max_{i≤j} sdp ≤ n^{1/3}(log n)^8`
   with `∃ a ≤ b` for the lower and `∀ a ≤ b` for the upper bound; Thm 1.10 over the uniform meandric system of size n (points ordered by `pt`); Thm 1.12 for every probability space and every
   `IsTwoSidedPlanarBM L R P`, on the induced map `G_{0,n}` (AUTO-25: the event may be non-measurable; `P.real` is the outer measure — confirm this reading is not weaker than the source).
3. Inhabitation: transient examples applying each theorem (apply both at a concrete `p`; for Thm 1.12 instantiate with the Brownian motion of `exists_twoSidedPlanarBM` (grep); check the bounds are not vacuous).
4. Seal: proof-body-only diffs; `lake build` the anchor modules; `python3 -I tools/leanprobe.py axioms` on each.
5. Provider sanity: read the providers and skim the modules they rest on (`P/DirectedUST/Internal/{Thm110,Thm112}/*.lean`, `P/DirectedUST/Infrastructure/Mated/{Analytic,Dyck}.lean`, `P/DirectedUST/Infrastructure/Walk/DyckSign.lean`; the `Thm61Stmt`/`Thm64Stmt` hypotheses must be
   discharged by the sealed `thm_6_1`, `thm_6_4` in the providers); no hypothesis assumed that the source proves (every conditional helper must be discharged on the path to the provider), no draft anchor or other provider imported (sealed anchors are fine).

Transient Lean checks go in `P/.lake/probes/AU-P13/` (delete afterwards): `cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/AU-P13/X.lean`.

## Output

Write `P/review/audits/AU-P13-batch.md`: the skill's verdict lines for each anchor (`DECLARATION_FIDELITY`, five-bin table, inhabitation, `SEAL`, `AXIOMS`, final `STATUS: PROVED | FAIL`), each with supporting commands and
outputs, and any finding. Do not edit any other file; do not commit. Hard rules: `P/briefs/_hard_rules.md`. Final message: the verdict lines per anchor and any finding.
