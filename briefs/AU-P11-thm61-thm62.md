# Audit brief AU-P11: sealed anchors `thm_6_1` (Thm 6.1) and `thm_6_2` (Thm 6.2)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/directed-distance-ust`. You did not write any of the code you audit. Follow the skill
`~/.claude/skills/lean-statement-audit/SKILL.md` exactly (read it in full first), for **two sealed theorems**. Read `P/CLAUDE.md` and `P/ERRATA.md` (AUTO-24: §6 route; AUTO-20; R4). Do not spawn subagents.

## Targets

| anchor | frozen file | manifest id | provider | seal commit |
|---|---|---|---|---|
| `DirectedUST.thm_6_1` | `P/DirectedUST/Frozen/Anchors/Thm_6_1.lean` | `thm.thm_6_1.v1` | `DirectedUST.Internal.thm_6_1` | `403fde9` |
| `DirectedUST.thm_6_2` | `P/DirectedUST/Frozen/Anchors/Thm_6_2.lean` | `thm.thm_6_2.v1` | `DirectedUST.Internal.thm_6_2` | `403fde9` |

The approved `DRAFT_SORRY` baseline of every anchor is the freeze commit `473c0c8`; the only allowed change since then is the proof body (`git -C P diff 473c0c8 HEAD -- <frozen file>`). Source: `P/source/paper.txt` (§6.1: Thm 6.1 `L3626-3640` with its proof (6.2)–(6.17), Thm 6.2 `L3809-3881` with (6.18)–(6.23); formulas in `P/source/arxiv-2609.22514v1/*.tex`); source audits `P/review/source-audit/S*.md`.
The definitions in each statement's closure (`walkLaw`, `prefixList`, `MullinVertex.u`, `sdpE`, `ustWalkLaw`, `IsQuadrantExcursion`, …) were audited at M1 (`P/review/audits/AU-M1-surface-{A,B,C}.md`) — bind to those audits if their bytes are unchanged since `473c0c8` (manifest `definition_closure` hashes), otherwise audit them.

## Tasks (per anchor; skill: pin → reconstruct → verify bytes → five-bin table → semantic closure → seal/axioms)

1. Pin identity (ABI via `python3 -I tools/leanprobe.py abi <Module> <Decl>` against the manifest; closure hashes).
2. Reconstruct each statement independently from the source and the rulings; five-bin table; fail on EXCESS. Points to check: Thm 6.1 — constants `c₃, c₄ > 0` before `n ≥ 2` and `C > 0`, the event `max_{0≤i≤j≤n} sdp(u_i,u_j) ≥ C n^{1/3}(log n)²` over
   `Fin ((prefixList ω n).length + 1)` with `i ≤ j`, the bound `c₃ exp(−c₄ C^{3/4})`; Thm 6.2 — `ustWalkLaw n` is the uniform law on quadrant excursions of length 2n (the UST map with n edges), the max over
   all pairs of vertices `x, y`, same threshold and bound shape.
3. Inhabitation: transient examples applying each theorem (apply both at concrete `n`, `C`; check the events are not trivially empty, e.g. that the threshold can be exceeded for some walk of length n).
4. Seal: proof-body-only diffs; `lake build` the anchor modules; `python3 -I tools/leanprobe.py axioms` on each.
5. Provider sanity: read the providers and skim the modules they rest on (`P/DirectedUST/Internal/Section6/*.lean`, `P/DirectedUST/Infrastructure/Walk/QuadrantCount*.lean`, `P/DirectedUST/Infrastructure/LimitTheory/{Absorb,Concentration}.lean`); no hypothesis assumed that the source proves (every conditional helper must be discharged on the path to the provider), no draft anchor or other provider imported (sealed anchors are fine).

Transient Lean checks go in `P/.lake/probes/AU-P11/` (delete afterwards): `cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/AU-P11/X.lean`.

## Output

Write `P/review/audits/AU-P11-batch.md`: the skill's verdict lines for each anchor (`DECLARATION_FIDELITY`, five-bin table, inhabitation, `SEAL`, `AXIOMS`, final `STATUS: PROVED | FAIL`), each with supporting commands and
outputs, and any finding. Do not edit any other file; do not commit. Hard rules: `P/briefs/_hard_rules.md`. Final message: the verdict lines per anchor and any finding.
