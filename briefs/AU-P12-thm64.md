# Audit brief AU-P12: sealed anchors `thm_6_4` (Thm 6.4)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/directed-distance-ust`. You did not write any of the code you audit. Follow the skill
`~/.claude/skills/lean-statement-audit/SKILL.md` exactly (read it in full first), for **one sealed theorem**. Read `P/CLAUDE.md` and `P/ERRATA.md` (AUTO-24: §6 route; AUTO-20; R4). Do not spawn subagents.

## Targets

| anchor | frozen file | manifest id | provider | seal commit |
|---|---|---|---|---|
| `DirectedUST.thm_6_4` | `P/DirectedUST/Frozen/Anchors/Thm_6_4.lean` | `thm.thm_6_4.v1` | `DirectedUST.Internal.thm_6_4` | `1117e4a` |

The approved `DRAFT_SORRY` baseline of every anchor is the freeze commit `473c0c8`; the only allowed change since then is the proof body (`git -C P diff 473c0c8 HEAD -- <frozen file>`). Source: `P/source/paper.txt` (§6.2: Thm 6.4 `L3893-4186`, proofs of (1) and (2), Figure 25; formulas in `P/source/arxiv-2609.22514v1/*.tex`); source audits `P/review/source-audit/S*.md`.
The definitions in each statement's closure (`walkLaw`, `prefixList`, `MullinVertex`, `MullinVertex.u`, `sdpE`, `lowerVertices`, `upperVertices`, …) were audited at M1 (`P/review/audits/AU-M1-surface-{A,B,C}.md`) — bind to those audits if their bytes are unchanged since `473c0c8` (manifest `definition_closure` hashes), otherwise audit them.

## Tasks (per anchor; skill: pin → reconstruct → verify bytes → five-bin table → semantic closure → seal/axioms)

1. Pin identity (ABI via `python3 -I tools/leanprobe.py abi <Module> <Decl>` against the manifest; closure hashes).
2. Reconstruct each statement independently from the source and the rulings; five-bin table; fail on EXCESS. Points to check: one joint anchor for (1) and (2) with common `A(δ) > 1` and `N(δ)` (PLAN rule), `δ ∈ (0,1)`, the complement event `¬((1) ∧ (2))` with probability `≤ δ`; (1) every `v ∈ V(m)` (`lowerVertices`) within
   directed distance `A n^{1/3}` of some `w ∈ V̄(m)` (`upperVertices`) — direction of the distance `sdpE v w`; (2) some `v ∈ V(m)` at distance `≥ A⁻¹ n^{1/3}` from `u_0`.
3. Inhabitation: transient examples applying each theorem (apply it at a concrete `δ`; check (1) and (2) are not trivially true or false, e.g. that `lowerVertices`/`upperVertices` are nonempty for nonempty walks).
4. Seal: proof-body-only diffs; `lake build` the anchor modules; `python3 -I tools/leanprobe.py axioms` on each.
5. Provider sanity: read the providers and skim the modules they rest on (`P/DirectedUST/Internal/Section6/{Core,ExitDart,Range,Tight,Lower,Thm64*}.lean`, `P/DirectedUST/Infrastructure/Mullin/Orientation/UpperConverse.lean`, `P/DirectedUST/Infrastructure/Walk/RunningMin*.lean`,
   `P/DirectedUST/Infrastructure/LimitTheory/{HeavyMax*,LevyRegular*}.lean`; note `LevyRegularJ1.lean` uses `import all` of a dependency module — check it reads only definitions); no hypothesis assumed that the source proves (every conditional helper must be discharged on the path to the provider), no draft anchor or other provider imported (sealed anchors are fine).

Transient Lean checks go in `P/.lake/probes/AU-P12/` (delete afterwards): `cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/AU-P12/X.lean`.

## Output

Write `P/review/audits/AU-P12-batch.md`: the skill's verdict lines for each anchor (`DECLARATION_FIDELITY`, five-bin table, inhabitation, `SEAL`, `AXIOMS`, final `STATUS: PROVED | FAIL`), each with supporting commands and
outputs, and any finding. Do not edit any other file; do not commit. Hard rules: `P/briefs/_hard_rules.md`. Final message: the verdict lines per anchor and any finding.
