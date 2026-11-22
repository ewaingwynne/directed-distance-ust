# Audit brief AU-P8: sealed anchors `prop_7_1` (Prop 7.1) and `thm_1_7_2` (Thm 1.7 (2))

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/directed-distance-ust`. You did not write any of the code you audit. Follow the skill
`~/.claude/skills/lean-statement-audit/SKILL.md` exactly (read it in full first), for **two sealed theorems**. Read `P/CLAUDE.md` and `P/ERRATA.md` (AUTO-8: Thms
1.6–1.8 are stated for every measurable a.s.-Busemann `X`; AUTO-10, AUTO-11, AUTO-19, AUTO-20; R4 Q3 for Prop 7.2's constants). Do not spawn subagents.

## Targets

| anchor | frozen file | manifest id | provider | seal commit |
|---|---|---|---|---|
| `DirectedUST.prop_7_1` | `P/DirectedUST/Frozen/Anchors/Prop_7_1.lean` | `thm.prop_7_1.v1` | `DirectedUST.Internal.prop_7_1` | `6bcc4d7` |
| `DirectedUST.thm_1_7_2` | `P/DirectedUST/Frozen/Anchors/Thm_1_7_2.lean` | `thm.thm_1_7_2.v1` | `DirectedUST.Internal.thm_1_7_2` | `9d535ae` |

The approved `DRAFT_SORRY` baseline of every anchor is the freeze commit `473c0c8`; the only allowed change since then is the proof body
(`git -C P diff 473c0c8 HEAD -- <frozen file>`). Source: `P/source/paper.txt` (Thm 1.7 statement and §4 proof of (2); §7 Prop 7.1, Results A/B, (7.2)–(7.3); formulas in
`P/source/arxiv-2609.22514v1/*.tex`); source audits `P/review/source-audit/S3.md`, `S4.md`, `S5.md`. The definitions in each statement's closure (`IsBusemann`, `walkLaw`,
`sdpE`, `MatedVertex`, `MullinVertex.u`, `prefixList`, …) were audited at M1 (`P/review/audits/AU-M1-surface-{A,B,C}.md`)
— bind to those audits if their bytes are unchanged since `473c0c8` (manifest `definition_closure` hashes), otherwise audit them.

## Tasks (per anchor; skill: pin → reconstruct → verify bytes → five-bin table → semantic closure → seal/axioms)

1. Pin identity (ABI via `python3 -I tools/leanprobe.py abi <Module> <Decl>` against the manifest; closure hashes).
2. Reconstruct each statement independently from the source and the rulings; five-bin table; fail on EXCESS. Points to check: Prop 7.1 — `p ≥ 0`, one constant `c` for both
   inequalities, the `c log n` factor and the `+1`, vertices `a*`, `b*` of the discrete mated map `t*_{0,n}` vs the Mullin vertices `u_a`, `u_b`, the `O(n^{-p})` form, AUTO-9/AUTO-20 (the degree-bound
   route is proof-internal); Thm 1.7 (2) — `IdentDistrib` of `X(k) − X(k−1)` with `X(1) − X(0)` for `k ≥ 1` and with `X(0) − X(−1)` for `k ≤ 0` (AUTO-8 shape).
3. Inhabitation: transient examples applying each theorem; for Thm 1.7 (2) instantiate `X` with the measurable Busemann function of the sealed `thm_1_5`;
   for Prop 7.1 check the event is not trivially full (e.g. the first inequality holds deterministically — confirm it is the paper's (7.3)/(a)).
4. Seal: proof-body-only diffs; `lake build` the three anchor modules; `python3 -I tools/leanprobe.py axioms` on each.
5. Provider sanity: read the providers and skim the modules they rest on (`P/DirectedUST/Internal/{Prop71,Section4}/*.lean`, `P/DirectedUST/Infrastructure/Mullin/Orientation/*.lean`,
   `P/DirectedUST/Infrastructure/Mated/*.lean`); no hypothesis assumed that the source proves (every conditional helper must be discharged),
   no draft anchor or other provider imported (sealed anchors are fine).

Transient Lean checks go in `P/.lake/probes/AU-P8/` (delete afterwards): `cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/AU-P8/X.lean`.

## Output

Write `P/review/audits/AU-P8-batch.md`: the skill's verdict lines for each anchor (`DECLARATION_FIDELITY`, five-bin table, inhabitation, `SEAL`, `AXIOMS`, final
`STATUS: PROVED | FAIL`), each with supporting commands and outputs, and any finding. Do not edit any other file; do not commit. Hard rules: `P/briefs/_hard_rules.md`.
Final message: the verdict lines per anchor and any finding.
