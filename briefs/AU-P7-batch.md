# Audit brief AU-P7: sealed anchors `thm_1_7_3`, `thm_1_7_4` (Thm 1.7 (3), (4)) and `prop_7_2` (Prop 7.2)

You are a fresh Sonnet auditor for the Lean 4 formalization in `P = ~/directed-distance-ust`. You did not write any of the code you audit. Follow the skill
`~/.claude/skills/lean-statement-audit/SKILL.md` exactly (read it in full first), for **three sealed theorems**. Read `P/CLAUDE.md` and `P/ERRATA.md` (AUTO-8: Thms
1.6–1.8 are stated for every measurable a.s.-Busemann `X`; AUTO-10, AUTO-11, AUTO-19, AUTO-20; R4 Q3 for Prop 7.2's constants). Do not spawn subagents.

## Targets

| anchor | frozen file | manifest id | provider | seal commit |
|---|---|---|---|---|
| `DirectedUST.thm_1_7_3` | `P/DirectedUST/Frozen/Anchors/Thm_1_7_3.lean` | `thm.thm_1_7_3.v1` | `DirectedUST.Internal.thm_1_7_3` | `7c74eb0` |
| `DirectedUST.thm_1_7_4` | `P/DirectedUST/Frozen/Anchors/Thm_1_7_4.lean` | `thm.thm_1_7_4.v1` | `DirectedUST.Internal.thm_1_7_4` | `59f2678` |
| `DirectedUST.prop_7_2` | `P/DirectedUST/Frozen/Anchors/Prop_7_2.lean` | `thm.prop_7_2.v1` | `DirectedUST.Internal.prop_7_2` | `f1ab0a3` |

The approved `DRAFT_SORRY` baseline of every anchor is the freeze commit `473c0c8`; the only allowed change since then is the proof body
(`git -C P diff 473c0c8 HEAD -- <frozen file>`). Source: `P/source/paper.txt` (Thm 1.7 statement and §4 proofs of (3), (4); §7 Prop 7.2, (7.8)–(7.20); formulas in
`P/source/arxiv-2609.22514v1/*.tex`); source audits `P/review/source-audit/S3.md`, `S4.md`, `S5.md`. The definitions in each statement's closure (`IsBusemann`, `walkLaw`,
`IsCouplingSeq`, `CompEvent`, `GoodEvent`, `sdpE`, `MatedVertex`, `OpenMeandricVertex`, `MatedCRTVertex`, …) were audited at M1 (`P/review/audits/AU-M1-surface-{A,B,C}.md`)
— bind to those audits if their bytes are unchanged since `473c0c8` (manifest `definition_closure` hashes), otherwise audit them.

## Tasks (per anchor; skill: pin → reconstruct → verify bytes → five-bin table → semantic closure → seal/axioms)

1. Pin identity (ABI via `python3 -I tools/leanprobe.py abi <Module> <Decl>` against the manifest; closure hashes).
2. Reconstruct each statement independently from the source and the rulings; five-bin table; fail on EXCESS. Points to check: Thm 1.7 (3) — the constant `c` is
   quantified after `X` (as the paper: `c` may depend on the law, which is fixed — check this is the paper's order or a ruled reading) and `x ∈ ℝ₊`; Thm 1.7 (4) — `k ≤ 0`
   and the a.s. quantifier placement; Prop 7.2 — one coupling sequence independent of `p`, then `c` depending on `p`, `CompEvent n c` = (7.8) with `c₈`, the `O(n^{-p})`
   form (R4 Q3).
3. Inhabitation: transient examples applying each theorem; for Thms 1.7 (3), (4) instantiate `X` with the measurable Busemann function of the sealed `thm_1_5` to show
   the hypotheses are satisfiable; for Prop 7.2 the `IsCouplingSeq` conjunct is part of the conclusion.
4. Seal: proof-body-only diffs; `lake build` the three anchor modules; `python3 -I tools/leanprobe.py axioms` on each.
5. Provider sanity: read the providers and skim the modules they rest on (`P/DirectedUST/Internal/{Thm17,Prop72}/*.lean`, `P/DirectedUST/Infrastructure/Mullin/Orientation/*.lean`,
   `P/DirectedUST/Infrastructure/Mated/*.lean`); no hypothesis assumed that the source proves (every conditional helper such as `exp_tail_of_pathBound` must be discharged),
   no draft anchor or other provider imported (sealed anchors are fine). Note: `Thm17/RChain.lean` uses `import all` of `Thm17.GeomTail`; check that this is benign.

Transient Lean checks go in `P/.lake/probes/AU-P7/` (delete afterwards): `cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/AU-P7/X.lean`.

## Output

Write `P/review/audits/AU-P7-batch.md`: the skill's verdict lines for each anchor (`DECLARATION_FIDELITY`, five-bin table, inhabitation, `SEAL`, `AXIOMS`, final
`STATUS: PROVED | FAIL`), each with supporting commands and outputs, and any finding. Do not edit any other file; do not commit. Hard rules: `P/briefs/_hard_rules.md`.
Final message: the verdict lines per anchor and any finding.
