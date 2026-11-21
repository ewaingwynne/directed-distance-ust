# Brief M7D: §7 packets P71b (Result A, `u_eq_level`, degree ≤ 2·visits) and P71d (visits tail, degree tail, constants)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-9, AUTO-20 (i): the sharpened degree
bound), the source `P/source/paper.txt` §7.1 (Prop 7.1, Results A/B, (7.2); formulas in `P/source/arxiv-2609.22514v1/Universality.tex`), `P/review/source-audit/S5.md`
(S5-P4, S5-B.5), and the design `P/review/plans/SEC7-design.md` §3.3 (Result A: `triVerts`, `triDeg`, `maxTriDeg`, `result_A_path`), §3.4 (the AUTO-9 route:
`u_eq_level`, `triDeg_le_two_visits`, `visits_tail`, `maxTriDeg_tail`, `tail_constants`, verbatim), §5 rows P71b, P71d. Frozen (read-only; import):
`P/DirectedUST/Frozen/{Triangulation,MullinMap,MatedMeandric,Walk,Probability}/*.lean`. Landed (read-only; import): `P/DirectedUST/Infrastructure/Mullin/Procedure/*.lean`
(`WF`, surgery lemmas, `step_cases`, `lemma_2_3`), `P/DirectedUST/Infrastructure/Mated/*.lean` (in particular the stack/time invariant `AdqInv`, `adqInv_all`,
`adq_step`, `matedVertex_nonempty_hom_iff`), `P/DirectedUST/Infrastructure/Walk/{IIDShift,StrongMarkov}.lean` (`measurePreserving_shiftN`, `iterTime`,
`iIndepFun_block`, `identDistrib_block`, `strongMarkov_inter`), and `P/DirectedUST/Internal/Thm17/GeomTail.lean` (a similar `(3/4)^m` tail argument, for reference).
Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): §7 infrastructure below the draft anchor `prop_7_1` (degree bound and Result A; topology-free).

## Goal (bounded, ≈2.1k lines; land in order)

1. **P71b** (`P/DirectedUST/Internal/Prop71/ResultA.lean`, `.../Prop71/Degree.lean`; namespace `DirectedUST.Internal`): `triVerts`, `triDeg`, `maxTriDeg`; `result_A`
   (consecutive incident triangles at a red vertex have a dual arrow) and `result_A_path`; `u_eq_level` (`u_a = u_b ⇒ L(a) = L(b) ∧ L ≥ L(a)` on `[a, b]`);
   `triDeg_le_two_visits` (every `Δ_j` has red vertices only among `u_{j−1}, u_j`). Check each by `#eval` on all walks of length ≤ 6 first.
2. **P71d** (`.../Prop71/Tail.lean`): `visits` (design §3.4), `visits_tail` (shift by `t₀` + block independence, each block exits with probability ≥ 1/4),
   `maxTriDeg_tail` (union over `t₀ ≤ n`), `tail_constants` (`C = 2(p+1)/log(4/3) + 3`).

Do not write the `prop_7_1` provider (it also needs Prop 7.1 (a) and the chain bound, which depend on the time-pair module and Lemma 2.13). Statements of the design
are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public
theorem; `tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only under `P/DirectedUST/Internal/Prop71/` (≤ 1500 lines each). Another worker is concurrently writing `P/DirectedUST/Infrastructure/Mullin/Orientation/`,
`P/DirectedUST/Internal/Thm17/RChain.lean` and `P/DirectedUST/Internal/Anchors/Thm_1_7_3.lean`; do not touch them. Hard rules: `P/briefs/_hard_rules.md`, verbatim
(importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in
`P/.lake/probes/M7D/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not
touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what the `prop_7_1` assembly can now consume.
