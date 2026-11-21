# Brief M7E: §7 packet P71a — Prop 7.1 (a): a dual arrow projects to a directed edge of the Mullin map (`tpair_iff_dualArrow`, `uOf_adj`, `sdpE_u_le`)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-19, AUTO-20), the source `P/source/paper.txt`
§7.1 (Prop 7.1, the first inequality and its proof: red/blue/green cases; formulas in `P/source/arxiv-2609.22514v1/Universality.tex`), and the design
`P/review/plans/SEC7-design.md` §3.1, §3.2 (`uOf`, `uOf_adj`, `sdpE_u_le`, and the shared `tpair_iff_dualArrow`: an oriented red/black dart with `tpair = (a,b)`, `0 < a`, iff a
dual arrow `a* → b*`; for `a = 0`, `b = 1`), §5 row P71a. Frozen (read-only; import): the anchor statement `P/DirectedUST/Frozen/Anchors/Prop_7_1.lean` (for the exact shape of
the first inequality; do not prove the anchor here), `P/DirectedUST/Frozen/{MatedMeandric,MullinMap,Triangulation}/*.lean`. Landed (read-only; import):
`P/DirectedUST/Infrastructure/Mullin/Orientation/{Step,TimePairs,Endpoints,Window}.lean` (`tpair`, `tpairSet_eq` dictionary, `tpair_tail`, `tpair_head`, `mem_orientation_snoc`),
`P/DirectedUST/Infrastructure/Mated/*.lean` (`matedVertex_nonempty_hom_iff`, `adqDset_ofWalk`, `AdqInv`, `sdpE_le_of_adj`), `P/DirectedUST/Internal/Prop71/*.lean`
(`uIdx`, `mullinVertex_u_val`, `triVerts_red_iff`). Do not spawn subagents.

## Goal (bounded, ≈1.5k lines)

New files `P/DirectedUST/Infrastructure/Mullin/Orientation/DualArrow.lean` (the shared `tpair_iff_dualArrow`, namespace `DirectedUST.Mullin`; it lives next to `TimePairs`
because Lemma 2.13 consumers reuse it) and `P/DirectedUST/Internal/Prop71/Arrow.lean` (namespace `DirectedUST.Internal`):
1. `tpair_iff_dualArrow` (design §3.2), via the dictionary (red darts = E/W steps with `tpair = (j−1, j)`; black darts = matched N/S pairs) and the (7.4)–(7.6) arrow criterion.
2. `uOf`, `uOf_adj` (each dual arrow `a* → b*` gives `sdpE (u_a) (u_b) ≤ 1` in the Mullin map: red / blue / green cases), `sdpE_u_le` (`sdpE (uOf a) (uOf b) ≤ sdpE a b`, by
   `sdpE_le_of_adj`) — in exactly the form the first conjunct of the frozen `prop_7_1` needs (read it: `a.val < b.val`, `MullinVertex.u … ⟨a.val, _⟩`).

Check `tpair_iff_dualArrow` by `#eval` on all walks of length ≤ 6 first. Statements of the design are binding where given (strengthen if needed, never weaken; if one is false,
give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public
theorem; `tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only (the two above, ≤ 1500 lines each). Another worker is concurrently writing `P/DirectedUST/Infrastructure/Mullin/Orientation/{Cycle,TreeCut,Potential,Fan,Jordan,
NoCwCycle}.lean`; do not touch those. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a
DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/M7E/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the
probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report
the exact obstruction.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs.
