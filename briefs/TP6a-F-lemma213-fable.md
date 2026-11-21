# Brief TP6a-F (Fable): Lemma 2.13, yellow-start apex form — after a Sonnet spike showed the design's route wrong

You are the Fable worker for the hardest packet of the Lean 4 formalization in `P = ~/directed-distance-ust` (a Sonnet attempt spiked it and did not land code; the orchestrator
authorized this Fable attempt under AUTO-19 (v)). Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-19), the **spike results `P/review/plans/TP6a-spike.md`** (which claims hold, which fail,
the corrected separation statement, the new crossing-case claim (Z)), the source `P/source/paper.txt` §2.5 (Lemma 2.13 and its proof, ~L1350-1420, Figures 11–12; formulas in
`P/source/arxiv-2609.22514v1/*.tex`), the design `P/review/plans/TOPO-design.md` §1 (what "clockwise", `LHat`, faces mean on the frozen data), §3.4 (route — partly superseded by the
spike), Appendix B (statements `lemma_2_13`, `lemma_2_13_apex`, `lemma_2_13_cut`, `pathDarts`) and Appendix D (the evaluation harness), and `P/review/plans/SEC7-design.md` §3.3
(`geodesic_time_chain`, the Prop 7.1 (b) consumer). Landed (read-only; import): everything under `P/DirectedUST/Infrastructure/Mullin/Orientation/` (time pairs and dictionary,
`tpair_tail/head`, `mem_orientation_snoc`; Jordan `jordan_disjoint`/`jordan_cover`/`pot_*`/`edge_mem_union`/`freach_pot`/`pot_fan`; Lemma 2.11 `no_cw_cycle`,
`isCW_of_left_face_ext`; Lemma 2.12 `orient_unique`; interface `interface_tail(_upper)`, `redArcVerts`, `IfInv`; `DualArrow`), `P/DirectedUST/Infrastructure/Mullin/{Generic,Procedure,
Infinite}/*.lean` (non-crossing `ntpair_nested`/`ntpair_no_half`/`tpair_nested`/`tpair_no_ba`, faces, dual tree, `ofWalk_baSeg`, `contour_ofWalk_append`, surgery lemmas,
`arrow_leave`, `arr_restrict_critical`, `stage_path_lift`, `isVert_mono`). Frozen (read-only): `P/DirectedUST/Frozen/{Geodesic,MullinMap,Triangulation}/*.lean`. Do not spawn
subagents.

## Goal (land in order)

New files under `P/DirectedUST/Infrastructure/Mullin/Orientation/` (`Separation.lean`, `Increasing*.lean`; namespace `DirectedUST.Mullin`):
1. The corrected separation lemma (spike row "corrected (SEP)") for `I = ba ∪ P_{≤j}` (a connected edge set with chords).
2. **`lemma_2_13_apex_yellow`**: for a simple directed path in `E_n` (the frozen `orientation`) from a vertex of `{x¹} ∪ (yellow arc)` to `u_n`, the time pairs `(a_j, b_j)` of its darts
   satisfy `a_j < b_j ≤ n` and `b_j ≤ a_{j+1}` (Appendix B shape, with the start restricted; a distinct name). You choose the proof: the paper's induction with the corrected
   (SEP), the stage-form first-hit exclusion, the corner argument at `x²`, and (Z) for the crossing case are the spike's suggestions — a different combinatorial route (e.g. an
   induction on `n` with a stronger invariant, or an argument through the contour order / non-crossing of time pairs) is welcome if it closes. Evaluate every new intermediate claim
   on all walks of length ≤ 7 with the harness before proving it.
3. `lemma_2_13_cut` for yellow starts (infinite map at a cut time; from 2 + the landed `arrow_leave`, `arr_restrict_critical`, `stage_path_lift`), and the Prop 7.1 (b) interface
   `geodesic_time_chain` of SEC7-design §3.3 if it follows directly (otherwise state what it still needs).

Do not weaken any statement relative to the paper for yellow starts; if a statement is false, give a counterexample and the corrected form. If the whole does not close, land every
sorry-free intermediate (in particular (SEP), (Z) if proved) and report the exact remaining gap.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.Mullin.Orientation.<Module>`;
`python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only under `P/DirectedUST/Infrastructure/Mullin/Orientation/` (≤ 1500 lines each). Another agent is concurrently designing §4–§5 (no code). Hard rules:
`P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in
`P/.lake/probes/TP6aF/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch
`P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim); the proof route actually used; deviations; build/axiom/gate outputs; what TP6b (purple starts, general ends) and P71c need.
