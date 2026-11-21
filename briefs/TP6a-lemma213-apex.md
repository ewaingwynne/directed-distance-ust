# Brief TP6a: Lemma 2.13 in the apex-ending form (time pairs along a directed simple path ending at u_n are ordered) — the riskiest Tier B packet

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-19 (iii): apex form first; (v): Fable fallback after a
failed Sonnet attempt), the source `P/source/paper.txt` §2.5 (Lemma 2.13 and its proof, ~L1350-1420, Figures 11–12; formulas in `P/source/arxiv-2609.22514v1/*.tex`), and the design
`P/review/plans/TOPO-design.md` §3.4 (the route: induction on `j`; the `e1` case; stage facts (T1); the "inside" case `a_{j+1} < b_{j+1} ≤ b_j` via the separation lemma (SEP) and a
clockwise directed cycle contradicting Lemma 2.11; the "crossing" case `a_{j+1} < b_j < b_{j+1}` — **not yet worked out in the design**; endpoint cases), §5 (exports: consumers are
Lemma 3.11 at a cut time and Prop 7.1 (b) via `geodesic_time_chain`, both apex-ending), §6 row TP6a, risk (1), and Appendix B (`lemma_2_13`, `lemma_2_13_apex`, `lemma_2_13_cut`,
`VL`/`lowerVertices`, `pathDarts`, verbatim). Also read `P/review/plans/SEC7-design.md` §3.3 (`geodesic_time_chain` and its requirement `u_0, u_n ∈ VL`). Landed (read-only;
import): `P/DirectedUST/Infrastructure/Mullin/Orientation/*.lean` (time pairs `tpair`, `tpair_tail`, `tpair_head`, dictionary, `mem_orientation_snoc`; Jordan `jordan_disjoint`,
`jordan_cover`, `pot_*`, `edge_mem_union`, `freach_pot`; `no_cw_cycle`, `isCW_of_left_face_ext`; `orient_unique`; interface `interface_tail`, `interface_tail_upper`,
`redArcVerts`), `P/DirectedUST/Infrastructure/Mullin/{Generic,Procedure,Infinite}/*.lean` (non-crossing `ntpair_nested`, `ntpair_no_half`, `tpair_nested`, `tpair_no_ba`;
`ofWalk_baSeg`, `contour_ofWalk_append`; `arrow_leave`, `arr_restrict_critical`, `stage_path_lift`, `isVert_mono`). Frozen (read-only): `P/DirectedUST/Frozen/Geodesic/*.lean`
(`lowerVertices`, `upperVertices`), `MullinMap/*`. Do not spawn subagents.

## Goal (bounded; land in order; spike first)

New files under `P/DirectedUST/Infrastructure/Mullin/Orientation/` (`Separation.lean`, `Increasing*.lean`; namespace `DirectedUST.Mullin`):
0. **Spike (do first, report even if you go no further):** turn every intermediate claim of the route (the stage facts (T1), (SEP), the first-hit cycle `PC` being directed in
   `E_{b_j}` and clockwise, and above all the crossing case) into Bool checks and evaluate them on all walks of length ≤ 7 (the `Dump.lean`/`an*.py` harness of TOPO-design
   Appendix D can be reused), before writing any proof. If a claim fails, find the correct one.
1. **(SEP)**: off-cycle vertices get a side class from any incident face (fan lemma); adjacent off-cycle vertices share it; a path from one class to the other meets the cycle.
2. **`lemma_2_13_apex`** (Appendix B; apex-ending, start on the yellow arc / `lowerVertices` as the two consumers need — read them): for a simple directed path ending at `u_n`, the time
   pairs `(a_j, b_j)` of its darts satisfy `a_j < b_j ≤ n` and `b_j ≤ a_{j+1}`.
3. **`lemma_2_13_cut`** (Appendix B): the infinite-map form at a cut time (a simple path to the cut vertex stays in `m_{0,T}`; then the apex form).

Statements of Appendix B are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form). If the crossing case does not close,
land (SEP), the spike results and every sorry-free intermediate, and report the exact obstruction with what remains — this packet has an approved Fable fallback.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.Mullin.Orientation.<Module>`;
`python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only under `P/DirectedUST/Infrastructure/Mullin/Orientation/` (≤ 1500 lines each). Another agent is concurrently designing §4–§5 (no code). Hard rules:
`P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in
`P/.lake/probes/TP6a/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end (keep the spike's results in your handoff). Do not
edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Spike results (each intermediate claim: holds / fails with counterexample / corrected form); files; main statements (verbatim); deviations; build/axiom/gate outputs; if unfinished,
the exact remaining gap and a size estimate.
