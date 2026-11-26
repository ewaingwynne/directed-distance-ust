# Brief S6-B: §6 packet S6-B

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-24 and the rulings it cites), the design `P/review/plans/SEC6-design.md` (all of it; your packet
is row S6-B of §3 and the matching items of §2), the source `P/source/paper.txt:L3588-4186` (§6; formulas from the TeX source `P/source/arxiv-2609.22514v1/*.tex`, authoritative), and `P/STATUS.md` (landed/sealed
inventory). **Update to the design:** `lemma_2_19`, `thm_1_7_1`, `thm_1_8`, `thm_1_6` are now SEALED (as are `thm_1_5`, `thm_1_7_2/3/4`, `lemma_2_10`, `prop_2_7`, `prop_3_5`, …): consume the sealed anchors directly
(`import DirectedUST.Frozen.Anchors.Thm_1_7_1` etc.; refer to them as `DirectedUST.thm_1_7_1`), so no `_of_CI` statements are needed in §6. Do not spawn subagents.

## Goal

Design §2.1 items **B2** and **B5**: `sec6_eq69` (`sdpE (u_0) (u_k) = ofReal (−X(L k))` on `{k ∈ S}`, `X = busemannFn`, via `busemannFn_eq_cut` (`Internal/Section4/ShiftLeft.lean`), `sdp_stage_eq` (`Internal/Thm15/*`), `u_eq_level`), submap monotonicity `sdp_{prefix n}(u_i,u_j) ≤ sdp_{(prefix j).drop i}(u_0,u_{j−i})` (`TimeModel.path_up`, `stageFunctor`, `sdp_stageEmb_le`, `arr_prefix_mono`), and the stationarity `walkLaw.map (fun ω => (prefixList ω j).drop i) = walkLaw.map (fun ω => prefixList ω (j − i))` (`prefixList_drop`, `Infrastructure/Walk/IIDShift.lean`).

Statements of the design are binding (strengthen if needed, never weaken; if one is false, give a counterexample — check numerically with `P/tools/ref/*.py` or `#eval` on the frozen definitions — and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight).

## Ownership and rules

New files only: `P/DirectedUST/Internal/Section6/{Busemann69,Submap}*.lean` (≤ 1500 lines each). Other workers are concurrently writing `P/DirectedUST/Internal/Section6/{Classes,Cut}*.lean` and `Infrastructure/Mullin/Orientation/UpperConverse*.lean`; do not touch them. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem
anchor — `thm_6_1`, `thm_6_2`, `thm_6_4`, `thm_1_10`, `thm_1_12` — or its provider). Before defining a new global name, grep that it is unused. **Draft exclusively in `P/.lake/probes/S6-B/`; copy a file into `DirectedUST/`
only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report
the exact obstruction with the remaining goal.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what the next packets (S6-B's consumers in §3) can now consume.
