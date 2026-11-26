# Brief S6-A: §6 packet S6-A

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-24 and the rulings it cites), the design `P/review/plans/SEC6-design.md` (all of it; your packet
is row S6-A of §3 and the matching items of §2), the source `P/source/paper.txt:L3588-4186` (§6; formulas from the TeX source `P/source/arxiv-2609.22514v1/*.tex`, authoritative), and `P/STATUS.md` (landed/sealed
inventory). **Update to the design:** `lemma_2_19`, `thm_1_7_1`, `thm_1_8`, `thm_1_6` are now SEALED (as are `thm_1_5`, `thm_1_7_2/3/4`, `lemma_2_10`, `prop_2_7`, `prop_3_5`, …): consume the sealed anchors directly
(`import DirectedUST.Frozen.Anchors.Thm_1_7_1` etc.; refer to them as `DirectedUST.thm_1_7_1`), so no `_of_CI` statements are needed in §6. Do not spawn subagents.

## Goal

Design §2.1 item **B1** (eq (6.2)–(6.7)): `sdp_class_invariant` (`sdpE (u_0) (u_k)` constant on `UnmarkedIso` classes), `cut_iff_srm` (cut marks `vidx = arcLen ∧ ebar = none` ⟺ `k ∈ S`, the simultaneous running minimum times), the quantitative bound `P[k ∈ S] ≥ 1/(k+2)` (check whether `P/DirectedUST/Internal/Prop35/*` (sealed `prop_3_5` internals, `Ballot.lean`) already exports it; else prove it, ≈100 lines), the class counting `|A| ≤ (k+1)²·|A ∩ B|` (fibres of the mark-normalisation map via `Lemma210/Marks.exists_unique_walk_with_marks`, `class_ncard`), and **`E_k_le`**: `P[E_k] ≤ (k+1)²(k+2)·P[E_k ∩ {k ∈ S}]` for every event `E_k` on the first `k` steps that is a union of `UnmarkedIso` classes (state it for the `sdp(u_0,u_k) ≥ T` events, which is what S6-C consumes, and generically if cheap).

Statements of the design are binding (strengthen if needed, never weaken; if one is false, give a counterexample — check numerically with `P/tools/ref/*.py` or `#eval` on the frozen definitions — and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight).

## Ownership and rules

New files only: `P/DirectedUST/Internal/Section6/{Classes,Cut}*.lean` (≤ 1500 lines each). Another worker is concurrently writing `P/DirectedUST/Infrastructure/Mullin/Orientation/UpperConverse*.lean` (S6-G); do not touch it. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem
anchor — `thm_6_1`, `thm_6_2`, `thm_6_4`, `thm_1_10`, `thm_1_12` — or its provider). Before defining a new global name, grep that it is unused. **Draft exclusively in `P/.lake/probes/S6-A/`; copy a file into `DirectedUST/`
only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report
the exact obstruction with the remaining goal.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what the next packets (S6-A's consumers in §3) can now consume.
