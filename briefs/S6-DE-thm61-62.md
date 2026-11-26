# Brief S6-DE: §6 packet S6-DE

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-24 and the rulings it cites), the design `P/review/plans/SEC6-design.md` (all of it; your packet
is row S6-DE of §3 and the matching items of §2), the source `P/source/paper.txt:L3588-4186` (§6; formulas from the TeX source `P/source/arxiv-2609.22514v1/*.tex`, authoritative), and `P/STATUS.md` (landed/sealed
inventory). **Update to the design:** `lemma_2_19`, `thm_1_7_1`, `thm_1_8`, `thm_1_6` are now SEALED (as are `thm_1_5`, `thm_1_7_2/3/4`, `lemma_2_10`, `prop_2_7`, `prop_3_5`, …): consume the sealed anchors directly
(`import DirectedUST.Frozen.Anchors.Thm_1_7_1` etc.; refer to them as `DirectedUST.thm_1_7_1`), so no `_of_CI` statements are needed in §6. Do not spawn subagents.

## Goal

Design §2.1 item **B6** and §2.2 (packets S6-D, S6-E): the `thm_6_1` provider `P/DirectedUST/Internal/Anchors/Thm_6_1.lean` (statement = the frozen `thm_6_1` verbatim; from `sec6_tail_prefix` at `C̃ = C (log n)²` and `absorb_poly`; follow the pattern of sealed providers such as `Internal/Anchors/Thm_1_8.lean`; the orchestrator seals it via `tools/seal.py`, you never edit the frozen anchor), and Thm 6.2: `ust_count_lower` (`c n^{−p} ≤ P[IsQuadrantExcursion]` for the uniform `2n`-step walk, via shuffles of two Dyck words, Mathlib `DyckWord`/`catalan`, no Stirling), `ust_reduction` (`(ustWalkLaw n) A ≤ (uniform walk) A / P[E_n]`, `u_0 = u_{2n}` on excursions, surjectivity of `t ↦ u_t` onto `MullinVertex` — **import `exists_u_eq` from `Internal/Prop71/USurj.lean` (owned by packet T12, AUTO-26); do not re-prove it; the names `IsDyckSign`/`DyckSign` are reserved for T9**, concatenation `sdp(u_i,u_j) ≤ sdp(u_i,u_{2n}) + sdp(u_0,u_j)`), and the provider `P/DirectedUST/Internal/Anchors/Thm_6_2.lean` (frozen `thm_6_2` verbatim). Evaluate the reduction claims on small `n` first.

Statements of the design are binding (strengthen if needed, never weaken; if one is false, give a counterexample — check numerically with `P/tools/ref/*.py` or `#eval` on the frozen definitions — and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight).

## Ownership and rules

New files only: `P/DirectedUST/Internal/Section6/Ust*.lean`, `P/DirectedUST/Infrastructure/Walk/QuadrantCount*.lean`, and the two provider stubs `Internal/Anchors/Thm_6_1.lean`, `Thm_6_2.lean` (currently docstring-only; you may fill them) (≤ 1500 lines each). Other §6 workers may be writing other `Internal/Section6/*` files; touch only yours. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem
anchor — `thm_6_1`, `thm_6_2`, `thm_6_4`, `thm_1_10`, `thm_1_12` — or its provider). Before defining a new global name, grep that it is unused. **Draft exclusively in `P/.lake/probes/S6-DE/`; copy a file into `DirectedUST/`
only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report
the exact obstruction with the remaining goal.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what the next packets (S6-DE's consumers in §3) can now consume.
