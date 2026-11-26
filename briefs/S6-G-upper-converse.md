# Brief S6-G: §6 packet S6-G

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-24 and the rulings it cites), the design `P/review/plans/SEC6-design.md` (all of it; your packet
is row S6-G of §3 and the matching items of §2), the source `P/source/paper.txt:L3588-4186` (§6; formulas from the TeX source `P/source/arxiv-2609.22514v1/*.tex`, authoritative), and `P/STATUS.md` (landed/sealed
inventory). **Update to the design:** `lemma_2_19`, `thm_1_7_1`, `thm_1_8`, `thm_1_6` are now SEALED (as are `thm_1_5`, `thm_1_7_2/3/4`, `lemma_2_10`, `prop_2_7`, `prop_3_5`, …): consume the sealed anchors directly
(`import DirectedUST.Frozen.Anchors.Thm_1_7_1` etc.; refer to them as `DirectedUST.thm_1_7_1`), so no `_of_CI` statements are needed in §6. Do not spawn subagents.

## Goal

Design §2.3, packet **S6-G**: the converse dictionary — a vertex that is a time target of a future-minimum time (the converse of the landed `upperVertices_timeTarget`; grep `IncreasingDict.lean`, `Orientation/*`, `Mullin/Infinite/*` for the forward direction and the stack invariants) lies in `upperVertices`, in the exact forms consumed by S6-F cases (A) (tail `u_a` of the first dart with `b > n`, `a ≥ n`, a future-minimum vertex `= x^n_{-i}`) and (B) (black dart with `a ≤ n < b`: tail in `upperVertices` via the unmatched N / blue edge, head `x^n_κ`); and `lowerVertices ⊆ {x_k : −σ_0 ≤ k ≤ σ^R_0}` (range statement, via `StageBoundary`: `xStage w (−i) = headM ba[i−1]`). Evaluate each claim on all walks of length ≤ 8 first (`#eval` on the frozen `lowerVertices`/`upperVertices` or `tools/ref/mullin.py`).

Statements of the design are binding (strengthen if needed, never weaken; if one is false, give a counterexample — check numerically with `P/tools/ref/*.py` or `#eval` on the frozen definitions — and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight).

## Ownership and rules

New files only: `P/DirectedUST/Infrastructure/Mullin/Orientation/UpperConverse*.lean` (and `P/DirectedUST/Internal/Section6/Range*.lean` if it needs Internal results) (≤ 1500 lines each). Another worker is concurrently writing `P/DirectedUST/Internal/Section6/{Classes,Cut}*.lean` (S6-A); do not touch them. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem
anchor — `thm_6_1`, `thm_6_2`, `thm_6_4`, `thm_1_10`, `thm_1_12` — or its provider). Before defining a new global name, grep that it is unused. **Draft exclusively in `P/.lake/probes/S6-G/`; copy a file into `DirectedUST/`
only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report
the exact obstruction with the remaining goal.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what the next packets (S6-G's consumers in §3) can now consume.
