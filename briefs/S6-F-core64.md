# Brief S6-F: §6 packet S6-F

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-24 and the rulings it cites), the design `P/review/plans/SEC6-design.md` (all of it; your packet
is row S6-F of §3 and the matching items of §2), the source `P/source/paper.txt:L3588-4186` (§6; formulas from the TeX source `P/source/arxiv-2609.22514v1/*.tex`, authoritative), and `P/STATUS.md` (landed/sealed
inventory). **Update to the design:** `lemma_2_19`, `thm_1_7_1`, `thm_1_8`, `thm_1_6` are now SEALED (as are `thm_1_5`, `thm_1_7_2/3/4`, `lemma_2_10`, `prop_2_7`, `prop_3_5`, …): consume the sealed anchors directly
(`import DirectedUST.Frozen.Anchors.Thm_1_7_1` etc.; refer to them as `DirectedUST.thm_1_7_1`), so no `_of_CI` statements are needed in §6. Do not spawn subagents.

## Goal

Design §2.3, packet **S6-F**: the deterministic core of Thm 6.4 (1), `sec6_64_key`: for `ω`, `n`, a critical time `T ≥ n`, `X^n := busemannFn (shiftN n ω)`, every `v ∈ lowerVertices (prefix n)` (an `x_k`, `−σ_0 ≤ k ≤ σ^R_0`) has `w ∈ upperVertices` with `sdp(v, w) ≤ X(k) − X^n(κ) + X^n(−σ_n − 1) − X(−σ_0 − 1)` for some `κ ∈ [−σ_n, σ^R_n]` — exactly as in design §2.3 (geodesic from `x_k` to `u_T`, `lemma_2_13` general form (landed), first dart with `b > n`, cases (A)/(B) via S6-G's converse dictionary, the normalising identity (6.35) from `sdp_shift_prefix`/`sdp_uVtx_drop` at the strict record low `τ_{σ+1} > n`, `busemannFn_eq_cut` for both walks, `sdp_stage_eq`). Check the inequality numerically first (the design reports 508 checks, 0 violations).

Statements of the design are binding (strengthen if needed, never weaken; if one is false, give a counterexample — check numerically with `P/tools/ref/*.py` or `#eval` on the frozen definitions — and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight).

## Ownership and rules

New files only: `P/DirectedUST/Internal/Section6/{Core,ExitDart}*.lean` (≤ 1500 lines each). Other §6 workers may be writing other `Internal/Section6/*` files; touch only yours. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem
anchor — `thm_6_1`, `thm_6_2`, `thm_6_4`, `thm_1_10`, `thm_1_12` — or its provider). Before defining a new global name, grep that it is unused. **Draft exclusively in `P/.lake/probes/S6-F/`; copy a file into `DirectedUST/`
only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report
the exact obstruction with the remaining goal.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what the next packets (S6-F's consumers in §3) can now consume.
