# Brief T17B: time-pair dictionary and window theorem (TP4), right chain (TH3), and the Thm 1.7 (3) provider

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-4 window rule, AUTO-8, AUTO-19),
the source `P/source/paper.txt` §2.3 (Def 2.9, time pairs), §2.7 (Lemma 2.21) and §4 (proof of Thm 1.7 (3)); formulas in `P/source/arxiv-2609.22514v1/*.tex`;
and the design `P/review/plans/TOPO-design.md` §3.1 (`redTimes`, `blackPairs`, the dictionary `tpairSet_eq`, `tpair_*` lemmas), §3.2 (`E_{c,d}` =
`orientation ((xs.take d).drop c)`, `window_tpairSet`, `lemma_2_21`), §4 (Thm 1.7 (3): `exists_path_x0_x1` via consecutive `rMinTimes`, the assembly), §6 rows
TP4, TH3, and Appendices B–C (verbatim statements). Target (read-only): the frozen anchor `P/DirectedUST/Frozen/Anchors/Thm_1_7_3.lean` (`thm_1_7_3`); the
manifest entry `thm.thm_1_7_3.v1` registers `DirectedUST.Internal.thm_1_7_3` in `DirectedUST.Internal.Anchors.Thm_1_7_3` (a stub). Build on (read-only;
import): the **SEALED** anchors `thm_1_5`, `thm_1_7_4`, `prop_2_7`, `prop_3_5`; `P/DirectedUST/Internal/Thm17/{PathBound,LChain,GeomTail}.lean`
(`busemann_path_bound`, `rMinTimes`, `rMinCount`, `walkLaw_rMinCount`, the conditional `exp_tail_of_pathBound` — its hypothesis is exactly the a.s. path bound
`−(rMinCount − 1) ≤ X 1 − X 0` that this packet must prove); `P/DirectedUST/Internal/Thm15/*.lean`; `P/DirectedUST/Infrastructure/Mullin/{Procedure,Infinite}/*.lean`
(`contour_ofWalk_append`, `ofWalk_baSeg`, `ofWalk_halves`, `ofWalk_lst_inv`, `ofWalk_rst_inv`, `step_cases`, `orientation_prefix_stable`, `arr_prefix_mono`,
`uVert_val`, `xVertex_nat_eq`, `nonempty_hom_iff`). Do not spawn subagents.

## Goal (bounded; land in order)

1. **TP4** (`P/DirectedUST/Infrastructure/Mullin/Orientation/{TimePairs,Window}.lean`, namespace `DirectedUST.Mullin`, ≈1.9k): `tpair`, `redTimes`, `blackPairs`,
   `tpairSet`, the dictionary `tpairSet_eq` (red darts = E/W steps, black darts = matched N/S pairs, one dart per pair), `tpair_lt`, `tpair_red`, `tpair_injOn`,
   `mem_orientation_take_iff`, `tpair_take`, `tpair_prefix_stable`; `window_tpairSet` (AUTO-4 rule) and `lemma_2_21`. Check the dictionary by `#eval` first.
   This module is shared with Prop 7.1 (a), (b) (AUTO-20 (iv)): keep names stable and statements general.
2. **TH3** (`P/DirectedUST/Internal/Thm17/RChain.lean`): `exists_path_x0_x1` — a path from `x_0` to `x_1` of length `p.length + 1 ≤ rMinCount Z` when `x_1` exists
   **and `rMinTimes Z` is finite** (the T17A handoff notes `rMinCount` is `ncard`, 0 on infinite sets; prove a.s. finiteness of `rMinTimes` — `R` hits `−1` a.s.
   by `ae_hit` — and use it). Chain over consecutive elements of `rMinTimes` via red/black darts of the dictionary, lifted to the infinite quiver.
3. **Provider** `DirectedUST.Internal.thm_1_7_3` with the anchor's statement **verbatim** (stub `P/DirectedUST/Internal/Anchors/Thm_1_7_3.lean`; keep its docstring),
   from `exp_tail_of_pathBound` + the a.s. path bound (from `busemann_path_bound` and `exists_path_x0_x1`). Seal probe in `P/.lake/probes/T17B/Seal.lean`
   (fresh name, `exact` the provider with the anchor's binder names `X hX hB`).

Statements of the design are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Internal.Anchors.Thm_1_7_3`;
`python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for the provider and every new public theorem; `tools/check.sh --quick`. Check `df -h ~`.

## Ownership and rules

You own the stub `P/DirectedUST/Internal/Anchors/Thm_1_7_3.lean`, new files under `P/DirectedUST/Infrastructure/Mullin/Orientation/` and the new file
`P/DirectedUST/Internal/Thm17/RChain.lean` (≤ 1500 lines each). The provider must not import any `DRAFT_SORRY` anchor or another provider (sealed anchors are
fine). Another worker is concurrently writing `P/DirectedUST/Infrastructure/Mated/` and `P/DirectedUST/Internal/Prop72/`; do not touch them. Hard rules:
`P/briefs/_hard_rules.md`, verbatim. **Draft exclusively in `P/.lake/probes/T17B/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete
the probe directory at the end. Do not edit any other existing file; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`, the manifest. Stop
condition: land what is sorry-free (TP4 first) and report the exact obstruction.

## Handoff

Files; the provider's statement (verbatim) and seal probe output; main statements; deviations; build/axiom/gate outputs.
