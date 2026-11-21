# Brief IA4: infinite maps, packet INF-A5 (deterministic core of Thm 1.5) and INF-A7 part 2 (`busemannFn` is Busemann)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-8, AUTO-18), the source
`P/source/paper.txt` §1 (Def 1.4/(1.5) the Busemann property, Thm 1.5, footnote 3) and §3 (proof of Thm 1.5: (3.7), (3.8), uniqueness; formulas in
`P/source/arxiv-2609.22514v1/*.tex`), and the design `P/review/plans/INF-design.md` §2.1 (the table: rows `lemma_3_2` (path form), `sdp_stage_eq`,
`exists_isBusemann`, `isBusemann_unique`, `isBusemann_busemannFn`), §2.4, §2.6, §3 rows A5, A7, risk 1, and Appendix A (statements from line ~283 on:
`lemma_3_2`, `sdp_stage_eq`, `exists_isBusemann`, `isBusemann_unique`, the assembly `thm_1_5_assembled`, verbatim). Frozen (read-only; import):
`P/DirectedUST/Frozen/Future/*.lean` (`IsBusemann`, `xVertex`, `FutureVertex` and its quiver), `MullinMap/MullinVertex_dist.lean`. Landed (read-only;
import): `P/DirectedUST/Infrastructure/Mullin/Infinite/{Prefix,CutInv,CutVertex,CutPaths}.lean` (`stageFunctor`, `nonempty_hom_iff`, `Arr`,
`isCriticalAt_iff`, `lemma_3_2_arrow(_of_append)`, `arr_ends`, `reachable_cut`, `stage_reach`, `xVertex_neg_eq_uVert`, `exists_admissible`,
`exists_reach_xn`), `P/DirectedUST/Internal/Thm15/{Hit,Measurable}.lean` (`ae_xVertex_isSome`, `m1`, `busemannFn`, `Good`, `good_m1`,
`exists_good_of_infinite`, `stageValue`, `busemannFn_eq_stage`), `P/DirectedUST/Internal/Section3/Lemma34.lean`. DLQG1 (import only):
`DirectedDistances.DirectedPath.*` (`sdp`, `sdp_difference_eq_of_common_separator` — find its module). Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): Tier A of Thm 1.5, below the draft anchor `thm_1_5`.

## Goal (bounded, ≈1.5k lines; land in order)

New files `P/DirectedUST/Internal/Thm15/Core.lean` (+ splits; namespace `DirectedUST.Internal`):
1. `lemma_3_2` (path form: every path of the infinite quiver from a vertex of `m_{0,n}` to a vertex outside passes `u_n`, at a critical `n`), from
   `lemma_3_2_arrow` and prefix stability (design §2.1 row).
2. `exists_isBusemann` (with `X` defined by the **infinite** `sdp`: `X(k) = d(x_k, u_T) − d(x_0, u_T)` at `T = T_{m₁(k)}`; DLQG1's
   `sdp_difference_eq_of_common_separator` with separator `u_{T}` and `lemma_3_2`) and `isBusemann_unique` (admissible sequences
   `w_j = x_{−K−j}`, `exists_admissible`). Both deterministic, taking `(simultaneousRunningMinTimes Z).Infinite` and `∀ k, (xVertex Z k).isSome`
   (Appendix A). These need **no** orientation monotonicity (design risk 1).
3. `sdp_stage_eq` (finite stage distance `MullinVertex.dist` at a critical stage = infinite `sdp`) and `isBusemann_busemannFn` need
   orientation monotonicity across prefixes (`arr_prefix_mono`, packet INF-A4, not yet written: it waits for the Prop 2.7 contour-append lemma).
   Prove them as **conditional helpers with distinct names** (`sdp_stage_eq_of_mono`, `isBusemann_busemannFn_of_mono`) taking exactly the
   statement of `arr_prefix_mono` from Appendix A (line ~238) as a hypothesis (hard rule 3: conditional helpers get distinct names; the
   hypothesis is discharged by INF-A4). If the `≤` direction of `sdp_stage_eq` (via `stageFunctor`) needs no hypothesis, prove it unconditionally.

Statements of Appendix A are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Internal.Thm15.Core`;
`python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only under `P/DirectedUST/Internal/Thm15/` (≤ 1500 lines each). Another worker is concurrently writing
`P/DirectedUST/Infrastructure/Mullin/Procedure/` and `P/DirectedUST/Internal/Prop27/`; do not touch them. Hard rules: `P/briefs/_hard_rules.md`,
verbatim (importing frozen DEFINITION files and the SEALED `prop_3_5` anchor is allowed; never import a DRAFT_SORRY theorem anchor or its provider).
**Draft exclusively in `P/.lake/probes/IA4/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at
the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free
and report the exact obstruction for the rest.

## Handoff

Files; main statements (verbatim); the exact hypothesis of the conditional helpers; deviations; build/axiom/gate outputs.
