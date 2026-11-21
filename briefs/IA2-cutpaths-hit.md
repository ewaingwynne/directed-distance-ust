# Brief IA2: infinite maps, packets INF-A3 (directed reachability to the cut vertex) and INF-A6 (a.s. every level is hit)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-4, AUTO-8, AUTO-16,
AUTO-18), the source `P/source/paper.txt` §2.7 ((2.26)–(2.27), Lemma 2.20, L1817-1961) and §3 (the proof of Thm 1.5 up to the admissible
sequences, footnote 3; formulas in `P/source/arxiv-2609.22514v1/*.tex`), and the design `P/review/plans/INF-design.md` §2.3 (INF-A3), §2.5
(INF-A6), §3 rows A3, A6, and Appendix A (statements `reachable_cut`, the yellow-arc orientation, `u_T = x_{−j}`, admissible sequences, `ae_hit`,
`ae_xVertex_isSome` — verbatim where given). Frozen definitions (read-only; import): `P/DirectedUST/Frozen/{Future,Triangulation,MullinMap,Walk,
Probability}/*.lean` (`orientation`, `xVertex`, `hitTimeL/R`, `IsBusemann`, `walkLaw`). Landed (read-only; import):
`P/DirectedUST/Infrastructure/Mullin/Infinite/{Prefix,CutInv,CutVertex}.lean` (`IsCriticalAt`, `isCriticalAt_iff`, `arr_ends`, `cutInvT_append`,
`uVert`, `xVertex_nat_eq`/`negSucc_eq`, `nonempty_hom_iff`, `vred_prefix_mono`), `Procedure/{WF,Lookup,Stacks,SurgeryDict}.lean` (`WF.lchain`,
`ofWalk_baSeg` = the dictionary `baSeg = lst.reverse.map inl`), `P/DirectedUST/Internal/Section3/Lemma34.lean` (`exc`, `iIndepFun_exc`,
`identDistrib_exc`, `ae_srmTime_ne_top`, `srmTime`), the sealed anchor `DirectedUST.prop_3_5`. DLQG1 (import only): `DirectedDistances.DirectedPath.*`
(`sdp`). Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): Tier A of Thm 1.5, below the draft anchor `thm_1_5`; no draft anchor imported.

## Goal (bounded; land in order)

1. **INF-A6** (`P/DirectedUST/Internal/Thm15/Hit.lean`, ≈450 lines; namespace `DirectedUST.Internal`): `ae_hit` (a.s. every level `−k` is hit by
   `L` and by `R`) via Lemma 3.4 + the second Borel–Cantelli lemma (`ProbabilityTheory.measure_limsup_eq_one`): the events `{exc j = [n1]}`
   are independent with probability `1/4`; on them `L(T_{j+1}) = L(T_j) − 1`; `L(T_j)` is nonincreasing; steps of `L` are in `{0, ±1}`. Same for `R`
   with `[n2]`. Then `ae_xVertex_isSome : ∀ᵐ Z ∂walkLaw, ∀ k, (xVertex Z k).isSome` (via `xVertex_isSome_iff`). This proves the graph's SOURCE_GAP
   node `eq:2.27#almost-sure` as far as Thm 1.5 needs it (AUTO-18 (ii)); if the full (2.27) (liminf = −∞ **and** limsup = +∞ of both coordinates)
   follows with little extra work (symmetry `Z ↦ −Z` of `walkLaw` for the limsup, or the events `{exc j = …}` with an `e1`-excursion), prove it too.
2. **INF-A3** (`P/DirectedUST/Infrastructure/Mullin/Infinite/CutPaths.lean`, ≈900 lines): at a critical stage `T`, both darts of every red edge are
   oriented, the yellow edges form the directed path `x_0 → x_{−1} → … → x_{−j} = u_T` (dictionary + `WF.lchain`), every red vertex of `m_{0,T}`
   has a directed path to `u_T` (`reachable_cut`, by strong induction on the vertex id), `u_T = x_{−j(T)}` when `L(T) = −j`, and admissible
   sequences (`w_i = x_{−K−i}`) reachable from every `x_k` (the footnote-3 non-vacuity of `IsBusemann`'s quantifier over sequences).

Statements of Appendix A are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form).
Check facts on small walks by `#eval` first.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>`
for every public theorem; `tools/check.sh --quick`. Check `df -h ~` before building (~13 GB free).

## Ownership and rules

New files only: `P/DirectedUST/Internal/Thm15/Hit.lean` (+ splits) and `P/DirectedUST/Infrastructure/Mullin/Infinite/CutPaths.lean` (+ splits),
≤ 1500 lines each. Another worker is concurrently writing `P/DirectedUST/Infrastructure/Mullin/Procedure/`; do not touch it. Hard rules:
`P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and the SEALED `prop_3_5` anchor is allowed; never import a DRAFT_SORRY
theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/IA2/`; copy a file into `DirectedUST/` only once it compiles with no
`sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`.
Stop condition: land what is sorry-free and report the exact obstruction for the rest.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what INF-A5 (deterministic core) can now consume.
