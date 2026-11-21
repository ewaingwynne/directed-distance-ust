# Brief IA1: infinite maps, packets INF-A1 (prefix stability) and INF-A2 (`CutInv`, Lemma 3.2: boundary cut vertices at critical times)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (R1, AUTO-4, AUTO-18), the
source `P/source/paper.txt` §2.7 (infinite maps, L1817-1961: (2.26), (2.27)) and §3 (Def 3.3 and (3.1), Lemma 3.2 with its proof, ~L1962-2040;
formulas in `P/source/arxiv-2609.22514v1/*.tex`), and the design `P/review/plans/INF-design.md` §0, §1 (frozen definitions and evidence),
§2.1–2.2, §3 rows INF-A1, INF-A2 (and "order of attack" item 2: spike the `e1` and `n1`-pop cases of `CutInv` first), Appendix A (statements:
`vred_prefix_mono`, `IsVert`, `uVert`, `u_red`, `xVertex_isSome_iff`, `nonempty_hom_iff`, `stageEmb`/`stageFunctor`, `isCriticalAt_iff`,
`lemma_3_2_arrow`, verbatim), Appendix D (`CutInv`, verbatim, including the corrected right-stack clause) and Appendix E (the executable
invariant checks). Frozen definitions (read-only; import): `P/DirectedUST/Frozen/Future/*.lean`, `P/DirectedUST/Frozen/Triangulation/*.lean`,
`P/DirectedUST/Frozen/Walk/*.lean`. Landed infrastructure (read-only; import): `P/DirectedUST/Infrastructure/Mullin/Procedure/{WF,PushWF,PopWF,
Lookup,Stacks}.lean` (`WF`, `ofWalk_wf`, lookup specs, `lemma_2_3`) and, if useful, `Procedure/Surgery*.lean`. Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): Tier A of Thm 1.5 (infinite map built from prefixes; Lemma 3.2 is a purely procedural invariant),
below the draft anchor `thm_1_5`; no draft anchor imported.

## Goal (bounded, ≈1.6k lines; land in order)

1. **INF-A1** (`P/DirectedUST/Infrastructure/Mullin/Infinite/Prefix.lean`): the Appendix A stability statements (vertex ids/colours stable under
   extending the prefix, `uVert`, `xVertex_isSome_iff`, quiver unfolding `nonempty_hom_iff`, `stageEmb`/`stageFunctor`, and the
   stopping-time dependence of `hitTimeL/R`).
2. **INF-A2** (`.../Infinite/CutInv.lean`, `.../Infinite/CutVertex.lean`): `isCriticalAt_iff` ((3.1): critical at `n` iff `L(n) = min L` and
   `R(n) = min R` up to `n`, i.e. `n` is a simultaneous running minimum time), the invariant `CutInv` (Appendix D), `cutInv_append` (preserved by
   every later step), and `lemma_3_2_arrow` (every arrow of `m_{0,∞}` from an old vertex to a new one passes `u_n` — read the exact form). Check
   each clause of `CutInv` by `#eval` on small walks (Appendix E harness) before proving it; the naive right-stack clause is false (AUTO-18 (iii)).

Statements of Appendix A/D are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected
form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.Mullin.Infinite.<Module>`;
`python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~` before building
(~13 GB free).

## Ownership and rules

New files only under `P/DirectedUST/Infrastructure/Mullin/Infinite/` (≤ 1500 lines each; namespace `DirectedUST.Mullin`). Another worker is
concurrently writing `P/DirectedUST/Infrastructure/Mullin/Procedure/`; do not touch it. Hard rules: `P/briefs/_hard_rules.md`, verbatim
(importing frozen DEFINITION files is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in
`P/.lake/probes/IA1/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit
existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact
obstruction for the rest.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what INF-A3 (directed reachability to the cut vertex) can now consume.
