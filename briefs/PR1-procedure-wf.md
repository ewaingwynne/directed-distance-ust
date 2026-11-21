# Brief PR1: combinatorial core, procedure packet P1 of the design (well-formedness invariant of the Mullin procedure)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (R1, AUTO-2,
AUTO-4, AUTO-17), the source `P/source/paper.txt` §2.1 (Def 2.1 the Mullin procedure, properties (1)–(3), Lemma 2.3; formulas in
`P/source/arxiv-2609.22514v1/*.tex`), the M1 carrier design `P/review/plans/carriers.md` Q1 (the append-only dart structure; the frozen
files are authoritative where they differ), and the combinatorial design `P/review/plans/COMB-design.md` §1.1 (rows `nextFrom`, `fuel`,
`cycNext`, `ng`/`outD`/`redV`/`tri`/`dcol`/`dtail` junk defaults, `step`/`pop*`/`push*`/`ofWalk`, `toData` fields), §1.2 (the dictionary
between procedure stacks and intrinsic arcs; locality of one step; contour prefix), §2.4, §5 (row P1 and what P2/P3/P4 need from it).
Frozen definitions (read-only; import): `P/DirectedUST/Frozen/Triangulation/*.lean` (`MullinTriangulation` and its helpers, `ofWalk`,
`toData`, …) and `P/DirectedUST/Frozen/Walk/*.lean`. Python oracle `P/tools/ref/mullin.py` (read-only) for sanity checks. Do not spawn
subagents.

Off-frontier reason (recorded in STATUS.md): source-level lemmas on the frozen procedure (graph nodes `claim:mullin-prop-1..3`,
`claim:mullin-no-loops`, `claim:mullin-map-wellposed`, Lemma 2.3 `lem:2.3`), below the draft anchor `prop_2_7`; no draft anchor imported.

## Goal (bounded, ≈2k lines)

New files under `P/DirectedUST/Infrastructure/Mullin/Procedure/` (e.g. `WF.lean`, `Lookup.lean`, `Stacks.lean`; namespace
`DirectedUST.Mullin`):
1. A **well-formedness invariant** `WF (s : MullinTriangulation)` capturing everything later packets need about the dart structure:
   edge list / dart numbering (`d/2 < E`), triangle list with `tris[j-1].birth = j`, each triangle's dart triple and exactly one non-green
   dart, the boundary stacks (left: yellow then red; right: blue then purple; the active dart) as nodup lists of boundary darts, `bdry`
   nodup of length ≥ 2, `triOf d = none ↔ d ∈ bdry` for `d < 2E`, colours of vertices and edges (property (1)), no self-loops.
2. `step_wf : WF s → WF (step s x)` for each of the six step cases (`e1`; `e2`; `n1` push/pop; `n2` push/pop), `ofWalk_wf`.
3. Lookup specs that remove the junk defaults: `nextFrom_spec` (the first non-skipped dart is found within the fuel, in fact within 3
   rotations — design P5 evidence; prove the bound you need), `phi_spec`, `outD` exists for blue/purple triangles, `ng` well defined.
4. **Lemma 2.3** (`lem:2.3`: stack heights vs running minima of the walk, i.e. `#left boundary = L(n) − min L`-type identities — read
   the source for the exact form) and the **stack dictionary** of design §1.2 as far as it is a statement about `ofWalk` alone
   (`toData.baSeg = lst.reverse.map Sum.inl`, `toData.halves = …`, `toData.c2 = endM`, `toData.vidx = lowerLeft.length`) — if the dictionary
   needs the surgery lemma of P2, land what does not and say so.

Check each invariant against `tools/ref/mullin.py` or `#eval` on small walks in a probe before proving it. State everything as lemmas
about the frozen definitions as they are; if a frozen definition behaves differently from the design's description, stop and report.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.Mullin.Procedure.<Module>`;
`python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (~13 GB free).

## Ownership and rules

New files only under `P/DirectedUST/Infrastructure/Mullin/Procedure/` (≤ 1500 lines each). You may import (read-only)
`P/DirectedUST/Infrastructure/Mullin/Generic/{Orbit,OrbCount}.lean`. Another worker is concurrently writing
`P/DirectedUST/Infrastructure/Mullin/Generic/{WordMatching,ReconstructAbstract}.lean`; do not touch them. Hard rules:
`P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files is allowed; never import a DRAFT_SORRY theorem anchor or its
provider). **Draft exclusively in `P/.lake/probes/PR1/`; copy into `DirectedUST/` only once it compiles with no `sorry`.** Delete the
probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop
condition: land what is sorry-free and report the exact obstruction for the rest.

## Handoff

Files; main statements (verbatim), in particular the exact `WF` definition; deviations from the design; build/axiom/gate outputs; what P2
(the surgery lemma) can now consume.
