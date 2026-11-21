# Brief CM3: combinatorial core, packets C2-A (the tree `T`) and C2-B (the contour permutation is one cycle; contour adequacy)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-3, AUTO-17:
building the small DLQG1 modules `PlanarMap.CombinatorialMapEulerBound` and its imports is allowed), and the design
`P/review/plans/COMB-design.md` §1.1 (rows `treeReach`, `baSeg`, `restSeg`, `contour`, `cstep`, `size`), §2.2 (the single-cycle argument via the
doubled map and DLQG's `eulerChar_le_two_of_isConnected`, and its fallback: leaf-removal induction), §3 B, §5 rows C2-A, C2-B, §7 R2, and
Appendix A section B (`IsMullin.permOn_sig`, `permOn_cstep`, `contour_nodup`, `mem_contour_iff`, `contour_length`, `size_pos`, verbatim). Frozen
definitions (read-only; import): `P/DirectedUST/Frozen/MullinMap/MData*.lean` (`MData`, `IsMullin` with its 12 conjuncts, `contour`,
`cstep`, `treeReach`, `baSeg`, `size`, …). Landed infrastructure (read-only; import): `P/DirectedUST/Infrastructure/Mullin/Generic/{Orbit,
OrbCount,ReconstructPairs,ReconstructAbstract}.lean` (`PermOn`, `PermOn.toPerm`, `orbCount_eq_cycCount`, `mem_orbit_iff`, `orbKey_eq_iff`;
and the reconstruction helper `iso_of_encodingWalk_eq_of_props`, whose hypotheses `hnd`, `hmem`, `hend` this packet must supply). DLQG1
(import only): `DirectedDistances.PlanarMap.CombinatorialMap`, `CombinatorialMapEulerBound`. Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): generic layer of the combinatorial core (design Layer B), below the draft anchor `prop_2_7`.

## Goal (bounded; land in order)

1. **C2-A** (`P/DirectedUST/Infrastructure/Mullin/Generic/Tree.lean`, ≈1.8k): from `IsMullin`: `permOn_sig`, the involution `alp`, the
   vertex graph on `σ`-orbits, `T` is a spanning tree (`E_T = V − 1` and connected, `SimpleGraph.isTree_iff_connected_and_card`),
   `treeReach` adequacy (`d ∈ treeReach ↔` tree-connected to `c1`), `|ba| ≤ E_T`, `size_pos`.
2. **C2-B** (`.../Generic/EulerBridge.lean`, `.../Generic/ContourCycle.lean`, ≈2.5k): `permOn_cstep`; `ρ := cstep` has exactly one cycle on
   `dom` (doubled map → DLQG `CombinatorialMap`, `F₂ = #cycles ρ`, `eulerChar_le_two_of_isConnected`; or the leaf-removal fallback if the
   bridge is blocked — say which and why); then `contour_nodup`, `mem_contour_iff`, `contour_length`, and exactly the reconstruction
   helper's hypotheses `hnd : m.contour.Nodup`, `hmem : ∀ d ∈ m.dom, d ∈ m.contour ↔ d ∉ m.baSeg.map m.alp`,
   `hend : ∀ x, m.contour.getLast? = some x → m.cstep x = m.sigInv m.c2` (read their exact forms in `ReconstructAbstract.lean`).

Statements of Appendix A are binding where given (strengthen if needed, never weaken; say so). Check facts on small examples (`#eval` on
`mullinMap` of short walks in a probe) before proving.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.Mullin.Generic.<Module>`;
`python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~` before
building (~13 GB free).

## Ownership and rules

New files only under `P/DirectedUST/Infrastructure/Mullin/Generic/` (≤ 1500 lines each). Another worker is concurrently writing
`P/DirectedUST/Infrastructure/Mullin/Procedure/`; do not touch it. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen
DEFINITION files is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/CM3/`; copy
into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch
`P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction for the rest.

## Handoff

Files; main statements (verbatim); deviations from the design (bridge or fallback); build/axiom/gate outputs; what C2-C can now consume.
