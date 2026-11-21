# Brief CM4: combinatorial core, packet C2-C (faces, dual tree, non-crossing of the contour) and the finish of C3-B (reconstruction)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-1, AUTO-3,
AUTO-17), the source `P/source/paper.txt` §2.2 (Defs 2.4–2.6, the contour exploration, Prop 2.7; formulas in
`P/source/arxiv-2609.22514v1/*.tex`), and the design `P/review/plans/COMB-design.md` §2.3 (corner–face identities; `G*` is a tree by
`F = k + 1`; a closed walk on a tree crossing each edge once in each direction is parenthesised; the same for `T`), §3 C–D, §5 rows C2-C,
C3-B, §7 R1, and Appendix A sections B (`faces_eq`, `nontreeEdges`) and C (`ntpair_nested`, `ntpair_no_unmatched`, `tpair_nested`,
`tpair_no_unmatched`, verbatim). Frozen definitions (read-only; import): `P/DirectedUST/Frozen/MullinMap/MData*.lean`. Landed
infrastructure (read-only; import), all under `P/DirectedUST/Infrastructure/Mullin/Generic/`: `Orbit`, `OrbCount` (`PermOn.toPerm`,
`orbCount_eq_cycCount`), `Tree`/`TreeGraph` (`treeGraph_isTree`, `tconn_of_mem_dom`, `treeReach_iff`, `size_eq`), `EulerBridge`
(the doubled map into DLQG's `CombinatorialMap`), `ContourCycle` (`IsMullin.contour_nodup`, `mem_contour_iff`, `contour_length`,
`contour_hend`, `contour_data`, `cstep_reach`; call them as `IsMullin.foo h`), `ReconstructPairs` (`NTPair`, `TPair`, `Unmatched` are
**already defined there — import, do not redefine**) and `ReconstructAbstract` (`iso_of_encodingWalk_eq_of_props`, the conditional
helper). DLQG1 (import only): `DirectedDistances.PlanarMap.*` modules already used by `EulerBridge`. Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): generic layer of the combinatorial core (design Layer B), below the draft anchor `prop_2_7`.

## Goal (bounded; land in order)

1. **Faces** (`Generic/Faces.lean`): the face of a corner; a tree contour step stays in a face, a non-tree step crosses the edge
   `{x, α x}` from `orbit_φ(α x)` to `orbit_φ(x)` (identity `φ(α σ⁻¹ x) = x`, `φ = σ ∘ α`); `faces_eq : m.orbCount m.phi = nontreeEdges m + 1`
   (from `IsMullin`'s Euler conjunct and `E = V − 1 + k`).
2. **Dual tree and non-crossing** (`Generic/DualTree.lean`): `G*` (faces; one edge per non-tree edge) is a tree; the contour is a closed
   walk on `G*` crossing each edge exactly twice, once in each direction, hence parenthesised: `ntpair_nested`, `ntpair_no_unmatched` (the
   outer face carries every half edge and every `ba` dart); the same argument for `T`: `tpair_nested`, `tpair_no_unmatched`. Prove the
   generic "closed walk on a tree using each edge once in each direction is nested" lemma once (on `SimpleGraph` with
   `isAcyclic_iff_forall_adj_isBridge` or by induction) and apply it twice.
3. **The two order facts** the reconstruction needs beyond the design (CM2 handoff; checked on all walks ≤ 6): `hba :
   m.contour.filter (· ∈ m.baSeg) = m.baSeg` and `hhal : m.contour.filter (fun x => m.alp x = x) = m.halves.reverse` (read their exact
   forms, and of all other hypotheses, in `ReconstructAbstract.lean`). `contour_data` (positions of `ba` in the contour) should help.
4. **C3-B finish** (`Generic/Reconstruct.lean`): `iso_of_encodingWalk_eq : m.IsMullin → m'.IsMullin → m.encodingWalk = m'.encodingWalk →
   MData.Iso m m'` (unconditional), by discharging every hypothesis of `iso_of_encodingWalk_eq_of_props` for both maps.

Statements of Appendix A are binding where given (strengthen if needed, never weaken; say so). If item 2 stalls, land 1 and 3 and the
sorry-free parts of 2 and report the exact obstruction — this is the designated Fable fallback packet.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.Mullin.Generic.<Module>`;
`python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~` before
building (~13 GB free).

## Ownership and rules

New files only under `P/DirectedUST/Infrastructure/Mullin/Generic/` (≤ 1500 lines each). Another worker is concurrently writing
`P/DirectedUST/Infrastructure/Mullin/Procedure/`; do not touch it. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen
DEFINITION files is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/CM4/`; copy
into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch
`P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction for the rest.

## Handoff

Files; main statements (verbatim), in particular `iso_of_encodingWalk_eq`; deviations; build/axiom/gate outputs.
