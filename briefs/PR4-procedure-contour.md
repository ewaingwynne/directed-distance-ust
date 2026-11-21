# Brief PR4: combinatorial core, procedure packet P4 of the design (contour prefix; `encodingWalk (mullinMap xs) = xs`) and the Prop 2.7 assembly

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-1, AUTO-17, AUTO-18 (iv):
export the contour-append lemma under a stable name), the source `P/source/paper.txt` §2.2 (Def 2.6 the encoding walk, Prop 2.7; formulas in
`P/source/arxiv-2609.22514v1/*.tex`), and the design `P/review/plans/COMB-design.md` §1.2 (**contour prefix**: `contour m_{j+1} = contour m_j ++
[d_{j+1}]` with `d_{j+1} = inl (2E)` for `e1` and `n1`-push, `inr j'` for `e2`, `n2`, `inl (dartRev p)` for `n1`-pop; label stability), §2.4 (last
paragraph), §3 E–F, §5 rows P4, A1, and Appendix A sections E–F (`ofWalk_encodingWalk`, `prop27_conj1..3`, the assembly). Frozen (read-only):
`P/DirectedUST/Frozen/MullinMap/{MData_contour,MData_cstep,MData_encodingWalk,MullinMap,MMap*}.lean`, the anchor
`P/DirectedUST/Frozen/Anchors/Prop_2_7.lean` (its manifest entry `thm.prop_2_7.v1` registers the implementation `DirectedUST.Internal.prop_2_7` in
`DirectedUST.Internal.Anchors.Prop_2_7`, a stub now). Landed (read-only; import): `P/DirectedUST/Infrastructure/Mullin/Procedure/*.lean` (PR1–PR3:
`WF`, surgery lemmas `pushL/pushR/popL/popR_toData`, `step_cases`, `ofWalk_baSeg`, `ofWalk_halves`, `ofWalk_faceInv`, `cinv_ofWalk`,
`mullinMap_isMullin`, `mullinMap_size`) and `P/DirectedUST/Infrastructure/Mullin/Generic/*.lean` (`ContourCycle`: `contour_data`, `contour_nodup`,
`mem_contour_iff`, `contour_hend`; `Reconstruct`: `iso_of_encodingWalk_eq`; `Transport`: `encodingWalk_iso_invariant`,
`mmap_encodingWalk_iso_invariant`). Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): the last procedure packet and the provider of the draft anchor `prop_2_7`.

## Goal (bounded; land in order)

1. **Contour prefix** (`P/DirectedUST/Infrastructure/Mullin/Procedure/Contour.lean`): `contour_ofWalk_append` (stable name; consumed by INF-A4):
   for `xs ≠ []`, `(ofWalk (xs ++ [x])).toData.contour = (ofWalk xs).toData.contour ++ [d]` with `d` as in design §1.2, per step case (use the
   surgery lemmas: the new `c1`, `c2`, the redirected `sig` entry, and the single-cycle window from `ContourCycle`).
2. **Labels** (`.../Procedure/EncodingWalk.lean`): the label of the new last position is `x`, the labels of earlier positions are stable (they depend
   on `ba`, `tree`, first/second occurrence and the `halves` rank vs `ebar`: use `ofWalk_baSeg`, `ofWalk_halves`), hence `ofWalk_encodingWalk`
   and `mullinMap_encodingWalk : (mullinMap xs).encodingWalk = xs` (empty walk included).
3. **Provider of `prop_2_7`** (`P/DirectedUST/Internal/Prop27/Assembly.lean` + the stub `P/DirectedUST/Internal/Anchors/Prop_2_7.lean`; namespace
   `DirectedUST.Internal`): `theorem DirectedUST.Internal.prop_2_7 : <the anchor's statement verbatim>` from conjunct 1 (`mullinMap_isMullin`,
   `mullinMap_size`, `mullinMap_encodingWalk`), conjunct 2 (`iso_of_encodingWalk_eq` applied to `m` and `mullinMap m.encodingWalk`, plus
   `encodingWalk.length = size`; mind the `MMap` wrapper with its `.point` case), conjunct 3 (`mmap_encodingWalk_iso_invariant`). Seal probe: in
   `P/.lake/probes/PR4/Seal.lean` restate the anchor's statement under a fresh name and prove it by `exact DirectedUST.Internal.prop_2_7`.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Internal.Anchors.Prop_2_7`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Internal.Anchors.Prop_2_7 DirectedUST.Internal.prop_2_7` (and every new public theorem);
`tools/check.sh --quick`. Check `df -h ~` before building (~13 GB free).

## Ownership and rules

New files under `P/DirectedUST/Infrastructure/Mullin/Procedure/` and `P/DirectedUST/Internal/Prop27/`, plus the stub
`P/DirectedUST/Internal/Anchors/Prop_2_7.lean` (keep its module docstring). ≤ 1500 lines each. Another worker is concurrently writing
`P/DirectedUST/Internal/Thm15/` and `P/DirectedUST/Infrastructure/Mullin/Infinite/`; do not touch them. The provider must not import any
`DRAFT_SORRY` anchor or another provider. Hard rules: `P/briefs/_hard_rules.md`, verbatim. **Draft exclusively in `P/.lake/probes/PR4/`; copy a
file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit any other existing file; do not
touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`, the manifest. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Files; the provider's statement (verbatim) and the seal probe output; for each graph node of the closure of `prop:2.7`, the Lean declaration; deviations;
build/axiom/gate outputs.
