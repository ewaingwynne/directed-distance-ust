# Brief LG11: Lemma 2.19 packet LG11 (`glue_encodingWalk`: boundary counts and size of the glued map; orientation of the glue restricted to L/R) and the half-edge order `hord` of the right cut map

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-22), the design `P/review/plans/L219-design.md` §3 row GLUE, §5 row LG11 (`glue_encodingWalk`: boundary
counts `IsA ℓ r`, size `|a| + |b| − s`; orientation of the glued map restricted to `L`/`R`, i.e. `restrict_orient_*` instances), Appendix A (`glue_encodingWalk`, verbatim), and the CM2 handoff in `P/STATUS.md` (the open
`hord : ∀ mR, rightGeodesicMap w = .proper mR → mR.halves = (ofWalk w).toData.halves` — checked on 7 698 walks; outline: `restSeg(m) ⊆ SR`, `c2_R = c2_m`, `φ_R(last) = p1` with `p1 ∉ restSeg(m)`, then `sigOn_eq_sig` gives
`restSeg(mR) = restSeg(m)`; step 1 needs that no edge of `ba ∖ P` has both sides on the outer face). Landed (read-only; import): `P/DirectedUST/Infrastructure/Mullin/Geodesic/{Glue,GlueArcs,GlueMullin*,GlueTree}.lean`
(`glue`, `GlueGood`, `glue_isMullin`, `GM.glue_counts`, `GM.glue_baSeg`, `GM.glue_restSeg`, `GM.glue_ntree`, `GM.claim_A/B`, `GM.phi_emb`, `GM.glue_phi_*`), `.../Geodesic/{Orient,Transfer,EulerAdd,Classes,Lens*}.lean`,
`P/DirectedUST/Infrastructure/Mullin/Generic/{EncodingCounts,TransportGeo,Transport,…}.lean` (`isA_encodingWalk`), `P/DirectedUST/Internal/Lemma219/*.lean` (`IsCut`, `IsCut.left_baSeg/right_baSeg`, `IsCut.orient_left/right`,
`real_cut_pack`, `cut_left_geom`, `IsCut.sigOn_left_qd`, `sigOn_left_end`, `restrict_boundary`, `sigOn_alp_qd_right`, `ba_right_not_R`, `left_of_P_not_R`, `right_of_P_in_R_all`), `P/DirectedUST/Internal/Section4/
CutLocalityFinalRight.lean` (`cut_locality_of_halves_order`), the sealed `prop_2_7`. Do not spawn subagents.

## Goal (bounded, ≈1.8k lines; land in order)

1. **`hord`** (`P/DirectedUST/Internal/Lemma219/RightHalves.lean`): `restSeg(m^R) = restSeg(m)` (as dart lists) and hence `mR.halves = (ofWalk w).toData.halves`, for `w ∈ A_{ℓ,r}` with `P ≠ []`; then the unconditional
   right cut locality `cut_locality_right` and the full `cut_locality` (Appendix B of SEC45-design) from `cut_locality_of_halves_order` (new file in `P/DirectedUST/Internal/Section4/CutLocalityAll.lean`).
2. **LG11** (`P/DirectedUST/Infrastructure/Mullin/Geodesic/GlueCounts.lean`): `glue_encodingWalk` (`IsA ℓ r (glue mL mR).encodingWalk ∧ (glue mL mR).encodingWalk.length + s = a.length + b.length`, via `isA_encodingWalk`,
   `glue_baSeg`, `glue_restSeg`, the counts and `prop_2_7`), and the orientation of the glue restricted to the `L` and `R` dart sets (instances of `IsCut.orient_left/right` for the glue as a cut of itself along `P`).

Statements of the designs are binding (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight: 12 GB).

## Ownership and rules

New files only (`Internal/Lemma219/RightHalves*.lean`, `Internal/Section4/CutLocalityAll.lean`, `Geodesic/GlueCounts*.lean`; ≤ 1500 lines each). Another worker is concurrently writing `P/DirectedUST/Internal/Lemma219/PhiInj*.lean`;
do not touch them. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in
`P/.lake/probes/LG11/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`.
Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what LG18 and STG can now consume.
