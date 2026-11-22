# Brief LG1516: Lemma 2.19 packets LG15 (`cut_orient` = conjunct 1 of the anchor) and LG16 (`cut_mem_classes`, `cut_size_add`)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-22), the frozen anchor `P/DirectedUST/Frozen/Anchors/Lemma_2_19.lean` (conjunct 1: for
`IsA ℓ r w`, `d ∈ (leftGeodesicMap w).orient ↔ d ∈ leftRestrictedOrient w`, and the same on the right) and its definitions (`leftRestrictedOrient`, `rightRestrictedOrient` under `P/DirectedUST/Frozen/Geodesic/`), the source
`P/source/paper.txt` §2.6 (Lemma 2.19 and its proof: (2.25) size additivity, the classes `M^L_{ℓ,s}`, `M^R_{s,r}`), and the design `P/review/plans/L219-design.md` §3 rows ORI (`cut_orient` via `orient_unique` / Lemma 2.12 on
`m^L`, `m^R` with (1)–(3) by restriction and (4) from `no_cw_cycle` on `m` + TR; for `R`, `E^R ⊆ E_m` since `P` is a directed path of `E_m`), CLS (`cut_mem_classes`: `IsLeftClass ℓ s (encL w)`, `IsRightClass s r (encR w)`;
counts of `∂_L`, no half edges, `restSeg(m^L) = α̂ P` reversed (the ccw arc is `P`); `SDP = s`: a shorter path `x¹ → x²` in `m^L` or `m^R` is one in `m`; uniqueness of the geodesic of `m^L`: a second geodesic of `m^L` is a
geodesic of `m`, contradicting that `P` is the leftmost boundary arc of `U`; `P` geodesic in `m^R`), SIZE (`cut_size_add : |w| + s = |encL w| + |encR w|`, via `size = 2E + H − |ba|` and `DL ∩ DR` = the `s` edges of `P`),
§5 rows LG15, LG16, Appendix A (verbatim). Landed (read-only; import): `P/DirectedUST/Internal/Lemma219/*.lean` (`cut_isMullin`, `real_cut_isMullin`, `IsCut`, `restrict_boundary`, `sigOn_alp_qd_right`, `lemma_2_16_*`,
`sep_lr`, `vertex_corr_*`, `sig_glue`, `geodesicCutMaps_eq`, `darts_*`, `leftmostGeodesic_*` (incl. `_sector`, `_en`), `isGeo12_iff_dist'`, `Dist`), `P/DirectedUST/Infrastructure/Mullin/Geodesic/*.lean` (`restrict_orient_left`,
`restrict_orient_right` (needs `hbaS`, supplied by `rightDarts_ba_subset_ofWalk`), `isCW_transfer`, `hext_left/right`, `Classes`), `P/DirectedUST/Infrastructure/Mullin/Orientation/*.lean` (`orient_unique`), the sealed
`prop_2_7` (size = length, `mullinMap_encodingWalk`), the Generic layer (`Transport`). Do not spawn subagents.

## Goal (bounded, ≈2k lines; land in order)

New files `P/DirectedUST/Internal/Lemma219/{CutOrient,CutClasses}.lean` (namespace `DirectedUST.Internal`):
1. **LG15** `cut_orient`: exactly conjunct 1 of the frozen `lemma_2_19` (both sides, all `w` with `IsA ℓ r w`, including the degenerate `.point`/`P = []` branch).
2. **LG16** `cut_mem_classes` and `cut_size_add` (Appendix A statements) for `w ∈ A_{ℓ,r}` with `GeoLen s w`, `s ≥ 1`.

Statements of the design/anchor are binding (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight: 13 GB).

## Ownership and rules

New files only under `P/DirectedUST/Internal/Lemma219/` (≤ 1500 lines each). Another worker is concurrently writing `P/DirectedUST/Infrastructure/Mullin/Geodesic/GlueMullin*.lean`, `GlueTree*.lean`; do not touch them. Hard rules:
`P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/LG1516/`; copy a file into
`DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is
sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what LG17 (Φ injective), LG19 (assembly) and CM can now consume.
