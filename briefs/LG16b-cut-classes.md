# Brief LG16b: Lemma 2.19 packet LG16 part 2 — `cut_mem_classes` (the cut maps' encoding walks lie in `M^L_{ℓ,s}` and `M^R_{s,r}`)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-22), the source `P/source/paper.txt` §2.6 (Lemma 2.19: the classes `M^L_{ℓ,s}`, `M^R_{s,r}`,
~L1682-1704), the design `P/review/plans/L219-design.md` §3 row CLS, Appendix A (`cut_mem_classes`, verbatim), the audit `P/review/audits/AU-LG2-classes.md` (the class predicates are faithful), and the previous worker's
handoff summary in `P/STATUS.md` (LG1516: three missing pieces). Landed (read-only; import): `P/DirectedUST/Internal/Lemma219/*.lean` (`cut_isMullin`, `real_cut_isMullin`, `IsCut`, `real_cut_pack`, `cut_orient`,
`IsCut.orient_left/right`, `IsCut.left_baSeg`, `IsCut.right_baSeg`, `cut_right_isGeo12`, `cut_left_path_ge`, `sameVtx_restrict_vt`, `isPath12_of_restrict`, `cut_size_add`, `sig_glue`, `sep_lr`,
`leftmostGeodesic_sector`, `leftmostGeodesic_en`, `lens_cycle`, `restrict_boundary`, `sigOn_alp_qd_right`, `Lemma216*`), `P/DirectedUST/Infrastructure/Mullin/Geodesic/*.lean` (`Classes`: `IsLeftClass`,
`IsRightClass`, `IsGeo12`, `ccwArc`, `IsPath12`; `Lens*`; `Transfer`), `P/DirectedUST/Infrastructure/Mullin/Generic/*.lean` (`Transport` — `Transport.baSeg`, `restSeg`, `contour`, `mem_orient_iff`; `Reconstruct`
`iso_of_encodingWalk_eq`; `ContourCycle`; `ReconstructPairs`/`WordMatching` for the contour matching), the Procedure layer, and the sealed `prop_2_7` (with `mullinMap_encodingWalk`). Do not spawn subagents.

## Goal (bounded, ≈1.5k lines; land in order)

1. **Boundary counts of an encoding walk** (generic, `P/DirectedUST/Infrastructure/Mullin/Generic/EncodingCounts.lean`): for an intrinsic Mullin `m` with `vidx = |ba|` and `ebar = none`, `IsA |ba| #halves m.encodingWalk`
   (the walk ends at `(−|ba|, −#halves)` and stays above it, with the frozen `IsA`'s exact first-passage conditions — read `P/DirectedUST/Frozen/Boltzmann/IsA.lean`). Evaluate on all walks ≤ 7 first.
2. **Transport** of `IsGeo12`, `IsPath12`, `ccwArc`, lengths and uniqueness of geodesics along `MData.Iso` (generic, next to `Transport.lean`).
3. **Left geometry:** `restSeg(m^L)` = `α̂ P` reversed (so `ccwArc m^L = P`, via `sig_glue`), and uniqueness of the geodesic of `m^L` (a second geodesic of `m^L` is a geodesic of `m` in the left set, contradicting that
   `P` is the literal leftmost arc — `leftmostGeodesic_sector`, `lens_cycle`).
4. **`cut_mem_classes`** (Appendix A, verbatim): `IsLeftClass ℓ s (encL w)` and `IsRightClass s r (encR w)` for `IsA ℓ r w`, `GeoLen s w`, `s ≥ 1` (via `mullinMap (encodingWalk m) ≅ m` from `prop_2_7` + 2).

Statements of the design are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight: 13 GB).

## Ownership and rules

New files only (`Generic/EncodingCounts.lean`, `Generic/TransportGeo.lean`, `Internal/Lemma219/CutClasses2*.lean`; ≤ 1500 lines each). Another worker is concurrently writing
`P/DirectedUST/Infrastructure/Mullin/Geodesic/GlueMullin*.lean`, `GlueTree*.lean`; do not touch them. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never
import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/LG16b/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit
existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what LG17, LG18, LG19 can now consume.
