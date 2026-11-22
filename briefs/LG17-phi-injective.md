# Brief LG17: Lemma 2.19 packet LG17 — injectivity of Φ (`iso_of_cut_iso`, `phi_injective`)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-22), the source `P/source/paper.txt` §2.6 (Lemma 2.19: Φ is a bijection), and the design
`P/review/plans/L219-design.md` §2 idea **(I5)** (injectivity needs no glue: if `m^L ≅ m'^L` and `m^R ≅ m'^R` — isomorphisms from `iso_of_encodingWalk_eq` applied to the equal encoding walks, both sides `IsMullin` by LG14 —
define `f = f_L ∪ f_R`; `P` is intrinsic in `m^L` (the unique geodesic of `(m^L, E_{m^L})`, preserved by `orient_iso_invariant`) and is `ba(m^R)` (preserved by `Transport.baSeg`), so `f_L, f_R` agree dart by dart on `P`
and `α̂ P`; `alp`, `tree` agree by construction, `sig` by (I4) `sig_glue`; then `m ≅ m'` and `w = f₃(m) = f₃(m') = w'` (Prop 2.7)), §3 row INJ, §5 row LG17, Appendix A (`iso_of_cut_iso`, `phi_injective`, verbatim). Landed
(read-only; import): `P/DirectedUST/Internal/Lemma219/*.lean` (`cut_isMullin`, `real_cut_isMullin`, `real_cut_pack`, `IsCut`, `cut_orient`, `IsCut.left_baSeg`, `IsCut.right_baSeg`, `sig_glue` (with its two corner cases),
`sep_lr`, `vertex_corr_*`, `geodesicCutMaps_eq`, `darts_*`, `leftmostGeodesic_*`, `cut_size_add`), `P/DirectedUST/Infrastructure/Mullin/Generic/*.lean` (`Reconstruct`: `iso_of_encodingWalk_eq`; `Transport`: `Transport`,
`encodingWalk_iso_invariant`, `orient_iso_invariant`, `Transport.baSeg`; `TransportGeo.lean` (geodesics along isomorphisms — being written by another worker; if absent or incomplete when you need it, prove what you need
under a distinct name)), the sealed `prop_2_7`. Do not spawn subagents.

## Goal (bounded, ≈1.6k lines)

New file(s) `P/DirectedUST/Internal/Lemma219/PhiInj*.lean` (namespace `DirectedUST.Internal`): `iso_of_cut_iso` (two maps in `A_{ℓ,r}` with the same geodesic length whose left and right cut maps are isomorphic are
isomorphic) and `phi_injective` (for `w, w' ∈ A_{ℓ,r}` with `GeoLen s`, `encL w = encL w'` and `encR w = encR w'` imply `w = w'`) — Appendix A statements verbatim (strengthen if needed, never weaken; if one is false, give a
counterexample and the corrected form). Mind that `P` must be identified intrinsically in `m^L` (the unique geodesic — if the uniqueness lemma for `m^L` from the class-membership packet is not yet landed, use an alternative
intrinsic identification, e.g. `ccwArc` / the boundary from `x¹` to `x²` of `m^L` via `IsCut.left_baSeg` and the restSeg structure, and say which).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight: 13 GB).

## Ownership and rules

New files only under `P/DirectedUST/Internal/Lemma219/` (`PhiInj*.lean`; ≤ 1500 lines each). Another worker is concurrently writing `P/DirectedUST/Infrastructure/Mullin/Generic/TransportGeo.lean` and
`P/DirectedUST/Internal/Lemma219/CutClasses2*.lean`; do not touch them. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem
anchor or its provider). **Draft exclusively in `P/.lake/probes/LG17/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch
`P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what LG19 can now consume.
