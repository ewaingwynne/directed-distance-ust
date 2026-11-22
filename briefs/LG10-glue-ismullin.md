# Brief LG10: Lemma 2.19 packet LG10 — the glue of `m^L ∈ M^L_{ℓ,s}` and `m^R ∈ M^R_{s,r}` is an intrinsic Mullin map (`glue_isMullin`)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-3, AUTO-22), the frozen `P/DirectedUST/Frozen/MullinMap/MData_IsMullin.lean` (the 14
conjuncts — the target), the source `P/source/paper.txt` §2.6 (the gluing in the proof of Lemma 2.19), and the design `P/review/plans/L219-design.md` §2 (I2) (for the glue `χ(glue) = χ_L + χ_R − 2 = 2` with equality, by
direct orbit counting — no inequality needed), §3 row GLUE, §5 row LG10 (`glue_isMullin`: Euler by counting (equality), spanning tree `T^L ∪ (T^R ∖ P)`, `ba(glue) = ba(m^L)`, simple, `restSeg`, half edges), §5 risks (LG10 is
#1 jointly with LG18), Appendix A (`glue_isMullin`, verbatim). Landed (read-only; import): `P/DirectedUST/Infrastructure/Mullin/Geodesic/{Glue,GlueArcs}.lean` (`embR`, `glueSig`, `glue`, `GlueGood`,
`GlueGood.of_classes`, `glue_laws`, `glue_permOn_sig_of_classes`, the per-dart equations `glueSig_off/arc/e0/inr` and `glueSig_char` (`LSrc`, `RSrc`), `embR_*`, `ccwArc_sig_*`, `baSeg_sig_alp*`, `geo_*`;
the LG9 handoff in `P/STATUS.md`: whole-orbit (vertex) descriptions are left to you), `.../Geodesic/{EulerAdd,Classes,Restrict}.lean` (`orbCount_sig_add_phi_le`, `euler_add`'s counting technique, `RotSys`, `RConn`,
`nfcOf`, `IsLeftClass`, `IsRightClass`, `IsGeo12`, `ccwArc`), `P/DirectedUST/Infrastructure/Mullin/Generic/*.lean` (`OrbCount`: `orbCount_eq_cycCount`, delta lemmas, `orbCount_of_equiv`; `Tree`: `treeReach_iff`,
`TConn`), the Orientation layer. Do not spawn subagents.

## Goal (bounded, ≈2.4k lines)

New file(s) `P/DirectedUST/Infrastructure/Mullin/Geodesic/GlueMullin*.lean` (+ `GlueTree.lean`; namespace `DirectedUST.Mullin`): `glue_isMullin` (Appendix A statement): the vertex orbits of the glue (three types:
interior of `P`, `x¹`, `x²`, off `P`), the face orbits, the edge count, and Euler `= 2` by equality counting from `IsMullin mL`, `IsMullin mR`; the spanning tree `T^L ∪ (T^R ∖ P)` (tree count and `treeReach`); `c1, c2` and
`c2 ∈ orbit φ c1`; `ba(glue) = ba(m^L)` (as embedded darts) with its tree and simplicity conjuncts; `vidx ≤ |ba|`; half edges in `restSeg`; `ē = none`. The LG9 worker evaluated all 14 conjuncts on 407 rectangle pairs
(0 failures); re-evaluate any intermediate claim you introduce.

Statements of the design are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form). If the face/vertex counting stalls, land the rest and report the exact
obstruction — this packet has an approved Fable fallback after a failed Sonnet attempt.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight: 13 GB).

## Ownership and rules

New files only (`Geodesic/GlueMullin*.lean`, `Geodesic/GlueTree*.lean`; ≤ 1500 lines each). Another worker is concurrently writing `P/DirectedUST/Internal/Lemma219/CutMullin*.lean`; do not touch them. Hard rules:
`P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/LG10/`; copy a file into
`DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is
sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what LG11 (encoding walk counts) and LG18 (literal arc of the glue, `cut_glue`) can now consume.
