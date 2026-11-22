# Brief LG9: Lemma 2.19 packet LG9 — the abstract glue of two intrinsic Mullin data along P (definition and basic laws)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-22), the source `P/source/paper.txt` §2.6 (the proof of Lemma 2.19: the gluing of
`m^L ∈ M^L_{ℓ,s}` and `m^R ∈ M^R_{s,r}` along the geodesic), and the design `P/review/plans/L219-design.md` §1.3 (the glue was tested on all 2 691 rectangle pairs with the Appendix A `glueSig`/`glue` "(both
fixes)"), §2 ideas (I2), (I4), (I5), §3 row GLUE, §5 row LG9, and **Appendix A, layer GL** (`embR`, `glueSig`, `glue`, ~lines 552-600, verbatim — use these definitions; the three vertex types: interior vertex of `P`,
`x¹` (only `p₁` shared), `x²` (only `α p_s` shared), vertices off `P`). Note: the landed sector structure `sig_glue` (`P/DirectedUST/Internal/Lemma219/Sep.lean`) found that the design's interleaving needed two
corner cases at `x¹`, `x²`; compare `glueSig` against it and against evaluation before relying on it. Landed (read-only; import): `P/DirectedUST/Infrastructure/Mullin/Geodesic/{Restrict,Classes}.lean` (`ccwArc`,
`IsLeftClass`, `IsRightClass`, `IsGeo12`), `P/DirectedUST/Infrastructure/Mullin/Generic/*.lean` (`Laws.Closed`, `Transport`, `PermOn`), the frozen `MData` definitions. Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): generic infrastructure (the surjectivity half of Φ) below the draft anchor `lemma_2_19`.

## Goal (bounded, ≈1.3k lines)

New file `P/DirectedUST/Infrastructure/Mullin/Geodesic/Glue.lean` (namespace `DirectedUST.Mullin`): `embR`, `glueSig`, `glue` (Appendix A; fix and document any discrepancy found by evaluation), and the basic laws for
`mL`, `mR` intrinsic Mullin maps in `IsLeftClass ℓ s a` / `IsRightClass s r b` position (`mullinMap a = .proper mL`, `mullinMap b = .proper mR`): `dom` nodup; closed under `alp`, `sig`, `sigInv`; `alp` an
involution; `sig`/`sigInv` inverse permutations (`PermOn`); `tree` α-closed; `c1`, `c2 ∈ dom`; the vertex-type classification (each σ-orbit of the glue is of one of the three types) — i.e. conjuncts 1–2, 4 and the
`c1/c2` part of `IsMullin (glue mL mR)` (the Euler, tree-spanning and boundary conjuncts are LG10). Evaluate `glueSig`/`glue` and every law on the small rectangle pairs (`IsLeftClass` × `IsRightClass` with total
length ≤ 7; the predicates are decidable via the BFS bridge used in `review/audits/AU-LG2-classes.md`) before proving.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.Mullin.Geodesic.Glue`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem;
`tools/check.sh --quick`. Check `df -h ~` before building (disk is tight: 13 GB).

## Ownership and rules

New file only (`Geodesic/Glue.lean`, + splits; ≤ 1500 lines each). Another worker is concurrently writing `P/DirectedUST/Internal/Lemma219/Lemma216*.lean`; do not touch them. Hard rules: `P/briefs/_hard_rules.md`,
verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/LG9/`; copy a file into `DirectedUST/` only
once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report
the exact obstruction.

## Handoff

Evaluation results (and any fix to the design's `glueSig`); files; main statements (verbatim); deviations; build/axiom/gate outputs; what LG10 can now consume.
