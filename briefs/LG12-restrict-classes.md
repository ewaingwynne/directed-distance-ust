# Brief LG12: Lemma 2.19 packets LG1 (generic restriction layer on `MData`) and LG2 (path/geodesic/class predicates)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-12, AUTO-15, AUTO-17 (iv), AUTO-22), the source
`P/source/paper.txt` §2.5–2.6 (Defs 2.14, 2.15, Lemma 2.16, Lemma 2.19 and the classes `M^L_{ℓ,s}`, `M^R_{s,r}`, ~L1440-1704; formulas in `P/source/arxiv-2609.22514v1/*.tex`), and the
design `P/review/plans/L219-design.md` §0–§3 (in particular the restriction layer and the class predicates), §5 rows LG1, LG2, and Appendix A (verbatim elaborated statements for
`firstOn`, `sigOn`, `sigInvOn`, `restrict`, the permutation laws, `orbit = ∩`, `Closed (restrict …)`, `φ_S` as a chain of `φ`-faces; `SameVtx`, `DirPath`, `IsPath12`, `IsGeo12`,
`ccwArc`, `IsLeftClass`, `IsRightClass` and their non-vacuity lemmas). Frozen (read-only; import): `P/DirectedUST/Frozen/{Geodesic,Triangulation,MullinMap}/*.lean` (the frozen
`firstIn`, `sigOn`, … — check whether the design's `firstOn/sigOn` coincide with or wrap the frozen ones, and prove the bridge). Landed (read-only; import):
`P/DirectedUST/Infrastructure/Mullin/Generic/*.lean` (`PermOn`, `orbCount`, `Laws.Closed`, `Transport`), `P/DirectedUST/Infrastructure/Mullin/Orientation/*.lean`. Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): generic infrastructure below the draft anchor `lemma_2_19`.

## Goal (bounded, ≈1.1k lines)

1. **LG1** (`P/DirectedUST/Infrastructure/Mullin/Geodesic/Restrict.lean`, namespace `DirectedUST.Mullin`): the restriction of an `MData` to a dart subset `S` (`firstOn`, `sigOn`,
   `sigInvOn`, `restrict`), its permutation laws, orbits of the restricted rotation as intersections, `Closed (restrict …)`, and `φ_S` as a chain of `φ`-faces (fan form).
2. **LG2** (`.../Geodesic/Classes.lean`): `SameVtx`, `DirPath`, `IsPath12`, `IsGeo12`, `ccwArc`, `IsLeftClass`, `IsRightClass` (the paper's classes `M^L_{ℓ,s}`, `M^R_{s,r}`), each
   `Prop` package with a non-vacuity lemma for real objects (hard rule 3). Document precisely how each predicate transcribes paper L1682–1704 (a fresh statement audit of these
   predicates follows, AUTO-22 (i)).

Statements of the design are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form). Check by `#eval` on small maps
first.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.Mullin.Geodesic.<Module>`;
`python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only under `P/DirectedUST/Infrastructure/Mullin/Geodesic/` (≤ 1500 lines each). Another worker is concurrently writing `P/DirectedUST/Infrastructure/Mullin/Infinite/{TimeModel,
DartSplit}.lean` and `P/DirectedUST/Internal/Section4/`; do not touch them. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is
allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/LG12/`; copy a file into `DirectedUST/` only once it compiles with no
`sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free
and report the exact obstruction.

## Handoff

Files; main statements (verbatim), with the transcription notes for the class predicates; deviations; build/axiom/gate outputs.
