# Brief IA3: infinite maps, packet INF-A7 part 1 (the measurable Busemann candidate `busemannFn` and its measurability)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-8: Thm 1.5's second
conjunct asks for a measurable `X` that is a.s. Busemann; AUTO-18), the source `P/source/paper.txt` §3 (proof of Thm 1.5, the measurability
remark), and the design `P/review/plans/INF-design.md` §2.4, §2.6, §3 row INF-A7, §3 "Risks" item 3, and Appendix B (`measurable_stopped`, `m1`,
`busemannFn`, `measurable_busemannFn`, verbatim; the design namespace `DirectedUST.Inf` becomes `DirectedUST.Mullin` for infrastructure and
`DirectedUST.Internal` for the provider side). Frozen definitions (read-only; import): `P/DirectedUST/Frozen/{Future,MullinMap,Triangulation,Walk,
Probability}/*.lean` (`xVertex`, `hitTimeL/R`, `MullinVertex.dist`, `prefixList`, `walkLaw`). Landed (read-only; import):
`P/DirectedUST/Infrastructure/Walk/{IIDShift,StrongMarkov}.lean` (`IsCoordStoppingTime`, `DepsBelow`), `P/DirectedUST/Internal/Section3/Lemma34.lean`
(`srmTime`, `isCoordStoppingTime_srmTime`), `P/DirectedUST/Infrastructure/Mullin/Infinite/{Prefix,CutVertex,CutPaths}.lean` (`hitTimeL/R_eq_some_congr`
— hitting times are stopping times —, `vred_prefix_mono`, `xVertex_nat_eq`/`negSucc_eq`). Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): Tier A of Thm 1.5, below the draft anchor `thm_1_5`.

## Goal (bounded, ≈700 lines)

1. `measurable_stopped` (`P/DirectedUST/Infrastructure/Walk/StoppedMeasurable.lean`, namespace `DirectedUST.Infrastructure.Walk`): a function of the
   prefix read at a coordinate stopping time is measurable (Appendix B statement; generalize if useful, e.g. to `ℕ∞`-valued `τ` with
   `{τ = n}` determined by coordinates `< n`, and `β` countable with measurable singletons).
2. `m1`, `busemannFn` exactly as in Appendix B (`P/DirectedUST/Internal/Thm15/Measurable.lean`), and `measurable_busemannFn : Measurable (fun ω =>
   busemannFn ω)` (as a map into `ℤ → ℤ` with the product σ-algebra; via `measurable_pi_iff` and, for each `k`, the decomposition into cells
   `{m1 = j, srmTime j = n}` determined by the first `n` coordinates, plus `hitTimeL/R` being stopping times). Also prove that `m1 ω k` is
   well-defined (the defining `∃` holds) whenever `(simultaneousRunningMinTimes ω).Infinite` and `(xVertex ω k).isSome` — this is what
   `isBusemann_busemannFn` (INF-A5/A7 part 2) will use.

Do not prove `isBusemann_busemannFn` (it needs the deterministic core INF-A5, not yet written). If the Appendix B definitions need a change to be
measurable or well-defined, say exactly why and propose the corrected definition (they are new, non-frozen definitions).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Internal.Thm15.Measurable`;
`python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only: `P/DirectedUST/Infrastructure/Walk/StoppedMeasurable.lean`, `P/DirectedUST/Internal/Thm15/Measurable.lean` (≤ 1500 lines each).
Another worker is concurrently writing `P/DirectedUST/Infrastructure/Mullin/Procedure/` and `P/DirectedUST/Internal/Prop27/`; do not touch them.
Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and the SEALED `prop_3_5` anchor is allowed; never import a
DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/IA3/`; copy a file into `DirectedUST/` only once it compiles
with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`.
Stop condition: land what is sorry-free and report the exact obstruction for the rest.

## Handoff

Files; main statements (verbatim); deviations (especially any change to `m1`/`busemannFn`); build/axiom/gate outputs.
