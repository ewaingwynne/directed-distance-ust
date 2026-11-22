# Brief L52: §5 packet L52 — the recursion (5.13) of Lemma 5.2 (`lemma_5_2_of_CI`)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md`, the source `P/source/paper.txt:L3257-3300` (Lemma 5.2 and its proof; formulas from the TeX source
`P/source/arxiv-2609.22514v1/*.tex`, which is authoritative), the design `P/review/plans/SEC45-design.md` §2.7 item 2, row L52, Appendix D (`Rec513`, `lemma_5_2`, verbatim).

Landed (read-only; import): `P/DirectedUST/Internal/Section5/StepRelations.lean` (`lemma_5_1` — the four a.s. pathwise relations (5.3)–(5.6) between `busemannFn ω` and `busemannFn (shiftN 1 ω)`; `fpm`, `gpm`),
`P/DirectedUST/Internal/Section5/Deep.lean` (`ae_busemannFn_zero`, `gpm_deep`, and how it uses the independence of `ω 0` and `shiftN 1 ω`), `P/DirectedUST/Internal/Thm18/GenFun.lean` (`Rec513`, verbatim target),
`P/DirectedUST/Internal/Thm15/{Busemann,Measurable}.lean` (`isBusemann_busemannFn`, `measurable_busemannFn`), `P/DirectedUST/Infrastructure/Walk/{IIDShift,StrongMarkov}.lean` (`measurePreserving_shiftN`,
`prob_inter_shiftN`, …), `P/DirectedUST/Internal/Section4/StageCI.lean` (`Lemma219CI`, **`thm_1_7_1_of_CI`**: independence of the increments of any measurable a.s.-Busemann `X`, under the hypothesis `CI : Lemma219CI`),
the sealed anchors `thm_1_7_2` (stationarity), `thm_1_7_3`, `thm_1_7_4` (`f = 0` on `x > 1`). Do not spawn subagents.

## Goal (bounded, ≈1.4k lines)

New file(s) `P/DirectedUST/Internal/Section5/Recursion*.lean` (namespace `DirectedUST.Internal`):

**`lemma_5_2_of_CI (CI : Lemma219CI) : Rec513 fpm gpm`** — the recursion (5.13) for the real pmfs, with the one hypothesis `CI` (the second conjunct of the not-yet-sealed `lemma_2_19`; the orchestrator discharges it at sealing:
do not try to prove `Lemma219CI`). Route (paper): condition on `ω 0 ∈ {n1, n2, e1, e2}` (each probability `1/4`, independent of `shiftN 1 ω`); by `lemma_5_1` the pair `(B(0) − B(−1), B(1) − B(0))` of `ω` is a function
of the increments of `B¹ := busemannFn (shiftN 1 ω)` at `−1, 0, 1, 2` (note `B(0) = 0` a.s.); `B¹` has the law of `B` (`measurePreserving_shiftN`), and its increments are independent (`thm_1_7_1_of_CI` applied to
`busemannFn`, transported along the shift) and stationary (`thm_1_7_2`); the four cases give the six terms of (5.13) (the `min(·, 1)`/`min(· + 1, 0)` cases give the two convolution sums over `z ≤ −1` and the sum
over `0 ≤ z`). Write the joint law of independent integer increments as products of `fpm`/`gpm` values, the convolutions as `tsum`s over `ℤ` (summability: the pmfs are nonnegative with total mass 1). Check each term of
your case computation against `Rec513` before proving (a small `#eval`/hand table on the four cases is enough).

Statements of the design are binding (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form; in particular if a term of `Rec513` disagrees with the TeX (5.13), stop and report —
`Rec513` is consumed by the landed `analytic_core`).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight).

## Ownership and rules

New files only (`Internal/Section5/Recursion*.lean`; ≤ 1500 lines each). Other workers are writing `Internal/Lemma219/{PhiSurj*,Assembly*}.lean`, `Infrastructure/Mullin/Geodesic/GlueCut*`, `Internal/Anchors/Lemma_2_19.lean`,
`Internal/Section5/FiniteMean*.lean`; do not touch them. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor or its
provider). **Draft exclusively in `P/.lake/probes/L52/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not touch `P/graph/`, `P/DEPGRAPH*.md`,
`P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what T18 can consume.
