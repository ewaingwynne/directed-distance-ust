# Brief FM: §5 packet FM — finite first moments of the increments (Lemma 5.3, `fpm_gpm_mean_of_CI`)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md`, the source `P/source/paper.txt:L3401-3444` (Lemma 5.3 and its proof; TeX source authoritative), the
design `P/review/plans/SEC45-design.md` §2.7 item 3 (left: `D_{−k}` i.i.d., `≤ 1`, truncation `max(D, −M)` + `strong_law_ae` against `B(0) − B(−k_n) ≥ 0` along the boundary cut vertices (Lemma 3.2 +
`exists_admissible`); right: `E D_1⁻ < ∞` by Thm 1.7(3), and if `E D_1⁺ = ∞` truncation gives `B(k)/k → +∞` against `B(k_n) − B(0) ≤ 0` at the special times `T_n` (probe S4-P1), second Borel–Cantelli via the landed
`iIndepSet_exc_singleton`, `ae_frequently_exc_singleton`), row FM, Appendix D (`fpm_gpm_mean`, verbatim).

Landed (read-only; import): `fpm`, `gpm` (`P/DirectedUST/Internal/Section5/StepRelations.lean`), `busemannFn` API (`P/DirectedUST/Internal/Thm15/*`, `Internal/Section4/*` incl. SI-L/SI-R shift identities, `Stationary.lean`,
the stopped-shift independence in `CutAll.lean`), `P/DirectedUST/Internal/Section3/Lemma34.lean` and the Lemma 3.2 / boundary cut-vertex results (grep `exists_admissible`, `cutVertex`), the special-time excursion lemmas
(grep `iIndepSet_exc_singleton`, `ae_frequently_exc_singleton`), `P/DirectedUST/Internal/Section4/StageCI.lean` (`Lemma219CI`, **`thm_1_7_1_of_CI`**), the sealed `thm_1_7_2`, `thm_1_7_3` (exponential lower tail of
`B(1) − B(0)`), `thm_1_7_4`, Mathlib `ProbabilityTheory.strong_law_ae`. Do not spawn subagents.

## Goal (bounded, ≈1.8k lines)

New file(s) `P/DirectedUST/Internal/Section5/FiniteMean*.lean` (namespace `DirectedUST.Internal`):

**`fpm_gpm_mean_of_CI (CI : Lemma219CI) : Summable (fun x : ℤ => |(x : ℝ)| * fpm x) ∧ Summable (fun y : ℤ => |(y : ℝ)| * gpm y)`** — with the one hypothesis `CI` (the second conjunct of the not-yet-sealed
`lemma_2_19`; the orchestrator discharges it at sealing: do not try to prove `Lemma219CI`). If one of the two halves does not need the independence of the increments (e.g. the left half via the i.i.d. structure of
`D_{−k}` from SI-L + strong Markov alone), prove it without `CI` under its own name. Bridge between `Summable (|x| f x)` and `Integrable` of the increment (`fpm` is `walkLaw.real` of a level set; integer-valued variable).

Statements of the design are binding (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight).

## Ownership and rules

New files only (`Internal/Section5/FiniteMean*.lean`; ≤ 1500 lines each). Other workers are writing `Internal/Lemma219/{PhiSurj*,Assembly*}.lean`, `Infrastructure/Mullin/Geodesic/GlueCut*`, `Internal/Anchors/Lemma_2_19.lean`,
`Internal/Section5/Recursion*.lean`; do not touch them. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor or its
provider). **Draft exclusively in `P/.lake/probes/FM/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not touch `P/graph/`, `P/DEPGRAPH*.md`,
`P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; what T18 can consume.
