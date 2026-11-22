# Brief STG: §4 packet STG — `StageCondIndep` from the conditional independence of Lemma 2.19

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-21, AUTO-22, AUTO-23), the design `P/review/plans/SEC45-design.md` §3 items 4–5 and row STG of
the packet table, the frozen anchor `P/DirectedUST/Frozen/Anchors/Lemma_2_19.lean` (read its statement; **do not import it — it is `DRAFT_SORRY`**), and the STATUS.md handoffs of CM, CM2, S4F/S4G.

Landed (read-only; import): `P/DirectedUST/Internal/Section4/*.lean` — `StageCondIndep` and `stageBlockL`/`stageBlockR` (`CondExp.lean`), `thm_1_7_1_of_stageCondIndep` (`CutAll.lean`), `geoLen_iff_fdist`,
`stageBlockL_eq_enc`, `stageBlockR_eq_enc_of_halves` (`StageBridge.lean`), `cut_locality_left`, `cut_locality_right_of_halves`; `fdist` (`Additivity.lean`); `GeoLen` (`Internal/Lemma219/CutClasses.lean`); the Boltzmann
API (`P/DirectedUST/Frozen/Boltzmann/*` and the landed lemmas on `boltzC`/`boltzWeight`/`boltzmannLaw`: the law is carried by `{w | IsA ℓ r w}`). Another worker (LG11) is landing `hord` (the half-edge order:
`∀ mR, rightGeodesicMap w = .proper mR → mR.halves = (ofWalk w).toData.halves` for `w ∈ A_{ℓ,r}`) in `P/DirectedUST/Internal/Lemma219/RightHalves*.lean` and the unconditional `cut_locality_right` in
`P/DirectedUST/Internal/Section4/CutLocalityAll.lean`; they may land during your run. Do not spawn subagents.

## Goal (bounded, ≈1k lines)

New file(s) `P/DirectedUST/Internal/Section4/StageCI*.lean` (namespace `DirectedUST.Internal`):

1. **`stageCondIndep_of_atoms`** (distinct name; the conditional helper): let `CI` be the second conjunct of the frozen `lemma_2_19` statement, as a `Prop` (`∀ ℓ r s a b, μ[|GeoLen s]{encL = a ∧ encR = b} =
   μ[|GeoLen s]{encL = a} * μ[|GeoLen s]{encR = b}` with `μ = boltzmannLaw ℓ r`, written exactly as in the anchor). Prove `CI → (hord for all w ∈ A) → StageCondIndep`. Route: under `boltzmannLaw ℓ r` (a.e. on `IsA ℓ r`) the
   conditioning event `{fdist w = d}` equals `{GeoLen d w}` (`geoLen_iff_fdist`); `stageBlockL s w = gL (encL w)` with `gL := stageBlockL s` (`stageBlockL_eq_enc`, `s ≤ ℓ`) and `stageBlockR s w = gR (encR w)`
   (`stageBlockR_eq_enc_of_halves`, `s ≤ r`); the events `{stageBlockL s = u}`, `{stageBlockR s = v}` are countable unions of the atoms `{encL = a}`, `{encR = b}` over `a ∈ gL⁻¹ u`, `b ∈ gR⁻¹ v`; sum the atom
   factorization (`List Step` is countable, all sets measurable; use `measure_iUnion`/`tsum` on the countable fibres, `ENNReal.tsum_mul_left/right`). Handle the null-event conventions (`μ[|S] = 0` when `μ S = 0`) and
   the a.e. replacement of events by `IsA`-intersections cleanly (`Measure.restrict`/`ae` equality of sets, `measure_congr`).
2. **`stageCondIndep`** (unconditional): as soon as `hord` is landed by LG11, discharge that hypothesis. The `CI` hypothesis stays until the orchestrator seals `lemma_2_19`; then `StageCondIndep` follows by applying
   item 1 to `(lemma_2_19 ℓ r s).2` — do NOT write that last step (it needs the sealed anchor); stop at `stageCondIndep_of_CI : CI → StageCondIndep` (hord discharged) and `thm_1_7_1_of_CI` (= `thm_1_7_1_of_stageCondIndep`
   composed with it, the frozen `thm_1_7_1` statement verbatim apart from the `CI` hypothesis).

Statements of the design are binding (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight).

## Ownership and rules

New files only (`Internal/Section4/StageCI*.lean`; ≤ 1500 lines each). Other workers are writing `Internal/Lemma219/{PhiSurj*,Assembly*,RightHalves*}.lean`, `Internal/Section4/CutLocalityAll.lean`,
`Infrastructure/Mullin/Geodesic/{GlueCut*,GlueCounts*}.lean`, `Internal/Anchors/Lemma_2_19.lean`; do not touch them (importing a landed one is fine). Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen
DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/STG/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.**
Delete the probe directory at the end. Do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; the exact one-line step that closes `StageCondIndep` once `lemma_2_19` is sealed.
