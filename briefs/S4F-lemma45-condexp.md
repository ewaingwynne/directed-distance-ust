# Brief S4F: §4 packet L45 — Lemma 4.5 factorization, conditional-expectation identification, and `hfac` (conditional on the stage conditional independence)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (E1: Lemma 4.5 uses the free Boltzmann law (2.18) directly; AUTO-21, AUTO-23),
the source `P/source/paper.txt` §4 (Lemma 4.5 (4.14), the proof of Prop 4.4 (4.17)–(4.20); formulas in `P/source/arxiv-2609.22514v1/*.tex`), and the design `P/review/plans/SEC45-design.md`
§2.4 steps 3, 5, 6, 7 (`lemma_4_5_factor`: `walkLaw {prefix = w ∧ shift ∈ E ∩ Hset ℓ m} = 4^{-|w|} · walkLaw (E ∩ Hset ℓ m)` for `IsA ℓ r w`, `ℓ < m`, via `prob_inter_shiftN` at a deterministic
time plus the identification `{stageTime m = |w| ∧ prefix = w} = {prefix = w ∧ shift ∈ Hset ℓ m}`; consequence (4.17): the conditional law of the prefix given `(shift, Z(T))` is `boltzmannLaw ℓ r`;
`incr_eq_stageInc` (STG; you may prove it here if it is cheap); **`hfac`** with the indicator patterns `X = 1{blockL s = u}`, `Y = 1{blockR s = v}`, `E_m = {s ≤ ℓ_m ∧ s ≤ r_m}`:
`μ[h(prefix) | F_m] = Θ_h(ℓ_m, r_m, s_m)` by `ae_eq_condExp_of_forall_setIntegral_eq` on generating rectangles; stated as `hfac_of_stageCondIndep` taking the `Prop` package
`StageCondIndep` (the Lemma 2.19 consequence, proved later in STG from the sealed `lemma_2_19`) as a hypothesis — hard rule 3: give `StageCondIndep` a distinct name and a non-vacuity
note (its instance comes from STG); and `block_pattern_indep` (step 7, **proved in probe S3** from DLQG1 `integral_mul_eq_mul_integral_of_backward_factorization`; land it as
`block_pattern_indep_of_stageCondIndep`)), §4 rows L45, P44, Appendix B (verbatim statements). Landed (read-only; import): `P/DirectedUST/Internal/Section4/*.lean` (`Stages`: `tauE`, `kIdx`,
`stageTime`, `stageDist`, `Fsig`, `Hset`, `ellStage`, `rStage`, `Em`, `Fsig_le`, `Fsig_antitone`, `Fsig_trivial`, `Em_meas`, `Em_tendsto`, `stageData_succ`; `Additivity`; `CutTransfer`; the
shift identities), the **SEALED** anchors `lemma_2_18`, `lemma_2_18_restricted` (Boltzmann laws), `thm_1_5`, `prop_3_5`, `P/DirectedUST/Internal/Lemma218/*.lean`, `P/DirectedUST/Infrastructure/
Walk/*.lean` (`prob_inter_shiftN`, `measurePreserving_shiftN`), `P/DirectedUST/Internal/Thm15/*.lean` (`busemannFn_eq_stage`, `sdp_stage_eq`), DLQG1 (the backward-factorization lemma; find its
module). Do not spawn subagents.

## Goal (bounded, ≈1.8k lines)

New files `P/DirectedUST/Internal/Section4/{Cylinders,CondExp}.lean` (+ splits; namespace `DirectedUST.Internal`): `lemma_4_5_factor`, the (4.17) conditional-law identification, the definitions
`blockL`, `blockR`, `stageInc` (design §2.4 step 4/5 shapes), `StageCondIndep`, `hfac_of_stageCondIndep`, `block_pattern_indep_of_stageCondIndep`; `incr_eq_stageInc` if cheap.

Statements of the design are binding where given (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem;
`tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only under `P/DirectedUST/Internal/Section4/` (≤ 1500 lines each). Another worker is concurrently writing `P/DirectedUST/Internal/Lemma219/Arc*.lean`; do not touch them. Hard rules:
`P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in
`P/.lake/probes/S4F/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`,
`P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim), in particular the exact `StageCondIndep` package; deviations; build/axiom/gate outputs; what STG and P44 can now consume.
