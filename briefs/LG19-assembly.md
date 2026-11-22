# Brief LG19: Lemma 2.19 packet LG19 — the measure-theoretic assembly (`condIndep_trivial`, `condIndep_of_rectangle`, the `lemma_2_19` provider)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-1, AUTO-22), the source `P/source/paper.txt` §2.6 (Lemma 2.19, the product formula and the
trivial case), the frozen anchor `P/DirectedUST/Frozen/Anchors/Lemma_2_19.lean` (the exact statement; you never edit it) and its stub provider `P/DirectedUST/Internal/Anchors/Lemma_2_19.lean`, and the design
`P/review/plans/L219-design.md` §1.1 row `boltzmannLaw`, §1.2 (the `s = 0` and `s > ℓ` cases, the `0 · ∞` conventions), §3 row MEAS, §5 row LG19, Appendix A (`condIndep_of_rectangle`, `condIndep_trivial`,
`lemma_2_19_from_chain`, verbatim).

Landed (read-only; import): `P/DirectedUST/Internal/Lemma219/*.lean` — `GeoLen` (`CutClasses.lean`), `cut_orient` (conjunct 1 of the anchor), `cut_mem_classes` (`1 ≤ s` → encL ∈ `IsLeftClass ℓ s`, encR ∈ `IsRightClass s r`),
`cut_size_add` (`|w| + s = |encL w| + |encR w|`), `phi_injective`, `geoLen_some`, the class predicates `IsLeftClass`/`IsRightClass`; the Boltzmann API (`P/DirectedUST/Frozen/Boltzmann/*`, and the landed lemmas about
`boltzC`, `boltzWeight`, `boltzmannLaw` — grep `Internal/` and `Infrastructure/` for `boltzC`); the sealed `prop_2_7`; `P/DirectedUST/Internal/Section4/StageCI.lean` (`boltzmannLaw_congr_isA`, `cond_congr_isA`: the law is blind to sets modulo `IsA ℓ r`; its
`Lemma219CI` is the anchor's second conjunct as a `Prop` — proving `Lemma219CI` outright is the same as steps 2–3, so you may state `condIndep_*` to fit it). **`phi_surjective`** (`∀ a b, IsLeftClass ℓ s a → IsRightClass s r b → ∃ w, IsA ℓ r w ∧ GeoLen s w ∧
encL w = a ∧ encR w = b`) is being landed by another worker (LG18) in `P/DirectedUST/Internal/Lemma219/PhiSurj*.lean`; it may be absent when you start. Do not spawn subagents.

## Goal (bounded, ≈850 lines; land in order)

New file(s) `P/DirectedUST/Internal/Lemma219/Assembly*.lean` (namespace `DirectedUST.Internal`):

1. **Generic rectangle lemma** (no dependence on LG18): for a measure of the form `c • Measure.sum (fun w => ν w • dirac w)` on a type with all sets measurable, a set `W`, and `F = (F₁, F₂)` injective on `W` with
   `F '' W = A ×ˢ B` and `ν w = κ * α (F₁ w) * β (F₂ w)` on `W` (ENNReal), the conditional measure given `W` factorizes on the events `{F₁ = a ∧ F₂ = b}`, `{F₁ = a}`, `{F₂ = b}`. Handle `μ W = 0` and the ENNReal
   `0 · ∞` / `∞` edge cases explicitly (use that the Boltzmann law is a finite (probability) measure if that is landed; otherwise carry the finiteness hypothesis you need and discharge it for `boltzmannLaw`).
2. **`condIndep_trivial`** (Appendix A, verbatim): the `s = 0` case. Determine what `GeoLen 0 w` means on the real objects (e.g. `w = []`, or `P = []`; check `leftmostGeodesic` on `[]` and on walks with `x¹ = x²`) and
   show one of the two encoding walks is constant on `{w | IsA ℓ r w ∧ GeoLen 0 w}` (or that the event is null), which gives the factorization.
3. **`condIndep_of_rectangle`** (Appendix A, verbatim, `1 ≤ s`): item 1 with `W = {w | GeoLen s w}` (intersected with the support `IsA ℓ r`), `F = (encL, encR)`, `A = {a | IsLeftClass ℓ s a}`, `B = {b | IsRightClass s r b}`,
   injectivity `phi_injective`, image ⊆ by `cut_mem_classes`, image ⊇ by `phi_surjective`, weight `4^{-|w|} = 4^{s} · 4^{-|a|} · 4^{-|b|}` by `cut_size_add`. If `phi_surjective` has not landed when you reach this step,
   land `condIndep_of_rectangle_of_surj` (same conclusion, with the surjectivity statement above as an explicit hypothesis, distinct name) and report — the orchestrator closes it.
4. **Provider** `P/DirectedUST/Internal/Anchors/Lemma_2_19.lean`: only if steps 2–3 are unconditional. Add the provider theorem the anchor's proof will call (look at how sealed providers are written, e.g.
   `Internal/Anchors/Lemma_2_18.lean`, `Prop_7_2.lean`, and follow the same pattern; the anchor's `by sorry` is replaced by the orchestrator via `tools/seal.py`, not by you). The provider statement must be the anchor's
   statement verbatim (same binders, same expression); prove it from `cut_orient`, `condIndep_trivial`, `condIndep_of_rectangle` as in `lemma_2_19_from_chain`. Never import the frozen anchor itself.

Statements of the design are binding (strengthen if needed, never weaken; if one is false, give a counterexample and the corrected form).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build <Module>`; `python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (disk is tight).

## Ownership and rules

New files only (`Internal/Lemma219/Assembly*.lean`) plus the provider stub `Internal/Anchors/Lemma_2_19.lean` (step 4 only). Other workers are writing `Internal/Lemma219/PhiSurj*.lean`, `Infrastructure/Mullin/Geodesic/GlueCut*`,
`GlueCounts*`, `Internal/Lemma219/RightHalves*`, `Internal/Section4/CutLocalityAll.lean`; do not touch them (importing a landed one is fine). Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files
and SEALED anchors is allowed; never import a DRAFT_SORRY theorem anchor). **Draft exclusively in `P/.lake/probes/LG19/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at
the end. Do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs; whether the provider is ready for sealing.
