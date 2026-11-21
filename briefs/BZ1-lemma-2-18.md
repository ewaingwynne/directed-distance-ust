# Brief BZ1: providers of the frozen anchors `lemma_2_18` and `lemma_2_18_restricted` (Boltzmann Mullin maps; corrected Lemma 2.18, E1), with Lemma 2.8

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (**E1**: Lemma 2.18 is false for
ℓ ≥ 1 as printed; the frozen statements are the corrected forms; R4), the M1 carrier design `P/review/plans/carriers.md` §4.1 (the Boltzmann law, the
corrected Lemma 2.18, the walk representation `C_{ℓ,r} = Σ_n 4^{-n} #{walks of length n ending at their simultaneous running minimum (−ℓ,−r)}`), and the
source `P/source/paper.txt` §2.2 (Lemma 2.8) and §2.6 (Def 2.17, Lemma 2.18 and its proof, ~L1600-1645; formulas in `P/source/arxiv-2609.22514v1/*.tex`). The
published graph `P/DEPGRAPH.md` (read-only) has the plan: closures of `lem:2.18` and `lem:2.18.restricted` (`#E-positive`, `#c-finite`,
`#conditioning-identity`, `#l0-identification`, `def:2.18.tau-E`, `def:boltzC`, `def:boltzmannLaw`, `lem:2.8`, `lem:2.8#boundary-correspondence`).

Targets (read-only): `P/DirectedUST/Frozen/Anchors/{Lemma_2_18,Lemma_2_18_Restricted}.lean` and their frozen definitions under
`P/DirectedUST/Frozen/Boltzmann/` (`boltzC`, `boltzmannLaw`, `boltzmannLawFirst`, `firstPassageWeight`, `EEvent`, `tauOf`, …) and
`P/DirectedUST/Frozen/{Probability,Walk,MullinMap}/`. The manifest entries `thm.lemma_2_18.v1`, `thm.lemma_2_18_restricted.v1` register the
implementations `DirectedUST.Internal.lemma_2_18` / `DirectedUST.Internal.lemma_2_18_restricted` in `DirectedUST.Internal.Anchors.Lemma_2_18` /
`…Lemma_2_18_Restricted` (stubs now; check the exact names in `P/frozen-anchor-manifest.json`). Build on (read-only; import): the **SEALED** anchors
`DirectedUST.prop_2_7`, `DirectedUST.prop_3_5`; `P/DirectedUST/Infrastructure/Mullin/{Generic,Procedure}/*.lean` (e.g. `lemma_2_3` — Lemma 2.8 is its
Mullin-map form via the dictionary `ofWalk_baSeg`, `ofWalk_halves`; `mullinMap_*`); `P/DirectedUST/Infrastructure/Walk/{IIDShift,StrongMarkov}.lean`
(Markov property at (stopping) times, `prob_inter_shiftN`); `P/DirectedUST/Internal/Section3/Lemma34.lean`, `P/DirectedUST/Internal/Prop35/*.lean`. Do
not spawn subagents.

## Goal (bounded)

1. Lemma 2.8 (`P/DirectedUST/Internal/Lemma218/Lemma28.lean` or as infrastructure under `P/DirectedUST/Infrastructure/Mullin/Procedure/`): boundary
   lengths of `mullinMap xs` from the walk (`arcLen`, `halfCount`, `vIdx`, `eIdx` vs running minima/final position), as the Boltzmann definitions need it.
2. `#E-positive`, `#conditioning-identity` (on `E_{ℓ,r}`, `Z|[0,τ−1]` has weight `4^{-n}` restricted to first-passage walks; Markov property at the
   stopping time `τ`), `#c-finite` (`0 < C_{ℓ,r} < ∞` via the walk representation), `#l0-identification` (for ℓ = 0 there is no earlier simultaneous
   running minimum, so the restricted law is the free one and `C_{0,r} = 4 P[E_{0,r}]`).
3. The two providers with the anchors' statements **verbatim**, and seal probes in `P/.lake/probes/BZ1/` (restate each anchor's statement under a fresh
   name, prove it by `exact` the provider with the anchor's binder names).

Check every identity numerically first (`#eval` on small `ℓ, r`, or `P/tools/ref/*.py`). If a frozen statement looks wrong, stop and report.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Internal.Anchors.Lemma_2_18 DirectedUST.Internal.Anchors.Lemma_2_18_Restricted`;
`python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for both providers and every new public theorem; `tools/check.sh --quick`. Check `df -h ~`.

## Ownership and rules

You own the two stubs `P/DirectedUST/Internal/Anchors/{Lemma_2_18,Lemma_2_18_Restricted}.lean` (keep their module docstrings) and new files under
`P/DirectedUST/Internal/Lemma218/` (namespace `DirectedUST.Internal`), ≤ 1500 lines each. Providers must not import any `DRAFT_SORRY` anchor or another
provider (sealed anchors are fine). Hard rules: `P/briefs/_hard_rules.md`, verbatim. **Draft exclusively in `P/.lake/probes/BZ1/`; copy a file into
`DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit any other existing file; do not touch
`P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`, the manifest. Stop condition: land what is sorry-free and report the exact obstruction.

## Handoff

Files; the providers' statements (verbatim) and seal probe outputs; for each graph node of the two closures, the Lean declaration; deviations;
build/axiom/gate outputs.
