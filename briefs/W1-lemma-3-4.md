# Brief W1: Lemma 3.4 (stopping times T_k and i.i.d. excursions) with the generic strong Markov property for i.i.d. sequences

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md` (AUTO-5,
AUTO-16), the source `P/source/paper.txt` §3 (Def 3.3 ~L2020-2038, Lemma 3.4 ~L2039-2047, (3.3), and how §3–§4 use it: Thm 1.5's proof,
Lemma 3.11, the proofs of Thm 1.7 in §4; formulas in `P/source/arxiv-2609.22514v1/*.tex`), and the graph records `lem:3.4`,
`lem:3.4#stopping-time`, `#strong-markov-excursions`, `#shift-invariance`, `def:3.3#T-k` in `P/DEPGRAPH.md` (read-only; also grep
which nodes consume `lem:3.4`, to see the forms needed downstream). Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): Lemma 3.4 is walk-only (no Mullin combinatorics); it is consumed by Thm 1.5, Lemma 3.11
and Thm 1.7 and was bypassed in the proof of Prop 3.5 (AUTO-16).

## Build on (read-only; import)

- Sealed anchor `DirectedUST.prop_3_5` (`P/DirectedUST/Frozen/Anchors/Prop_3_5.lean`, SEALED — importing it is allowed) and its
  frozen definitions (`walkLaw`, `Step`, `walkAt`, `simultaneousRunningMinTimes`, `IsSimultaneousRunningMin`).
- `P/DirectedUST/Infrastructure/Walk/IIDShift.lean` (`shiftN`, `DepsBelow`, `measurePreserving_shiftN`, `prob_inter_shiftN`: Markov at
  deterministic times) and `P/DirectedUST/Internal/Prop35/*.lean` (`srm_add_iff` = shift invariance at a fixed time, `firstSRM`,
  `ae_srm_infinite`).
- DLQG1's `RandomWalk/IIDCodeStrongMarkov.lean` shows the pattern for its `Fin 3` walk (`iidCodeMeasure_strongMarkov`); it is
  hard-wired to `Fin 3`: read it, write your own generic proof, do not copy code.

## Goal (bounded)

1. **Generic strong Markov** (`P/DirectedUST/Infrastructure/Walk/StrongMarkov.lean`, namespace `DirectedUST.Infrastructure.Walk`): for
   `μ` a probability measure on a measurable space `α` (countable `α` is enough if it simplifies), `P = Measure.infinitePi (fun _ => μ)`
   on `ℕ → α`, and an `ℕ∞`-valued stopping time `τ` of the natural filtration (state it as: `{τ = n}` depends only on coordinates `< n`
   — match the convention of `DepsBelow`), `P(A ∩ {τ = n} ∩ shiftN n ⁻¹' B) = P(A ∩ {τ = n}) · P(B)` for `A` determined by
   coordinates `< n` on `{τ = n}`, summed over `n` into the `{τ < ⊤}` form; and the iterated version: if `τ` is a.s. finite, the
   sequence of blocks `(τ_{j+1} − τ_j, (ω (τ_j + i))_{i < τ_{j+1} − τ_j})` of the iterated stopping times `τ_{j+1} = τ_j + τ ∘ shift_{τ_j}`
   is i.i.d. (as random variables into `Σ m, Fin m → α` or `List α`, with `iIndepFun` and `IdentDistrib`).
2. **Lemma 3.4** (`P/DirectedUST/Internal/Section3/Lemma34.lean`, namespace `DirectedUST.Internal`): `T_k` = the k-th simultaneous
   running minimum time (`T_0 = 0`; with `ℕ∞` values or, using `prop_3_5`, a.s. finite), `T_{k+1} = T_k + T_1 ∘ shift_{T_k}` (shift
   invariance, `lem:3.4#shift-invariance`, via `srm_add_iff`), `T_k` is a stopping time, and the excursions (3.3) between consecutive
   `T_j` are i.i.d. under `walkLaw` — in the form the consumers need (read them: Thm 1.7's proofs use that the increments of
   quantities measurable w.r.t. the excursions are i.i.d.). State a clean API: the excursion map `exc j : (ℕ → Step) → List Step`,
   `iIndepFun exc walkLaw`, `IdentDistrib (exc j) (exc 0)`, `T (k+1) − T k = (exc k).length` a.s., and the reconstruction of `Z` from
   the excursions.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Internal.Section3.Lemma34`;
`python3 -I tools/leanprobe.py axioms <Module> <FullDeclName>` for every public theorem; `tools/check.sh --quick`. Check `df -h ~`
before building (~13 GB free).

## Ownership and rules

New files only: `P/DirectedUST/Infrastructure/Walk/StrongMarkov.lean` (+ splits) and `P/DirectedUST/Internal/Section3/` (≤ 1500 lines
each). Do not import any `DRAFT_SORRY` anchor or any provider other than through the sealed `prop_3_5` anchor. Hard rules:
`P/briefs/_hard_rules.md`, verbatim. **Draft exclusively in `P/.lake/probes/W1/`; copy into `DirectedUST/` only once it compiles with
no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch `P/graph/`, `P/DEPGRAPH*.md`,
`P/DirectedUST/Frozen/`. Stop condition: land what is sorry-free and report the exact obstruction for the rest.

## Handoff

Files; main statements (verbatim); for each graph node (`lem:3.4`, `#stopping-time`, `#strong-markov-excursions`, `#shift-invariance`,
`def:3.3#T-k`) the Lean declaration; deviations; build/axiom/gate outputs.
