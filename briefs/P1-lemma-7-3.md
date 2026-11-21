# Brief P1: provider of the frozen anchor `lemma_7_3` (Lemma 7.3 = [GHS20, Lemma 2.2])

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`, `P/ERRATA.md`
(AUTO-10, AUTO-11, R2), `P/review/source-audit/S5.md` (Lemma 7.3 part: T3(i)–(iii)), and the source
`P/source/paper.txt` (Lemma 7.3 and the definition of E^n, (7.9)–(7.13); formulas in `P/source/arxiv-2609.22514v1/Universality.tex`)
plus the secondary source `P/source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex` (`lem-sg-map-event` ~L876-880 with
proof ~L909-932, `lem-bm-bad-cell` ~L887-907). The dependency graph `P/DEPGRAPH.md` (published, read-only) has the proof plan:
the 19 nodes in the closure of `lem:7.3` — `lem:7.3#cond1-kmt`, `#cond2-oscillation`, `#cond3-reduction`, `#cond3-count`,
`#bm-bad-cell`, `#bad-cell-*`, `#union-assembly`, `#ghs20-reading` (read their STATEMENT/NOTE fields; review G settled the
off-by-one of `#cond3-reduction` against the frozen `Cond3`). Do not spawn subagents.

## Target

The frozen anchor (read-only): `P/DirectedUST/Frozen/Anchors/Lemma_7_3.lean`, `theorem DirectedUST.lemma_7_3`, with the frozen
definitions it uses: `P/DirectedUST/Frozen/Probability/{GoodEvent,IsCouplingSeq,KMTMoment}.lean`, `Cond3` (find it under
`P/DirectedUST/Frozen/`), `eucl`, `listWalkAt`, `signWalk`, `Step`. The manifest (`P/frozen-anchor-manifest.json`, entry
`thm.lemma_7_3.v1`) registers the implementation `DirectedUST.Internal.lemma_7_3` in module
`DirectedUST.Internal.Anchors.Lemma_7_3`. Prove

```lean
theorem DirectedUST.Internal.lemma_7_3 (b₀ b₁ : ℝ) (hb₀ : 0 < b₀) (p : ℝ) (hp : 0 < p) : <the anchor's statement, verbatim>
```

so that the anchor's body `by exact DirectedUST.Internal.lemma_7_3 b₀ b₁ hb₀ p hp` will typecheck (copy the statement text from
the anchor exactly; same binder names, same order). Note the quantifier order: `c₀` depends on `b₀, b₁, p` only, before the
coupling sequence and before `c`; the `=O` constant may depend on the coupling (e.g. on the `K` inside `KMTMoment`).

## Inputs you may use (read-only; import them)

Landed infrastructure (sorry-free, standard axioms): `P/DirectedUST/Infrastructure/Brownian/Cond3.lean` (`cond3_prob`: the
Condition (3) probability bound for one coordinate, already in the frozen `Cond3` form), `Oscillation.lean`
(`bm_oscillation_tail`, `brownian_abs_sup_tail`), `BadCell.lean` (`bm_bad_cell`), `Wiener.lean`/`Planar.lean`
(`IsBrownianReal.isBrownianRealOn` and the bridge between `IsBrownianRealOn n` and `IsBrownianReal` — check what
`IsCouplingSeq` actually gives you for `L n`, `R n` and how to reach `cond3_prob`/`bm_oscillation_tail`, which are stated for
`IsBrownianReal`; if the frozen predicate gives only a Brownian motion on `[0, n]`, extend or restrict as needed and prove the
bridge lemma), and anything in `P/DirectedUST/Infrastructure/KMT/` (e.g. Chebyshev/exponential-moment helpers). Mathlib.

Route (graph): Condition (1) by the exponential Chebyshev inequality from `KMTMoment` (both couplings: `√2 Z` vs `B` and `Z̃` vs
`B`), with `c₀ ≥ 10 (b₁ + p)/b₀`; Condition (2) by a union over the `n` unit cells of `bm_oscillation_tail` per coordinate
(`eucl ≤ √2 · max` of the coordinate oscillations, threshold `log n / √2`, giving `n · e^{-(log n)²/16}`-type decay); Condition (3)
by `cond3_prob` for `L n` and for `R n`; union assembly with `c₀ = max(...)`. Small `n` is absorbed into the `=O` constant
(`Asymptotics.IsBigO` along `atTop`).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Internal.Anchors.Lemma_7_3`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Internal.Anchors.Lemma_7_3 DirectedUST.Internal.lemma_7_3`;
a type-check probe that the sealed body would elaborate: in `P/.lake/probes/P1/Seal.lean` (a `module` importing the frozen
definitions the anchor imports plus your provider), restate the anchor's statement under a fresh name and prove it by
`exact DirectedUST.Internal.lemma_7_3 b₀ b₁ hb₀ p hp`; `tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

You own `P/DirectedUST/Internal/Anchors/Lemma_7_3.lean` (currently a stub; keep its module docstring, fill in the proof) and new
helper files under `P/DirectedUST/Internal/Lemma73/` (≤ 1500 lines each; namespace `DirectedUST.Internal`). The provider must not
import any `DRAFT_SORRY` anchor or another provider. Hard rules: `P/briefs/_hard_rules.md`, verbatim. **Draft exclusively in
`P/.lake/probes/P1/`; copy into `DirectedUST/` only once it compiles with no `sorry`.** Delete the probe directory at the end. Do
not edit any other existing file; do not touch `P/graph/`, `P/DEPGRAPH*.md`, `P/DirectedUST/Frozen/`, the manifest. If the frozen
statement looks wrong or unprovable as stated, stop and report the exact reason. Stop condition: land what is sorry-free (helper
lemmas in `Internal/Lemma73/`) and report the exact obstruction for the rest.

## Handoff

Files; the provider's statement (verbatim) and the seal probe output; for each graph node of the closure, the Lean declaration
that proves it (one line each); deviations; build/axiom/gate outputs.
