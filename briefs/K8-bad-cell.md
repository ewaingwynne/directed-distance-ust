# Brief K8: the bad-cell lemma and condition (3) of Lemma 7.3 (Brownian layer, last packet)

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`,
`P/ERRATA.md` (AUTO-10), `P/review/plans/KMT-design.md` §§2.2, 6 (and the notes after §2.2 on the one-cell slack and
`r' = (13/2) c log n`, `c' = 14/13`), the [GHS20] source of `lem-bm-bad-cell` and of the proof of `lem-sg-map-event`
(`P/source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex`, around lines 860–935), and the landed modules
`P/DirectedUST/Infrastructure/Brownian/*.lean` (read-only for you: in particular `Stopping.lean` (`hitLE`,
`hitLEFrom`, `isStoppingTime_hitLEFrom`, `isStoppingTime_add_const`), `StrongMarkov.lean`
(`strongMarkov_increment_ae`, `strongMarkov_increment_inter_ne_top`), `Oscillation.lean`). Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): source-independent infrastructure (ruling R2), the Brownian half of
Lemma 7.3.

## Goal (bounded)

1. `badCells` and **`bm_bad_cell`** exactly as in KMT-design §2.2 ([GHS20, `lem-bm-bad-cell`]): with `T_r` the
   hitting time of `−r`, `P[#{j ∈ (0, T_r] : inf_{[j−1,j]} B ≤ c r} > s r²] ≤ a₀ e^{−a₁ s}` for `r ≥ 1`, `s > 0`,
   constants depending only on `c`. Route as in GHS20: `τ_k = hitLEFrom B (c r) (τ_{k−1} + r²)`, at most `K (r² + 2)`
   bad cells where `K` is the first `k` with `inf_{[τ_{k−1}, τ_k]} B ≤ −r`; geometric trials with success probability
   `≥ p(c) > 0` via the strong Markov increment over lag `r²` and Brownian scaling (only the single Gaussian
   increment `B_{τ+r²} − B_τ` is needed: KMT-design §5 last bullet). Note that Brownian motion hits every level a.s.
   (prove it, or avoid it: the τ_k may be `⊤` and the `_inter_ne_top` form of the strong Markov theorem handles that).
2. `Cond3` and **`cond3_prob`** exactly as in KMT-design §2.2 (the Brownian half of Lemma 7.3 for one coordinate:
   for every `p > 0` there is `c₀` such that for every `c ≥ c₀` there is `C` with
   `P[¬ Cond3 n c B] ≤ C n^{−p}` for all `n ≥ 2`), via `bm_bad_cell` applied to `t ↦ B(i₁ + t) − B(i₁)`
   (`IsBrownianReal.shift`), the one-cell slack for the `j = i₁` cell (AUTO-10), `r' = (13/2) c log n` so that the
   non-strict hypothesis `inf ≥ −6 c log n` gives `T_{r'} > i₂ − i₁` deterministically, and a union bound over the
   fewer than `n²` pairs `(i₁, i₂)`.

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.Brownian.<Module>`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Infrastructure.Brownian.<Module> <FullDeclName>` for every main
theorem; `tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New files only: `P/DirectedUST/Infrastructure/Brownian/BadCell.lean`, `.../Cond3.lean` (split further if needed,
≤ 1500 lines each). Namespace `DirectedUST.Infrastructure.Brownian`. Hard rules: `P/briefs/_hard_rules.md`, verbatim.
**Draft exclusively in `P/.lake/probes/K8/`; copy a file into `DirectedUST/` only once it compiles with no `sorry`.**
Delete the probe directory at the end. Do not edit existing files; do not touch `P/.lake/probes/surface/` or
`Infrastructure/KMT/`. If the exact design statement of `Cond3`/`cond3_prob` turns out to be false or unprovable as
written, stop on that item and report why (these will become part of a frozen anchor). Stop condition: land what is
sorry-free and report the exact obstruction for the rest.

## Handoff

Files; main statements (verbatim); build/axiom/gate outputs; deviations.
