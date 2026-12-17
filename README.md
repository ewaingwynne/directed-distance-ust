# Directed distances in spanning-tree-decorated planar maps — Lean 4 formalization

This repository formalizes the results of

> Jacopo Borga, Ewain Gwynne and Yuanzheng Wang, *Directed distances in spanning-tree-decorated planar maps: exact exponent,
> scaling limit and universality*, [arXiv:2609.22514v2](https://arxiv.org/abs/2609.22514v2) (7 December 2026).

[**Paper to Lean**](RESULTS.md) lists the statements, their locations in the [v2 paper](source/arxiv-2609.22514v2.pdf),
and the differences in formulation and coverage.

**Status.** All 21 author-approved theorem declarations are proved in Lean 4 with Mathlib, using only
`propext`, `Classical.choice` and `Quot.sound`. The original statement audits cover v1.
The [v2 comparison](review/source-audit/arxiv-v2.md) explains how the revised paper matches these proofs.

**Lemma 2.18.** In v2 the lemma states that the Boltzmann normalizing constant is finite for every
pair of nonnegative integers `ℓ, r`. The existing [Lean proof](DirectedUST/Internal/Lemma218/Finite.lean)
gives the bound `C_{ℓ,r} ≤ 4^{ℓ+1}`. The conditional laws studied in response to v1 erratum E1
remain available as supplementary results.

## Layout

| Path | Content |
|---|---|
| `DirectedUST/Frozen/` | the author-approved statement surface: 171 definitions and 21 theorem anchors, one declaration per file, bound by `frozen-anchor-manifest.json` |
| `DirectedUST/Frozen/Anchors/*.lean` | the theorems of the paper; each proof is `by exact DirectedUST.Internal.<name> …` |
| `DirectedUST/Internal/` | the proofs (providers in `Internal/Anchors/`, one directory per section or lemma) |
| `DirectedUST/Infrastructure/` | source-independent mathematics: walks and stopping times, the Mullin bijection as planar combinatorial maps, orientations and geodesics, gluing and cutting of maps, planar Brownian motion, the 1-D KMT coupling, heavy-tailed limit theorems, Dyck words |
| `DEPGRAPH.md`, `graph/` | the original v1 proof dependency graph (tag `depgraph-v1`, 475 nodes) |
| `ERRATA.md` | author rulings (R0–R4), orchestrator rulings (AUTO-1…AUTO-26), v1 erratum E1 |
| `review/` | source audits, design documents, approval packets, statement audits (`review/audits/AU-*.md`) |
| `source/` | [v2 TeX](source/arxiv-2609.22514v2/), [transcript](source/paper-v2.txt) and PDF, plus the v1 files cited by the audits and frozen declarations ([checksums](source/SHA256SUMS)) |
| `PLAN.md`, `STATUS.md`, `briefs/` | project plan, progress ledger, worker briefs |

## Building

```bash
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
lake exe cache get
lake build
```

Toolchain `leanprover/lean4:v4.36.0-rc2` (`lean-toolchain`), Mathlib and the dependency
[DLQG1](https://github.com/jacopoborga/DLQG1-bipolar-triangulations-Lean) (Apache-2.0, formalization of [BG25]) pinned in
`lake-manifest.json`. `lake build` builds every module under `DirectedUST/` (there is no root aggregator module).

## Checking

```bash
(cd source && sha256sum -c SHA256SUMS)
tools/check.sh                      # build, joint import, module headers, frozen-anchor guard, ABI hashes, axioms of all anchors
python3 -I tools/check_results.py   # every declaration named in RESULTS.md exists and uses only the standard axioms
python3 -I tools/leanprobe.py axioms DirectedUST.Frozen.Anchors.Thm_1_6 DirectedUST.thm_1_6
```

## Notes

* Maps are walk-built (ruling R1): the infinite-volume map is the Mullin map of a simple random walk and the UST map with `n`
  edges is the Mullin construction of a uniform quadrant excursion; the Benjamini–Schramm identification and surjectivity onto
  abstract spanning-tree maps are cited, not formalized (see `RESULTS.md` §3).
* No license has been chosen yet.
