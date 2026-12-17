# Directed distances in spanning-tree-decorated planar maps

**This repository gives a Lean 4 formalization of [arXiv:2609.22514v2](https://arxiv.org/abs/2609.22514v2),
the revision of 7 December 2026.**

> Jacopo Borga, Ewain Gwynne and Yuanzheng Wang, *Directed distances in spanning-tree-decorated planar maps: exact exponent,
> scaling limit and universality*.

[**Paper to Lean**](RESULTS.md) lists the statements, their locations in the [v2 paper](source/arxiv-2609.22514v2.pdf),
and the differences in formulation and coverage.

**What changed in v2?** Only Lemma 2.18 changed among the 43 labeled theorem, proposition,
lemma and corollary statements. The [v2 theorem in Lean](DirectedUST/ArxivV2/Lemma_2_18.lean)
states exactly that the Boltzmann normalizing constant is finite for every pair of nonnegative integers.

```lean
import DirectedUST.ArxivV2.Lemma_2_18

#check DirectedUST.lemma_2_18_v2  -- (ℓ r : ℕ) → DirectedUST.boltzC ℓ r < ⊤
```

The [Lean proof](DirectedUST/Internal/Lemma218/Finite.lean#L66-L109) bounds the mass using disjoint
walk events. The paper uses walk enumeration. The [version comparison](review/source-audit/arxiv-v2.md)
explains both arguments and the supplementary conditional laws retained from the v1 review.

**Status.** All 21 author-approved theorem declarations are proved in Lean 4 with Mathlib, using only
`propext`, `Classical.choice` and `Quot.sound`. The v2 lemma follows directly from one of them.
The original audits and their v1 line references remain available for reproducibility.

## Layout

| Path | Content |
|---|---|
| [`DirectedUST/ArxivV2/`](DirectedUST/ArxivV2/) | the revised statement of Lemma 2.18 and its proof |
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
python3 -I tools/leanprobe.py axioms DirectedUST.ArxivV2.Lemma_2_18 DirectedUST.lemma_2_18_v2
python3 -I tools/leanprobe.py axioms DirectedUST.Frozen.Anchors.Thm_1_6 DirectedUST.thm_1_6
```

## Notes

* Maps are walk-built (ruling R1): the infinite-volume map is the Mullin map of a simple random walk and the UST map with `n`
  edges is the Mullin construction of a uniform quadrant excursion; the Benjamini–Schramm identification and surjectivity onto
  abstract spanning-tree maps are cited, not formalized (see `RESULTS.md` §3).
* No license has been chosen yet.
