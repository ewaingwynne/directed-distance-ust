# Directed distances in spanning-tree-decorated planar maps — Lean 4 formalization

A complete Lean 4 / Mathlib formalization of all results of

> J. Borga, E. Gwynne, Z. Wang, *Directed distances in spanning-tree-decorated planar maps: exact exponent,
> scaling limit and universality*, arXiv:2609.22514v1.

**Status.** All 21 theorem anchors (Theorems 1.5, 1.6, 1.7 (1)–(4), 1.8, 1.10, 1.12, 6.1, 6.2, 6.4, Propositions 2.7,
3.5, 7.1, 7.2, Lemmas 2.10, 2.18 (corrected and restricted forms), 2.19, 7.3) are proved, with no `sorry` and only
the standard axioms `propext`, `Classical.choice`, `Quot.sound`. Each one passed a fresh statement audit against the
paper. The paper → Lean map, with readings and coverage gaps, is in [`RESULTS.md`](RESULTS.md).

## Layout

| Path | Content |
|---|---|
| `DirectedUST/Frozen/` | the author-approved statement surface: 171 definitions and 21 theorem anchors, one declaration per file, bound by `frozen-anchor-manifest.json` |
| `DirectedUST/Frozen/Anchors/*.lean` | the theorems of the paper; each proof is `by exact DirectedUST.Internal.<name> …` |
| `DirectedUST/Internal/` | the proofs (providers in `Internal/Anchors/`, one directory per section or lemma) |
| `DirectedUST/Infrastructure/` | source-independent mathematics: walks and stopping times, the Mullin bijection as planar combinatorial maps, orientations and geodesics, gluing and cutting of maps, planar Brownian motion, the 1-D KMT coupling, heavy-tailed limit theorems, Dyck words |
| `DEPGRAPH.md`, `graph/` | the source-level dependency graph of the paper's proofs (tag `depgraph-v1`, 475 nodes) |
| `ERRATA.md` | author rulings (R0–R4), orchestrator rulings (AUTO-1…AUTO-26), source errata (E1) |
| `review/` | source audits, design documents, approval packets, statement audits (`review/audits/AU-*.md`) |
| `source/` | the pinned paper (PDF, line-addressable transcript, TeX source) with hashes |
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
tools/check.sh                   # build, joint import, module headers, frozen-anchor guard, ABI hashes, axioms of all anchors
python3 -I tools/check_results.py   # every declaration named in RESULTS.md exists and uses only the standard axioms
python3 -I tools/leanprobe.py axioms DirectedUST.Frozen.Anchors.Thm_1_6 DirectedUST.thm_1_6
```

## Notes

* Maps are walk-built (ruling R1): the infinite-volume map is the Mullin map of a simple random walk and the UST map with `n`
  edges is the Mullin construction of a uniform quadrant excursion; the Benjamini–Schramm identification and surjectivity onto
  abstract spanning-tree maps are cited, not formalized (see `RESULTS.md` §3).
* Lemma 2.18 is false as printed for `ℓ ≥ 1` (erratum E1); the corrected statement is formalized.
* No license has been chosen yet; the repository is private.
