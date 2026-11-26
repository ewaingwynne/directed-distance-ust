# Final report — formalization of arXiv:2609.22514 (Borga–Gwynne–Wang)

Date: 2026-11-26. Repository: `ewaingwynne/directed-distance-ust` (private).

## Outcome

* **All results of the paper are formalized and proved.** 21 theorem anchors (the paper's numbered theorems, propositions and
  the lemmas the author chose to freeze: Thms 1.5, 1.6, 1.7 (1)–(4), 1.8, 1.10, 1.12, 6.1, 6.2, 6.4; Props 2.7, 3.5, 7.1, 7.2;
  Lemmas 2.10, 2.18 (corrected + restricted), 2.19, 7.3) are sealed. Every intermediate lemma of the paper is a proved internal
  lemma (see `RESULTS.md` §2 and the dependency graph `DEPGRAPH.md`).
* **No `sorry`, no extra axioms.** Every anchor depends only on `propext`, `Classical.choice`, `Quot.sound`
  (`tools/check.sh`: `EXTERNALS OK (21 sealed theorems)`; `tools/check_results.py`: `RESULTS OK`). No `native_decide`,
  heartbeat overrides, `opaque`/`axiom` placeholders anywhere in tracked files (gate).
* **Every anchor audited.** Fresh Sonnet statement audits (`review/audits/AU-P1` … `AU-P13`) against the paper: pinned ABI and
  definition-closure hashes, independent reconstruction, five-bin tables (0 EXCESS), inhabitation, seal diffs, axioms — all
  `STATUS: PROVED`. The 171 frozen definitions were audited at M1 (`AU-M1-surface-{A,B,C}`) and are byte-identical to the
  approved surface (commit `473c0c8`).
* **Fresh-clone build.** A fresh clone of `2b289ca` (dependency builds reused by hard link) compiles all 571 project modules from
  scratch: `Build completed successfully (19551 jobs)`, 2m17s wall / 25m CPU on 32 cores; the full gate and `check_results.py`
  pass in the clone.

## Size

112k lines of Lean in 571 modules: 11.3k frozen statement surface (192 files), 42.6k paper-specific proofs (`Internal/`, 197
files), 58.5k source-independent infrastructure (`Infrastructure/`, 182 files: Mullin bijection as planar combinatorial maps,
orientations and geodesics, gluing/cutting of maps, planar Brownian motion and the 1-D KMT coupling, heavy-tailed limit theorems,
walk fluctuation bounds, Dyck words). Every module is in the import closure of some anchor (no dead modules).

## What the author decided, and what was decided automatically

* Author rulings (two approval stops): R1 walk-built maps, R2 KMT and planar Brownian motion in-project, R3 disk, R4 the
  statement surface (all defaults).
* 26 orchestrator AUTO rulings (`ERRATA.md`): readings and routes that keep every frozen statement, e.g. AUTO-8 (Busemann
  theorems for every measurable version), AUTO-12 (literal leftmost geodesic), AUTO-24 (§6 route), AUTO-25 (outer-measure
  reading of Thm 1.12 and three §7.3 gap repairs), AUTO-26 (conditional helpers for Thms 1.10/1.12).
* Source erratum E1: Lemma 2.18 is false as printed for `ℓ ≥ 1`; the corrected statement is formalized; the main line never used
  the false part.

## Coverage gaps (by ruling R1)

The Benjamini–Schramm identification of the UIST map [She16, Che17] and surjectivity of the Mullin bijection onto abstract
spanning-tree-decorated maps are cited, not formalized: the maps of the paper are formalized through their walk encodings
(`RESULTS.md` §3).

## Source gaps found and repaired (statements unchanged)

The §2.7 window rule (AUTO-4); a null-set junk value in the Prop 4.4 stages (AUTO-23); §6: the maximal Hoeffding gap (6.30)
and the running-minimum bound (6.42); §7.3: non-uniform one-window bounds (7.25), the `n ↦ 2n` threshold (7.32), and the
vertex-to-index step (7.27). The dependency graph records 98 SOURCE_GAP nodes with their repairs.

## Process notes

* At most two Sonnet subagents at a time; Fable was not needed for any packet (the riskiest packets — the gluing for
  surjectivity in Lemma 2.19 and the regularity of 0 for the stable limit in Thm 6.4 (2) — were completed by Sonnet, the first
  after splitting it into three packets).
* Downstream results were proved before their inputs were sealed as conditional helpers whose only hypothesis is the exact type
  of the unsealed anchor (`Lemma219CI`, `Thm61Stmt`, `Thm64Stmt`), closed by one-line providers after sealing.
* History note: commits `8e6da34` and `94983e9` are mid-refactor snapshots (a staged module move was committed together with
  an audit report before its import rewrite); `2b289ca` and later build. Do not bisect into the two snapshots.
