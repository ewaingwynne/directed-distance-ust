# AU-P3: audit of sealed anchor `DirectedUST.prop_2_7` (Prop 2.7, the Mullin bijection)

## 1. Pin
- Manifest `thm.prop_2_7.v1`, theorem, path `DirectedUST/Frozen/Anchors/Prop_2_7.lean`, export `DirectedUST.prop_2_7`, source `paper.txt:L1112-1134`.
- `python3 -I tools/leanprobe.py abi DirectedUST.Frozen.Anchors.Prop_2_7 DirectedUST.prop_2_7` gives abi_sha256 `2f50efb1...460c7f`, equal to the manifest value.
- Definition closure: `git log -- DirectedUST/Frozen/MullinMap` shows only `473c0c8` (the M2 freeze), so all definition bytes are unchanged since the freeze; the AU-M1-surface-{A,B,C} audits are bound. I also re-read the definition bodies (`MMap`, `MMap.size`, `encodingWalk`, `IsMullin`, `Iso`, `MData.IsIso`/`IsUnmarkedIso`, `mullinMap`) against Defs 2.4-2.6 and AUTO-3.

## 2. Reconstruction (from source, AUTO-1, AUTO-3)
Source: for each n, f1: walks -> Mullin triangulations, f2: -> Mullin maps, f3: Mullin maps -> walks, with f3 f2 f1 = f2 f1 f3... = id, hence bijections.
Faithful (AUTO-1) form over intrinsic Mullin maps (Def 2.5 + AUTO-3 simple `ba`):
1. for every walk xs, `mullinMap xs` is Mullin, of size |xs|, with encoding walk xs (injectivity of f2 f1 and f3 f2 f1 = id);
2. for every intrinsic Mullin map m over any dart type D: |f3 m| = size m and m ~ f2(f1(f3 m)) (surjectivity);
3. f3 is invariant under isomorphism (well-definedness on isomorphism classes).
The Lean statement is exactly these three conjuncts, in this order. No hypothesis beyond the stated ones.

## 3. Five-bin binder table
| # | Conjunct | Binder | Bin | Citation |
|---|---|---|---|---|
| 1 | 1 | `xs : List Step` | SOURCE (walk of n steps, n = length; n=0 gives point map, D1A-7) | Prop 2.7, Def 2.1 |
| 2 | 2 | `D : Type` | TYPING (carrier of intrinsic maps; AUTO-1 "over any dart type") | AUTO-1 |
| 3 | 2 | `[DecidableEq D]` | TYPING (needed for `size`, `encodingWalk`; no content) | Def 2.5/2.6 |
| 4 | 2 | `m : MMap D` | SOURCE (a Mullin map candidate) | Def 2.5 |
| 5 | 2 | `m.IsMullin` | SOURCE (Mullin map, with AUTO-3 simple path) | Def 2.5, AUTO-3 |
| 6 | 3 | `D D' : Type` | TYPING | AUTO-1 |
| 7 | 3 | `[DecidableEq D] [DecidableEq D']` | TYPING | -- |
| 8 | 3 | `m : MMap D`, `m' : MMap D'` | SOURCE | Def 2.5 |
| 9 | 3 | `m.IsMullin`, `m'.IsMullin` | SOURCE | Def 2.5 |
| 10 | 3 | `MMap.Iso m m'` | SOURCE (isomorphism of Mullin maps; preserves rotation, edge involution, tree, C1, C2, v (`vidx`), e) | AUTO-1 |

Counts: SOURCE 6 rows (1, 4, 5, 8, 9, 10), TYPING 4 rows (2, 3, 6, 7), STANDING 0, RULED 0 (AUTO-1/AUTO-3 entered via citations), EXCESS 0.
Points checked: `D : Type` (universe 0) is adequate: darts of Mullin maps are finite and `MDart : Type`; `MMap.point` has size 0, encoding walk `[]`, `IsMullin = True`, and is Iso only to point (conjunct 2 at point: `mullinMap [] = point`); the isomorphism is an `∃ f : D -> D'` bijecting the dart lists, commuting with alp/sig/tree, sending c1,c2 to c1',c2', with equal `vidx` and `ebar` mapped; this is the marked-map isomorphism notion required (marks included). Conclusion carriers: `List Step` for walks, `Nat` sizes. The step assignment of `MData.encodingWalk` (edges of `ba` before v̄ -> (-1,0), after -> (1,0); T-edges first/second visit (1,0)/(-1,0); non-tree first/second (0,1)/(0,-1); half edges up to and including ē (0,1), after (0,-1), all (0,-1) if ē empty) matches prelim.tex Def 2.6 (items 1-4) and the "before/after v" reading.
EXCESS: none.
`DECLARATION_FIDELITY: PASS`

## 4. Inhabitation and consumption
Transient file (deleted) `.lake/probes/AU-P3/X.lean`, compiled with `lake env lean`:
- `example : <independently re-typed statement> := DirectedUST.prop_2_7` compiles (type identical up to syntactic restatement).
- `(mullinMap [e1,n1]).IsMullin ∧ size = 2` from `prop_2_7.1`; `#eval (mullinMap [e1,n1]).size` = 2; `#eval (mullinMap [e1,n1,e2,n2]).encodingWalk` = `[e1, n1, e2, n2]`.
- Conjunct 2 applied at `D := Nat` and `D := Fin 3` (arbitrary dart types, not only `MDart`) compiles; `(MMap.point : MMap Nat).IsMullin` by `trivial`.
`IsMullin` is satisfiable (image of every walk by conjunct 1).
Inhabit: OK; consume: OK.

## 5. Seal
`git diff 96fbbf5 3bb8ba0 -- DirectedUST/Frozen/Anchors/Prop_2_7.lean`: the only change is `by sorry` -> `by exact DirectedUST.Internal.prop_2_7`. The `import DirectedUST.Internal.Anchors.Prop_2_7` line already existed in the baseline (the seal adds no import line). `lake build DirectedUST.Frozen.Anchors.Prop_2_7`: Build completed successfully (only long-line linter warnings). `SEAL: PASS`

## 6. Axioms
`python3 -I tools/leanprobe.py axioms ...`: `["propext","Classical.choice","Quot.sound"]`, nonstandard `[]`. `#print axioms DirectedUST.prop_2_7` same. `AXIOMS: PASS`

## 7. Provider sanity
- `Internal/Anchors/Prop_2_7.lean` is a 3-line assembly of `Prop27.prop27_conj{1,2,3}` (`Internal/Prop27/Assembly.lean`), whose statements equal the anchor's conjuncts.
- Headline theorems: `mullinMap_isMullin` (Size.lean:84), `mullinMap_size` (Size.lean:92), `mullinMap_encodingWalk` (EncodingWalk.lean:720) all unconditional on xs; `iso_of_encodingWalk_eq` (Reconstruct.lean:260) takes only `IsMullin` for both maps and equal encoding walks, discharging the contour facts internally (`IsMullin.contour_nodup`, `ntpair_nested`, `tpair_nested`, ...); `mmap_encodingWalk_iso_invariant` (Transport.lean:512) takes only IsMullin and Iso. conj2 proves length via `contour_length` and nonemptiness via `IsMullin.size_pos`. No source-proved hypothesis is assumed.
- grep for `sorry|native_decide|implemented_by|maxHeartbeats|axiom|unsafe|opaque` over `Internal/Prop27`, `Infrastructure/Mullin`, provider: no hits. (Infrastructure/Mullin is 17,847 lines in total including Infinite/, of which the Generic + Procedure parts used here were skimmed at headline level; correctness is certified by the clean axiom closure.)
- Imports: only Frozen definition modules (MullinMap, Triangulation, Walk, Future.IsBusemann/InstQuiverFutureVertex, both definitions with no `sorry`), Mathlib and own infrastructure; no `Frozen.Anchors.*` and no other provider imported (grep: only the anchor's own provider file name matches `Frozen.Anchors`, which is its docstring/path mention).
- Dead code (note, not a defect): `iso_of_encodingWalk_eq_of_props` (ReconstructAbstract.lean:455) is a conditional helper with unsatisfiable hypotheses (`hnu`, `htu` false per Reconstruct.lean docstring); it has no consumer (grep). The distinctly named corrected helper `iso_of_encodingWalk_eq_of_pair_props` is discharged in `iso_of_encodingWalk_eq`. Recommend deleting the dead helper (hygiene only).

## Verdict
DECLARATION_FIDELITY: PASS
FIVE_BIN: SOURCE 6, TYPING 4, STANDING 0, RULED 0, EXCESS 0
INHABITATION/CONSUMPTION: PASS
SEAL: PASS
AXIOMS: PASS (propext, Classical.choice, Quot.sound)
STATUS: PROVED

Findings: none blocking. Two notes: (a) the brief's "import line the seal adds" does not exist (the import was in the baseline); (b) dead unsatisfiable helper `iso_of_encodingWalk_eq_of_props`.
