# AU-P4: audit of sealed anchor `DirectedUST.lemma_2_10` (`thm.lemma_2_10.v1`)

## Pin
- Manifest: state SEALED, path `DirectedUST/Frozen/Anchors/Lemma_2_10.lean`, export `DirectedUST.lemma_2_10`, kind theorem, implementation `DirectedUST.Internal.lemma_2_10`.
- `python3 -I tools/leanprobe.py abi DirectedUST.Frozen.Anchors.Lemma_2_10 DirectedUST.lemma_2_10` -> `abi_sha256 bd09ef07...a18f`, equal to the manifest value.
- All 70 `definition_closure` files hash to their manifest sha256 (0 mismatches), so the definitions `uniformWalk`, `MMap.UnmarkedIso`, `MData.IsUnmarkedIso`, `vIdx`, `eIdx`, `arcLen`, `halfCount`, `orient` are byte-identical to the M1-audited freeze (AU-M1-surface-A/B/C bind).

## Source reconstruction (paper.txt:L1204-1220)
For uniform Mullin map of size n: given (M,T,C1,C2): v uniform on vertices of the arc (|ba|+1 values), e uniform on {empty} u half edges (H+1 values); orientation depends only on (M,T,C1,C2) and is independent of (v,e). Proof "follows from Defs 2.5, 2.9".
Lean: (1) iso of unmarked data maps oriented darts to oriented darts; (2) conditional on the unmarked-iso class of mullinMap w0, P(vIdx=i, eIdx=j) = ((arcLen+1)(halfCount+1))^-1 for i<=arcLen, j<=halfCount. Joint uniformity implies both marginals uniform and their independence, i.e. strictly stronger than the source's separate statements; recorded in AU-M1-surface-A.md (line 78) and ERRATA R4. Correct. n is any natural (source n in Z+); n=0 is the harmless extra case (point map, value 1).

## Five-bin table
| Binder | Bin | Citation |
|---|---|---|
| n : N | TYPING | source "fix n" (n=0 extra, harmless) |
| w w' : Fin n -> Step, m m' : MData MDart, f : MDart -> MDart | TYPING | objects of conjunct 1 |
| mullinMap (ofFn w) = .proper m, same for w' | TYPING | m, m' are the Mullin data of walks (source: Mullin maps) |
| MData.IsUnmarkedIso f m m' | SOURCE | "iso of (M,T,C1,C2)" (first claim, R4) |
| d in m.dom | TYPING | domain of the map |
| w0 : Fin n -> Step, i j : N | TYPING | class representative, marks |
| i <= arcLen, j <= halfCount | SOURCE | support of v-bar on the arc, e-bar on half edges + empty |
Counts: SOURCE 3, TYPING 9 (incl. conclusion-side items), STANDING 0, RULED 0 (R4 surface), EXCESS 0. No project Prop bundles or instance binders. Conclusion: carrier ENNReal, value ((arcLen+1)(halfCount+1))^-1 cast from N, conditioning set = unmarked-iso class (contains w0). No conversion factors or hidden constants.
DECLARATION_FIDELITY: PASS

## Inhabitation (transient probe, deleted)
`example ... := DirectedUST.lemma_2_10 n` at the independently retyped statement compiled; `(lemma_2_10 n).2 w0 0 0 (Nat.zero_le _) (Nat.zero_le _)` compiled, so range hypotheses are satisfiable (i=j=0) and the conclusion instance is derivable. Class contains w0 (reflexivity `mmap_unmarkedIso_refl`, used in `lemma210_part2` as `hne`), so conditioning mass is positive.
INHABITATION: PASS

## Seal
`git diff 1013c03 e94f1e1 -- DirectedUST/Frozen/Anchors/Lemma_2_10.lean`: only `by sorry` -> `by exact DirectedUST.Internal.lemma_2_10 n` (no import line change; the provider import already existed in the baseline). `lake build DirectedUST.Frozen.Anchors.Lemma_2_10`: Build completed successfully (7138 jobs). Internal.lemma_2_10 statement is textually identical to the frozen one.
SEAL: PASS

## Axioms
`leanprobe axioms ...`: `["propext","Classical.choice","Quot.sound"]`, nonstandard `[]`; `#print axioms DirectedUST.lemma_2_10` same. No sorry/axiom/native_decide in the provider files (grep empty).
AXIOMS: PASS

## Provider sanity
- `Internal/Anchors/Lemma_2_10.lean` is `⟨lemma210_part1 n, lemma210_part2 ...⟩`. Anchors imported by providers: only `DirectedUST.Frozen.Anchors.Prop_2_7` (sealed, AU-P3 PROVED); Infrastructure files import no anchors or Internal modules (grep empty). Other imports: frozen definition modules, Mathlib.
- Part 1: `orient_iso_invariant` applied to `prop_2_7.1` Mullin-ness; no extra hypothesis.
- Part 2: `uniformWalk_cond` (counting ratio on finite type, requires nonempty class: proved via w0), `class_ncard` (class in bijection with range x range via `exists_unique_walk_with_marks` + `marks_in_range`), uses `prop_2_7.2.1/.2.2` (encoding walk, injectivity) as proofs, not assumptions.
- `remark_isMullin` extra `hnd : m.halves.Nodup`: used once (Marks.lean `exists_unique_walk_with_marks`), discharged by `ofWalk_halves_nodup _ h0` for the walk map; the empty-walk case handled separately. Not smuggled.
No finding.

STATUS: PROVED
