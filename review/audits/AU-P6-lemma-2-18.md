# AU-P6: audit of sealed anchors `DirectedUST.lemma_2_18` and `DirectedUST.lemma_2_18_restricted` (E1, R4 Q2 "Both")

Auditor: fresh Sonnet. Date 2026-11-21. HEAD a9789f6, seal e178e74, baseline b1215a4.

## 1. Pin
- Manifest `thm.lemma_2_18.v1` / `thm.lemma_2_18_restricted.v1`: SEALED, source `paper.txt:L1603-1640`, impl `DirectedUST.Internal.lemma_2_18` / `..._restricted`.
- `leanprobe.py abi`: lemma_2_18 `89de9f71...0ffc0`, lemma_2_18_restricted `7496d300...c5d58`. Both match the manifest.
- Definition-closure sha256 (17 and 20 files) all recomputed: all match. Prefix hash (up to and including `-- FROZEN_ANCHOR_PROOF_BEGIN` line) `a80f245f` / `0cdcbaac` match; suffix hash `311a91bb` matches.
- All M1-audited definitions (boltzC, boltzWeight, boltzmannLaw, boltzmannLawFirst, FirstPassage, firstPassageWeight, EEvent, tauOf, IsTauCandidate, IsMinOver, IsA, walkLaw, prefixList, walkPos, walkAt) are byte-identical to the manifest hashes, so the AU-M1-surface-{A,B,C} audits bind. I also re-read their bodies against the source (below).

## 2. Independent reconstruction (prelim.tex L444-470, Increments.tex L208-225, Def 2.17 (2.18), E1)
- Corrected statement (i): for all l, r in N, 0 < C_{l,r} < inf. (ii) l = 0: P[E_{0,r}] > 0, C_{0,r} = 4P[E_{0,r}], law of Z|[0,tau-1] given E_{0,r} = Boltzmann(0,r). Restricted: all l, r: P[E] > 0, conditional law = Boltzmann restricted to first-passage walks, 4P[E] = total mass of restricted weights.
- Source match checks:
  - `IsA l r w`: end position (-l,-r), all positions >= (-l,-r) coordinatewise; equals A_{l,r} (w(0)=(0,0), w(len)=(-l,-r), both coordinates end at their minimum). `boltzWeight = 4^{-len}` on A, else 0; `boltzC` = sum over all walks; `boltzmannLaw` = C^{-1} * sum of weighted Diracs = (2.18) transported through the Mullin bijection (R4 convention; walk-level, the Mullin bijection restricts to A_{l,r} per Increments.tex L375-377). OK.
  - `IsTauCandidate omega n`: 1 <= n, L(n) = min_{0<=j<=n-1} L(j) - 1 (IsMinOver L (n-1) (L n + 1)), R(n) = min_{0<=j<=n} R(j). Matches (2.20) incl. n in Z_+. `tauOf` = inf over candidates (top if none). OK.
  - `EEvent l r` = exists n, tauOf = n (finite), L(n-1) = -l, R(n) = -r. Matches (2.21). OK.
  - Prefix length: `prefixList omega (tau.toNat - 1)` = increments of Z|[0,tau-1] (tau-1 steps, size n = tau-1, as in the proof "size n iff tau = n+1"). On E, tau finite so toNat is faithful. OK.
  - `FirstPassage`: w of length n that is prefix of some omega in E with tau = n+1; weight 4^{-n}. The restricted total mass equals 4P[E] since E ∩ {prefix = w} is a cylinder of length n+1 (last step forced n1): prob 4^{-(n+1)}. Consistent with E1.
  - l = 0: a walk in A_{0,r} never goes below L = 0 so no earlier tau-candidate; hence A_{0,r} = FirstPassage 0 r and the printed statement holds. l >= 1 is the E1 counterexample. Statements are the corrected forms.
- Quantifier/carrier: C_{l,r} in ENNReal, probabilities in ENNReal, `4 *` is ENNReal. `walkLaw[| E]` is Mathlib `cond` (restrict scaled by inverse mass); positivity conjunct guarantees the conditioning is genuine. `Measure.map` of a function: equality with a nonzero measure (boltzmannLaw) rules out the junk value 0 for non-a.e.-measurable maps. Measurable spaces on List Step / Step are top (instances frozen, audited M1).

## 3. Five-bin binder table

lemma_2_18: no binders (closed statement; inner universally quantified l, r : N are TYPING in the conclusion).

| # | binder | bin | citation |
|---|---|---|---|
| 1 | `ℓ r : ℕ` (inside conclusion (i)) | TYPING | Lemma 2.18 "Let l, r in Z>=0" |
| 2 | `r : ℕ` (inside conclusion (ii)) | TYPING | l = 0 specialisation, E1/R4 |

Counts: SOURCE 0, STANDING 0, TYPING 2, RULED 0 (the l=0 restriction is in the conclusion, ruled by E1/R4), EXCESS 0.

lemma_2_18_restricted:

| # | binder | bin | citation |
|---|---|---|---|
| 1 | `ℓ : ℕ` | TYPING | Lemma 2.18 "Let l, r in Z>=0" |
| 2 | `r : ℕ` | TYPING | same |

Counts: SOURCE 0, STANDING 0, TYPING 2, RULED 0, EXCESS 0. No instance/implicit binders, no project Prop aliases in either type.

## 4. Verdict lines

lemma_2_18:
```
DECLARATION_FIDELITY: PASS  (corrected form per E1/R4; defs bound to M1 audits, bytes unchanged)
BINDERS: SOURCE 0 / STANDING 0 / TYPING 2 / RULED 0 / EXCESS 0
INHABITATION: PASS
SEAL: PASS
AXIOMS: PASS (propext, Classical.choice, Quot.sound)
STATUS: PROVED
```
lemma_2_18_restricted:
```
DECLARATION_FIDELITY: PASS
BINDERS: SOURCE 0 / STANDING 0 / TYPING 2 / RULED 0 / EXCESS 0
INHABITATION: PASS
SEAL: PASS
AXIOMS: PASS (propext, Classical.choice, Quot.sound)
STATUS: PROVED
```

## 5. Inhabitation / non-vacuity / term-level consumption
Transient probe `.lake/probes/AU-P6/X.lean` (deleted), `lake env lean` compiled with no errors:
- `example : <independently re-typed statement> := DirectedUST.lemma_2_18` and `... := DirectedUST.lemma_2_18_restricted l r` (exact types).
- Concrete applications: `walkLaw (EEvent 3 5) ≠ 0 := (lemma_2_18_restricted 3 5).1`; `0 < boltzC 7 2 ∧ boltzC 7 2 < ⊤`; `boltzC 0 0 = 4 * walkLaw (EEvent 0 0)`.
- Composition: `boltzC 0 r = ∑' w, firstPassageWeight 0 r w := ((lemma_2_18.2 r).2.1).trans (lemma_2_18_restricted 0 r).2.2` (the two anchors agree at l = 0, as E1 predicts).
- Non-vacuity of the conditioning events: positivity conjuncts `walkLaw (EEvent l r) ≠ 0` are proved conjuncts (restricted for all l, r; l = 0 in the first). `boltzmannLaw 0 r Set.univ = 1` derived from `lemma_2_18.1` (C positive, finite): the Boltzmann law is a genuine probability measure.

## 6. Seal
`git diff b1215a4 e178e74 -- DirectedUST/Frozen/Anchors/`: exactly two hunks, `by sorry` -> `by exact DirectedUST.Internal.lemma_2_18` and `by exact DirectedUST.Internal.lemma_2_18_restricted ℓ r`; nothing else changed.
`lake build DirectedUST.Frozen.Anchors.Lemma_2_18 DirectedUST.Frozen.Anchors.Lemma_2_18_Restricted`: "Build completed successfully (6852 jobs)" (only long-line linter warnings).
`leanprobe.py axioms`: both `["propext","Classical.choice","Quot.sound"]`, `nonstandard: []`.

## 7. Provider sanity
- Files: `Internal/Anchors/Lemma_2_18*.lean` (45+45), `Internal/Lemma218/{Basic,Core,Finite,Tau}.lean` (164+263+139+266 = 832 lines, all < 1500).
- grep for `sorry|admit|axiom|opaque|native_decide|implemented_by|unsafe|maxHeartbeats|set_option`: no hits.
- Provider theorem statements are copies of the frozen types (no extra hypotheses); the proof is walk-level cylinder decomposition, Kraft inequality `boltzC l r * 4^{-(l+1)} <= 1` (finite), `A_{0,r} = FirstPassage 0 r`. Helper defs (`Hit`, `First`, `G`, `Cyl`, `wit`, `extW`) are definitions, not hypothesis packages; no `Prop` package assumed.
- Import closure (36 DirectedUST modules, computed transitively from both provider modules): zero non-SEALED manifest anchors or providers (14 non-sealed entries checked). `Lemma218/Basic` imports `DirectedUST.Internal.Prop35.Reversal` (infrastructure-style helper module, not a manifest anchor/provider, no draft anchor in its closure): allowed.

## Findings
None blocking. Notes only: (a) the Lemma_2_18_Restricted frozen file line 59 exceeds the 100-char linter limit (style warning only, file is frozen); (b) `Internal/Lemma218/Basic` depends on `Internal/Prop35/Reversal`, so a future change to that module affects these seals (dependency-tracking note, not a defect).
