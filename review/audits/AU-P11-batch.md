# AU-P11: audit of sealed anchors `thm_6_1` and `thm_6_2`

Auditor: fresh Sonnet (wrote none of the code). Edited only this file; probes in `.lake/probes/AU-P11/` deleted. Nothing committed.

## 1. Pin
- `thm.thm_6_1.v1`: `DirectedUST/Frozen/Anchors/Thm_6_1.lean`, export `DirectedUST.thm_6_1`, kind theorem, state SEALED, provider `DirectedUST.Internal.thm_6_1`, source `paper.txt:L3626-3640`, R4 approval.
- `thm.thm_6_2.v1`: `.../Thm_6_2.lean`, export `DirectedUST.thm_6_2`, SEALED, provider `DirectedUST.Internal.thm_6_2`, source `paper.txt:L3809-3820`.
- `python3 -I tools/leanprobe.py abi`: thm_6_1 `8c8375ea...972b` and thm_6_2 `fc0cd37f...8af44`, both equal to manifest `abi_sha256`.
- Definition closure: sha256 of every file in each `definition_closure` (64 for 6.1, 62 for 6.2) recomputed from disk: 0 mismatches. So the M1 audits (AU-M1-surface-A/B/C; B sections 1.7, 1.8, 3.2, 3.4; A D1, D5) bind unchanged (`walkLaw`, `prefixList`, `MullinVertex`, `MullinVertex.u`, `sdpE`, `ustWalkLaw`, `IsQuadrantExcursion`, `walkPos`).

## 2. Source reconstruction
Thm 6.1: exist c3,c4>0, for all n>=2, C>0: P[max_{0<=i<=j<=n} SDP_{m_{0,n}}(u_i,u_j) >= C n^{1/3}(log n)^2] <= c3 exp(-c4 C^{3/4}); the map is the directed uniform Mullin map of size n (walk Z|[0,n] under the iid uniform-step law).
Thm 6.2: exist c5,c6>0, for every n>=2, C>0: P[max_{x,x' in V(M_n)} SDP(x,x') >= C n^{1/3}(log n)^2] <= c5 exp(-c6 C^{3/4}); M_n directed UST map with n edges = Mullin map of a uniform quadrant excursion of length 2n (R1; Thm 2.2).

Lean vs source:
- Quantifier order: `∃ c₃ c₄, 0<c₃ ∧ 0<c₄ ∧ ∀ n ≥ 2, ∀ C>0` (constants before n, C): matches. Same for 6.2.
- 6.1 law `walkLaw` = infinitePi uniformStep on `ℕ → Step`; `prefixList ω n` = first n increments (length n), so `Fin (n+1)` indexes u_0..u_n; `i ≤ j`. Event threshold `ofReal(C n^{1/3} (log n)^2) ≤ sdpE (u i) (u j)` in `ℝ≥0∞` (⊤ for unreachable, correct direction). Bound `c₃ exp(-(c₄ C^{3/4}))`. Matches (6.1).
- 6.2 law `ustWalkLaw n` = `uniformOn` of {w : Fin (2n) → Step | IsQuadrantExcursion w} (positions in closed first quadrant, last position (0,0)); event over all `x y : MullinVertex (List.ofFn w)` (all ordered pairs, as in the max over x,x' in V(M_n)); same threshold and bound shape. Matches (6.18) with R1.
- Source "min(.,1) <= c exp" vs Lean `P <= c exp`: equivalent since P <= 1 (the proof uses this, `measureReal_le_one`).

## 3. Five-bin tables
Thm 6.1 binders (after the quantifiers; no hypotheses of any other kind, no instance binders, no project Prop aliases in the statement): 
| binder | bin | citation |
|---|---|---|
| `c₃ c₄` existential, `0<c₃`, `0<c₄` | SOURCE | Thm 6.1 "positive constants c3, c4" |
| `n : ℕ`, `2 ≤ n` | SOURCE | "for all n >= 2" |
| `C : ℝ`, `0 < C` | SOURCE | "C > 0" |
| `ω : ℕ → Step`, `i j : Fin (len+1)` (bound variables of the event) | TYPING | R1/AUTO-12 carrier of the directed uniform Mullin map |
Counts: SOURCE 3 (c3,c4 / n / C groups), STANDING 0, TYPING 1, RULED 0 (law R1/AUTO-12 baked into definitions), EXCESS 0.

Thm 6.2:
| binder | bin | citation |
|---|---|---|
| `c₅ c₆`, `0<c₅`, `0<c₆` | SOURCE | Thm 6.2 |
| `n : ℕ`, `2 ≤ n` | SOURCE | "for every n >= 2" |
| `C : ℝ`, `0 < C` | SOURCE | (6.18) "for all C > 0" |
| `w : Fin (2n) → Step`, `x y : MullinVertex (List.ofFn w)` (bound) | TYPING / RULED (R1 law `ustWalkLaw`) | R1 |
Counts: SOURCE 3, STANDING 0, TYPING 1, RULED 1 (R1, inside the definition of `ustWalkLaw`), EXCESS 0.

Constant dependence: constants are quantified before n and C; no dependence smuggled.

## 4. Inhabitation / consumption (transient probes, deleted)
`.lake/probes/AU-P11/A.lean` (compiled with `lake env lean`, no errors):
- `example : <independently retyped statement of 6.1> := DirectedUST.thm_6_1` and the same for 6.2: elaborate (exact-type identity).
- term-level uses: `obtain ⟨c,d,hc,hd,h⟩ := thm_6_1; exact ⟨_, h 2 le_rfl 1 one_pos⟩` and `thm_6_2 ... h 3 (by norm_num) 2 two_pos`: elaborate.
`.lake/probes/AU-P11/B.lean` (non-triviality of the events, axioms `propext, Classical.choice, Quot.sound`):
- `w4 = [e1,e2,n1,n2]` is a quadrant excursion of length 4 (`IsQuadrantExcursion w4`, proved), `#eval` of `MullinVertex.u` gives vertex ids [0,2,2,0,0], so u_0 != u_1; `sdp a b >= 1` for `a != b` (proved).
- `ne61`: at n=4, C=1/100 there is ω such that the 6.1 event holds (i=0, j=1, sdpE >= 1 >= threshold).
- `ne62`: at n=2, C=1/100 there is an excursion w of length 2*2 (so in the support of `ustWalkLaw 2`) and vertices x y with threshold <= sdpE x y.
So the events are not empty and the support of `ustWalkLaw` is nonempty; the statements are not vacuous. (Probability positivity not claimed; unnecessary for an upper bound.)

## 5. Seal and axioms
- `git diff 473c0c8 HEAD` on each frozen file: only `by sorry` -> `by exact DirectedUST.Internal.thm_6_1` (resp. `_6_2`) in the proof region; prefix/suffix unchanged (manifest prefix/suffix hashes unaffected; the theorem text is unchanged, ABI matches).
- `lake build DirectedUST.Frozen.Anchors.Thm_6_1 DirectedUST.Frozen.Anchors.Thm_6_2`: "Build completed successfully (19208 jobs)" (only longLine style warnings).
- `python3 -I tools/leanprobe.py axioms`: both `["propext","Classical.choice","Quot.sound"]`, `nonstandard: []`.

## 6. Provider sanity
- Providers `Internal/Anchors/Thm_6_{1,2}.lean`: statements byte-identical to the frozen ones; 6.1 = `sec6_tail_prefix` (c n^5 exp(-c' Ct^{3/4}), (6.16)) at Ct = C (log n)^2 plus `absorb_poly`; 6.2 = `ust_tail_poly` (n^10, conditioning on E_n and the reduction to i<=j via u_0 = u_{2n}) plus `absorb_poly`; matches AUTO-24 and the source proof (6.19)-(6.24) in structure. The helpers are unconditional existentials (`∃ c c'`), no hypothesis taken that the source proves.
- grep for `sorry|axiom|native_decide|maxHeartbeats` over `Internal/Section6`, the two providers, `Infrastructure/Walk/QuadrantCount*.lean`, `LimitTheory/{Absorb,Concentration}.lean`: no hits. Axiom closure of the final theorems is the standard three (no sorryAx), which covers the whole path.
- Imports: no `Internal.Anchors.*` module is imported from `Internal/Section6` or `Infrastructure`; frozen anchors imported there (Thm_1_7_1/2/4, Thm_1_8) are SEALED; manifest lists only thm_1_10, thm_1_12, thm_6_4 as DRAFT_SORRY, none imported.

## Findings
None blocking. NOTE: 6.1 as formalized quantifies over `n >= 2` for threshold `ofReal(...)` with `Real.log n > 0`, consistent with source.

## Verdicts
### thm_6_1
DECLARATION_FIDELITY: PASS
FIVE_BIN: SOURCE 3, STANDING 0, TYPING 1, RULED 0, EXCESS 0
INHABITATION: PASS (exact-type, concrete application, non-empty event)
SEAL: PASS (proof-body-only diff from 473c0c8)
AXIOMS: PASS (propext, Classical.choice, Quot.sound)
STATUS: PROVED

### thm_6_2
DECLARATION_FIDELITY: PASS
FIVE_BIN: SOURCE 3, STANDING 0, TYPING 1, RULED 1 (R1), EXCESS 0
INHABITATION: PASS (exact-type, concrete application, non-empty event and support)
SEAL: PASS (proof-body-only diff from 473c0c8)
AXIOMS: PASS (propext, Classical.choice, Quot.sound)
STATUS: PROVED
