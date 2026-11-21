# AU-P1: audit of sealed anchor `DirectedUST.lemma_7_3` (`thm.lemma_7_3.v1`)

Auditor: fresh Sonnet. Skill: lean-statement-audit (sealed theorem).

## 1. Pin
- Manifest `thm.lemma_7_3.v1`: state SEALED, path `DirectedUST/Frozen/Anchors/Lemma_7_3.lean`, export `DirectedUST.lemma_7_3`, kind theorem,
  implementation `DirectedUST.Internal.lemma_7_3` in `DirectedUST.Internal.Anchors.Lemma_7_3`, approval R4 (Ewain Gwynne, 2026-11-21).
- `python3 -I tools/leanprobe.py abi DirectedUST.Frozen.Anchors.Lemma_7_3 DirectedUST.lemma_7_3` -> abi_sha256
  `61209fe845dfa7ba940d44ba07a7e3f3a0aa7285852e36cd6357f41ceef27b8c` = manifest. MATCH.
- sha256 of Cond3.lean, GoodEvent.lean, KMTMoment.lean, IsCouplingSeq.lean equal the manifest `definition_closure` hashes; each file has a single
  commit (473c0c8, the M2 freeze), so the AU-M1-surface-{A,B,C} audits bind.

## 2. Source reconstruction (paper.txt:L4506-4660, Universality.tex (7.8)-(7.13), GHS20 lem-sg-map-event, AUTO-10, R4 Q3)
For every b0>0, b1, p>0 there is c0>0 (depending only on p,b0,b1) such that for any sequence of couplings (7.9) of Z|[0,n], Z~|[0,n], B|[0,n]
satisfying (7.8) (E exp(b0 max_j |.-B|) = O(n^b1) for both walks) and every c >= c0: P_n[E^n(c)] = 1 - O(n^-p).
E^n: (7.10) max_j |sqrt2 Z(j)-B(j)|, |Z~(j)-B(j)| <= (c/10) log n; (7.11) osc of B on [i-1,i] <= log n, i in [1,n];
(7.12)-(7.13) for 0<=i1<i2<=n with inf_{[i1,i2]}(L-L(i1)) >= -6c log n and |L(i2)-L(i1)| <= 6c log n (TeX has |.|; paper.txt transcript drops the bars),
#{j in [i1,i2]: inf_{[j-1,j]}(L-L(i1)) <= 7c log n} <= c^3 (log n)^3, same for R. Cells j>=1 only (AUTO-10). Strong form
(exists c0 before the couplings) is R4 Q3; dependence on b0,b1 is forced because (7.8) is a premise (S5-Q3).

## 3. Five-bin binder table
| Binder | Bin | Citation |
|---|---|---|
| b0 b1 : R | SOURCE (constants of (7.8)) | paper (7.8) |
| hb0 : 0 < b0 | SOURCE | Prop 7.2/(7.8) b0>0 |
| p : R, hp : 0 < p | SOURCE | Lemma 7.3 "for each p>0" |
| (outer) c0, 0<c0 | conclusion | Lemma 7.3 + R4 Q3 |
| Omega, MeasurableSpace instances | TYPING | coupling probability spaces |
| P, Z, S, L, R | TYPING | the couplings of (7.9) |
| IsCouplingSeq.prob | SOURCE | (7.9) probability spaces |
| IsCouplingSeq.hZ | SOURCE | Z simple walk on Z^2 |
| IsCouplingSeq.hS | SOURCE | Z~ pair of independent walks |
| IsCouplingSeq.hL, hR | SOURCE | B planar BM on [0,n] |
| IsCouplingSeq.hLR | SOURCE | independent coordinates of planar BM |
| KMTMoment (both conjuncts) | SOURCE | (7.8) / (7.9), both walks |
| c, hc : c0 <= c | RULED | R4 Q3 (strong form) |
Counts: SOURCE 11, STANDING 0, TYPING 3 groups, RULED 2, EXCESS 0. No EXCESS: no result, estimate, gate, witness or convenience premise.
Quantifier order: c0 depends only on (b0,b1,hb0,p,hp), before Omega,P,Z,S,L,R, c (enforced). Conclusion carrier: `(P n).real {not GoodEvent} =O[atTop] n^(-p)`,
literal O_n(n^-p) of the bad event. Condition (3) matches (7.12)-(7.13) with AUTO-10 (j>=1). KMTMoment/GoodEvent use b0, c/10, 6c, 7c, c^3 as in source.
GoodEvent conjuncts: (1) = (7.10) both walks, j <= n; (2) = (7.11) i in [1,n]; (3) Cond3 for L and R = (7.12)-(7.13). Correct.
Only note: Cond3 uses `1 <= j` in the filter (AUTO-10, documented); (7.10) j=0 is included (trivially true at 0).

## 4. Inhabitation / consumption (transient probe, deleted)
Probe `.lake/probes/AU-P1/X.lean` (imports the frozen export and `DirectedUST.Infrastructure.KMT.Planar`):
- `example : <independently reconstructed exact type> := DirectedUST.lemma_7_3 b0 b1 hb0 p hp` compiles.
- `obtain` from `DirectedUST.Infrastructure.KMT.exists_kmt_coupling` (b0,b1,Omega,P,Z,S,L,R,IsCouplingSeq,KMTMoment), then
  `h := (lemma_7_3 b0 b1 hb p hp).2` applied to hC hK at c = c0: compiles, no errors.
- `#print axioms exists_kmt_coupling` -> [propext, Classical.choice, Quot.sound]. So both premises are satisfiable by real objects, with no vacuity.
Output of `lake env lean .lake/probes/AU-P1/X.lean`: only the axiom line, no errors.

## 5. Seal
`git diff 9336a88 cb7c7c5 -- DirectedUST/Frozen/Anchors/Lemma_7_3.lean`: sole changes are `by sorry` -> `by exact DirectedUST.Internal.lemma_7_3 b0 b1 hb0 p hp`
and the added line `import DirectedUST.Internal.Anchors.Lemma_7_3` (private import in prefix, allowed). Statement bytes unchanged.
`lake build DirectedUST.Frozen.Anchors.Lemma_7_3`: Build completed successfully (6846 jobs).
`python3 -I tools/leanprobe.py axioms DirectedUST.Frozen.Anchors.Lemma_7_3 DirectedUST.lemma_7_3` ->
{"axioms": ["propext","Classical.choice","Quot.sound"], "nonstandard": []}.

## 6. Provider sanity
Files: Internal/Anchors/Lemma_7_3.lean (77), Lemma73/{Cond1 176, Cond2 139, Cond3 47, Extension 226}; no sorry/admit/axiom/native_decide/opaque/maxHeartbeats
(grep clean). Imports: only Frozen Probability/Walk/Brownian definitions (non-anchor), Infrastructure.Brownian.{Wiener,Cond3,Oscillation}; no Frozen.Anchors or other
Internal providers; no sorry in Infrastructure (grep) and axioms clean transitively. Assembly: c0 = max c3 (max 1 (10(b1+p)/b0)); the bad event is covered by
union of not Cond1, not Cond2, not Cond3 L, not Cond3 R (via `goodEvent_iff`); each bounded by C n^-p for n>=2 (Cond1 eventually), small n absorbed in the O-constant.
No source-proved hypothesis is assumed: `cond1_prob` (exp Chebyshev from KMTMoment), `cond2_prob` (Gaussian tail union), `cond3_prob` (bm_bad_cell) are proved theorems. The
only Prop packages used are the frozen `IsCouplingSeq`/`KMTMoment`, shown non-vacuous by exists_kmt_coupling.
Bridge `extB n B t (w,v) = B (min t n) w + wB (t-n) v`: `extB_of_le` (equal to B on [0,n]; wB_zero), `isBrownianReal_extB` (Gaussian process, covariance min s t checked
by cases s,t<=n, independence via indepFun_prod, continuity a.e.), so Brownian estimates for IsBrownianReal apply on P.prod wMeasure. Transfer
`measure_le_prod_preimage_fst`: P E <= (P.prod mu)(fst^-1 E) for arbitrary E via measurable superset and Fubini + Markov; correct without measurability. `cond3_congr`: Cond3 n c
depends only on values on [0,n] (integer points i1,i2<=n, cells j<=n). In `cond3_prob_on` direction: fst^-1{not Cond3 B} subset {not Cond3 extB}, using cond3_congr with b=extB, b'=B. Sound.

## Verdict
DECLARATION_FIDELITY: PASS
BINDER_TABLE: SOURCE 11, STANDING 0, TYPING 3, RULED 2, EXCESS 0
INHABITATION: PASS (exists_kmt_coupling gives IsCouplingSeq and KMTMoment; composition compiled)
SEAL: PASS (proof-body-only change from 9336a88; build OK)
AXIOMS: PASS (propext, Classical.choice, Quot.sound)
PROVIDER: PASS (no smuggling, no draft imports)
STATUS: PROVED

Findings: none blocking. Note only that paper.txt (7.12) transcript lost the absolute value bars; Universality.tex has |L(i2)-L(i1)|, which the frozen Cond3 matches.
