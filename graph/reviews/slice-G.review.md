# Slice G topology review (reviewer-G/sonnet)

Reviewer: `reviewer-G/sonnet`. Scope: slice G = `source/paper.txt:L4174-L4822` (Section 7: Prop 7.1 with proof and footnote 7, the three mated maps, Prop 7.2 with proof, Lemma 7.3, §7.3 proofs of Thms 1.10 and 1.12) plus the GHS20 secondary source (`planar-map-dist-final.tex` L840-945: Lemmas 2.2, 2.3 and the proof of 2.2; L1159-1171: Lemma 3.4). The 86 node records and 87 coverage items of the merged `DEPGRAPH.md` / `DEPGRAPH_COVERAGE.md` with `EXTRACTOR: extractor-G/sonnet` (checked identical to `graph/packets/slice-G.md`; every DEPS/ROUTES id resolves, every DEPS id has exactly one EDGE line and conversely).

Spans re-read: `source/paper.txt` L4174-L4822 in full; TeX `Universality.tex` (E^n, (7.10)-(7.13) with the absolute value in (7.12), Result A typo S5-T1, the formulas of §7.3); GHS20 L840-945 and L1155-1175; `review/source-audit/S5.md` in full (A, B.5-B.9, C: T1-T4, P4, P5, Q3-Q7, D); `ERRATA.md` (R1, R2, AUTO-4, AUTO-8, AUTO-9, AUTO-10, AUTO-11); `graph/EXTRACTION_SPEC.md`, `graph/anchor-table.md`, `graph/INVENTORY.md` (every slice-G row is mapped; no substantive claim or proof paragraph of L4174-L4822 is missing); the statements of `Prop_7_1.lean`, `Prop_7_2.lean`, `Lemma_7_3.lean`, `Thm_1_10.lean`, `Thm_1_12.lean` and of `IsCouplingSeq`, `KMTMoment`, `Cond3`, `GoodEvent`, `CompEvent`, `MatedVertex` (statement text only; the eight owned anchors copy the identity fields of the anchor table exactly, all other slice-G nodes have `FROZEN_*: -`); the merged records of the cross-slice nodes cited by slice G (`def:time-pair`, `def:time-pair#window-rule`, `lem:2.13`, `lem:2.12`, `lem:2.20`, `lem:2.3`, `def:boundary-sets`, `thm:6.1`, `thm:6.4`, `def:matedCond`, `def:MatedCRTVertex`, `def:IsTwoSidedPlanarBM`, `thm:1.10`, `thm:1.12`, `ext:stirling`, `ext:strong-markov-walk`, `def:uniformMeandricSystem`, `def:1.9`).

Tally: nodes 86 reviewed: PASS 58, FAIL 28 (fixes F1-F21, F23-F29; F22 is one new node, `prop:7.2#apply-lemma-7.3`, which brings the slice to 87 nodes); coverage items 87 reviewed: PASS 86, FAIL 1 (fix F30).

## 0. Rulings on the extractor's uncertainty list and on the earlier slice rulings

1. `def:fui-discrete-mated-map`, `def:infinite-meandric-system` with non-frozen IDs: ACCEPTED (spec section 8: other source definitions are ordinary `definition` nodes; the frozen `def:MatedVertex` is the vertex set only and `def:fui-discrete-mated-map` depends on it).
2. `CompEvent` not in the anchor table: ACCEPTED. It is an auxiliary frozen file, not a graph anchor (the spec fixes 54 graph anchors); I compared it with (7.8): all 1<=i<j<=n, both inequalities for both MS~ and G, with c^{-1}(log n)^{-3} and c(log n)^3, i.e. exactly the source display. The root `prop:7.2` correctly records (7.8) and the existential-over-couplings-then-p-then-c order of the frozen statement.
3. `IsCouplingSeq` requires independent Brownian coordinates: ACCEPTED. For a planar Brownian motion with identity covariance the coordinates are independent standard Brownian motions, so the frozen structure is the source's B, not a strengthening. The non-vacuity (existence of such a coupling) is `prop:7.2#coupling-glue`, which is correctly tagged SOURCE_GAP (gluing the two KMT couplings over a common B conditionally independently, and filling B in between integer times).
4. The "verbatim" claims (steps 2-4 of Prop 7.2, parts (3) of §7.3): REJECTED as modelled. Steps 2-3 and `eq:7.32`, `eq:7.33` depend on the step they copy but omit the premises the copied argument consumes directly (E^n, `prop:7.2#path-substitution`, the lattice remark `prop:7.2#1-consecutive`, the cardinality bound, the coupling-to-marginal transfer for Z~ and the -1 shift). The transfer in steps 2 and 3 is itself unwritten in the source (step 3 needs (7.16) re-derived from (7.19)); both must carry `SOURCE_GAP:`. I verified by hand that the re-derivations go through (for (7.19): inf over cells i1-1 and i2 bound the interval below, B(i1)-inf_{[i1-1,i1]}B <= log n by condition (2), and B(i2) <= inf_{[i2-1,i2]}B + log n <= B(i1) + log n; the lattice remark holds because between consecutive points of VL the walk can only cross the level by +-1 steps) but, as required, I do not add them to the graph. See F18-F20, F27, F28.
5. `prop:7.1#auto9-*` locating their proof in `review/source-audit/S5.md#S5-P4@L119`: ACCEPTED (the AUTO-9 route has no paper text; same treatment as the slice F ruling 4).
6. Window rule assumed without checking slice B: REJECTED. Slice B owns `def:time-pair#window-rule` (AUTO-4: red e_(a,b) in E_{0,n} iff 0<=a<b<=n, black iff 0<a<b<=n). Ruling (b) is applied to every node that moves between a dart of E_{0,infty} (or a time pair) and membership in E_{0,n}: `case-red`, `case-blue`, `case-green`, `eq:7.27#shift-u0-u1` (F5-F7, F25). `geodesic-time-pairs` and `result-B` stay on `def:time-pair`/`lem:2.13` (finite map m_{0,n} with its own time pairs; t_{0,n} is an initial segment of t_{0,infty}), and `result-A` needs `def:time-pair` for the head/tail identification (F10).
7. E^n degrees counted in t_{0,n} versus t_{0,infty} (the weaker event): MOOT, but the node text is wrong. The AUTO-9 decomposition counts Delta_s and Delta_j for s<j<=tau with tau the exit time, which is not truncated at n (S5-P4: "This also proves the t_{0,infty} version"), so `route-auto9` proves exactly the source event (7.2) and both routes under `prop:7.1#degree-bound` have the same conclusion. Even if only the truncated event were available it would suffice for Results A and B as used: they only use the triangles Delta_{N_l} with N_l in [b_j,a_{j+1}] within [1,n], and a prefix of the increasing enumeration N_1<N_2<... keeps consecutive indices consecutive (S5 B.5.3). F8, F9 remove the parenthesis and the misleading note.
8. Off-by-one in `lem:7.3#cond3-reduction`: SETTLED against the frozen `Cond3`, which counts j in [i1,i2] with j>=1, hence the cell j=i1 when i1>=1 and no extra cell when i1=0. Lemma 2.3 counts j' in (0,i2-i1], i.e. j>i1. The literal frozen bound c^3(log n)^3 is obtained by using s=(c^3(log n)^3-1)/r^2 = c log n/36 - 1/r^2 (r=6c log n, c=7/6 in Lemma 2.3) instead of c log n/36; the failure probability stays a_0 e^{a_1} n^{-a_1 c/36}, and s>0 for c>=2, n>=2. No change of statement and no new constant. The extractor's wording left `lem:7.3#cond3-count` using the unrepaired s, which gives c^3(log n)^3 + 1. F14, F15.
9. Descriptive locator anchors: ACCEPTED (line ranges are exact; spot-checked 45 locators against `paper.txt`).

Earlier slice rulings: (a) no slice-G node consumes Lemma 3.2 or Prop 3.5's cut vertices: not applicable. (b) applied, see 6. (c) not applicable: the consumers of Thm 6.1 / 6.4 in slice G (`eq:7.22`, `eq:7.27`, `eq:7.32`, `eq:7.33`) use only the distance bounds (6.1), (6.26), none of which involves the Busemann function; the AUTO-8 premise belongs to the proofs inside slice F, so no `thm:1.5` edge or AUTO-8 premise is needed here (adding one would be an unnecessary dependency).

Other findings. AUTO-9: the route is a legitimate OR beside [GHS20, Lemma 3.4]; the route-ghs20 side honestly records the footnote-7 gap (S5-P4 counterexample: t_{0,1} for the walk E, W is not a submap of the bi-infinite triangulation). AUTO-10: `def:Cond3`, `def:GoodEvent` and all uses are consistent with the frozen files (j>=1; in step (1) i1>=1, so the cell j=i1 is counted and is exactly why F15 is needed). AUTO-11 and the R2 1-D reduction of (7.9): topologically `ext:kmt` stays the paper's cited multidimensional leaf (spec section 3, AUTO-11 is Lean status), the rotation/independence reduction (S5-Q4) is a NOTE at `ext:kmt` / `prop:7.2#kmt-application`; what the topology needs is that the hypotheses of the cited theorem are recorded and discharged (F1, F2). Roots: `prop:7.1`, `prop:7.2`, `lem:7.3` statement fields compare equal to the frozen statements apart from F12, F16, F23; `thm:1.10#proof` and `thm:1.12#proof` match the frozen statements (strict versus non-strict: the frozen failure event is contained in the failure events proved at (7.31)/(7.24), and the lower bound is existential, correctly obtained as the complement of "all sdp < threshold").

Each `### Fn` block below replaces exactly the listed fields; where DEPS is changed the block lists the complete new DEPS and the complete set of EDGE lines (replacing all existing EDGE lines of the node).

## 1. Node verdicts

FAIL ext:kmt: SOURCE_HYPOTHESES is 'none' although [Zai98, Thm 1.3] is conditional (i.i.d., mean 0, identity covariance, finite exponential moment); the premises are hidden inside SOURCE_CONCLUSION ('as needed') so no application can discharge them (Fix F1)
PASS ext:ghs20-degree
PASS ext:dyck-arc-bijection
PASS ext:brownian-strong-markov
PASS ext:gaussian-tail
PASS def:MatedVertex
PASS def:fui-discrete-mated-map
FAIL eq:7.4: the converse direction (inequality => shared red edge), which eq:7.6 uses, is asserted by 'it follows' only; NOTE must carry the SOURCE_GAP tag (Fix F3)
FAIL eq:7.5: direct DEPS missing: the proof is 'similarly' but consumes lem:2.3 (right/upper-right boundary count) and the Mullin procedure directly; it cannot lean on eq:7.4 alone (Fix F4)
PASS eq:7.6#green-edge
PASS eq:7.6
PASS eq:7.6#window-determined
PASS eq:7.7
PASS def:infinite-meandric-system
PASS claim:7.2#arc-dyck-bijection
FAIL prop:7.1#case-red: ruling (b): membership of the dart with time pair (b-1,b) in E_{0,n} is the AUTO-4 window rule; edge to def:time-pair#window-rule missing (Fix F5)
FAIL prop:7.1#case-blue: ruling (b): black dart (a,b), 1<=a<b<=n in E_{0,n} needs def:time-pair#window-rule (black: c<a) (Fix F6)
FAIL prop:7.1#case-green: ruling (b): red dart (b-1,b) in E_{0,n} needs def:time-pair#window-rule (Fix F7)
PASS prop:7.1#edge-projection
PASS prop:7.1#first-inequality
PASS prop:7.1#ghs20-transfer
PASS prop:7.1#auto9-creation-decomposition
PASS prop:7.1#auto9-geometric
FAIL prop:7.1#auto9-union: NOTE misdescribes the result as a t_{0,n}-degree version; the stated conclusion (t_{0,infty}) is the right one (Fix F9)
PASS prop:7.1#route-ghs20
FAIL prop:7.1#route-auto9: conclusion carries the parenthesis '(counted among Delta_j, j<=n)', which is not what the route proves: the decomposition counts Delta_j for s<j<=tau with tau unrestricted, so the route proves exactly the event (7.2) in t_{0,infty}; as written the route does not establish the conclusion of prop:7.1#degree-bound (Fix F8)
PASS prop:7.1#degree-bound
PASS prop:7.1#geodesic-time-pairs
PASS prop:7.1#neighbouring-triangles
FAIL prop:7.1#result-A: direct DEP on def:time-pair missing: u_{b_j}=u_{a_{j+1}} is the head of the j-th edge equals the tail of the (j+1)-st, i.e. 'e_(a,b) points from u_a to u_b' (Fix F10)
PASS prop:7.1#result-B
FAIL prop:7.1#constant-choice: c_7=2C takes C from prop:7.1#degree-bound; DEPS is '-' (Fix F11)
PASS prop:7.1#second-inequality
FAIL prop:7.1: the frozen statement is about the walk-defined DM on MatedVertex; the proof is about the dual map t*_{0,n}; the bridge eq:7.6 is not a dependency (S5-Q5), and def:walkLaw (the law) is absent (Fix F12)
PASS def:IsCouplingSeq
PASS def:KMTMoment
PASS def:Cond3
PASS def:GoodEvent
FAIL prop:7.2#kmt-application: discharges only 'mean zero, identity covariance'; the finite-exponential-moment premise of ext:kmt (here: bounded steps) is not recorded; the R2 1-D reduction must stay a NOTE (Lean status), not a topology change (Fix F2)
PASS prop:7.2#coupling-glue
PASS prop:7.2#coupling-existence
PASS prop:7.2#path-substitution
PASS prop:7.2#1-band
PASS prop:7.2#1-VL-cardinality
FAIL prop:7.2#1-consecutive: direct DEP is wrong: the ordering/definition of VL (7.15) comes from prop:7.2#1-band, not from the cardinality bound (Fix F17)
PASS prop:7.2#step1-ms-to-dm
FAIL prop:7.2#step2-dm-to-ms: 'verbatim' step modelled only through step1; the premises it consumes directly (E^n, path-substitution, lattice remark/1-consecutive, (7.7) on L~) are missing; the transfer is a SOURCE_GAP (Fix F18)
FAIL prop:7.2#step3-g-to-dm: 'verbatim' step: missing direct DEPS (E^n, path-substitution, VL cardinality, lattice remark, (7.6)); re-derivation of (7.16) from (7.19) is unwritten, NOTE must carry SOURCE_GAP (Fix F19)
FAIL prop:7.2#step4-dm-to-g: missing prop:7.2#path-substitution (the edgewise-to-SDP passage, including the trivial i2=i1+1 case, is used at the end) (Fix F20)
FAIL prop:7.2#deterministic-comparison: SOURCE_HYPOTHESES adds the proof ingredient 'C0=C0(p) from Lemma 7.3' (the comparison is deterministic and holds for every C0>=1, S5 B.6) (Fix F21)
FAIL prop:7.2: Lemma 7.3 is cited as a dependency but its premises (IsCouplingSeq, KMTMoment for the constructed coupling) and the witness choice C0=max(c0,1), c_8=C0^3 have no application node; the third map G_{0,n} (def:matedCond, def:MatedCRTVertex) is missing from the statement-level DEPS (Fix F23)
PASS lem:7.3#ghs20-reading
PASS lem:7.3#cond1-kmt
FAIL lem:7.3#cond2-oscillation: DEPS omits def:IsCouplingSeq although the node uses its hL, hR, hLR (B planar BM with independent coordinates; SOURCE_HYPOTHESES names them) (Fix F13)
PASS lem:7.3#bad-cell-counting
PASS lem:7.3#bad-cell-trial
PASS lem:7.3#bad-cell-tail
PASS lem:7.3#bm-bad-cell
FAIL lem:7.3#cond3-reduction: unresolved off-by-one: the repaired parameter s=(C0^3(log n)^3-1)/r^2 must be stated here (literal def:Cond3 counts the cell j=i1 when i1>=1); also B'=B(i1+.)-B(i1) exists only on [0,n-i1] (Fix F14)
FAIL lem:7.3#cond3-count: uses s=C0 log n/36, which yields a count of at most C0^3(log n)^3 + 1 for i1>=1 (the extra cell j=i1), i.e. does not give the frozen Cond3 bound; s must be C0 log n/36 - 1/r^2 (Fix F15)
PASS lem:7.3#union-assembly
FAIL lem:7.3: quantifier order not explicit: frozen order is b0,b1,p, then c0(p,b0,b1), then every coupling sequence and every c>=c0 (Fix F16)
PASS thm:1.12#window-law
FAIL thm:1.12#marginal-transfer: covers only Z and B; Z~ (needed by eq:7.32/7.33) is absent, and the identification of B|[0,n] with the restriction of the two-sided planar BM of Thm 1.12 (def:IsTwoSidedPlanarBM) is not a dependency (Fix F24)
PASS eq:7.22
PASS eq:7.23
PASS eq:7.24
PASS eq:7.25#uniform-in-block-length
PASS eq:7.25
PASS eq:7.26
PASS thm:1.12#upper-bound
FAIL eq:7.27#shift-u0-u1: ruling (b): u_0->u_1 being a dart of E_{0,n} (time pair (0,1)) is the AUTO-4 window rule; edge to def:time-pair#window-rule missing (Fix F25)
PASS eq:7.27
PASS eq:7.28
PASS eq:7.29
PASS eq:7.30
PASS eq:7.31
FAIL thm:1.12#lower-bound: consumes eq:7.26 for general endpoints a<=b in a block (the printed (7.26) is for i+1,j only); the extension must be tagged SOURCE_GAP (Fix F26)
FAIL thm:1.12#proof: unnecessary DEP on def:fui-mullin-triangulation (u_n, lambda_n enter only through eq:7.22 and the Prop 7.1 nodes) (Fix F29)
PASS thm:1.10#ims-window-law
FAIL eq:7.32: 'verbatim' step: the coupling-to-marginal transfer for Z|[0,2n], Z~|[0,2n] (thm:1.12#marginal-transfer) is missing (Fix F27)
FAIL eq:7.33: 'verbatim' step: missing thm:1.12#marginal-transfer and the -1 shift eq:7.27#shift-u0-u1 (Thm 6.4(2) is about u_0, the maximum in (7.27) over i>=1) (Fix F28)
PASS thm:1.10#dyck-conditioning
PASS thm:1.10#dyck-probability
PASS thm:1.10#conditional-transfer
PASS thm:1.10#proof

## 2. Coverage verdicts

PASS inv:heading:L4174
PASS inv:cite:L4177:GHS20
PASS inv:cite:L4177:KMT76
PASS inv:heading:L4187
PASS inv:proposition:7.1
PASS inv:figure:26
PASS inv:cite:L4254:GHS20
PASS inv:proof:L4260
PASS inv:eq:7.2
PASS inv:cite:L4290:GHS20
PASS inv:cite:L4296:GHS20
PASS inv:cite:L4299:GHS20
PASS inv:cite:L4300:GHS20
PASS inv:cite:L4301:GHS20
PASS inv:cite:L4302:GHS20
PASS inv:cite:L4305:GHS20
PASS inv:figure:27
PASS inv:eq:7.3
PASS inv:heading:L4390
PASS inv:cite:L4393:KMT76
PASS inv:eq:7.4
PASS inv:eq:7.5
PASS inv:eq:7.6
PASS inv:cite:L4440:KMT76
PASS inv:eq:7.7
PASS inv:figure:28
PASS inv:proposition:7.2
PASS inv:cite:L4524:GHS20
PASS inv:cite:L4526:GHS20
FAIL inv:proof:L4528: the new application node prop:7.2#apply-lemma-7.3 (Lemma 7.3 applied to the coupling, choice C0=C0(p)) must be mapped here (Fix F30)
PASS inv:cite:L4531:KMT76
PASS inv:eq:7.9
PASS inv:eq:7.10
PASS inv:eq:7.11
PASS inv:eq:7.12
PASS inv:eq:7.13
PASS inv:cite:L4575:GHS20
PASS inv:cite:L4576:GHS20
PASS inv:cite:L4577:GHS20
PASS inv:lemma:7.3
PASS inv:cite:L4579:GHS20
PASS inv:figure:29
PASS inv:eq:7.14
PASS inv:eq:7.15
PASS inv:eq:7.16
PASS inv:eq:7.17
PASS inv:eq:7.18
PASS inv:eq:7.19
PASS inv:eq:7.20
PASS inv:eq:7.21
PASS inv:heading:L4693
PASS inv:proof:L4697
PASS inv:eq:7.22
PASS inv:eq:7.24
PASS inv:eq:7.25
PASS inv:eq:7.26
PASS inv:eq:7.27
PASS inv:eq:7.28
PASS inv:eq:7.29
PASS inv:eq:7.30
PASS inv:eq:7.31
PASS inv:eq:7.32
PASS inv:eq:7.33
PASS inv:L4181:setting
PASS inv:L4205:fui-discrete-mated-map
PASS inv:L4247:eq-7.1
PASS inv:L4295:footnote-7
PASS inv:L4332:result-A
PASS inv:L4338:result-B
PASS inv:L4381:conclusion-7.1
PASS inv:L4428:window-determined
PASS inv:L4433:dyck-standard-fact
PASS inv:L4445:infinite-meandric-system
PASS inv:L4492:three-maps
PASS inv:L4516:eq-7.8
PASS inv:L4545:event-E-n
PASS inv:L4584:step-1
PASS inv:L4642:step-2
PASS inv:L4651:step-3
PASS inv:L4666:step-4
PASS inv:L4717:eq-7.23
PASS inv:L4723:g-window-law
PASS inv:L4805:dyck-conditioning
PASS inv:ghs20:lem-sg-map-event
PASS inv:ghs20:proof-lem-sg-map-event
PASS inv:ghs20:lem-bm-bad-cell
PASS inv:ghs20:lem-8-deg

## 3. Fixes

### F1 ext:kmt

```
SOURCE_HYPOTHESES: X_1,X_2,... i.i.d. R^d-valued with mean zero, identity covariance matrix and a finite exponential moment (E exp(a abs(X_1)) < infinity for some a>0)
SOURCE_CONCLUSION: there are positive constants b0,b1 depending only on the law of X_1 and, for every n, a coupling of the walk (X_1+...+X_j)_{j<=n} with a standard d-dimensional Brownian motion B such that E[exp(b0 max_{j in [0,n]} abs(S(j)-B(j)))] = O(n^{b1}) (multidimensional strong coupling, [Zai98, Theorem 1.3], the higher-dimensional analogue of [KMT76])
```

### F2 prop:7.2#kmt-application

```
SOURCE_HYPOTHESES: sqrt2 Z and Z~ have i.i.d. increments of mean zero, identity covariance matrix and finite exponential moment (the increments are bounded: sqrt2 Z has steps (+-sqrt2,0),(0,+-sqrt2), Z~ has steps (+-1,+-1))
NOTE: Premises of ext:kmt discharged in one clause in the source ('Clearly sqrt2 Z and Z~ both have i.i.d. increments of mean zero and identity covariance matrix'); the exponential-moment premise is unstated in the source and holds because the steps are bounded (read, not a SOURCE_GAP). R2 (Lean status only, AUTO-11): S5-Q4 shows one 1-D KMT for +-1 walks suffices: (A,D)=(L+R,L-R) is a rotation of sqrt2 Z with A,D independent simple +-1 walks, Z~ is two independent 1-D walks, B=Rot^{-1}(beta1,beta2); the topology keeps the paper's multidimensional leaf ext:kmt.
```

### F3 eq:7.4

```
NOTE: SOURCE_GAP: Paper: only 'it follows' (L4404-4406). The direction 'shared red edge => L(i-1)=L(j)<min' is derived from Lemma 2.3 (counts of the left boundary); the converse 'inequality => Delta_i and Delta_j share a red edge', which eq:7.6 (an iff) and the frozen walk-defined DM_{0,n} need, is asserted but not argued. S5 B.5 item 2 verified (7.6) = dual of t_{0,n} for all 87,381 walks n<=8 numerically.
```

### F4 eq:7.5

```
DEPS: eq:7.4, lem:2.3, def:fui-mullin-triangulation, def:mullin-terminology
EDGE: eq:7.4 | source/paper.txt#eq7.5@L4412-L4413 | 'Similarly': same argument with the colours swapped
EDGE: lem:2.3 | source/paper.txt#eq7.5@L4412-L4416 | right-boundary count R(k)-min R of the upper-right arc, used as in (7.4)
EDGE: def:fui-mullin-triangulation | source/paper.txt#eq7.5@L4412-L4415 | blue edge added at step i (Z(i)-Z(i-1)=(0,1)) and removed at step j ((0,-1))
EDGE: def:mullin-terminology | source/paper.txt#eq7.5@L4412-L4413 | boundary arcs of t_{0,k}
```

### F5 prop:7.1#case-red

```
DEPS: def:time-pair, def:time-pair#window-rule, def:fui-discrete-mated-map, def:fui-mullin-triangulation
EDGE: def:time-pair | source/paper.txt#prop7.1-proof@L4267-L4270 | red dart has time pair (b-1,b)
EDGE: def:time-pair#window-rule | source/paper.txt#prop7.1-proof@L4268-L4270 | AUTO-4: the dart with time pair (b-1,b), 0<=b-1<b<=n, belongs to E_{0,n}
EDGE: def:fui-discrete-mated-map | source/paper.txt#prop7.1-proof@L4261-L4264 | e* crosses a red edge shared by Delta_a and Delta_b
EDGE: def:fui-mullin-triangulation | source/paper.txt#prop7.1-proof@L4267-L4268 | identification of the red vertices u_j of t_{0,infty}
```

### F6 prop:7.1#case-blue

```
DEPS: def:time-pair, def:time-pair#window-rule, def:fui-discrete-mated-map
EDGE: def:time-pair | source/paper.txt#prop7.1-proof@L4272-L4275 | black dart with time pair (a,b) crossing the blue edge shared by Delta_a and Delta_b, pointing from u_a to u_b
EDGE: def:time-pair#window-rule | source/paper.txt#prop7.1-proof@L4273-L4275 | AUTO-4: black dart with 1<=a<b<=n (black: c<a) belongs to E_{0,n}
EDGE: def:fui-discrete-mated-map | source/paper.txt#prop7.1-proof@L4261-L4264 | e* crosses the blue edge shared by Delta_a and Delta_b
```

### F7 prop:7.1#case-green

```
DEPS: eq:7.6#green-edge, def:time-pair, def:time-pair#window-rule
EDGE: eq:7.6#green-edge | source/paper.txt#prop7.1-proof@L4277-L4277 | green edge shared by Delta_a and Delta_b means b=a+1
EDGE: def:time-pair | source/paper.txt#prop7.1-proof@L4277-L4280 | red dart with time pair (b-1,b)
EDGE: def:time-pair#window-rule | source/paper.txt#prop7.1-proof@L4278-L4280 | AUTO-4: the red dart with time pair (b-1,b), b<=n, belongs to E_{0,n}
```

### F8 prop:7.1#route-auto9

```
SOURCE_CONCLUSION: for every p>=0 there is C=C(p) with P[every red vertex in t_{0,n} lies on at most C log n triangles of t_{0,infty}] = 1-O_n(n^{-p}), i.e. the event E^n of (7.2) (the decomposition counts Delta_s and Delta_j, s<j<=tau, with tau the exit time not truncated at n, so the full t_{0,infty} degree is bounded)
NOTE: Adopted re-route AUTO-9: avoids [GHS20, Lemma 3.4], [Che17, Lemma 6] and the bi-infinite Mullin procedure; same conclusion as prop:7.1#route-ghs20 and as prop:7.1#degree-bound.
```

### F9 prop:7.1#auto9-union

```
NOTE: AUTO-9 route; witness choice C=C(p) (constant before n): k=(C log n-2)/2 and C large so that (n+1)(3/4)^k=O(n^{-p}). The count 2V+2 of prop:7.1#auto9-creation-decomposition is for triangles of t_{0,infty}, so this is the source event (7.2), not a weaker t_{0,n}-degree event.
```

### F10 prop:7.1#result-A

```
DEPS: prop:7.1#neighbouring-triangles, prop:7.1#degree-bound, prop:7.1#geodesic-time-pairs, def:time-pair
EDGE: prop:7.1#neighbouring-triangles | source/paper.txt#prop7.1-resultA@L4359-L4361 | consecutive triangles at u_{b_j} are linked by directed dual edges
EDGE: prop:7.1#degree-bound | source/paper.txt#prop7.1-resultA@L4345-L4345 | m(j)<=C log n by the definition of E^n
EDGE: prop:7.1#geodesic-time-pairs | source/paper.txt#prop7.1-resultA@L4361-L4364 | b_j<=a_{j+1} from (7.3)
EDGE: def:time-pair | source/paper.txt#prop7.1-resultA@L4343-L4345 | the j-th edge points from u_{a_j} to u_{b_j} and the (j+1)-st from u_{a_{j+1}}: head of one = tail of the next, so u_{b_j}=u_{a_{j+1}}
```

### F11 prop:7.1#constant-choice

```
DEPS: prop:7.1#degree-bound
EDGE: prop:7.1#degree-bound | source/paper.txt#prop7.1-concl@L4386-L4388 | C=C(p) from the degree bound; c_7=2C
```

### F12 prop:7.1

```
DEPS: prop:7.1#first-inequality, prop:7.1#second-inequality, prop:7.1#degree-bound, def:fui-discrete-mated-map, eq:7.6, def:MullinVertex, def:sdpE, def:walkLaw
EDGE: prop:7.1#first-inequality | source/paper.txt#prop7.1-proof@L4260-L4285 | first inequality, almost surely
EDGE: prop:7.1#second-inequality | source/paper.txt#prop7.1-proof@L4286-L4388 | second inequality on E^n
EDGE: prop:7.1#degree-bound | source/paper.txt#prop7.1-proof@L4286-L4292 | P[E^n]=1-O_n(n^{-p})
EDGE: def:fui-discrete-mated-map | source/paper.txt#prop7.1@L4219-L4234 | the directed induced discrete mated map t*_{0,n}
EDGE: eq:7.6 | source/paper.txt#prop7.1@L4242-L4248 | identification of the dual-map edges used in the proof with the walk-defined adjacency (7.6) of the frozen DM_{0,n} on MatedVertex (S5-Q5)
EDGE: def:MullinVertex | source/paper.txt#prop7.1@L4235-L4237 | u_i: red vertices of t_{0,n} and m_{0,n}
EDGE: def:sdpE | source/paper.txt#prop7.1@L4242-L4248 | SDP in the directed maps
EDGE: def:walkLaw | source/paper.txt#prop7.1@L4242-L4244 | the probability is the law of the one-sided walk Z
```

### F13 lem:7.3#cond2-oscillation

```
DEPS: ext:gaussian-tail, def:IsCouplingSeq
EDGE: ext:gaussian-tail | source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-sg-map-event@L909-L910 | Gaussian tail bound and reflection principle for the oscillation over a unit interval
EDGE: def:IsCouplingSeq | source/paper.txt#eq7.11@L4557-L4558 | B|[0,n] is a planar Brownian motion with independent Brownian coordinates (hL, hR, hLR), so each coordinate is a standard linear Brownian motion on [0,n]
```

### F14 lem:7.3#cond3-reduction

```
SOURCE_CONCLUSION: for the pair (i1,i2) put B'(t)=B(i1+t)-B(i1), a standard Brownian motion independent of the past (extended beyond time n-i1 by an independent Brownian motion; only B' on [0,i2-i1] matters); the event {inf_{t in [i1,i2]}(B(t)-B(i1))>=-6C0 log n} is contained (up to a null set) in {T_r>=i2-i1} with r=6C0 log n; the cells j with i1<j<=i2 and inf_{[j-1,j]}(B-B(i1))<=7C0 log n are the cells j'=j-i1 in (0,T_r] counted by lem:7.3#bm-bad-cell with c=7/6, and the cell j=i1 (counted by def:Cond3 when i1>=1, absent when i1=0 by AUTO-10) is added separately; hence condition (3) fails for (i1,i2) only if the number of cells j' in (0,T_r] exceeds s r^2 with s=(C0^3(log n)^3-1)/r^2=C0 log n/36-1/r^2, which makes the total count including the cell j=i1 at most C0^3(log n)^3, the literal bound of def:Cond3
NOTE: SOURCE_GAP: S5-T3(i): off-by-one SETTLED (reviewer ruling 8): the repair is the parameter s above (no change of statement, no new constant; s>0 for C0>=2, n>=2). GHS20's own count (iii) has the same defect (j=i1 counted, Lemma 2.3 covers j>i1). Also {inf_{[i1,i2]}(B-B(i1))>=-r} versus {T_r>=i2-i1} differ on a null set (S5 B.7); r=6C0 log n>=1 needs n>=2, C0>=1. AUTO-10: cells j<1 are not counted.
```

### F15 lem:7.3#cond3-count

```
SOURCE_QUANTIFIERS: C0>=2 large; r=6C0 log n, c=7/6, s=C0 log n/36-1/r^2
SOURCE_CONCLUSION: applying lem:7.3#bm-bad-cell with r=6C0 log n, c=7/6, s=C0 log n/36-1/r^2 (for each pair (i1,i2), each coordinate) and adding the cell j=i1 by lem:7.3#cond3-reduction, P[Cond3 fails for (i1,i2)]<=a_0 e^{a_1} n^{-a_1 C0/36}; a union bound over at most n^2 pairs and two coordinates gives P[Cond3(L) or Cond3(R) fails]=O_n(n^{-p}) once C0 is large
NOTE: GHS20 item (iii); witness/parameter choice: r, c, s and 'C1 sufficiently large'. The correction -1/r^2 in s (reviewer ruling 8) is what makes the count at most C0^3(log n)^3 for the frozen Cond3 (j=i1 counted when i1>=1). Constants a_0,a_1 depend only on c=7/6 (universal), so C0 depends only on p. The pair bound is uniform in (i1,i2). For every c>=c0 (frozen statement) the same bound holds with c in place of C0.
```

### F16 lem:7.3

```
SOURCE_QUANTIFIERS: b_0>0, b_1 and p>0; there exists C0=c_0(p,b_0,b_1)>0 chosen before the coupling and n; then for every coupling sequence with IsCouplingSeq and KMTMoment (b_0,b_1) and every C0'>=C0; as n->infty
CONSTANT_SCOPE: C0 depends only on p, b_0, b_1 (not on n and not on the coupling beyond (b_0,b_1))
```

### F17 prop:7.2#1-consecutive

```
DEPS: eq:7.6, prop:7.2#1-band
EDGE: eq:7.6 | source/paper.txt#prop7.2-proof1@L4635-L4635 | edge criterion of the discrete mated map (7.6)
EDGE: prop:7.2#1-band | source/paper.txt#prop7.2-proof1@L4626-L4632 | definition (7.15) and ordering of VL, i1,i2 in VL, VL subset [i1,i2]
```

### F18 prop:7.2#step2-dm-to-ms

```
DEPS: prop:7.2#step1-ms-to-dm, prop:7.2#1-band, prop:7.2#1-consecutive, prop:7.2#path-substitution, def:GoodEvent, def:infinite-meandric-system, eq:7.7, eq:7.6
EDGE: prop:7.2#step1-ms-to-dm | source/paper.txt#prop7.2-proof2@L4642-L4645 | 'verbatim argument in (1)' after swapping sqrt2 Z <-> Z~ and (t*,E*) <-> (MS~,E~MS)
EDGE: prop:7.2#1-band | source/paper.txt#prop7.2-proof2@L4642-L4645 | the band estimates (7.16)-(7.17) and i1,i2 in VL, now with VL defined from L~ and the edge hypothesis given by (7.6) for sqrt2 L
EDGE: prop:7.2#1-consecutive | source/paper.txt#prop7.2-proof2@L4642-L4645 | lattice remark (L~ has +-1 steps) giving the equality needed for (7.7) between consecutive points of VL
EDGE: prop:7.2#path-substitution | source/paper.txt#prop7.2-proof2@L4642-L4649 | edgewise paths to the SDP inequality; both maps contain the edge i->i+1
EDGE: def:GoodEvent | source/paper.txt#prop7.2-proof2@L4642-L4645 | conditions (1)-(3) of E^n, in particular the cardinality bound by condition (3)
EDGE: def:infinite-meandric-system | source/paper.txt#prop7.2-proof2@L4642-L4645 | the maps MS~_{0,n}
EDGE: eq:7.7 | source/paper.txt#prop7.2-proof2@L4644-L4647 | edge criterion of MS~ used in place of (7.6)
EDGE: eq:7.6 | source/paper.txt#prop7.2-proof2@L4644-L4645 | hypothesis edge i1*->i2* expressed by (7.6)
NOTE: SOURCE_GAP: 'verbatim' transfer of step (1) with the roles of the two coupled walks exchanged (Z~ now supplies VL and the lattice, sqrt2 Z supplies the hypothesis edge): the source gives no argument; S5 B.6 'Steps (2)-(4) symmetric' checks it. Both directions use the lattice remark of prop:7.2#1-consecutive (lattice Z for Z~, sqrt2 Z for the walk scaled by sqrt2).
```

### F19 prop:7.2#step3-g-to-dm

```
DEPS: def:matedCond, def:MatedCRTVertex, prop:7.2#step1-ms-to-dm, prop:7.2#1-band, prop:7.2#1-VL-cardinality, prop:7.2#1-consecutive, prop:7.2#path-substitution, def:GoodEvent, eq:7.6
EDGE: def:matedCond | source/paper.txt#prop7.2-proof3@L4656-L4659 | edge condition (1.11) of the mated-CRT map yields (7.19)
EDGE: def:MatedCRTVertex | source/paper.txt#prop7.2-proof3@L4651-L4653 | vertex set of G_{0,n}
EDGE: prop:7.2#step1-ms-to-dm | source/paper.txt#prop7.2-proof3@L4663-L4664 | 'the remaining proof of (1) after (7.14)'
EDGE: prop:7.2#1-band | source/paper.txt#prop7.2-proof3@L4663-L4664 | (7.15)-(7.17) with (7.19) replacing (7.14)
EDGE: prop:7.2#1-VL-cardinality | source/paper.txt#prop7.2-proof3@L4663-L4664 | cardinality of VL by condition (3)
EDGE: prop:7.2#1-consecutive | source/paper.txt#prop7.2-proof3@L4663-L4664 | consecutive points of VL are joined in t* (lattice remark)
EDGE: prop:7.2#path-substitution | source/paper.txt#prop7.2-proof3@L4651-L4653 | edgewise to SDP; the case i1=i2-1 is trivial because (7.19) always holds
EDGE: def:GoodEvent | source/paper.txt#prop7.2-proof3@L4663-L4664 | conditions (1)-(3) of E^n
EDGE: eq:7.6 | source/paper.txt#prop7.2-proof3@L4663-L4664 | the edge k1*->k2* of t*_{0,n}
NOTE: SOURCE_GAP: (7.16) (inf_{[i1,i2]}(B-B(i1))>=-3C0 log n and B(i2)-B(i1)<=3C0 log n) and 'i1,i2 in VL' must be re-derived from (7.19) instead of (7.14); the source only says the proof 'works verbatim'. (S5 B.6 checks consistency.)
```

### F20 prop:7.2#step4-dm-to-g

```
DEPS: eq:7.6, def:matedCond, def:GoodEvent, prop:7.2#1-band, prop:7.2#path-substitution
EDGE: eq:7.6 | source/paper.txt#prop7.2-proof4@L4675-L4678 | edge hypothesis translates to (7.20)
EDGE: def:matedCond | source/paper.txt#prop7.2-proof4@L4689-L4691 | consecutive points of VL are adjacent in G_{0,n} by (1.11)
EDGE: def:GoodEvent | source/paper.txt#prop7.2-proof4@L4686-L4688 | conditions (1),(2),(3) of E^n
EDGE: prop:7.2#1-band | source/paper.txt#prop7.2-proof4@L4686-L4687 | (7.16) obtained as in step (1)
EDGE: prop:7.2#path-substitution | source/paper.txt#prop7.2-proof4@L4666-L4671 | edgewise to SDP; the case i1=i2-1 is trivial because E^G_{0,n} contains i->i+1
```

### F21 prop:7.2#deterministic-comparison

```
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map); E^n(C0) holds for a constant C0>=1 (and n>=2)
NOTE: Witness choice c_8:=C0^3 (parameter before n). The comparison is deterministic on E^n(C0) for every C0>=1 (S5 B.6); the choice C0=C0(p) is made at prop:7.2#apply-lemma-7.3.
```

### F22 new prop:7.2#apply-lemma-7.3

```
NODE: prop:7.2#apply-lemma-7.3
KIND: application
TITLE: Application of Lemma 7.3 to the KMT coupling sequence: choice of C0=C0(p) with P_n[E^n(C0)]=1-O_n(n^{-p})
STATEMENT_SOURCE: source/paper.txt#prop7.2-proof@L4579-L4582
PROOF_SOURCE: source/paper.txt#prop7.2-proof@L4579-L4582
CONTRACT_ID: G.prop-7.2-apply-lemma-7.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: the coupling sequence of prop:7.2#coupling-existence (IsCouplingSeq and KMTMoment with the constants b_0,b_1 of (7.9)); p>0
SOURCE_QUANTIFIERS: for each p>0; C0=C0(p) chosen large as in Lemma 7.3 and C0>=1
SOURCE_CONCLUSION: for each p>0, with C0=max(c_0(p,b_0,b_1),1) the event E^n(C0) of def:GoodEvent satisfies P_n[E^n(C0)]=1-O_n(n^{-p}) for the coupling sequence constructed in the proof
CONSTANT_SCOPE: C0 depends only on p (and on b_0,b_1 fixed by the coupling); precedes n
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:7.3, prop:7.2#coupling-existence, def:GoodEvent
ROUTES: -
ROUTE_FOR: -
EDGE: lem:7.3 | source/paper.txt#prop7.2-proof@L4579-L4582 | Lemma 7.3 with C0 chosen large depending on p
EDGE: prop:7.2#coupling-existence | source/paper.txt#prop7.2-proof@L4579-L4582 | discharges both conditional premises of Lemma 7.3: IsCouplingSeq and KMTMoment (b_0,b_1)
EDGE: def:GoodEvent | source/paper.txt#prop7.2-proof@L4545-L4549 | the event E^n(C0)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-G/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source: 'Choose C0=C0(p) large enough as in the statement of Lemma 7.3.' Parameter/witness choice and application of a conditional theorem: the premises of the frozen lemma_7_3 (IsCouplingSeq, KMTMoment b_0 b_1) are discharged by the coupling of prop:7.2#coupling-existence; C0=max(c_0,1) ensures C0>=1 as required by prop:7.2#deterministic-comparison. Reviewer-added node (replaces the direct lem:7.3 dependency of prop:7.2).
```

### F23 prop:7.2

```
DEPS: prop:7.2#coupling-existence, prop:7.2#apply-lemma-7.3, prop:7.2#deterministic-comparison, eq:7.6, def:infinite-meandric-system, def:matedCond, def:MatedCRTVertex, def:IsCouplingSeq, eq:7.6#window-determined
EDGE: prop:7.2#coupling-existence | source/paper.txt#prop7.2-proof@L4528-L4544 | the coupling sequence
EDGE: prop:7.2#apply-lemma-7.3 | source/paper.txt#prop7.2-proof@L4579-L4582 | P_n[E^n(C0)]=1-O_n(n^{-p}) for C0=C0(p)
EDGE: prop:7.2#deterministic-comparison | source/paper.txt#prop7.2-proof@L4581-L4582 | (7.8) on E^n with c_8=C0^3
EDGE: eq:7.6 | source/paper.txt#prop7.2@L4506-L4519 | the directed induced discrete mated map t*_{0,n}
EDGE: def:infinite-meandric-system | source/paper.txt#prop7.2@L4506-L4519 | the directed induced open meandric system MS~_{0,n}
EDGE: def:matedCond | source/paper.txt#prop7.2@L4506-L4519 | the directed induced mated-CRT map G_{0,n} (edge condition (1.11))
EDGE: def:MatedCRTVertex | source/paper.txt#prop7.2@L4506-L4519 | vertex set of G_{0,n}
EDGE: def:IsCouplingSeq | source/paper.txt#prop7.2@L4506-L4508 | coupling structure
EDGE: eq:7.6#window-determined | source/paper.txt#prop7.2@L4506-L4509 | t*_{0,n} is a function of Z on [0,n], so it can be coupled with Z~ on [0,n] and B on [0,n]
```
The edge `prop:7.2 -> lem:7.3` is deleted (its use is now through `prop:7.2#apply-lemma-7.3`).

### F24 thm:1.12#marginal-transfer

```
TITLE: Probabilities of events about Z, Z~ or B alone are the same under the coupling of Prop 7.2
SOURCE_HYPOTHESES: n-th coupling from Prop 7.2 (def:IsCouplingSeq): Z|[0,n] has the law of the walk, Z~|[0,n] the law of a pair of independent simple random walks, B|[0,n] the law of planar Brownian motion (independent Brownian coordinates)
SOURCE_CONCLUSION: events of Prop 7.1 and of t*_{0,n} (functions of Z|[0,n]) and events about MS~_{0,n} (functions of Z~|[0,n]) have the same probability under the n-th coupling as under the law of the walk, resp. of the pair of independent walks; events about G_{0,n} (functions of B|[0,n]) have the probability computed under the law of the restriction to [0,n] of the two-sided planar Brownian motion of def:IsTwoSidedPlanarBM; hence statements about the pairs (Z,B) and (Z,Z~) obtained from Props 7.1 and 7.2 under the coupling are statements about the marginal laws
DEPS: def:IsCouplingSeq, def:uniformWalk, def:walkLaw, def:IsTwoSidedPlanarBM
EDGE: def:IsCouplingSeq | source/paper.txt#sec7.3-1@L4710-L4714 | HasLaw of Z, Z~ and Brownian marginals
EDGE: def:uniformWalk | source/paper.txt#sec7.3-1@L4710-L4713 | law of Z on [0,n]
EDGE: def:walkLaw | source/paper.txt#sec7.3-1@L4710-L4713 | law of the one-sided walk whose prefix is Z on [0,n]
EDGE: def:IsTwoSidedPlanarBM | source/paper.txt#sec7.3-1@L4710-L4714 | the Brownian marginal B|[0,n] is the restriction of the two-sided planar Brownian motion of Thm 1.12
```

### F25 eq:7.27#shift-u0-u1

```
DEPS: def:time-pair, def:time-pair#window-rule
EDGE: def:time-pair | source/paper.txt#eq7.27@L4746-L4747 | time pair (0,1): u_0->u_1 is the red dart (steps E, W) or u_0=u_1 (steps N, S)
EDGE: def:time-pair#window-rule | source/paper.txt#eq7.27@L4746-L4747 | AUTO-4: the dart with time pair (0,1) lies in E_{0,n} (0<=0<1<=n)
```

### F26 thm:1.12#lower-bound

```
NOTE: SOURCE_GAP: the paragraph (7.31)+(7.26) uses SDP_{G_{block}}(i,j)=SDP_{G_{0,n}}(i,j) for all i<=j in the block (general endpoints), while the printed (7.26) is for the endpoints i+1,j only; same argument (monotone paths, edges inside [i+1,j] coincide), not written in the source. The max over (a-1)K_n+1<=i<=j<=aK_n of SDP_{G_{0,n}}(i,j) is a lower bound for the global max.
```

### F27 eq:7.32

```
DEPS: thm:1.12#upper-bound, thm:6.1, prop:7.1, prop:7.2, thm:1.10#ims-window-law, eq:7.25#uniform-in-block-length, thm:1.12#marginal-transfer
EDGE: thm:1.12#upper-bound | source/paper.txt#eq7.32@L4784-L4791 | 'the verbatim proof in (1)' with n->2n, B->Z~, G->MS~ (template: (7.22)-(7.26) are redone for MS~ and are not logical prerequisites)
EDGE: thm:6.1 | source/paper.txt#eq7.32@L4784-L4791 | (7.22) at size 2n (threshold (2n)^{1/3}(log 2n)^{11/3}, absorbed by the slack in (log n)^8)
EDGE: prop:7.1 | source/paper.txt#eq7.32@L4784-L4791 | (7.23) at size 2n
EDGE: prop:7.2 | source/paper.txt#eq7.32@L4784-L4791 | MS~-inequality of (7.8): SDP_{MS~_{0,2n}}(1,2n)<=c_8(log n)^3 SDP_{t*_{0,2n}}(1*,(2n)*)
EDGE: thm:1.10#ims-window-law | source/paper.txt#eq7.32@L4784-L4791 | stationarity of Z~ and monotone paths, as eq:7.25 and eq:7.26
EDGE: eq:7.25#uniform-in-block-length | source/paper.txt#eq7.32@L4784-L4791 | the same uniformity step in the union over blocks
EDGE: thm:1.12#marginal-transfer | source/paper.txt#eq7.32@L4784-L4791 | events about Z|[0,2n] (Prop 7.1, Thm 6.1) and Z~|[0,2n] (MS~) live on the same coupling space
```

### F28 eq:7.33

```
DEPS: thm:1.12#lower-bound, thm:6.4, eq:7.27#shift-u0-u1, prop:7.1, prop:7.2, thm:1.10#ims-window-law, thm:1.12#marginal-transfer
EDGE: thm:1.12#lower-bound | source/paper.txt#eq7.33@L4798-L4799 | 'the verbatim proof in (2)' with n->2n, B->Z~, G->MS~ (template for (7.28)-(7.31))
EDGE: thm:6.4 | source/paper.txt#eq7.33@L4798-L4799 | (7.27) at size 2n
EDGE: eq:7.27#shift-u0-u1 | source/paper.txt#eq7.33@L4798-L4799 | the -1 shift from u_0 to u_1 in (7.27) at size 2n
EDGE: prop:7.1 | source/paper.txt#eq7.33@L4798-L4799 | first inequality of (7.1) at size 2n
EDGE: prop:7.2 | source/paper.txt#eq7.33@L4798-L4799 | MS~ lower inequality of (7.8)
EDGE: thm:1.10#ims-window-law | source/paper.txt#eq7.33@L4798-L4799 | independence/stationarity over blocks; monotone paths
EDGE: thm:1.12#marginal-transfer | source/paper.txt#eq7.33@L4798-L4799 | events about Z|[0,2n] and Z~|[0,2n] live on the same coupling space
```

### F29 thm:1.12#proof

```
DEPS: thm:1.12#upper-bound, thm:1.12#lower-bound
EDGE: thm:1.12#upper-bound | source/paper.txt#sec7.3@L4740-L4740 | upper bound in (1.12)
EDGE: thm:1.12#lower-bound | source/paper.txt#sec7.3@L4782-L4782 | lower bound in (1.12)
```

### F30 inv:proof:L4528

```
DISPOSITION: NODE prop:7.2#kmt-application, prop:7.2#coupling-glue, prop:7.2#coupling-existence, prop:7.2#apply-lemma-7.3, prop:7.2#path-substitution, prop:7.2#deterministic-comparison, prop:7.2
REASON: proof of Prop 7.2: coupling and setup, application of Lemma 7.3 with the parameter choice C0=C0(p), c_8=C0^3, and the four steps
```
