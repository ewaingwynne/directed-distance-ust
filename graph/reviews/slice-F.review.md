# Slice F topology review (reviewer-F/sonnet)

Reviewer: `reviewer-F/sonnet`. Scope: slice F = `source/paper.txt:L3588-L4173` (Section 6: Thm 6.1 with proof, Thm 6.2 with proof, Remark 6.3 and Figure 25 (excluded), Thm 6.4 with the proofs of (1) and (2)); the 77 node records and 83 coverage items of the merged `DEPGRAPH.md` / `DEPGRAPH_COVERAGE.md` with `EXTRACTOR: extractor-F/sonnet`.

Spans re-read: `source/paper.txt` L3588-L4173 in full; TeX `source/arxiv-2609.22514v1/Finite.tex` (the overline/underline superscripts of (6.28)-(6.38), the Case A/B text at L242-L245, the coalescence paragraph at L218); `source/paper.txt` L2053-L2082 (proof of Prop 3.5, display (3.4)); `ERRATA.md` (R1, AUTO-4, AUTO-5, AUTO-6, AUTO-8, AUTO-9, E1); `review/source-audit/S5.md` (Verdict, A, B.1-B.4, C: S5-T2, T3, P1, P2, P3, Q1, Q2) and the S3 findings S3-P3/P4; `graph/EXTRACTION_SPEC.md`, `graph/INVENTORY.md`/`graph/inventory.json` (every slice-F row is present in coverage, none missing), `graph/anchor-table.md` and the statements of `Thm_6_1.lean`, `Thm_6_2.lean`, `Thm_6_4.lean` (identity fields compared: all three roots copy the table exactly, every other node has `FROZEN_*: -`); the merged records of the cross-slice nodes cited by slice F (`def:3.1`, `eq:3.1`, `lem:3.2`, `def:3.3#T-k`, `prop:3.5` and children, `cor:3.8`-`cor:3.10`, `def:time-pair#window-rule`, `def:boundary-sets`, `def:shifted-maps`, `lem:5.1#shifted-busemann`, `thm:1.5` and children, `thm:1.6`, `thm:1.7.x`, `thm:1.8`, `lem:2.20`, `lem:4.2`, `eq:4.3`). Every DEPS/ROUTES target of slice F resolves to an existing node. Slice-F nodes are consumed outside the slice only by `eq:7.22`, `eq:7.32` (thm:6.1), `eq:7.27`, `eq:7.33` (thm:6.4) and `thm:1.10#dyck-probability` (ext:stirling).

Tally: nodes 77 reviewed: PASS 50, FAIL 27 (fixes F1-F25 plus the rename F26/F27); coverage items 83 reviewed: PASS 79, FAIL 4 (fixes F28-F31).

## 0. Rulings on the extractor's uncertainty list

1. Thm 6.4 split into `part1`, `part2`, `joint`: ACCEPTED. The frozen statement is the single joint statement over one A(delta), N(delta); `thm:6.4#joint` correctly takes delta/2 for each part and A=max(A_1,A_2) (event (1) is monotone increasing in A, event (2) is monotone since the threshold A^{-1}n^{1/3} decreases). The root `thm:6.4` quantifies delta, then A, N, then n >= N exactly as `Thm_6_4.lean` does.
2. `thm:6.1#cut-probability` as a step with two route nodes: ACCEPTED (slice C owns no node stating P[k in S] >= c/k; the two routes mirror `prop:3.5#route-dw15`/`#route-ballot`). The AUTO-5 route record is wrong (F1). The source route `route-dw15` (reversal plus dw15-bound) is correct.
3. `eq:6.37`/`eq:6.38` as stochastic-bound nodes while the displays are `thm:6.4#case-A`/`#case-B`: REJECTED. In the paper (6.37) and (6.38) are the Case A and Case B displays (L4076-L4103, TeX confirms); keeping the labels on different content is a canonical-ID collision. Rename to `thm:6.4#case-A-bounded`/`#case-B-bounded` (F26, F27; consumer F25; coverage F28-F31).
4. EDGE locators into `review/source-audit/S5.md#S5-P1@L116`, `#S5-Q1@L123`, `#S5-Q2@L124`: ACCEPTED (the lines are the audit paragraphs of P1, Q1, Q2; the repair nodes have no printed source).
5. Vertex identification of (6.32)/(6.33) citing `lem:2.3`, `def:xk-yk-ek`, `lem:2.20`: ACCEPTED as the content nodes (no slice-D node states the FUIST/FUI vertex identification), but the identification of vertices of t_{n,inf} with vertices of t_{0,inf} is an S3-P3 time-pair identification and needs the edge to `def:time-pair#window-rule` (ruling c; F12).
6. Case A target in V-overline(m_{0,n}): ACCEPTED as the extractor's reading (S5 B.3 item 7 verifies it, it is definitional from `def:boundary-sets`), with an explicit edge and conclusion at `thm:6.4#part1-conclusion` (F25).
7. Overline/underline read from TeX: CONFIRMED against `Finite.tex` L189-L190, L211-L215, L242-L245 (slo/sro = pll/plr, sln/srn = pul/pur; (6.32) x_{-k-slo} = x^n_{-k-sln}; Case A: x^n_{-k^n} on pul with 0<=k^n<=sln; Case B: u_a in UV, u_b = x^n_{k^n}, 1<=k^n<=srn).
8. New gap `eq:6.42` (-min L >= c sqrt n w.h.p. with the infimum over n): RULED a legitimate SOURCE_GAP step; `eq:6.42` PASSES as recorded (the standard fact is not in the spec's external table and is not proved in the paper; no argument supplied). The extractor's note on `eq:6.30` (maximal form of Hoeffding) is likewise a genuine gap but was not tagged: F8.

Rulings (a), (b), (c) of the earlier reviews applied: (a) no slice-F node consumes `lem:3.2` directly; `thm:6.4#shifted-cut-vertex` takes criticality of lambda_{T_m} from `prop:3.5#cut-vertices` (correct); `eq:6.8` concerns an arbitrary k in S, correctly taken from `eq:3.1`/`def:3.1`. (b) the AUTO-8 premise is missing from the nodes listed below, and the consumers of `thm:1.6` (`thm:6.4#tightness-of-X`, `thm:6.4#regularity-zero`, `eq:6.40`) lack the `thm:1.5` edge (note: the regularity statement itself only needs the law of the limit; the edge is added per ruling). (c) `thm:6.1#submap-monotone`, `eq:6.35`, `thm:6.4#case-split` go through `def:time-pair#window-rule`; `eq:6.32` does not (F12).

Other checks that PASS: the S5 repairs. Case A := e in E_{n,inf} (red with b>n, or black with n<a<b) and Case B := black with a<=n<b is exhaustive by the AUTO-4 window rule (red in E_{0,n} iff b<=n, in E_{n,inf} iff a>=n; black in E_{0,n} iff 0<a<b<=n, in E_{n,inf} iff n<a); `T_{m(n)} >= n` is recorded in both `coalescence-time` and `shifted-cut-vertex` with the shifted-walk simultaneous-minimum argument (S5 B.3 item 3). The two routes of `thm:6.1#concentration-lemma` ([GM21a, Lemma 5.4] versus mgf bound plus Doob and optimisation of theta) are a proper OR with premises (i.i.d., mean 0, D<=1, tail K x^{-3/2}) discharged at `eq:6.12` through `thm:6.1#increment-input`; Doob's maximal inequality is correctly not an ext node (not cited by the paper; Mathlib-level), but see F8 for the same maximal step at (6.30).

## 1. Node verdicts

PASS ext:hoeffding
PASS ext:gm21a-concentration
PASS ext:mullin-count
PASS ext:stirling
PASS eq:6.2
PASS eq:6.3
PASS thm:6.1#fibre-map
PASS eq:6.4
PASS eq:6.5
PASS thm:6.1#cut-iff-S
PASS thm:6.1#cut-probability
PASS thm:6.1#cut-probability-route-dw15
FAIL thm:6.1#cut-probability-route-ballot: direct DEP is wrong: the AUTO-5 route is carried by prop:3.5#amgm-bound (P[n in S]>=1/(n+2), which already contains horizontal-decoupling and ballot-bound); the node cites reversal plus ballot-bound and describes an "independence of L,R" that is not an input of ballot-bound (Fix F1)
PASS eq:6.7
FAIL eq:6.8: missing DEP on the definition of S (k in S gives L(k)=min L, hence #pul=0 and #pll=-L(k)) (Fix F3)
FAIL eq:6.9: SOURCE_HYPOTHESES drops the AUTO-8 premise on X; k in S must be turned into k=T_m for cor:3.9/3.10 (missing def:3.3#T-k) (Fix F4)
FAIL eq:6.10: SOURCE_HYPOTHESES/CONCLUSION mention X but drop the AUTO-8 premise (Fix F5)
PASS eq:6.11
FAIL thm:6.1#increment-input: applies thm:1.7.x and thm:1.8 to X without the AUTO-8 premise and without the thm:1.5 edge that supplies a measurable a.s.-Busemann X (Fix F6)
PASS thm:6.1#mgf-bound
PASS thm:6.1#doob-optimise
PASS thm:6.1#concentration-lemma
PASS thm:6.1#route-gm21a
PASS thm:6.1#route-mgf
FAIL eq:6.12: AUTO-8 premise on X missing from SOURCE_HYPOTHESES (Fix F7)
PASS eq:6.13
PASS eq:6.14
FAIL eq:6.15: hypothesis "positive integers i<j" is used with i=0 in (6.16) (typo-level; note) (Fix F24)
PASS thm:6.1#submap-monotone
PASS eq:6.16
PASS eq:6.17
PASS thm:6.1#constants-all-n
PASS thm:6.1
PASS thm:6.2#En-probability
PASS eq:6.19
PASS eq:6.20
PASS eq:6.21
PASS eq:6.22
PASS thm:6.2#ust-conditioning
PASS eq:6.23
PASS thm:6.2#concatenation
PASS eq:6.24
PASS thm:6.2#constants-all-n
FAIL thm:6.2: transitive edge to eq:6.22 (the root proof reaches it through eq:6.24 -> eq:6.23 -> eq:6.22) (Fix F2)
PASS eq:6.27
PASS eq:6.39
PASS eq:6.28
PASS eq:6.29
FAIL eq:6.30: the fixed-time Hoeffding bound does not give max_{j<=n} abs(Z(j))=O_P(sqrt n); the missing maximal step must carry a SOURCE_GAP tag (Fix F8)
FAIL thm:6.4#shifted-busemann: AUTO-8 premise missing; X^n is the AUTO-8 object already built in slice E (lem:5.1#shifted-busemann, thm:1.5#measurable-version): no edge to it (Fix F9)
FAIL thm:6.4#tightness-of-X: consumer of thm:1.6 without the thm:1.5 edge (ruling b) and without the AUTO-8 premise (Fix F10)
FAIL eq:6.31: AUTO-8 premise missing from SOURCE_HYPOTHESES (Fix F11)
FAIL eq:6.32: vertex identification of t_{n,inf} with t_{0,inf} goes through time pairs (ruling c, S3-P3); no edge to def:time-pair#window-rule (Fix F12)
PASS eq:6.33
PASS thm:6.4#coalescence-time
PASS thm:6.4#shifted-cut-vertex
FAIL eq:6.34: AUTO-8 premise missing; unstated bridge x^n_j in m_{0,T} => x^n_j in m_{n,T} (needed to apply cor:3.9/3.10 to m_{n,inf}) must be a SOURCE_GAP (Fix F13)
FAIL eq:6.35: missing DEP on cor:3.9 (SDP to u_T equals the length of the initial part of the leftmost geodesic) (Fix F14)
FAIL eq:6.36: AUTO-8 premise missing from SOURCE_HYPOTHESES (Fix F15)
FAIL thm:6.4#first-exit-dart: the index range -sigma_lo^L_n<=k<=sigma_lo^R_n of V(m_{0,n}) uses the counts of eq:6.28 (no edge) (Fix F16)
PASS thm:6.4#case-split
FAIL thm:6.4#case-A: AUTO-8 premise missing from SOURCE_HYPOTHESES (Fix F17)
FAIL thm:6.4#case-B: AUTO-8 premise missing from SOURCE_HYPOTHESES (Fix F18)
FAIL eq:6.37: ID collision: in the paper (6.37) is the Case A display (node thm:6.4#case-A); this node is the stochastic-boundedness sentence (rename to thm:6.4#case-A-bounded) (Fix F26)
FAIL eq:6.38: ID collision: in the paper (6.38) is the Case B display (node thm:6.4#case-B); rename to thm:6.4#case-B-bounded (Fix F27)
FAIL thm:6.4#part1-conclusion: consumes the stochastic-bound nodes under the wrong labels; the Case A target in V-overline(m_{0,n}) is stated only vaguely and has no edge to def:boundary-sets (Fix F25)
PASS thm:6.4#part1
FAIL thm:6.4#regularity-zero: consumer of thm:1.6 without the thm:1.5 edge (ruling b) and without the AUTO-8 premise (Fix F19)
FAIL eq:6.40: consumer of thm:1.6 without the thm:1.5 edge (ruling b) and without the AUTO-8 premise (Fix F20)
PASS eq:6.41
PASS eq:6.42
FAIL eq:6.43: AUTO-8 premise missing from SOURCE_HYPOTHESES (Fix F21)
FAIL eq:6.44: AUTO-8 premise missing; (1.5) is applied to a sequence w_j that must be admissible (thm:1.5#admissible-sequence); unnecessary edge to cor:3.10 (the inequality is the Busemann property applied to the concatenated path, not coalescence) (Fix F22)
PASS eq:6.45
FAIL thm:6.4#part2: conclusion is about u_0 and u_i while eq:6.45 is about x_0, x_{-j}: u_0=x_0 and x_{-j}=u_i are not supplied by any edge (Fix F23)
PASS thm:6.4#joint
PASS thm:6.4

## 2. Coverage verdicts

PASS inv:heading:L3588
PASS inv:cite:L3611:BG25
PASS inv:heading:L3619
PASS inv:theorem:6.1
PASS inv:eq:6.1
PASS inv:proof:L3634
PASS inv:eq:6.2
PASS inv:eq:6.3
PASS inv:eq:6.4
PASS inv:eq:6.5
PASS inv:eq:6.6
PASS inv:eq:6.7
PASS inv:eq:6.8
PASS inv:eq:6.9
PASS inv:eq:6.10
PASS inv:eq:6.11
PASS inv:cite:L3755:GM21a
PASS inv:eq:6.12
PASS inv:eq:6.13
PASS inv:eq:6.14
PASS inv:eq:6.15
PASS inv:eq:6.16
PASS inv:eq:6.17
PASS inv:theorem:6.2
PASS inv:eq:6.18
PASS inv:proof:L3816
PASS inv:cite:L3823:Mul67
PASS inv:eq:6.19
PASS inv:eq:6.20
PASS inv:eq:6.21
PASS inv:eq:6.22
PASS inv:eq:6.23
PASS inv:eq:6.24
PASS inv:remark:6.3
PASS inv:figure:25
PASS inv:heading:L3892
PASS inv:theorem:6.4
PASS inv:eq:6.25
PASS inv:eq:6.26
PASS inv:cite:L3915:BG25
FAIL inv:proof:L3917: its disposition lists eq:6.37, eq:6.38 under the wrong meaning (Fix F28)
PASS inv:eq:6.27
PASS inv:eq:6.31
PASS inv:eq:6.32
PASS inv:eq:6.33
PASS inv:eq:6.35
PASS inv:cite:L4112:BG25
PASS inv:proof:L4114
PASS inv:eq:6.39
PASS inv:eq:6.40
PASS inv:eq:6.41
PASS inv:eq:6.42
PASS inv:eq:6.43
PASS inv:eq:6.44
PASS inv:eq:6.45
PASS inv:L3640:setting
PASS inv:L3657:phi-fibres
PASS inv:L3707:cut-class
PASS inv:L3720:Ek-and-S
PASS inv:L3748:increments
PASS inv:L3774:conclusion
PASS inv:L3788:submaps
PASS inv:L3798:union-bound
PASS inv:L3846:ust-conditioning
PASS inv:L3864:concatenation
PASS inv:L3911:time-reversal
PASS inv:L3924:shifted-busemann
PASS inv:L3938:eq6.28
PASS inv:L3948:eq6.29
PASS inv:L3954:eq6.30
PASS inv:L3970:relating
PASS inv:L3993:coalescence
PASS inv:L4004:eq6.34
PASS inv:L4011:normalising
PASS inv:L4031:eq6.36
PASS inv:L4040:conclusion
PASS inv:L4053:case-A
PASS inv:L4068:case-B
FAIL inv:L4076:eq6.37: maps the Case A display to the node eq:6.37, which is not the display (Fix F29)
FAIL inv:L4088:eq6.38: maps the Case B display to the node eq:6.38, which is not the display (Fix F30)
FAIL inv:L4104:part1-end: must list the renamed stochastic-bound nodes (Fix F31)
PASS inv:L4124:regularity
PASS inv:L4154:triangle

## 3. Fixes

Conventions: a block with `DEPS:` replaces the node's DEPS and lists ALL of its EDGE lines (they replace every existing EDGE line of the node); a block with other field lines changes only those fields. The standard AUTO-8 premise text is: `X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)`; where it is added it is appended to the existing SOURCE_HYPOTHESES (which are written out in full below).

### F1 thm:6.1#cut-probability-route-ballot

```
SOURCE_CONCLUSION: P[k in S] >= 1/(k+2) >= c/k (c=1/3)
DEPS: prop:3.5#amgm-bound
EDGE: prop:3.5#amgm-bound | source/paper.txt#thm:6.1#cut-probability-route-ballot@L3712-L3716 | AUTO-5: P[k in S] = E[p(K)p(k-K)] >= 1/(k+2) (this node proves the bound; the conditional independence of L and R is inside it)
```

### F2 thm:6.2

delete the EDGE line(s) to `eq:6.22`

```
DEPS: thm:6.2#constants-all-n, def:ustWalkLaw
EDGE: thm:6.2#constants-all-n | source/paper.txt#thm:6.2@L3877-L3881 | final form of the bound
EDGE: def:ustWalkLaw | source/paper.txt#thm:6.2@L3809-L3820 | the directed UST map with n edges is the Mullin construction of the uniform excursion (R1)
```

### F3 eq:6.8

```
DEPS: lem:2.8, lem:2.20, eq:3.1, def:3.1, def:xk-yk-ek, def:simultaneousRunningMinTimes
EDGE: lem:2.8 | source/paper.txt#eq:6.8@L3720-L3724 | (6.8): #pll = -min L(j) = -L(k) on {k in S}
EDGE: lem:2.20 | source/paper.txt#eq:6.8@L3720-L3727 | x_{-k}=u_n exactly when L(n)=min L=-k
EDGE: eq:3.1 | source/paper.txt#eq:6.8@L3725-L3727 | lambda_k critical iff k in S
EDGE: def:3.1 | source/paper.txt#eq:6.8@L3725-L3727 | critical edge gives boundary cut vertex
EDGE: def:xk-yk-ek | source/paper.txt#eq:6.8@L3720-L3727 | notation x_{L(k)}
EDGE: def:simultaneousRunningMinTimes | source/paper.txt#eq:6.8@L3720-L3724 | k in S means L(k)=min L (and R(k)=min R), which gives #pul=0 and #pll=-L(k) through lem:2.8
```

### F4 eq:6.9

```
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; k in S; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0
DEPS: eq:6.8, cor:3.9, cor:3.10, thm:1.5, def:3.3#T-k
EDGE: eq:6.8 | source/paper.txt#eq:6.9@L3728-L3732 | u_0=x_0 and u_k=x_{L(k)} is a boundary cut vertex
EDGE: cor:3.9 | source/paper.txt#eq:6.9@L3728-L3732 | P_{L(k)} passes u_k once and its initial part is the leftmost geodesic of m_{0,k}, so SDP in m_{0,k} equals the length of that part
EDGE: cor:3.10 | source/paper.txt#eq:6.9@L3728-L3732 | Busemann increment as length difference of P_0 and P_{L(k)} up to the coalescence point u_k
EDGE: thm:1.5 | source/paper.txt#eq:6.9@L3728-L3732 | normalisation X(0)=0 and the Busemann function
EDGE: def:3.3#T-k | source/paper.txt#eq:6.9@L3728-L3732 | k in S is T_m for some m, which is the form in which cor:3.9 and cor:3.10 are stated
```

### F5 eq:6.10

```
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
```

### F6 thm:6.1#increment-input

```
SOURCE_HYPOTHESES: X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
DEPS: thm:1.7.1, thm:1.7.2, thm:1.7.4, thm:1.8, thm:1.5
EDGE: thm:1.7.1 | source/paper.txt#thm:6.1#increment-input@L3748-L3750 | independence of the increments (AUTO-6: mutual independence)
EDGE: thm:1.7.2 | source/paper.txt#thm:6.1#increment-input@L3748-L3750 | identical distribution of increments for i<=0
EDGE: thm:1.7.4 | source/paper.txt#thm:6.1#increment-input@L3748-L3750 | D_i <= 1 for i<=0
EDGE: thm:1.8 | source/paper.txt#thm:6.1#increment-input@L3748-L3753 | mean 0 and the x^{-3/2} tail of X(0)-X(-1)
EDGE: thm:1.5 | source/paper.txt#thm:6.1#increment-input@L3748-L3750 | supplies a measurable a.s.-Busemann X, so the AUTO-8 form of thm:1.7.x and thm:1.8 is applied to a non-vacuous X
```

### F7 eq:6.12

```
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; D_i=X(i)-X(i-1), i<=0 as in thm:6.1#increment-input; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
```

### F8 eq:6.30

```
NOTE: SOURCE_GAP: not flagged by S5. The source writes 'applying Hoeffding's inequality yields max = O_P(sqrt n)'. Hoeffding (ext:hoeffding) bounds a sum at one fixed time; the bound for max_{0<=j<=n} abs(Z(j)) needs a maximal form (Doob on the exponential martingale, or a reflection/Levy argument), or a union bound that loses a log factor. The maximal step is not given; no argument supplied here.
```

### F9 thm:6.4#shifted-busemann

```
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; n in Z+; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
DEPS: def:shifted-maps, def:walkLaw, thm:1.5, def:xk-yk-ek, def:3.7, cor:3.8, lem:5.1#shifted-busemann, thm:1.5#measurable-version
EDGE: def:shifted-maps | source/paper.txt#thm:6.4#shifted-busemann@L3924-L3937 | m_{n,inf} for n>=0
EDGE: def:walkLaw | source/paper.txt#thm:6.4#shifted-busemann@L3924-L3937 | stationarity of Z
EDGE: thm:1.5 | source/paper.txt#thm:6.4#shifted-busemann@L3924-L3937 | existence/uniqueness (and measurable version, AUTO-8) of the Busemann function of the shifted map
EDGE: def:xk-yk-ek | source/paper.txt#thm:6.4#shifted-busemann@L3970-L3981 | counterpart vertices x^n_k, y^n_k
EDGE: def:3.7 | source/paper.txt#thm:6.4#shifted-busemann@L3970-L3981 | leftmost infinite directed geodesics P_k and P^n_k
EDGE: cor:3.8 | source/paper.txt#thm:6.4#shifted-busemann@L3970-L3981 | existence of P_k
EDGE: lem:5.1#shifted-busemann | source/paper.txt#thm:6.4#shifted-busemann@L3924-L3937 | canonical slice-E node for the AUTO-8 form of the shifted Busemann function X^k (rule X applied to the walk shifted by k steps) and its law; used here with k=n
EDGE: thm:1.5#measurable-version | source/paper.txt#thm:6.4#shifted-busemann@L3924-L3937 | X^n is the measurable rule X applied to the shifted walk
```

### F10 thm:6.4#tightness-of-X

```
SOURCE_HYPOTHESES: Thm 1.6 convergence of k^{-2/3} X(floor(kt)); a>0 fixed; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
DEPS: thm:1.6, thm:6.4#shifted-busemann, thm:1.5
EDGE: thm:1.6 | source/paper.txt#thm:6.4#tightness-of-X@L3962-L3969 | convergence of the rescaled Busemann function (continuous mapping on D[-a,a], local J1)
EDGE: thm:6.4#shifted-busemann | source/paper.txt#thm:6.4#tightness-of-X@L3962-L3969 | X^n has the law of X
EDGE: thm:1.5 | source/paper.txt#thm:6.4#tightness-of-X@L3962-L3969 | supplies the measurable a.s.-Busemann X to which thm:1.6 is applied (AUTO-8 premise of thm:1.6)
```

### F11 eq:6.31

```
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; n in Z+; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
```

### F12 eq:6.32

```
DEPS: eq:6.28, lem:2.3, def:xk-yk-ek, def:time-pair#window-rule
EDGE: eq:6.28 | source/paper.txt#eq:6.32@L3980-L3985 | sigma_lo^L_n=#pll t_{0,n}, sigma_up^L_n=#pul t_{0,n}
EDGE: lem:2.3 | source/paper.txt#eq:6.32@L3980-L3985 | the left boundary of t_{n,inf} from u_n consists of sigma_up^L_n red edges of t_{0,n}, then the future boundary of t_{0,inf}
EDGE: def:xk-yk-ek | source/paper.txt#eq:6.32@L3980-L3985 | x_k, y_k on the left and right branches
EDGE: def:time-pair#window-rule | source/paper.txt#eq:6.32@L3980-L3985 | S3-P3: the vertices x^n_k of t_{n,inf} are compared with vertices of t_{0,inf} through the time-pair identification of darts (window rule), not as the same vertex ids
```

### F13 eq:6.34

```
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; m=m(n); X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
NOTE: SOURCE_GAP: S5-new (reviewer-F). Cor 3.9 and Cor 3.10 are applied to the shifted map (m_{n,inf},E_{n,inf}) at the cone time T_{m(n)}-n of the shifted walk, which needs x^n_j to be a vertex of m_{n,T_{m(n)}}. The source (L3993-L3998) only secures that x^n_j lies in m_{0,T_{m(n)}}, and m_{n,T} is a sub-map of m_{0,T}. The step 'x^n_j in m_{0,T} implies x^n_j in m_{n,T}' (and the passage from T to a cone time of the shifted walk) is not given. No argument supplied here.
```

### F14 eq:6.35

```
DEPS: eq:4.3, lem:2.3, lem:2.20, lem:4.2, def:time-pair#window-rule, cor:3.8, eq:6.33, eq:6.34, cor:3.9
EDGE: eq:4.3 | source/paper.txt#eq:6.35@L4011-L4030 | tau_k=min{n:L(n)=-k}, here tau_{sigma_lo^L_n+1}>n
EDGE: lem:2.3 | source/paper.txt#eq:6.35@L4011-L4030 | x_{-sigma_lo^L_n-1} is not a vertex of t_{0,n}, so tau_{sigma_lo^L_n+1}>n
EDGE: lem:2.20 | source/paper.txt#eq:6.35@L4011-L4030 | tau_k times characterise when x_{-k} appears
EDGE: lem:4.2 | source/paper.txt#eq:6.35@L4011-L4030 | P_{-k} is also the leftmost infinite geodesic of (m_{tau_k,inf},E_{tau_k,inf})
EDGE: def:time-pair#window-rule | source/paper.txt#eq:6.35@L4011-L4030 | orientation inclusions E_{0,inf} contains E_{n,inf} contains E_{tau,inf} (window rule, AUTO-4)
EDGE: cor:3.8 | source/paper.txt#eq:6.35@L4011-L4030 | uniqueness of the leftmost infinite directed geodesic
EDGE: eq:6.33 | source/paper.txt#eq:6.35@L4011-L4030 | x_{-sigma_lo^L_n-1}=x^n_{-sigma_up^L_n-1}
EDGE: eq:6.34 | source/paper.txt#eq:6.35@L4011-L4030 | express SDP as the sum along the common geodesic
EDGE: cor:3.9 | source/paper.txt#eq:6.35@L4011-L4030 | SDP from x to u_T equals the length of the initial part of the leftmost geodesic P (it visits u_T once and its initial part is a geodesic of the sub-map), in m_{0,inf} and, for the shifted walk, in m_{n,inf}
```

### F15 eq:6.36

```
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; m=m(n); X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
```

### F16 thm:6.4#first-exit-dart

```
DEPS: def:fui-mullin-map#V-exhaustion, def:boundary-sets, def:3.7, lem:3.11, def:time-pair#infinite, eq:6.28
EDGE: def:fui-mullin-map#V-exhaustion | source/paper.txt#thm:6.4#first-exit-dart@L4040-L4046 | V(m_{0,n}) increases to {x_k}
EDGE: def:boundary-sets | source/paper.txt#thm:6.4#first-exit-dart@L4040-L4046 | V(m_{0,n}) = x_1-apex and vertices at pll, plr
EDGE: def:3.7 | source/paper.txt#thm:6.4#first-exit-dart@L4044-L4048 | P_k infinite directed geodesic from x_k
EDGE: lem:3.11 | source/paper.txt#thm:6.4#first-exit-dart@L4048-L4052 | the part of P_k after the first dart outside E_{0,n} is an infinite path in (m_{n,inf},E_{n,inf})
EDGE: def:time-pair#infinite | source/paper.txt#thm:6.4#first-exit-dart@L4044-L4048 | darts of E_{0,inf} have time pairs (a,b)
EDGE: eq:6.28 | source/paper.txt#thm:6.4#first-exit-dart@L4040-L4046 | the range -sigma_lo^L_n<=k<=sigma_lo^R_n of the indices of the vertices of V(m_{0,n}) uses #pll and #plr of t_{0,n}
```

### F17 thm:6.4#case-A

```
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; Case A of thm:6.4#case-split; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
```

### F18 thm:6.4#case-B

```
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; Case B of thm:6.4#case-split; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
```

### F19 thm:6.4#regularity-zero

```
SOURCE_HYPOTHESES: X a strictly stable mean-zero 3/2-stable Levy process started at 0 with only upward jumps (the limit of Thm 1.6); X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
DEPS: def:IsStrictStableUpwardLevyLaw, thm:1.6, thm:1.5
EDGE: def:IsStrictStableUpwardLevyLaw | source/paper.txt#thm:6.4#regularity-zero@L4124-L4130 | the strictly stable mean-zero 3/2-stable upward-jumping law
EDGE: thm:1.6 | source/paper.txt#thm:6.4#regularity-zero@L4124-L4130 | the limit process of the rescaled Busemann function
EDGE: thm:1.5 | source/paper.txt#thm:6.4#regularity-zero@L4124-L4130 | ruling (b): the limit process is that of thm:1.6 for a measurable a.s.-Busemann X, which thm:1.5 supplies; the regularity statement itself only uses the law
```

### F20 eq:6.40

```
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; n in Z+; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
DEPS: thm:1.6, thm:6.4#regularity-zero, eq:6.39, thm:1.5
EDGE: thm:1.6 | source/paper.txt#eq:6.40@L4124-L4135 | rescaled X(-floor(kt)), t>=0, converges in law to the stable Levy process
EDGE: thm:6.4#regularity-zero | source/paper.txt#eq:6.40@L4124-L4135 | limit negative a.s., giving lim inf P[-min>=c n^{2/3}]->1 as c->0
EDGE: eq:6.39 | source/paper.txt#eq:6.40@L4124-L4135 | meaning of Omega_P
EDGE: thm:1.5 | source/paper.txt#eq:6.40@L4124-L4135 | supplies the measurable a.s.-Busemann X to which thm:1.6 is applied
```

### F21 eq:6.43

```
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
```

### F22 eq:6.44

```
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
DEPS: def:orientation, def:mullin-map-boundaries, def:time-pair#window-rule, cor:3.8, thm:1.5, thm:1.5#admissible-sequence
EDGE: def:orientation | source/paper.txt#eq:6.44@L4154-L4162 | the red path along pll from x_0 to x_{-j} consists of arc edges oriented along the arc, hence a directed path in (m_{0,n},E_{0,n})
EDGE: def:mullin-map-boundaries | source/paper.txt#eq:6.44@L4154-L4162 | the lower-left red boundary pll m_{0,n} and its vertices x_0,...,x_{-j}
EDGE: def:time-pair#window-rule | source/paper.txt#eq:6.44@L4154-L4162 | directed path in m_{0,n} is a directed path in m_{0,inf} (E_{0,n} contained in E_{0,inf})
EDGE: cor:3.8 | source/paper.txt#eq:6.44@L4154-L4162 | P_{-j} the leftmost infinite directed geodesic from x_{-j}
EDGE: thm:1.5 | source/paper.txt#eq:6.44@L4154-L4167 | Busemann property: X(0)-X(-j) <= length of any directed path from x_0 to x_{-j} (compare cor:3.10)
EDGE: thm:1.5#admissible-sequence | source/paper.txt#eq:6.44@L4154-L4167 | (1.5) is applied with the sequence w_j of distinct vertices of P_{-j} reachable from both x_0 and x_{-j}; footnote 3 non-vacuity
```

### F23 thm:6.4#part2

```
DEPS: eq:6.45, eq:6.39, lem:2.20
EDGE: eq:6.45 | source/paper.txt#thm:6.4#part2@L4168-L4173 | Omega_P(n^{1/3}) bound
EDGE: eq:6.39 | source/paper.txt#thm:6.4#part2@L4168-L4173 | unfolding Omega_P into the probability statement
EDGE: lem:2.20 | source/paper.txt#thm:6.4#part2@L4168-L4173 | u_0=x_0 and the vertices x_{-j} are red vertices u_i: the statement is about u_0 and u_i while (6.45) is about x_0 and x_{-j}
```

### F24 eq:6.15

```
NOTE: Source prints "positive integers i < j"; (6.16) uses i=0, so read as integers 0<=i<j (typo, same proof: the map m_{i,j} is encoded by a walk of j-i steps). Edge to (6.14) at k=j-i.
```

### F25 thm:6.4#part1-conclusion

```
SOURCE_CONCLUSION: for every vertex x_k of V(m_{0,n}) (-sigma_lo^L_n<=k<=sigma_lo^R_n) the first exit dart e of P_k has its tail u_{a_T} in V-overline(m_{0,n}) in both cases (Case A: u_{a_T}=x^n_{-k^n} on pul t_{0,n}; Case B: u_{a_T} in V-overline by the source), and SDP_{m_{0,n}}(x_k,u_{a_T}) is bounded by the Case A resp. Case B right-hand side; hence sup over x_k in V(m_{0,n}) of min over u_j in V-overline(m_{0,n}) of SDP_{m_{0,n}}(x_k,u_j) = O_P(n^{1/3})
DEPS: thm:6.4#case-A-bounded, thm:6.4#case-B-bounded, thm:6.4#case-split, def:boundary-sets
EDGE: thm:6.4#case-A-bounded | source/paper.txt#thm:6.4#part1-conclusion@L4104-L4111 | Case A
EDGE: thm:6.4#case-B-bounded | source/paper.txt#thm:6.4#part1-conclusion@L4104-L4111 | Case B
EDGE: thm:6.4#case-split | source/paper.txt#thm:6.4#part1-conclusion@L4104-L4111 | exhaustiveness of the two cases (repaired Case A/B)
EDGE: def:boundary-sets | source/paper.txt#thm:6.4#part1-conclusion@L4104-L4111 | the target u_{a_T} lies in V-overline(m_{0,n}): in Case A because x^n_{-k^n}, 0<=k^n<=sigma_up^L_n, is a vertex of pul t_{0,n}; the source states this only for Case B (extractor uncertainty 6, accepted with this edge)
```

### F26 new thm:6.4#case-A-bounded

This replaces node `eq:6.37` (delete the node `eq:6.37`; the only consumer is `thm:6.4#part1-conclusion`, fixed in F25).

```
NODE: thm:6.4#case-A-bounded
KIND: step
TITLE: The right-hand side of the Case A formula (6.37) is stochastically bounded by n^{1/3}, uniformly in x_k
STATEMENT_SOURCE: source/paper.txt#eq:6.37@L4104-L4108
PROOF_SOURCE: source/paper.txt#eq:6.37@L4104-L4108
CONTRACT_ID: F.thm.6.4.case-A-bounded
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: the right side of the Case A inequality is O_P(n^{1/3}), with the bound uniform in x_k
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:6.4#case-A, eq:6.31, eq:6.36
ROUTES: -
ROUTE_FOR: -
EDGE: thm:6.4#case-A | source/paper.txt#eq:6.37@L4104-L4108 | right-hand side
EDGE: eq:6.31 | source/paper.txt#eq:6.37@L4104-L4108 | X(k) and X^n(-k^n) are O_P(n^{1/3}) (indices within the boundary range)
EDGE: eq:6.36 | source/paper.txt#eq:6.37@L4104-L4108 | normalising difference
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-F/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Renamed from eq:6.37 (reviewer-F): in the paper (6.37) is the Case A display itself (node thm:6.4#case-A); this node is the stochastic-boundedness sentence L4104-L4108 and must not carry the display label. Uniformity in x_k: the bound does not depend on the position of x_k.
```

### F27 new thm:6.4#case-B-bounded

This replaces node `eq:6.38` (delete the node `eq:6.38`).

```
NODE: thm:6.4#case-B-bounded
KIND: step
TITLE: The right-hand side of the Case B formula (6.38) is stochastically bounded by n^{1/3}, uniformly in x_k
STATEMENT_SOURCE: source/paper.txt#eq:6.38@L4104-L4108
PROOF_SOURCE: source/paper.txt#eq:6.38@L4104-L4108
CONTRACT_ID: F.thm.6.4.case-B-bounded
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: the right side of the Case B inequality is O_P(n^{1/3}), uniformly in x_k
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:6.4#case-B, eq:6.31, eq:6.36
ROUTES: -
ROUTE_FOR: -
EDGE: thm:6.4#case-B | source/paper.txt#eq:6.38@L4104-L4108 | right-hand side
EDGE: eq:6.31 | source/paper.txt#eq:6.38@L4104-L4108 | X(k) and X^n(k^n) are O_P(n^{1/3})
EDGE: eq:6.36 | source/paper.txt#eq:6.38@L4104-L4108 | normalising difference
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-F/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Renamed from eq:6.38 (reviewer-F): in the paper (6.38) is the Case B display itself (node thm:6.4#case-B).
```

### F28 inv:proof:L3917

```
ITEM: inv:proof:L3917
KIND: proof-region
SOURCE: source/paper.txt#proof:L3917@L3917-L3917
DISPOSITION: NODE eq:6.27, eq:6.28, eq:6.29, eq:6.30, thm:6.4#shifted-busemann, thm:6.4#tightness-of-X, eq:6.31, eq:6.32, eq:6.33, thm:6.4#coalescence-time, thm:6.4#shifted-cut-vertex, eq:6.34, eq:6.35, eq:6.36, thm:6.4#first-exit-dart, thm:6.4#case-split, thm:6.4#case-A, thm:6.4#case-B, thm:6.4#case-A-bounded, thm:6.4#case-B-bounded, thm:6.4#part1-conclusion, thm:6.4#part1
REASON: proof of Theorem 6.4(1): bounds for X and X^n, relation to SDP, coalescence point, normalising terms, Cases A/B with the S5 repair
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-F/sonnet
REVIEWER: -
```

### F29 inv:L4076:eq6.37

```
ITEM: inv:L4076:eq6.37
KIND: display
SOURCE: source/paper.txt#L4076:eq6.37@L4076-L4087
DISPOSITION: NODE thm:6.4#case-A
REASON: Case A display (6.37) is the node thm:6.4#case-A; its stochastic bound is thm:6.4#case-A-bounded (covered by inv:L4104:part1-end)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-F/sonnet
REVIEWER: -
```

### F30 inv:L4088:eq6.38

```
ITEM: inv:L4088:eq6.38
KIND: display
SOURCE: source/paper.txt#L4088:eq6.38@L4088-L4103
DISPOSITION: NODE thm:6.4#case-B
REASON: Case B display (6.38) is the node thm:6.4#case-B; its stochastic bound is thm:6.4#case-B-bounded (covered by inv:L4104:part1-end)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-F/sonnet
REVIEWER: -
```

### F31 inv:L4104:part1-end

```
ITEM: inv:L4104:part1-end
KIND: proof-region
SOURCE: source/paper.txt#L4104:part1-end@L4104-L4111
DISPOSITION: NODE thm:6.4#case-A-bounded, thm:6.4#case-B-bounded, thm:6.4#part1-conclusion, thm:6.4#part1
REASON: conclusion of Theorem 6.4(1): union over cases, uniform in x_k
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-F/sonnet
REVIEWER: -
```
