# Slice C topology review

REVIEWER: reviewer-C/sonnet
SLICE: C (`source/paper.txt:L1962-L2273`; records with `EXTRACTOR: extractor-C/sonnet`, plus the orchestrator's `inv:AUTO-5:*` coverage items)
DATE: 2026-11-21

## 0. Header

Scope: all 49 node records with `EXTRACTOR: extractor-C/sonnet` in the merged `DEPGRAPH.md` (this includes the two AUTO-5 nodes
`prop:3.5#horizontal-decoupling` / `#ballot-bound` / `#amgm-bound` / `#route-ballot`, which carry the extractor-C tag, and the externals
`ext:dw15-cone`, `ext:strong-markov-walk`), and all 48 coverage records of `DEPGRAPH_COVERAGE.md` that are extractor-C or
`inv:AUTO-5:*` (44 + 4).

Spans re-read: `source/paper.txt` L1962-L2273 in full (with line numbers for every EDGE/SOURCE locator); L428-L482 (Thm 1.5 and footnote 3);
`ERRATA.md` (AUTO-4, AUTO-5, AUTO-8, AUTO-12); `review/source-audit/S3.md` Part B (Lemma 3.2, Prop 3.5, Thm 1.5, Cors 3.8-3.10, Lemma 3.11)
and Part C (S3-P1..P4, Q1, Q5, T1, T3, T4, T5); `graph/EXTRACTION_SPEC.md`, `graph/anchor-table.md`, `graph/INVENTORY.md` (rows of slice C); the
merged records of every cross-slice node cited by slice C (`def:fui-mullin-map` and its `#increasing-union`/`#V-exhaustion` children,
`def:time-pair#infinite`/`#window-rule`, `def:boundary-sets`, `lem:2.13`, `lem:2.20`, `def:2.14`, `def:2.14#boundary-arc-directed`,
`def:leftmostGeodesic`, `def:xVertex`, `thm:1.5`, `thm:1.5#admissible-sequence`, ...); statement parts only of
`DirectedUST/Frozen/Anchors/Prop_3_5.lean`, `.../Thm_1_5.lean`, `DirectedUST/Frozen/Walk/SimultaneousRunningMinTimes.lean`. No Lean was run, no
other file was written. Note: `graph/packets/slice-C.md` contains no `## Report` / uncertainty section (it ends with the coverage records), so
the extractor's uncertainty list was not available; rulings on the points that would normally be on it (the two routes of Prop 3.5, AUTO-8, Def 3.7,
S3-P3/P4, `ext:dw15-cone`) are given below.

Mechanical checks (script): every DEPS/ROUTES entry has exactly one EDGE and conversely; every DEPS target exists in the merged graph; the two frozen
nodes (`prop:3.5`, `def:simultaneousRunningMinTimes`) match `anchor-table.md` (anchor id, path, decl, ABI hash) and carry `FROZEN_*: -` nowhere else;
route nodes have `ROUTE_FOR: prop:3.5` and `prop:3.5` lists them in ROUTES; no cycle introduced (`cor:3.10#busemann-length-difference -> thm:1.5 ->
thm:1.5#proof` does not return to Cor 3.10).

Tally: nodes 49 = 28 PASS + 21 FAIL (plus 3 new nodes proposed: `lem:3.4#shift-invariance`, `prop:3.5#ballot-formula`, `lem:3.11#m1-witness`);
coverage items 48 = 43 PASS + 5 FAIL; 22 node fixes (F1-F22, three of them new nodes) and 5 coverage fixes (F23-F27).

### Rulings on the points flagged for this review

1. **Prop 3.5, AND/OR.** Correct: `prop:3.5` has ROUTES `{route-dw15, route-ballot}` (OR) and each route is a conjunction of the shared steps
   (`reversal`/`horizontal-decoupling`, a bound, `expectation-diverges`, `renewal`). Each route discharges both conditional premises: the premise
   of `#expectation-diverges` (`P[n in S] >= c/(n+a)`, all n) is supplied by `reversal + dw15-bound` (a=0) resp. `amgm-bound` (c=1,a=2); the premise of
   `#renewal` (`E[#S]=inf`) is supplied by `#expectation-diverges` in both routes. The premises stay local to the two steps (not in the root), as required.
   `ext:dw15-cone` is reached only through route 1. PASS (root, both routes, both shared steps). Only the AUTO-5 chain has a defect (F4: the ballot step
   bundles two claims and its note mis-indexes the identity `p(2j)=p(2j+1)`; the correct identity is `p(2j-1)=p(2j)=C(2j,j)4^{-j}`, which still gives the
   needed bound `>= 1/sqrt(2(k+1))` for all k via `C(2n,n)4^{-n} >= 1/sqrt(4n)`, n>=1).
2. **Lemma 3.2 is conditional on `lambda_n` critical.** Every consumer must receive this premise directly from `prop:3.5#cut-vertices` (T_m finite, `u_{T_m}`
   cut vertex). In the extracted graph only `lem:3.11#chain-limit` has that edge; the six other consumers (`branch-through-cut`, `thm:1.5#splitting`,
   `cor:3.8#geodesics-nested`, `cor:3.9#visits-once`, `cor:3.9#containment`, `lem:3.11#apply-2.13`) relied on a transitive route. Fixed in F6-F8, F12, F14, F15, F19.
3. **Thm 1.5 proof.** `thm:1.5#proof` is a correct AND of reduction, define-X, splitting, uniqueness, measurable version and the slice-A node
   `thm:1.5#admissible-sequence` (non-vacuity; footnote 3 is self-contained and does not need Prop 3.5). The AUTO-8 node needs more direct dependencies (F9).
   The extractor's `sec3#m1-witness` lost `x_0` (source L2097-2099: "`x_0` and `x_k` both vertices"), and `sec3#branch-through-cut` has wrong locators
   (L2104-L2109 is footnote 4 of Prop 3.5 interleaved with the page break; the argument is L2098-L2099 + L2107-L2110).
4. **Def 3.7 / Cors 3.8-3.10.** Leftmost infinite geodesic is an ordinary node (AUTO-12): confirmed, no frozen fields. Two defects: the NOTE of `def:3.7`
   claims a typo "Definition 2.14 for Def 3.7" in Cor 3.10; there is none (the only citation is in Cor 3.8, L2178, where `P_{k,m}` is a *finite* leftmost
   geodesic and Def 2.14 is the right reference; S3-T5 concerns the TeX `\Cref`, not the printed text); and `def:3.7#leftmost-well-defined` adds "`x` on the
   boundary" as a hypothesis, which Def 3.7 does not state. Scope remark for the orchestrator (not a node failure): `def:2.14#boundary-arc-directed` and the Lean
   anchor `def:leftmostGeodesic` are the finite Mullin instance `x1 -> x2`; Cors 3.8/3.9 use leftmost geodesics between *boundary vertices `x_k`, `u_{T_m}`* of
   the infinite map `m_{0,inf}` and of the finite map `m_{0,T_m}` (where `x_k` is not the apex). Those uses are outside what S2-P1 verified; recorded as
   SOURCE_GAP in F12 and should be seen by the global reviewer.
5. **Lemma 3.11 and Lemma 2.13.** The application is not closed in the extracted graph: Lemma 2.13 needs a *directed simple path in `(m_{0,T_m},E_{0,T_m})`*;
   the only place the paper establishes that the part of `P_k` before `u_{T_m}` lies in `E_{0,T_m}` is Cor 3.9 (`cor:3.9#containment`), which the apply node
   did not depend on. Also the witness "x_k != u_{T_m} for large m" (L2250-2253) is a different (stronger) witness than the Thm 1.5 `m_1(k)` and needs
   `min_{[0,T_m]} L -> -inf` (the `u_{T_m} = x_{-L(T_m)}` need not be distinct for consecutive m since the running minimum may not decrease), and
   "j(m) -> infinity" needs infinitely many *distinct* vertices `u_{T_m}` on a path that visits each vertex once. These are bridges the source asserts; they
   become `SOURCE_GAP` nodes (F18, F20). The edges of `first-exit` and of the lemma to `vertex-membership` are unnecessary (T exists because `b_j` is strictly increasing
   by (3.10); the hypothesis "x_k in m_{0,n}" is not otherwise used by the printed proof) and are removed.
6. **S3's findings.** S3-P2 (admissible sequence, b-c: J, reachability from `u_T`) covered by `thm:1.5#splitting`/`#uniqueness`/slice A; S3-P3 covered by
   `cor:3.9#containment` and `lem:3.11#apply-2.13` notes; S3-P4 covered by `cor:3.8#geodesics-nested` and `cor:3.9#leftmost-identification`; S3-Q1 (Z+ = {1,2,...}) respected;
   S3-Q5 recorded as note; S3-T1 (`dw15-bound`), T3 (`edge-structure`), T4 (`first-exit`), T5 (`cor:3.10#...`) recorded. S3-P1/T2/T6/Q2-Q4 belong to slice D.
7. **`ext:dw15-cone` / `prop:3.5#dw15-bound`.** Acceptable as an external leaf: the premise `V(x)>0`, `x=(1,1) in K^+` is discharged in the step (footnote 4), the "for n large" versus
   "for every n" difference is a recorded SOURCE_GAP (S3-T1). PASS.

## 1. Node verdicts

PASS ext:dw15-cone  (L2063-2064, L2100-2104)
PASS ext:strong-markov-walk  (L2039-2041)
PASS def:3.1  (L1984-L1995; locators within one line of the printed range, harmless)
PASS lem:3.2#edge-structure  (L2008-L2013)
PASS lem:3.2#boundary-decomposition  (L2014-L2017)
FAIL lem:3.2#exit-through-u_n: depends on `def:fui-mullin-map#V-exhaustion` (the exhaustion of `{x_k}` by `V(m_{0,j})`), which this step does not use; it needs `def:fui-mullin-map#increasing-union` (vertices of `m_{0,n}` inside the closed bounded component, vertices outside `m_{0,n}` outside it) (Fix F1)
PASS lem:3.2  (L2005-L2021; n=0 trivial case noted; premise "lambda_n critical" is the statement's own hypothesis)
PASS eq:3.1  (L2024-L2030)
FAIL def:simultaneousRunningMinTimes: STATEMENT_SOURCE L2031-L2034 omits the sentence that defines `S` and `#S` (L2035-L2036); anchor-table range L2036-L2050 is also off (cosmetic, anchor fields untouched) (Fix F2)
PASS def:3.3#T-k  (L2036-L2038)
PASS lem:3.4#stopping-time  (L2039-L2041)
FAIL lem:3.4#strong-markov-excursions: the deterministic claim "after `T_k<inf` the simultaneous running minimum times of Z are `T_k` + those of the shifted walk" is a reused intermediate claim (a plausible independent Lean lemma) hidden inside this step; make it its own node and depend on it (Fix F3, new node F3a)
PASS lem:3.4  (L2041-L2047)
PASS prop:3.5#reversal  (L2057-L2062)
PASS prop:3.5#expectation-diverges  (L2064-L2069; premise is local, discharged by both routes)
PASS prop:3.5#renewal  (L2070-L2075; premise `E[#S]=inf` local, discharged by `#expectation-diverges` through both routes)
PASS prop:3.5#dw15-bound  (L2063-L2064, L2100-L2104; SOURCE_GAP S3-T1 recorded)
PASS prop:3.5#horizontal-decoupling  (ERRATA AUTO-5 L53-L55; S3.md L84)
FAIL prop:3.5#ballot-bound: two independent claims in one step (the closed form `p(k)=C(k,floor(k/2))2^{-k}` from the reflection/ballot count, and the central-binomial inequality), and the NOTE's identity `p(2j)=p(2j+1)` is wrong (correct: `p(2j-1)=p(2j)`) (Fix F4, new node F4a)
PASS prop:3.5#amgm-bound  (S3.md L84; depends on `horizontal-decoupling` and `ballot-bound`; the ballot-formula node of F4a reaches it through `ballot-bound`)
PASS prop:3.5#route-dw15
PASS prop:3.5#route-ballot
PASS prop:3.5  (root; frozen fields match the table; hypotheses/quantifiers/conclusion agree with the printed statement and `Prop_3_5.lean`: `forall^ae omega, (S omega).Infinite`; OR over the two routes)
FAIL prop:3.5#cut-vertices: SOURCE_HYPOTHESES lists "hypothesis: all T_m finite (Prop 3.5)", i.e. adds a proof ingredient (the conclusion of its own dependency `prop:3.5`) as a premise (Fix F5)
FAIL sec3#m1-witness: conclusion drops `x_0` (source L2097-L2099 "`x_0` and `x_k` both vertices of `t_{0,T_{m_1(k)}}`"), hypotheses list "times T_m all finite" (proof ingredient), locators start one line early (Fix F6)
FAIL sec3#branch-through-cut: locators L2104-L2109 are the footnote-4 text and page break, the argument is L2098-L2099 + L2107-L2110; conclusion treats only `x_k` though both branches (`x_0` and `x_k`) are used in (3.6); Lemma 3.2's premise (`lambda_{T_m}` critical) has no direct edge to `prop:3.5#cut-vertices` (Fix F7)
PASS thm:1.5#reduction  (L2087-L2093)
PASS thm:1.5#define-X  (L2110-L2113)
FAIL thm:1.5#splitting: application of Lemma 3.2 at `n = T_{m_1(k)}` lacks the direct edge to `prop:3.5#cut-vertices` that discharges "`lambda_n` critical" (Fix F8)
PASS thm:1.5#uniqueness  (L2091-L2093; uses slice-A `thm:1.5#admissible-sequence`, which is self-contained via footnote 3)
FAIL thm:1.5#measurable-version: omits the dependencies that carry the content (the property of the explicit X is `#splitting`; measurability of `T_m` is `lem:3.4#stopping-time`/`def:3.3#T-k`; finite-time maps and SDP are `def:fui-mullin-map`/`def:sdpE`); STATEMENT_SOURCE should be the ruling AUTO-8, not the printed proof (Fix F9)
PASS thm:1.5#proof  (assembly; the root's frozen statement `Thm_1_5.lean` = a.s. unique `IsBusemann` function and a measurable version; both parts have a node)
FAIL def:3.7: STATEMENT_SOURCE L2141-L2151 should be L2142-L2153 (definition ends L2153); NOTE asserts a nonexistent typo in Cor 3.10 (Fix F10)
FAIL def:3.7#leftmost-well-defined: SOURCE_HYPOTHESES adds "x on the boundary" which Def 3.7 does not state (the arc "started from x" is part of the asserted conclusion); locator L2147-L2151 should end L2153 (Fix F11)
FAIL cor:3.8#geodesics-nested: no direct edge to `prop:3.5#cut-vertices` (premise of Lemma 3.2) nor to `sec3#m1-witness` (the range `m >= m_1(k)`); SOURCE_GAP should record that the leftmost geodesic `x_k -> u_{T_m}` in the infinite map is outside S2-P1's verified scope (Fix F12)
PASS cor:3.8#infinite-geodesic  (L2181-L2184)
FAIL cor:3.8: "in particular, a unique leftmost infinite geodesic" applies `def:3.7#leftmost-well-defined`, whose premise "`m_{0,inf}` is an infinite directed planar map with boundary" is supplied by `def:fui-mullin-map`; no such edge (Fix F13)
FAIL cor:3.9#visits-once: the proof uses "P_k is an infinite directed geodesic" (Def 3.7: every finite segment is a geodesic) and geodesic minimality (Def 2.14: no repeated vertex) and Lemma 3.2 with its premise; edges to `def:3.7`, `def:2.14`, `prop:3.5#cut-vertices` missing (Fix F14)
FAIL cor:3.9#containment: Lemma 3.2 used without the direct edge to `prop:3.5#cut-vertices` (Fix F15)
PASS cor:3.9#leftmost-identification  (L2203; SOURCE_GAP S3-P3/P4 recorded)
PASS cor:3.9  (L2185-L2203)
PASS cor:3.10#coalescence  (L2209-L2220)
FAIL cor:3.10#busemann-length-difference: "segments of `P_k`, `P_{k'}` are geodesics, so their lengths are SDP distances to w_j" and that the tail vertices are distinct comes from `cor:3.8` (P_k is an infinite geodesic), not from Cor 3.9, which does not assert geodesicity; edge missing (Fix F16)
PASS cor:3.10  (L2204-L2226)
FAIL lem:3.11#vertex-membership: the "iff" (x_k in `m_{0,n}` iff x_k in `V(m_{0,n})`) does not follow from "`V(m_{0,j})` increase to `{x_k}`" alone (only "if" is trivial); asserted bridge must carry `SOURCE_GAP:` (Fix F17)
FAIL lem:3.11#apply-2.13: Lemma 2.13 needs the part of `P_k` to be a directed simple path of `(m_{0,T_m},E_{0,T_m})`; supplied only by `cor:3.9#containment` (not a dependency); simplicity of a geodesic needs `cor:3.8`/`def:2.14`; Lemma 3.2's premise needs `prop:3.5#cut-vertices`; the witness "x_k in V(m_{0,T_m}), x_k != u_{T_m}" is not the node `sec3#m1-witness` (that one has only "x_k vertex") and needs its own SOURCE_GAP node; the finite map `m_{0,T_m}`/`E_{0,T_m}` needs `def:shifted-maps` (Fix F19, new node F18)
FAIL lem:3.11#chain-limit: "j(m) -> infinity as m -> infinity" is asserted; it needs infinitely many distinct vertices `u_{T_m}` on a path visiting each vertex once (`cor:3.9#visits-once`, new node F18); unflagged bridge (Fix F20)
FAIL lem:3.11#first-exit: unnecessary edge to `lem:3.11#vertex-membership` (T exists because the `b_j` of (3.10) are strictly increasing integers); hypothesis list cites "chain (3.10)" (a proof ingredient) (Fix F21)
FAIL lem:3.11: edge to `lem:3.11#vertex-membership` unnecessary (hypothesis "x_k in m_{0,n}" is a premise of the statement itself, not a dependency) (Fix F22)

## 2. Coverage verdicts

PASS inv:heading:L1962
PASS inv:L1968:section-setup
PASS inv:heading:L1976
PASS inv:cite:L1981:BG25
PASS inv:definition:3.1
FAIL inv:L1996:intrinsic-cut-vertex-remark: SOURCE range L1996-L2004 includes L2003-L2004 ("We require that a path ... half edges"), which is the Lemma 3.2 path convention and is recorded in `lem:3.2` hypotheses; remark itself is L1996-L2002 (the exclusion "never used" is correct) (Fix F23)
PASS inv:lemma:3.2
PASS inv:proof:L2008
PASS inv:L2022:coalescence-remark
PASS inv:eq:3.1
PASS inv:definition:3.3
PASS inv:eq:3.2
FAIL inv:lemma:3.4: disposition must include the new node `lem:3.4#shift-invariance` (Fix F24)
PASS inv:eq:3.3
PASS inv:proposition:3.5
PASS inv:proof:L2057
PASS inv:eq:3.4
PASS inv:cite:L2063:DW15
PASS inv:eq:3.5
PASS inv:L2070:geometric-count
PASS inv:L2100:footnote-4
PASS inv:remark:3.6
PASS inv:cite:L2079:Shi85
PASS inv:proof:L2087
PASS inv:L2090:reduction-to-m
PASS inv:L2091:uniqueness
PASS inv:cite:L2102:DW15
PASS inv:cite:L2103:DW15
PASS inv:eq:3.6
PASS inv:eq:3.7
PASS inv:eq:3.8
PASS inv:heading:L2136
FAIL inv:definition:3.7: SOURCE L2142-L2151 should end at L2153 (Fix F25)
PASS inv:corollary:3.8
PASS inv:proof:L2162
PASS inv:figure:16
PASS inv:corollary:3.9
PASS inv:proof:L2194
PASS inv:corollary:3.10
PASS inv:proof:L2209
PASS inv:lemma:3.11
FAIL inv:proof:L2241: disposition must include the new node `lem:3.11#m1-witness` (Fix F26)
PASS inv:eq:3.9
PASS inv:eq:3.10
PASS inv:AUTO-5:horizontal-decoupling
FAIL inv:AUTO-5:ballot-bound: disposition must include the new node `prop:3.5#ballot-formula` (Fix F27)
PASS inv:AUTO-5:amgm-bound
PASS inv:AUTO-5:route-ballot

Inventory completeness: every inventory row of slice C (INVENTORY.md rows `inv:heading:L1962` ... `inv:eq:3.10`) has a coverage record; no substantive claim or
proof paragraph of L1962-L2273 is missing from the inventory. Figure 15 (L1959) lies in slice B's range and is covered there.

## 3. Fixes

### F1 lem:3.2#exit-through-u_n

delete the EDGE line(s) to `def:fui-mullin-map#V-exhaustion`

```
DEPS: lem:3.2#edge-structure, lem:3.2#boundary-decomposition, def:fui-mullin-map#increasing-union
EDGE: lem:3.2#edge-structure | source/paper.txt#lem:3.2#proof@L2017-L2021 | paths in m_{0,inf} cross dt_{0,n} only through red edges at the vertex u_n; black edges cross only blue edges
EDGE: lem:3.2#boundary-decomposition | source/paper.txt#lem:3.2#proof@L2017-L2021 | dt_{0,n} is the closed curve whose crossings are excluded except at u_n
EDGE: def:fui-mullin-map#increasing-union | source/paper.txt#lem:3.2#proof@L2017-L2018 | m_{0,n} is embedded in m_{0,inf}: vertices of m_{0,n} lie in the closed bounded component of C minus dt_{0,n}, vertices of m_{0,inf} outside m_{0,n} in the unbounded one
```

### F2 def:simultaneousRunningMinTimes

```
STATEMENT_SOURCE: source/paper.txt#def:3.3@L2031-L2036
NOTE: Definition anchor. Display (3.2) mapped here. Z+ = positive integers, so 0 is not in S (S3-Q1); T_0:=0 is a convention (node def:3.3#T-k). The statement of the definition is L2031-L2036 (condition (3.2) and the sentence defining S and #S); the anchor table lists L2036-L2050, which also covers Lemma 3.4, and is not a source locator for this node.
```

### F3 lem:3.4#strong-markov-excursions

```
DEPS: lem:3.4#stopping-time, lem:3.4#shift-invariance, ext:strong-markov-walk, def:Step, def:walkLaw, def:3.3#T-k
EDGE: lem:3.4#stopping-time | source/paper.txt#lem:3.4@L2039-L2040 | T_j are stopping times, so the strong Markov property applies
EDGE: lem:3.4#shift-invariance | source/paper.txt#lem:3.4@L2041-L2047 | T_{k+1}-T_k is the first simultaneous running minimum time of the shifted walk Z(.+T_k)-Z(T_k), so it is a function of the shifted walk alone and has the law of T_1
EDGE: ext:strong-markov-walk | source/paper.txt#lem:3.4@L2039-L2040 | 'direct consequence of ... the strong Markov property of Z'
EDGE: def:Step | source/paper.txt#lem:3.4@L2041-L2047 | Z has i.i.d. steps
EDGE: def:walkLaw | source/paper.txt#lem:3.4@L2041-L2047 | Z has the law of the one-sided simple random walk
EDGE: def:3.3#T-k | source/paper.txt#lem:3.4@L2041-L2047 | excursion lengths T_j-T_{j-1}
```

### F3a new lem:3.4#shift-invariance

```
NODE: lem:3.4#shift-invariance
KIND: step
TITLE: Shift invariance of simultaneous running minimum times at a time T_k<infinity
STATEMENT_SOURCE: source/paper.txt#lem:3.4@L2039-L2041
PROOF_SOURCE: source/paper.txt#lem:3.4@L2039-L2041
CONTRACT_ID: C.lem.3.4.shift-invariance
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z=(L,R) a walk on Z^2 started at the origin; k>=0; T_k<infinity; Z' := Z(.+T_k)-Z(T_k)
SOURCE_QUANTIFIERS: for every walk path and every k with T_k<infinity (deterministic)
SOURCE_CONCLUSION: for n>T_k: n in S(Z) iff n-T_k in S(Z'); hence T_{k+j}-T_k equals the j-th simultaneous running minimum time of Z' for every j>=1 (in particular T_{k+1}-T_k = T_1(Z'))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:simultaneousRunningMinTimes, def:3.3#T-k
ROUTES: -
ROUTE_FOR: -
EDGE: def:simultaneousRunningMinTimes | source/paper.txt#lem:3.4@L2039-L2041 | n in S iff L(n), R(n) are running minima; at T_k both coordinates are at their running minimum, so the condition at n>T_k only involves Z on [T_k,n]
EDGE: def:3.3#T-k | source/paper.txt#lem:3.4@L2041-L2047 | T_k is the k-th element of S
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Expansion of the printed 'direct consequence of Definition 3.3'. Not a SOURCE_GAP (the source claims it is direct); exposed because it is a reused deterministic walk lemma used by Lemma 3.4 (and again in Lemma 4.5/4.7 of slice D).
```

### F4 prop:3.5#ballot-bound

```
TITLE: Central-binomial inequality: p(k) >= 1/sqrt(2(k+1))
SOURCE_HYPOTHESES: k>=0; p(k)=P[simple random walk of k steps stays >= 0] (closed form from prop:3.5#ballot-formula)
SOURCE_QUANTIFIERS: for all k>=0
SOURCE_CONCLUSION: p(k) >= 1/sqrt(2(k+1))
DEPS: prop:3.5#ballot-formula
EDGE: prop:3.5#ballot-formula | ERRATA.md#AUTO-5@L53-L55 | closed form of p(k) used in the inequality
NOTE: Not in the source: AUTO-5. Elementary inequality on central binomial coefficients (S3 checked k<=10^4). With p(2j-1)=p(2j)=C(2j,j)4^{-j} it reduces to C(2n,n)4^{-n} >= 1/sqrt(4n) for n>=1 (k=2n-1 and k=2n: 2(k+1)=4n resp. 4n+2) and p(0)=1; note the printed S3 line 'p(2j)=p(2j+1)' is mis-indexed. No external input.
```

### F4a new prop:3.5#ballot-formula

```
NODE: prop:3.5#ballot-formula
KIND: step
TITLE: Ballot/reflection count: P[simple random walk of k steps stays >= 0] = C(k,floor(k/2)) 2^{-k}
STATEMENT_SOURCE: ERRATA.md#AUTO-5@L53-L55
PROOF_SOURCE: review/source-audit/S3.md#prop-3.5-rederived@L84-L84
CONTRACT_ID: C.prop.3.5.ballot-formula
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k>=0; simple random walk on Z with steps +-1 started at 0
SOURCE_QUANTIFIERS: for all k>=0
SOURCE_CONCLUSION: P[S_1,...,S_k >= 0] = C(k,floor(k/2)) 2^{-k} =: p(k)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Not in the source: AUTO-5 (S3 states the formula without proof). Reflection principle / ballot theorem; the formula is not in Mathlib in this form.
```

### F5 prop:3.5#cut-vertices

```
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; T_m as in Definition 3.3
```

### F6 sec3#m1-witness

```
STATEMENT_SOURCE: source/paper.txt#thm:1.5#proof@L2097-L2099
PROOF_SOURCE: source/paper.txt#thm:1.5#proof@L2097-L2099
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; times T_m as in Definition 3.3
SOURCE_QUANTIFIERS: a.s., for every k in Z
SOURCE_CONCLUSION: there is m_1(k) in Z+ such that x_0 and x_k are both vertices of t_{0,T_m} and of m_{0,T_m} for all m>=m_1(k); for two indices m_2(k,k')=m_1(k) v m_1(k') works for x_0, x_k and x_{k'}
```

### F7 sec3#branch-through-cut

```
STATEMENT_SOURCE: source/paper.txt#thm:1.5#proof@L2098-L2110
PROOF_SOURCE: source/paper.txt#thm:1.5#proof@L2098-L2110
SOURCE_CONCLUSION: for x in {x_0,x_k}: the infinite branch in T_{0,inf} from x to infinity is an infinite directed path in (m_{0,inf},E_{0,inf}) and goes through u_{T_m}; hence there are finite directed paths from x_0 and from x_k to u_{T_m}
DEPS: lem:3.2, prop:3.5#cut-vertices, sec3#m1-witness, def:FutureVertex, def:fui-mullin-map
EDGE: lem:3.2 | source/paper.txt#thm:1.5#proof@L2098-L2108 | the infinite branch starts at a vertex of the finite map m_{0,T_m} and ends outside it, so it passes through the cut vertex u_{T_m}
EDGE: prop:3.5#cut-vertices | source/paper.txt#thm:1.5#proof@L2095-L2099 | lambda_{T_m} is critical (u_{T_m} boundary cut vertex), the premise of Lemma 3.2 at n=T_m
EDGE: sec3#m1-witness | source/paper.txt#thm:1.5#proof@L2097-L2099 | x_0 and x_k vertices of m_{0,T_m} for m>=m_1(k)
EDGE: def:FutureVertex | source/paper.txt#thm:1.5#proof@L2099-L2108 | orientation of the FUIST map: tree branches are directed paths (the left branch is singly oriented along its direction, other tree edges doubly oriented)
EDGE: def:fui-mullin-map | source/paper.txt#thm:1.5#proof@L2099-L2108 | T_{0,inf} is an infinite connected spanning tree; infinite branches
```

### F8 thm:1.5#splitting

```
DEPS: lem:3.2, prop:3.5#cut-vertices, thm:1.5#define-X, sec3#m1-witness, def:sdpE
EDGE: lem:3.2 | source/paper.txt#thm:1.5#proof@L2119-L2122 | every directed path to w_j beyond m_{0,T_{m_2}} passes through the cut vertex
EDGE: prop:3.5#cut-vertices | source/paper.txt#thm:1.5#proof@L2119-L2122 | lambda_{T_{m_1(k)}} and lambda_{T_{m_1(k')}} are critical, the premise of Lemma 3.2 at these n
EDGE: thm:1.5#define-X | source/paper.txt#thm:1.5#proof@L2124-L2132 | X(k), X(k') as defined by (3.6) are inserted into (3.7), (3.8)
EDGE: sec3#m1-witness | source/paper.txt#thm:1.5#proof@L2116-L2118 | m_2(k,k')=m_1(k) v m_1(k') and finiteness of m_{0,T_{m_2}}
EDGE: def:sdpE | source/paper.txt#thm:1.5#proof@L2124-L2132 | additivity SDP(x,w)=SDP(x,u)+SDP(u,w) when every directed path from x to w passes u
```

### F9 thm:1.5#measurable-version

```
STATEMENT_SOURCE: ERRATA.md#AUTO-8@L63-L67
PROOF_SOURCE: source/paper.txt#thm:1.5#proof@L2110-L2134
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7
SOURCE_CONCLUSION: there is a measurable X : (N -> Step) -> Z -> Z such that for a.e. omega, X(omega) satisfies the Busemann property of Theorem 1.5; X(omega)(k) is given by (3.6) with a fixed rule for m_1(k) (e.g. the first m with x_0, x_k vertices of m_{0,T_m}), extended by 0 off the a.s. event
DEPS: thm:1.5#define-X, thm:1.5#splitting, sec3#m1-witness, lem:3.4#stopping-time, def:3.3#T-k, def:fui-mullin-map, def:sdpE, def:walkLaw
EDGE: thm:1.5#define-X | source/paper.txt#thm:1.5#proof@L2110-L2113 | X is an explicit function of the walk through (3.6)
EDGE: thm:1.5#splitting | source/paper.txt#thm:1.5#proof@L2114-L2134 | the explicit X satisfies (1.5) for every admissible sequence on the a.s. event
EDGE: sec3#m1-witness | source/paper.txt#thm:1.5#proof@L2097-L2099 | a fixed rule for m_1(k): first index m with x_0, x_k in m_{0,T_m}
EDGE: lem:3.4#stopping-time | source/paper.txt#thm:1.5#proof@L2094-L2095 | T_m is a stopping time, hence a measurable function of the walk
EDGE: def:3.3#T-k | source/paper.txt#thm:1.5#proof@L2094-L2095 | the times T_m
EDGE: def:fui-mullin-map | source/paper.txt#thm:1.5#proof@L2110-L2113 | m_{0,T_m} depends measurably on the finite walk Z|[0,T_m]
EDGE: def:sdpE | source/paper.txt#thm:1.5#proof@L2110-L2113 | SDP in the finite-type data entering (3.6)
EDGE: def:walkLaw | source/paper.txt#thm:1.5#proof@L2086-L2087 | measure space of walks
NOTE: SOURCE_GAP: AUTO-8 (not in the printed proof): the frozen anchor additionally asserts existence of a measurable version, which the paper does not discuss; the measurability obligation (T_m, finite maps, SDP, joint measurability in (omega,k)) is exposed here. By splitting the property holds for any admissible rule for m_1, so choice-independence is not needed for existence; uniqueness is used only to identify the version with the paper's X.
```

### F10 def:3.7

```
STATEMENT_SOURCE: source/paper.txt#def:3.7@L2142-L2153
EDGE: def:2.14 | source/paper.txt#def:3.7@L2142-L2147 | directed geodesic for finite segments
EDGE: def:planar-map-boundary | source/paper.txt#def:3.7@L2147-L2153 | planar map with boundary
NOTE: AUTO-12: ordinary node, not a frozen anchor. The only printed citation of Def 2.14 near Section 3.2 is in the proof of Cor 3.8 (L2178), for the FINITE leftmost geodesics P_{k,m}, and is correct; S3-T5's remark concerns a TeX \Cref label, not a typo in the printed text.
```

### F11 def:3.7#leftmost-well-defined

```
STATEMENT_SOURCE: source/paper.txt#def:3.7@L2147-L2153
PROOF_SOURCE: source/paper.txt#def:3.7@L2147-L2153
SOURCE_HYPOTHESES: (M,E) an infinite directed planar map with boundary; x a vertex of M; the set of infinite directed geodesics from x to infinity is nonempty
SOURCE_CONCLUSION: the union of all infinite directed geodesics from x to infinity forms a directed planar map with boundary and has a unique directed infinite boundary arc started at x with the union on its right
EDGE: def:3.7 | source/paper.txt#def:3.7@L2147-L2153 | the object being asserted well defined
EDGE: def:2.14#boundary-arc-directed | source/paper.txt#def:3.7@L2147-L2153 | finite analogue: the clockwise boundary arc of the union of geodesics is a directed path
```

### F12 cor:3.8#geodesics-nested

```
DEPS: sec3#branch-through-cut, prop:3.5#cut-vertices, sec3#m1-witness, lem:3.2, def:leftmostGeodesic, def:2.14
EDGE: sec3#branch-through-cut | source/paper.txt#cor:3.8#proof@L2172-L2176 | existence of finite directed paths from x_k to u_{T_m}, so P_{k,m} is defined
EDGE: prop:3.5#cut-vertices | source/paper.txt#cor:3.8#proof@L2162-L2164 | lambda_{T_m} critical, the premise of Lemma 3.2
EDGE: sec3#m1-witness | source/paper.txt#cor:3.8#proof@L2164-L2167 | the range m>=m_1(k)
EDGE: lem:3.2 | source/paper.txt#cor:3.8#proof@L2178-L2179 | every path from x_k to u_{T_{m'}} passes through u_{T_m}
EDGE: def:leftmostGeodesic | source/paper.txt#cor:3.8#proof@L2176-L2181 | P_{k,m} is the leftmost directed geodesic (Def 2.14) and is unique
EDGE: def:2.14 | source/paper.txt#cor:3.8#proof@L2176-L2181 | directed geodesic
NOTE: SOURCE_GAP: S3-P4 (restriction of the leftmost geodesic to the part before a cut vertex is the leftmost geodesic of that part: stated as 'from the uniqueness of leftmost directed geodesics' without proof; follows from geodesics being concatenations at the cut vertex). Scope: the leftmost geodesic from the boundary vertex x_k to the boundary vertex u_{T_m} of the infinite map m_{0,inf} is outside the instance (x1 -> x2 of a finite Mullin map) for which def:2.14#boundary-arc-directed (S2-P1) records the planar-map-with-boundary claim; the source uses Def 2.14 here without argument.
```

### F13 cor:3.8

```
DEPS: cor:3.8#infinite-geodesic, def:3.7#leftmost-well-defined, prop:3.5, sec3#m1-witness, def:fui-mullin-map
EDGE: cor:3.8#infinite-geodesic | source/paper.txt#cor:3.8#proof@L2181-L2184 | existence
EDGE: def:3.7#leftmost-well-defined | source/paper.txt#cor:3.8@L2158-L2161 | 'in particular' uniqueness of the leftmost infinite geodesic (the set of infinite geodesics is nonempty by the existence part)
EDGE: prop:3.5 | source/paper.txt#cor:3.8#proof@L2162-L2164 | T_m all finite
EDGE: sec3#m1-witness | source/paper.txt#cor:3.8#proof@L2164-L2167 | m_1(k) with x_k a vertex of m_{0,T_{m_1(k)}}
EDGE: def:fui-mullin-map | source/paper.txt#cor:3.8@L2157-L2161 | m_{0,inf} is an infinite directed planar map with boundary, the premise of the uniqueness claim of Def 3.7
```

### F14 cor:3.9#visits-once

```
DEPS: lem:3.2, prop:3.5#cut-vertices, cor:3.8, def:3.7, def:2.14
EDGE: lem:3.2 | source/paper.txt#cor:3.9#proof@L2194-L2195 | P_k starts in the finite map m_{0,T_m} and is infinite, so it passes through u_{T_m}
EDGE: prop:3.5#cut-vertices | source/paper.txt#cor:3.9#proof@L2194-L2195 | lambda_{T_m} critical, the premise of Lemma 3.2
EDGE: cor:3.8 | source/paper.txt#cor:3.9#proof@L2194-L2195 | P_k is an infinite directed geodesic
EDGE: def:3.7 | source/paper.txt#cor:3.9#proof@L2194-L2195 | every finite segment of P_k is a directed geodesic
EDGE: def:2.14 | source/paper.txt#cor:3.9#proof@L2194-L2195 | a second visit would give a segment of positive length from u_{T_m} to u_{T_m}, contradicting minimality (remark L1465-L1468)
```

### F15 cor:3.9#containment

```
DEPS: cor:3.9#visits-once, lem:3.2, prop:3.5#cut-vertices, def:shifted-maps, def:time-pair#window-rule
EDGE: cor:3.9#visits-once | source/paper.txt#cor:3.9#proof@L2198-L2199 | second visit of u_{T_m} excluded
EDGE: lem:3.2 | source/paper.txt#cor:3.9#proof@L2195-L2199 | every re-entry/exit goes through u_{T_m}
EDGE: prop:3.5#cut-vertices | source/paper.txt#cor:3.9#proof@L2195-L2199 | lambda_{T_m} critical, the premise of Lemma 3.2
EDGE: def:shifted-maps | source/paper.txt#cor:3.9#proof@L2196-L2201 | the maps m_{0,T_m}, m_{T_m,inf} and orientations E_{0,T_m}, E_{T_m,inf}
EDGE: def:time-pair#window-rule | source/paper.txt#cor:3.9#proof@L2196-L2201 | darts of P_k belong to E_{0,T_m} resp. E_{T_m,inf} (dart identification via time pairs)
```

### F16 cor:3.10#busemann-length-difference

```
DEPS: cor:3.10#coalescence, thm:1.5, def:IsBusemann, cor:3.9, cor:3.8
EDGE: cor:3.10#coalescence | source/paper.txt#cor:3.10#proof@L2221-L2224 | the common tail supplies the sequence (w_j)
EDGE: thm:1.5 | source/paper.txt#cor:3.10#proof@L2221-L2224 | the Busemann function X and property (1.5)
EDGE: def:IsBusemann | source/paper.txt#cor:3.10#proof@L2221-L2224 | (1.5) with the sequence (w_j) of distinct vertices reachable from x_k and x_{k'}
EDGE: cor:3.9 | source/paper.txt#cor:3.10#proof@L2221-L2226 | each of P_k, P_{k'} visits u_{T_{m_2}} once and shares the tail
EDGE: cor:3.8 | source/paper.txt#cor:3.10#proof@L2221-L2226 | P_k, P_{k'} are infinite directed geodesics: segments are geodesics (lengths are SDP distances to w_j) and the tail vertices are distinct
```

### F17 lem:3.11#vertex-membership

```
NOTE: SOURCE_GAP: the 'hence' of the source (x_k lies in m_{0,n} iff x_k in V(m_{0,n})) is not a consequence of 'V(m_{0,j}) increase to {x_k}' alone: only 'if' is immediate; 'only if' needs that a vertex of m_{0,n} that is a boundary vertex of m_{0,inf} already lies in V(m_{0,n}). S3 (Lemma 3.11 paragraph) verifies the instances needed (x_{-j} on the left arc, x_k, k>0, via a half edge). Recalled from 'below Lemma 2.12'; the exhaustion is the slice-B SOURCE_GAP node.
```

### F18 new lem:3.11#m1-witness

```
NODE: lem:3.11#m1-witness
KIND: step
TITLE: Choice of m_1(k) for Lemma 3.11: x_k in V(m_{0,T_m}) and x_k != u_{T_m} for all m>=m_1(k); infinitely many distinct u_{T_m}
STATEMENT_SOURCE: source/paper.txt#lem:3.11#proof@L2250-L2253
PROOF_SOURCE: source/paper.txt#lem:3.11#proof@L2250-L2253
CONTRACT_ID: C.lem.3.11.m1-witness
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; times T_m as in Definition 3.3; k in Z
SOURCE_QUANTIFIERS: a.s., for every k in Z
SOURCE_CONCLUSION: there is m_1(k) in Z+ such that for all m>=m_1(k): x_k is a vertex of V(m_{0,T_m}) and x_k != u_{T_m}; the vertices u_{T_m}, m>=0, take infinitely many distinct values
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:3.5#cut-vertices, lem:3.11#vertex-membership, lem:2.20, def:xVertex, eq:2.27
ROUTES: -
ROUTE_FOR: -
EDGE: prop:3.5#cut-vertices | source/paper.txt#lem:3.11#proof@L2250-L2251 | T_m finite and T_m -> infinity
EDGE: lem:3.11#vertex-membership | source/paper.txt#lem:3.11#proof@L2241-L2244 | x_k in V(m_{0,T_m}) once x_k is a vertex of m_{0,T_m}
EDGE: lem:2.20 | source/paper.txt#lem:3.11#proof@L2244-L2246 | u_{T_m} = x_{-L(T_m)} with L(T_m) the running minimum
EDGE: def:xVertex | source/paper.txt#lem:3.11#proof@L2250-L2253 | the x_{-j}, j>=0, are pairwise distinct, x_k equals at most one of them
EDGE: eq:2.27 | source/paper.txt#lem:3.11#proof@L2250-L2253 | liminf L = -infinity a.s., so the running minimum L(T_m) tends to -infinity along T_m -> infinity
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-C/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: the source says 'since T_m -> infinity there exists m_1(k) such that ... x_k != u_{T_m}'. T_m -> infinity alone does not give it: consecutive cut times may have the same running minimum, so u_{T_m} = x_{-L(T_m)} may repeat; one needs L(T_m) -> -infinity (recurrence of L, S3-P2(d)) and that x_k coincides with at most one x_{-j}. Differs from the witness of Theorem 1.5 (sec3#m1-witness), which only needs x_k a vertex of m_{0,T_m}.
```

### F19 lem:3.11#apply-2.13

```
DEPS: lem:2.13, lem:3.2, prop:3.5#cut-vertices, cor:3.8, cor:3.9#containment, def:time-pair#infinite, def:fui-mullin-triangulation, def:shifted-maps, lem:3.11#m1-witness, def:boundary-sets
EDGE: lem:2.13 | source/paper.txt#lem:3.11#proof@L2254-L2257 | time pairs along a directed simple path from V to V-bar are ordered
EDGE: lem:3.2 | source/paper.txt#lem:3.11#proof@L2252-L2254 | P_k goes through u_{T_m}
EDGE: prop:3.5#cut-vertices | source/paper.txt#lem:3.11#proof@L2252-L2254 | lambda_{T_m} critical, the premise of Lemma 3.2
EDGE: cor:3.8 | source/paper.txt#lem:3.11#proof@L2247-L2249 | the leftmost infinite geodesic P_k and its darts; a geodesic is a simple path (hypothesis of Lemma 2.13)
EDGE: cor:3.9#containment | source/paper.txt#lem:3.11#proof@L2254-L2256 | the part of P_k from x_k to u_{T_m} is a directed path in (m_{0,T_m},E_{0,T_m}), the finite directed map to which Lemma 2.13 is applied
EDGE: def:time-pair#infinite | source/paper.txt#lem:3.11#proof@L2247-L2250 | time pairs of the darts of E_{0,inf}; head of the dart with pair (a,b) is u_b
EDGE: def:fui-mullin-triangulation | source/paper.txt#lem:3.11#proof@L2244-L2246 | u_j is the red endpoint of the j-th active edge lambda_j
EDGE: def:shifted-maps | source/paper.txt#lem:3.11#proof@L2254-L2256 | the finite directed Mullin map (m_{0,T_m},E_{0,T_m})
EDGE: lem:3.11#m1-witness | source/paper.txt#lem:3.11#proof@L2250-L2253 | m_1(k) with x_k in V(m_{0,T_m}) and x_k != u_{T_m} for m>=m_1(k)
EDGE: def:boundary-sets | source/paper.txt#lem:3.11#proof@L2254-L2256 | V(m_{0,T_m}) and V-bar(m_{0,T_m}) as the endpoint hypotheses of Lemma 2.13
```

### F20 lem:3.11#chain-limit

```
DEPS: lem:3.11#apply-2.13, prop:3.5#cut-vertices, lem:3.11#m1-witness, cor:3.9#visits-once
EDGE: lem:3.11#apply-2.13 | source/paper.txt#lem:3.11#proof@L2258-L2262 | (3.9) for every large m; consistent as the darts are those of the same P_k
EDGE: prop:3.5#cut-vertices | source/paper.txt#lem:3.11#proof@L2258-L2259 | T_m -> infinity so m can be taken arbitrarily large
EDGE: lem:3.11#m1-witness | source/paper.txt#lem:3.11#proof@L2259-L2260 | the u_{T_m} take infinitely many distinct values
EDGE: cor:3.9#visits-once | source/paper.txt#lem:3.11#proof@L2259-L2260 | P_k visits each u_{T_m} exactly once, so distinct u_{T_m} sit at unboundedly large positions j(m)
NOTE: SOURCE_GAP: 'since j(m) -> infinity as m -> infinity' is asserted: j(m) is the position of u_{T_m} on P_k, unbounded because infinitely many distinct vertices u_{T_m} lie on a path that visits each of them once. Limit passage; display (3.10) mapped here.
```

### F21 lem:3.11#first-exit

delete the EDGE line(s) to `lem:3.11#vertex-membership`

```
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; k in Z; n in Z>=0 with x_k a vertex of m_{0,n}; a_j, b_j the time pairs of the successive darts of P_k
DEPS: lem:3.11#chain-limit, def:time-pair#window-rule, def:shifted-maps
EDGE: lem:3.11#chain-limit | source/paper.txt#lem:3.11#proof@L2263-L2273 | (3.10): b_j strictly increasing integers, so the smallest T with b_T>n exists
EDGE: def:time-pair#window-rule | source/paper.txt#lem:3.11#proof@L2263-L2273 | membership of darts e_(a,b) in E_{0,n} and E_{n,inf} (AUTO-4: black darts need a>n)
EDGE: def:shifted-maps | source/paper.txt#lem:3.11#proof@L2263-L2273 | (m_{n,inf},E_{n,inf}) and (m_{0,n},E_{0,n})
```

### F22 lem:3.11

delete the EDGE line(s) to `lem:3.11#vertex-membership`

```
DEPS: lem:3.11#apply-2.13, lem:3.11#first-exit, cor:3.8
EDGE: lem:3.11#apply-2.13 | source/paper.txt#lem:3.11#proof@L2244-L2257 | time-pair chain
EDGE: lem:3.11#first-exit | source/paper.txt#lem:3.11#proof@L2263-L2273 | the conclusion
EDGE: cor:3.8 | source/paper.txt#lem:3.11@L2227-L2229 | P_k exists and goes to infinity
NOTE: Used in Lemma 4.2/Prop 4.4 (slice D) and Section 6. The hypothesis 'x_k is a vertex of m_{0,n}' is a premise of the statement; the printed proof uses it only through the identification of T (the first dart outside E_{0,n}) and never needs vertex-membership (that step feeds lem:3.11#m1-witness).
```

### F23 inv:L1996:intrinsic-cut-vertex-remark

```
SOURCE: source/paper.txt#def:3.1#remark@L1996-L2002
```

### F24 inv:lemma:3.4

```
DISPOSITION: NODE lem:3.4, lem:3.4#stopping-time, lem:3.4#strong-markov-excursions, lem:3.4#shift-invariance
```

### F25 inv:definition:3.7

```
SOURCE: source/paper.txt#def:3.7@L2142-L2153
```

### F26 inv:proof:L2241

```
DISPOSITION: NODE lem:3.11#vertex-membership, lem:3.11#m1-witness, lem:3.11#apply-2.13, lem:3.11#chain-limit, lem:3.11#first-exit
REASON: V(m) membership; witness m_1(k); application of Lemma 2.13; limit; first exit time
```

### F27 inv:AUTO-5:ballot-bound

```
DISPOSITION: NODE prop:3.5#ballot-bound, prop:3.5#ballot-formula
REASON: AUTO-5: closed form of p(k) and the inequality p(k) >= 1/sqrt(2(k+1))
```
