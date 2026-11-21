# Slice D topology review

REVIEWER: reviewer-D/sonnet
SLICE: D (`source/paper.txt:L2274-L3093`, Section 4; records with `EXTRACTOR: extractor-D/sonnet`)
DATE: 2026-11-21

## 0. Header

Scope: all 65 node records with `EXTRACTOR: extractor-D/sonnet` in the merged `DEPGRAPH.md` (63 ordinary, 2 external `ext:hewitt-savage`, `ext:backward-martingale`) and all 72 coverage records of `DEPGRAPH_COVERAGE.md` with that extractor.

Spans re-read: `source/paper.txt` L2274-L3093 in full (every EDGE locator and every statement field was compared with the printed text); L452-L495 (Theorem 1.7 statement and footnote 3); TeX `Increments.tex` around the proof of Lemma 4.2 (to resolve the overline/underline arcs lost in the transcript); `ERRATA.md` (AUTO-6, AUTO-7, AUTO-8, AUTO-12); `review/source-audit/S3.md` Part B (Lemmas 4.2-4.7, Prop 4.4, Thm 1.7(1)-(4)) and Part C (S3-P1..P7, Q1-Q5, T1-T6); `graph/EXTRACTION_SPEC.md`, `graph/INVENTORY.md` (slice D rows), `graph/anchor-table.md`; the merged records of the cross-slice nodes cited by slice D (`lem:3.2`, `lem:3.4`, `lem:3.11`, `cor:3.8`-`cor:3.10`, `def:3.7`, `prop:3.5#cut-vertices`, `def:3.3#T-k`, `def:simultaneousRunningMinTimes`, `lem:2.11`/`2.12`/`2.19`/`2.20`/`2.21`, `lem:2.18#c-finite`, `def:boltzmannLaw`, `def:fui-mullin-map` and children, `def:time-pair#infinite`/`#window-rule`, `def:shifted-maps`, `thm:1.5` and children, `thm:1.7.1`-`thm:1.7.4`). Statement parts of frozen files were not needed (slice D owns no anchor; all 65 records have `FROZEN_*: -`, correctly). No Lean was run, no file other than this report was written.

Mechanical checks (script): every DEPS entry has exactly one EDGE and conversely (65/65 records consistent); every DEPS target exists in the merged graph; no `def:3.3` (unrenamed) reference remains in slice D; no cycle among slice-D nodes; slice A's `thm:1.7.k` depend on the four `#proof` nodes; slice-D nodes are depended on by `lem:5.1#geodesics-persist`, `lem:5.3#right-nonpos`, `eq:6.35` (only `lem:4.2`, `eq:4.3`; both exist). Every slice-D node is mapped by some coverage item except the two externals (not mapped by any item; consistent with other slices, not a failure).

Tally: nodes 65 = 34 PASS + 31 FAIL (plus 2 new nodes proposed: `lem:4.2#leftmost-in-submap`, `def:4.1#Pj-determined-by-map`); coverage items 72 = 66 PASS + 6 FAIL; 33 node fixes (F1-F33, F10 and F33 are new nodes) and 6 coverage fixes (F34-F39).

### Rulings on the points flagged for this review

1. **Extractor uncertainty 1 (`ext:strong-markov-walk`).** Resolved: the node exists in the merged graph (owned by slice C, PASS in the slice-C review); slice D only cites it. Note that Lemma 4.2's conclusion also needs it (F9/F10).
2. **Uncertainty 2 (`def:simultaneousRunningMinTimes`).** Resolved by the orchestrator rename; all D references use the anchor. However the anchor defines only the set S (Def 3.3 display (3.2)); the k-th element T_k and T_0=0 are the node `def:3.3#T-k`. Every slice-D node that uses T_k, T_{k_m} must depend on `def:3.3#T-k` (F15, F21, F23, F24).
3. **Uncertainty 3 (`def:time-pair#infinite`).** Ruling: no direct edge to `#infinite` (the window rule `def:time-pair#window-rule` already depends on it), but every step that relies on the S3-P3 dart identification of sub-maps with darts of m_{0,inf} must carry an explicit edge to `def:time-pair#window-rule`: `lem:4.2#P-minus-k`, `#P-plus-k`, the new `lem:4.2#leftmost-in-submap`, `lem:4.3#map-decomposition`, `lem:4.6#restriction-well-defined`, `#identify-finite-maps`, `lem:4.7#sdp-additivity`, `#sdp-sum` (`lem:4.3#cross-edges` already has it).
4. **Uncertainty 4 (Def 4.1 granularity; `def:4.1#noncrossing-geodesics`).** Accepted: it is an ordinary step with PROOF_SOURCE in the Thm 1.7(2) proof (L2648-2651), used by Thm 1.7(1) and (2). The ID is misleading but harmless; the coverage items that contain its source (`inv:proof:L2648`, `inv:proof:L2675`) must list it (F36, F37). It is a planar-topology claim stated without proof and is correctly tagged in its NOTE.
5. **Uncertainty 5 (cut-independence for k<0, k>0).** Accepted: `thm:1.7.1#cut-independence` depends on `thm:1.7.1#joint-independence-at-stopping-times`, `lem:4.3` (identities (4.5)) and `prop:4.4` (k=0). The three-piece structure (prefix, left, right at tau_{-k} for k<0 and eta_k for k>0) matches L2693-2721. The E^cross gap is correctly tagged (S3-Q3). PASS.
6. **Uncertainty 6 (geometric tail).** Accepted without an external node: the 1/4 chance per visit is Markov at deterministic times plus the geometric large deviation, below the step threshold; the constant c_1 = log(4/3) is absolute (S3-Q4). PASS.
7. **Uncertainty 7 (typo at L2532).** The extractor's reading 'dL read as dR' is WRONG. The TeX (`Increments.tex` line 121-122) reads: boundary of t_{0,eta_k} = lambda_0, pll t_{0,eta_k} (contained in pll t_{0,inf}), pul t_{0,eta_k} (only red edges), lambda_{eta_k}, plr t_{0,eta_k}; the exit is through pul, z is the first hit of pul, and P_C returns to x_k along pul (the red arc, singly oriented towards x_k). The transcript loses the overline/underline, so all arcs print as dL. The only real typo is in the sentence 'some point on P_k after x_k that also lies on pll' (TeX), which must be read pul. See F8.
8. **AUTO-6 induction.** `thm:1.7.1#induction-mutual` is correct: the cut at k_1 gives sigma(D_j, j<=k_1) independent of sigma(D_j, j>k_1) (measurability node + cut-independence), D_{k_1} is measurable for the first, (D_{k_2},...,D_{k_n}) for the second, induction on n. SOURCE_GAP tag correct. The only defect of the four-node chain is the AUTO-8 scoping of X (F3, F4, F14, F31, F32) and the shared 'P_j determined by the map' bridge (F13, F31, F33).
9. **AUTO-8 (measurable version).** (3) and (4) use only the Busemann property (1.5) of the given X, which is non-vacuous only through footnote 3 (`thm:1.5#admissible-sequence`): added (F2, F4). (1) and (2) go through `cor:3.10`, whose `#busemann-length-difference` step already shows the length-difference formula for any X satisfying (1.5) (it takes the tail of P_k as the admissible sequence), so no uniqueness (`thm:1.5#uniqueness`) is needed inside slice D; the four assembly nodes only have to carry the hypothesis 'X measurable, a.s. Busemann' in SOURCE_HYPOTHESES (F3, F4, F14, F31/F32).
10. **Prop 4.4 and AUTO-12.** `prop:4.4` is an ordinary `proposition` node with `FROZEN_*: -` (PASS). The backward-martingale step is `ext:backward-martingale` (new ID, accepted; statement correct) and Hewitt-Savage is applied to the i.i.d. excursions X_j, not to the steps of Z (S3-P5). The independence at s and exhaustion steps are correct in structure; only the cut-vertex dependencies need sharpening (F28-F30).
11. **Lemmas 4.5-4.7 (conditional law = free Boltzmann law; S3).** `lem:4.5#mullin-restriction` correctly records that the law obtained is the free law (2.18) (all walks of A_{l,r}), consistent with `def:boltzmannLaw` and `lem:2.19` (E1). The cross-slice note is confirmed: `lem:4.5`, `lem:4.5#conditional-law` and `lem:4.5#mullin-restriction` need `lem:2.18#c-finite` (F16-F18). Lemma 3.2 premise (criticality of lambda_{T_{k_m}}) is not discharged at three D-applications (F20, F22, F25) although slice C's ruling 2 requires every consumer to take it from `prop:3.5#cut-vertices`. Cor 3.9's premise 'x_k is a vertex of m_{0,T_m}' is trivially met for k=0 in `lem:4.6#P0-prefix` (PASS).
12. **Cross-slice notes for `lem:4.2#P-plus-k`/`#P-minus-k`.** `lem:2.11` and `lem:2.12` are applied to the FINITE map m_{0,eta_k} (the cycle P_C lives in (m_{0,eta_k}, E_{0,eta_k})), so the direct edges to `lem:2.11` and `lem:2.12` are correct and need not go through `def:fui-mullin-map#topological-lemmas`. For m_{0,inf} the orchestrator-added edge `sec4#boundary-arcs-directed -> def:fui-mullin-map#topological-lemmas` is correct (the arc claim passes from m_{0,n} to the infinite map).
13. **S3 section-4 findings.** P1 (AUTO-6) done; P3 covered by notes, now with edges (F7, F8, F10, F12, F19, F20, F22, F25); P5 tagged (F23); P6 tagged (limit-m, exhaustion-s); P7 tagged (identify-finite-maps); Q2 (conditioning only as the factorization (4.14) plus the discrete conditional law) respected by `lem:4.5#factorization`; Q3 tagged; T2 (pur vs pul) added in F12; T6 added in F8. Note an unflagged notational collision: Z_m in (4.13) is the future shifted to start at (0,0) while Z_m in (4.19) is the unshifted future Z(j+T_{k_m}); the sigma-algebra Z|[T_{k_m},inf) of Lemma 4.5/(4.18) is the latter (it carries Z(T_{k_m}), so E_m in (4.28) is F_m-measurable); recorded in F16 NOTE.

## 1. Node verdicts

PASS sec4#fuist-vs-fui-mullin-map
PASS sec4#boundary-arcs-directed
PASS thm:1.7.3#green-edge-chain
FAIL thm:1.7.3#edges-oriented: third case (black e_j on the right boundary arc via an infinite path in the external face, Figure 17 right) and the ordering of u_{k,j-1}, u_{k,j} along dL are asserted from the figure; per spec s6 an asserted bridge needs a SOURCE_GAP tag (Fix F1)
FAIL thm:1.7.3#directed-path-bound: (4.1) is read from the Busemann property (1.5), which is vacuous unless an admissible sequence (w_j) reachable from x_k and x_{k+1} exists (S3-P2(a), footnote 3 = thm:1.5#admissible-sequence); the triangle inequality step is not marked; missing DEPS thm:1.5#admissible-sequence (Fix F2)
PASS thm:1.7.3#d-count
PASS thm:1.7.3#geometric-tail
FAIL thm:1.7.3#proof: SOURCE_HYPOTHESES drops the AUTO-8 premise on X (any measurable, a.s.-Busemann X); the proof uses only the Busemann property of that X (Fix F3)
FAIL thm:1.7.4#proof: missing DEPS thm:1.5#admissible-sequence (same reason as thm:1.7.3#directed-path-bound); SOURCE_HYPOTHESES drops the AUTO-8 premise on X (Fix F4)
PASS eq:4.3
FAIL eq:4.3#active-edge-times: the claim that step eta_k of the Mullin procedure adds the blue triangle (x_k,y_{k-1},y_k) is a statement about Definition 2.1, not only about t_{0,infinity}; missing DEPS def:MullinTriangulation.ofWalk (Fix F5)
FAIL def:4.1#interface-sets: P_k meeting dL t_{0,infinity} infinitely often (needed for the bounded/unbounded components of C minus I_k) is Cor 3.9 plus the cut vertices of Prop 3.5 (L2408-2409); DEPS cite only the root prop:3.5, not the cut-vertex step prop:3.5#cut-vertices and cor:3.9 (Fix F6)
PASS def:4.1#edge-conventions
PASS def:4.1
PASS def:4.1#remarks
PASS def:4.1#noncrossing-geodesics
FAIL lem:4.2#P-minus-k: missing DEPS: cor:3.8 (existence of P_{-k}; premise of Lemma 3.11), def:orientation (singly oriented dL edge), def:MullinTriangulation.ofWalk (Mullin procedure, L2515-2517), def:time-pair#window-rule (S3-P3 dart identification, extractor uncertainty 3) (Fix F7)
FAIL lem:4.2#P-plus-k: missing DEPS cor:3.8, def:time-pair#window-rule; the notation dL t_{0,eta_k} in SOURCE_CONCLUSION conflates the lower-left arc (pll) with the upper-left red arc (pul) that the cycle P_C uses (TeX: pul); the extractor's 'typo dL->dR' reading of L2532 is wrong (TeX: pul); S3-T6 (part of P_k before z lies in E_{0,eta_k} needs Lemma 3.11's chain, not only the choice of z) and the unproved 'clockwise' are not tagged SOURCE_GAP (Fix F8)
FAIL lem:4.2: the 'Conclusion' (L2557-2560) is not a trivial consequence of uniqueness: uniqueness of the leftmost geodesic in the SHIFTED map needs Cor 3.8 for the shifted walk (strong Markov at tau_k, eta_k, simultaneously a.s. in k), and P_k a geodesic of the full map lying in the sub-map must be shown to be a (leftmost) geodesic of the sub-map; missing bridge step and ext:strong-markov-walk (Fix F9 + F10)
PASS lem:4.3#shifted-geodesic-maps
PASS lem:4.3#law-claim
PASS lem:4.3#cross-edges
FAIL lem:4.3#orientation-on-Pk: SOURCE_CONCLUSION over-claims: it states the whole equality E^{-k,R}_{0,inf} = E^R_{tau_k,inf} u E_{0,tau_k} u E^cross (that is lem:4.3#map-decomposition); the source subtlety (L2626-2638) is only that edges of P_{-k} carry the same single orientation on both sides (Fix F11)
FAIL lem:4.3#map-decomposition: S3-P3 identification of sub-map darts with darts of m_{0,inf} is asserted (SOURCE_GAP note) but no edge to def:time-pair#window-rule (extractor uncertainty 3); NOTE should also record S3-T2 (pur vs pul typo in the Fig 21 caption) (Fix F12)
PASS lem:4.3
FAIL thm:1.7.2#increment-determined: lumps the unproved bridge 'P_k, P_{k-1} are determined by the geodesic map in a way independent of k' with Cor 3.10; per spec s6 the bridge is a separate SOURCE_GAP step (it needs intrinsic recoverability of P_j inside M^{k,L} and Lemma 4.2 for the shifted walk at tau_{|k|}); also shared with thm:1.7.1#measurability (Fix F13)
PASS thm:1.7.2#equal-laws
FAIL thm:1.7.2#proof: SOURCE_HYPOTHESES drops the AUTO-8 premise on X (Fix F14)
FAIL eq:4.6: T_k (k-th positive simultaneous running minimum time, T_0=0) is the node def:3.3#T-k, not the anchor def:simultaneousRunningMinTimes (which defines only the set S) (Fix F15)
PASS lem:4.5#setup
PASS lem:4.5#factorization
FAIL lem:4.5#conditional-law: (4.16)-(4.17) divide by sum over A_{l,r} of 4^{-len(w)} = C_{l,r}; positivity and finiteness is lem:2.18#c-finite (cross-slice note); missing DEPS lem:2.18#c-finite and lem:4.5#setup (A_{l,r}) (Fix F16)
FAIL lem:4.5#mullin-restriction: the Boltzmann law of Def 2.17 is a probability law only if 0<C_{l,r}<infinity: missing DEPS lem:2.18#c-finite; missing lem:4.5#setup (A_{l,r}); NOTE 'Lemma 2.18 is NOT used' is misleading (the free law is used, its normalization is the c-finite part of Lemma 2.18) (Fix F17)
FAIL lem:4.5: missing DEPS lem:2.18#c-finite (def:boltzmannLaw hypothesis C_{l,r} in (0,infinity)) (Fix F18)
PASS eq:4.18
FAIL lem:4.6#restriction-well-defined: S3-P3: the restriction of the infinite geodesic maps to m_{0,T_{k_m}} is via darts and time pairs (no black dart with exactly one half edge in m_{0,T}): missing DEPS def:time-pair#window-rule and eq:4.6 (T_{k_m} is a T_k); STATEMENT_SOURCE must start at L2890 (the restrictions are defined at L2890-2896) (Fix F19)
PASS lem:4.6#P0-prefix
FAIL lem:4.6#identify-finite-maps: applies Lemma 3.2 without discharging its premise 'lambda_{T_{k_m}} critical' (must come from prop:3.5#cut-vertices, S3 ruling 2 of slice C); missing def:time-pair#window-rule (Fix F20)
PASS lem:4.6#conditional-law-given-Fm
PASS lem:4.6
FAIL lem:4.7#shift-recursion: T_{k_m} and T_{k_{m+1}} are k-th elements of S: missing DEPS def:3.3#T-k (Fix F21)
FAIL lem:4.7#sdp-additivity: applies Lemma 3.2 without its premise (lambda_{T_{k_m}} critical = prop:3.5#cut-vertices) and without the premise 'u_{T_{k_{m+1}}} is a vertex outside m_{0,T_{k_m}}' (fails if u_{T_{k_{m+1}}} = u_{T_{k_m}}, i.e. L(T_{k_{m+1}}) = L(T_{k_m}); the case is trivial but unstated); containment of geodesics in m_{T_{k_m},inf} is a dart identification (missing def:time-pair#window-rule) (Fix F22)
PASS lem:4.7#decreasing
FAIL lem:4.7#iid-excursions: Hewitt-Savage needs the X_j to be i.i.d. (Lemma 3.4 only gives conditional i.i.d. given T_k<inf): the premise T_k<inf a.s. for all k (and T_k->inf, so that sigma(X_j)=sigma(Z)) is supplied by prop:3.5#cut-vertices, which is not a dependency; T_j needs def:3.3#T-k; S3-P5(b) (events of F_m are invariant as events on the sequence space of the X_j, Z<->(X_j) a bijection on the full-measure set) not tagged (Fix F23)
FAIL lem:4.7#permutation-invariance-event: permuting X_1..X_k is defined through the decomposition of Z into excursions (4.23): missing DEPS lem:4.7#iid-excursions (Fix F24)
FAIL lem:4.7#sdp-sum: applies Lemma 3.2 at each T_{j-1}, j<=k_{m'}, without the criticality premise (prop:3.5#cut-vertices), is the iteration of (4.22) (lem:4.7#sdp-additivity) and a dart identification (def:time-pair#window-rule) (Fix F25)
FAIL lem:4.7#permutation-invariance-F: the permutation of X_1..X_k is defined through lem:4.7#iid-excursions; the invariance of the index k_{m'} itself (so that the summation range in (4.26) is unchanged) is used but not stated (S3-P5) (Fix F26)
FAIL lem:4.7#limit-event-cap: 'k_m increases to infinity a.s.' needs T_k<inf for every k (prop:3.5#cut-vertices) and tau_m->inf (eq:4.3) (Fix F27)
PASS lem:4.7
FAIL prop:4.4#sub-maps: existence of the smallest k>=s with x_{-k} on P_0 and of y_k joined to P_0 by a green edge needs Cor 3.9 (P_0 visits every u_{T_m}) and the critical edges lambda_{T_m} (prop:3.5#cut-vertices, Def 3.1), not the root prop:3.5 alone (Fix F28)
PASS prop:4.4#event-Em
FAIL prop:4.4#submap-determined: the claim that the smallest k is at most k_m uses that u_{T_{k_m}} = x_{-l} lies on P_0 (cor:3.9) and is a cut vertex of m_{0,inf} (prop:3.5#cut-vertices); DEPS cite only the root prop:3.5 (Fix F29)
PASS prop:4.4#cond-indep-on-Em
PASS prop:4.4#limit-m
PASS prop:4.4#independence-at-s
FAIL prop:4.4#exhaustion-s: exhaustion uses cut vertices on P_0 (prop:3.5#cut-vertices, cor:3.9), not the root prop:3.5 alone (Fix F30)
PASS prop:4.4
FAIL thm:1.7.1#measurability: 'X(j)-X(j-1) is measurable w.r.t. (M^{k,L},E^{k,L})' needs P_j, P_{j-1} to be recoverable from the map itself (unproved bridge shared with thm:1.7.2#increment-determined: new node def:4.1#Pj-determined-by-map); SOURCE_HYPOTHESES drops the AUTO-8 premise on X (Fix F31)
PASS thm:1.7.1#strong-markov-split
PASS thm:1.7.1#joint-independence-at-stopping-times
PASS thm:1.7.1#cut-independence
PASS thm:1.7.1#induction-mutual
FAIL thm:1.7.1#proof: SOURCE_HYPOTHESES drops the AUTO-8 premise on X (measurable, a.s.-Busemann) (Fix F32)
PASS ext:hewitt-savage
PASS ext:backward-martingale

New nodes proposed (not verdicts): `lem:4.2#leftmost-in-submap` (F10), `def:4.1#Pj-determined-by-map` (F33).

PASS verdicts re-read the cited source spans of the node (STATEMENT_SOURCE, PROOF_SOURCE and every EDGE locator) inside `source/paper.txt` L2274-L3093 (and L452-L495 for the Thm 1.7 anchors' statements).

## 2. Coverage verdicts

PASS inv:heading:L2274
PASS inv:figure:17
PASS inv:cite:L2289:BG25
PASS inv:cite:L2290:BG25
PASS inv:heading:L2310
FAIL inv:proof:L2313: proof region omits sec4#boundary-arcs-directed (its source L2344-L2349 lies inside this proof) (Fix F34)
PASS inv:eq:4.1
PASS inv:eq:4.2
PASS inv:proof:L2369
PASS inv:heading:L2374
PASS inv:figure:18
PASS inv:figure:19
PASS inv:eq:4.3
PASS inv:definition:4.1
PASS inv:figure:20
PASS inv:lemma:4.2
FAIL inv:proof:L2509: proof region omits the new bridge lem:4.2#leftmost-in-submap (L2557-L2560) (Fix F35)
PASS inv:figure:21
PASS inv:lemma:4.3
PASS inv:eq:4.4
PASS inv:proof:L2624
PASS inv:heading:L2640
FAIL inv:proof:L2648: proof region omits def:4.1#noncrossing-geodesics (source L2648-L2651) and the new bridge def:4.1#Pj-determined-by-map (Fix F36)
PASS inv:proposition:4.4
FAIL inv:proof:L2675: proof region omits def:4.1#noncrossing-geodesics (used at L2675-L2678) and the new bridge def:4.1#Pj-determined-by-map (Fix F37)
PASS inv:figure:22
PASS inv:eq:4.6
PASS inv:lemma:4.5
PASS inv:proof:L2750
PASS inv:eq:4.7
PASS inv:eq:4.8
PASS inv:eq:4.9
PASS inv:eq:4.10
PASS inv:eq:4.12
PASS inv:eq:4.13
PASS inv:eq:4.15
PASS inv:eq:4.16
PASS inv:eq:4.17
PASS inv:eq:4.18
PASS inv:lemma:4.6
PASS inv:proof:L2909
PASS inv:lemma:4.7
FAIL inv:proof:L2924: proof region omits lem:4.7#shift-recursion, lem:4.7#sdp-additivity and lem:4.7 (the first half of the proof) (Fix F38)
PASS inv:eq:4.19
PASS inv:eq:4.21
PASS inv:eq:4.22
PASS inv:eq:4.23
PASS inv:eq:4.24
PASS inv:eq:4.25
PASS inv:eq:4.26
PASS inv:eq:4.27
PASS inv:proof:L3010
PASS inv:figure:23
PASS inv:eq:4.28
PASS inv:eq:4.29
PASS inv:eq:4.30
PASS inv:eq:4.31
PASS inv:L2288:section-intro
PASS inv:L2293:section-setup
PASS inv:L2396:eq-4.3-reading
PASS inv:L2466:def41-remarks
PASS inv:L2493:lemma42-intro
PASS inv:L2561:shifted-geodesic-maps
PASS inv:L2590:eq-4.5
PASS inv:L2600:union-interpretation
PASS inv:L2723:prop44-strategy
PASS inv:L2784:eq-4.11
PASS inv:L2802:eq-4.14
PASS inv:L2933:eq-4.20
PASS inv:L2885:active-edge-notation
FAIL inv:L2900:restriction-no-ambiguity: SOURCE span L2900-L2903 omits L2890-L2896, which define the restrictions and are the STATEMENT_SOURCE of lem:4.6#restriction-well-defined (Fix F39)
PASS inv:L2859:mullin-translation

Completeness of the inventory over L2274-L3093: no substantive claim or proof paragraph is missing. The unmapped items are exactly: none (all 57 inventory rows of slice D plus the 15 added items are present; the figures, headings, the section intro, the Lemma 4.2 intro line and the Prop 4.4 roadmap L2723-2731 are correctly EXCLUDED; the roadmap's Hewitt-Savage mention is carried by `ext:hewitt-savage`).
## 3. Fixes

Conventions: a block with `DEPS:` replaces the node's DEPS and lists ALL of its EDGE lines (they replace every existing EDGE line of the node); a block with other field lines changes only those fields. `H4` abbreviates the standard hypothesis text "all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294)"; it is written out in full where a field is replaced. `AUTO8` abbreviates "X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)".

### F1 thm:1.7.3#edges-oriented

```
NOTE: SOURCE_GAP: the third case (e_j black, crossing a blue edge at y_k) is argued only from Figure 17 right: an infinite path from y_k to infinity in the external face of t_{0,infinity} is turned into an infinite path from the right side of e_j to infinity in the external face of m_{0,infinity}, whence e_j lies on the right boundary arc (a directed path by sec4#boundary-arcs-directed). In case 1 the order of u_{k,j-1}, u_{k,j} along dL t_{0,infinity} is read off the clockwise order of g_{j-1}, g_j and not proved. Planar-topology content, no argument supplied here.
```

### F2 thm:1.7.3#directed-path-bound

```
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); X the Busemann function of Theorem 1.5 (AUTO-8: any measurable a.s.-Busemann X); d=d_k as above
DEPS: thm:1.7.3#edges-oriented, thm:1.5#admissible-sequence, def:IsBusemann, def:sdpE
EDGE: thm:1.7.3#edges-oriented | source/paper.txt#thm1.7.3-proof@L2350-L2352 | concatenation of the directed edges e_1..e_d is a directed path x_k to x_{k+1}
EDGE: thm:1.5#admissible-sequence | source/paper.txt#thm1.7.3-proof@L2352-L2354 | an admissible sequence (w_j), each w_j reachable from x_k and x_{k+1}, exists (footnote 3), so (1.5) can be instantiated for the pair k, k+1
EDGE: def:IsBusemann | source/paper.txt#thm1.7.3-proof@L2352-L2354 | (1.5) for the pair k, k+1 along such a sequence: X(k+1)-X(k)=SDP(x_{k+1},w_j)-SDP(x_k,w_j)
EDGE: def:sdpE | source/paper.txt#thm1.7.3-proof@L2352-L2354 | triangle inequality SDP(x_k,w_j)<=d+SDP(x_{k+1},w_j) via the explicit path of length d
NOTE: The source writes "X(k) <= X(k+1)+d" directly (4.1). It is the Busemann identity (1.5) for the pair (k,k+1) plus the triangle inequality for directed distances along the path e_1...e_d; non-vacuity of (1.5) is footnote 3 (S3-P2(a)). k=0 and k>=1 are treated uniformly (Theorem 1.7(3) is for k=0).
```

### F3 thm:1.7.3#proof

```
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
```

### F4 thm:1.7.4#proof

```
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
DEPS: sec4#boundary-arcs-directed, thm:1.5#admissible-sequence, def:IsBusemann, sec4#fuist-vs-fui-mullin-map
EDGE: sec4#boundary-arcs-directed | source/paper.txt#thm1.7.4-proof@L2370-L2372 | dL t_{0,infinity} viewed as an infinite directed path from x_0 gives a directed edge from x_k to x_{k-1} for each k<=0
EDGE: thm:1.5#admissible-sequence | source/paper.txt#thm1.7.4-proof@L2369-L2370 | an admissible sequence for the pair (k-1,k) exists (footnote 3), so (1.5) is non-vacuous
EDGE: def:IsBusemann | source/paper.txt#thm1.7.4-proof@L2369-L2370 | Busemann property: X(k)-X(k-1)=SDP(x_k,w_j)-SDP(x_{k-1},w_j)<=SDP(x_k,x_{k-1})<=1
EDGE: sec4#fuist-vs-fui-mullin-map | source/paper.txt#thm1.7.4-proof@L2370-L2372 | x_k for k<=0 are the successive vertices of dL t_{0,infinity}; distances read on m_{0,infinity}
```

### F5 eq:4.3#active-edge-times

```
DEPS: eq:4.3, lem:2.20, sec4#fuist-vs-fui-mullin-map, def:MullinTriangulation.ofWalk
EDGE: eq:4.3 | source/paper.txt#eq4.3@L2396-L2397 | definition of tau_k, eta_k
EDGE: lem:2.20 | source/paper.txt#eq4.3@L2396-L2397 | times at which x_{-k} is the red (resp. y_k blue) endpoint of lambda_n
EDGE: sec4#fuist-vs-fui-mullin-map | source/paper.txt#eq4.3@L2398-L2400 | for k>=1, x_k, y_{k-1}, y_k form a blue triangle of t_{0,infinity}
EDGE: def:MullinTriangulation.ofWalk | source/paper.txt#eq4.3@L2398-L2400 | Mullin procedure (Def 2.1): the eta_k-th step (a downward step of R to a new minimum) adds exactly this blue triangle
```

### F6 def:4.1#interface-sets

```
DEPS: def:3.7, cor:3.8, prop:3.5#cut-vertices, cor:3.9, def:fui-mullin-map, eq:4.3, def:2.15#left-right-sets
EDGE: def:3.7 | source/paper.txt#def:4.1@L2410-L2413 | P_k is a leftmost infinite directed geodesic (Definition 3.7)
EDGE: cor:3.8 | source/paper.txt#def:4.1@L2404-L2408 | existence and uniqueness of the leftmost infinite directed geodesic P_k from x_k
EDGE: prop:3.5#cut-vertices | source/paper.txt#def:4.1@L2408-L2410 | boundary cut vertices u_{T_m} of m_{0,infinity} are infinitely many
EDGE: cor:3.9 | source/paper.txt#def:4.1@L2408-L2410 | P_k visits every u_{T_m}, hence meets dL t_{0,infinity} infinitely often, so I_k separates C into bounded components and one unbounded component
EDGE: def:fui-mullin-map | source/paper.txt#def:4.1@L2436-L2464 | boundary arcs dL, dR of t_{0,infinity}, edge lambda_0
EDGE: eq:4.3 | source/paper.txt#def:4.1@L2461-L2463 | lambda_{eta_k} is the green active edge with red endpoint x_k and blue endpoint y_k
EDGE: def:2.15#left-right-sets | source/paper.txt#def:4.1@L2436-L2440 | infinite analogue of the left/right sets of Def 2.15
```

### F7 lem:4.2#P-minus-k

```
DEPS: lem:3.11, cor:3.8, eq:4.3#active-edge-times, def:MullinTriangulation.ofWalk, def:fui-mullin-triangulation#properties, def:orientation, def:shifted-maps, def:time-pair#window-rule
EDGE: lem:3.11 | source/paper.txt#lem:4.2@L2510-L2513 | reduction: a geodesic through a vertex x_{-k} of m_{0,tau_k} whose first edge is not in E_{0,tau_k} stays in m_{tau_k,infinity}
EDGE: cor:3.8 | source/paper.txt#lem:4.2@L2509-L2511 | P_{-k} exists (and is the P_k of Lemma 3.11 for the vertex x_{-k})
EDGE: eq:4.3#active-edge-times | source/paper.txt#lem:4.2@L2514-L2517 | tau_k is the first time x_{-k} is the red endpoint of the active edge, so x_{-k} is a vertex of m_{0,tau_k}
EDGE: def:MullinTriangulation.ofWalk | source/paper.txt#lem:4.2@L2515-L2517 | Mullin procedure: x_{-k} is not red in t_{0,tau_k-1} and is added at step tau_k
EDGE: def:fui-mullin-triangulation#properties | source/paper.txt#lem:4.2@L2517-L2518 | the only edge of m_{0,tau_k} at x_{-k} is the edge of dL t_{0,infinity} between x_{-k} and x_{-k+1}
EDGE: def:orientation | source/paper.txt#lem:4.2@L2518-L2520 | that edge is only singly oriented from x_{-k+1} to x_{-k} in E_{0,infinity}
EDGE: def:shifted-maps | source/paper.txt#lem:4.2@L2509-L2511 | sub-maps m_{0,tau_k}, m_{tau_k,infinity} inside m_{0,infinity}
EDGE: def:time-pair#window-rule | source/paper.txt#lem:4.2@L2520-L2522 | a directed edge of E_{0,infinity} not in E_{0,tau_k} is an edge of E_{tau_k,infinity} (darts identified through time pairs)
```

### F8 lem:4.2#P-plus-k

```
SOURCE_CONCLUSION: P_k is an infinite directed path in (m_{eta_k,infinity}, E_{eta_k,infinity}): by Lemma 3.11 applied to x_k in m_{0,eta_k} it suffices that the first directed edge of P_k is not in E_{0,eta_k}; otherwise (the boundary of t_{0,eta_k} being lambda_0, the lower-left arc pll t_{0,eta_k} in pll t_{0,infinity}, the upper-left red arc pul t_{0,eta_k}, lambda_{eta_k}, and the lower-right arc plr t_{0,eta_k} in plr t_{0,infinity}) P_k can only exit t_{0,eta_k} through pul t_{0,eta_k}; let z be its first hitting point of pul t_{0,eta_k} after x_k; the loop P_k from x_k to z followed by pul t_{0,eta_k} from z to x_k would be a clockwise directed simple cycle in (m_{0,eta_k},E_{0,eta_k}), contradicting Lemma 2.11
DEPS: lem:3.11, cor:3.8, lem:2.11, lem:2.12, eq:4.3#active-edge-times, def:fui-mullin-triangulation#properties, def:shifted-maps, def:time-pair#window-rule
EDGE: lem:3.11 | source/paper.txt#lem:4.2@L2524-L2526 | reduction to the first directed edge not lying in E_{0,eta_k}
EDGE: cor:3.8 | source/paper.txt#lem:4.2@L2524-L2526 | P_k exists (premise of Lemma 3.11)
EDGE: lem:2.11 | source/paper.txt#lem:4.2@L2545-L2547 | no clockwise directed simple cycle in the FINITE map (m_{0,eta_k},E_{0,eta_k})
EDGE: lem:2.12 | source/paper.txt#lem:4.2@L2541-L2543 | edges of pul t_{0,eta_k} are singly oriented towards x_k in E_{0,eta_k} (finite map, direct use)
EDGE: eq:4.3#active-edge-times | source/paper.txt#lem:4.2@L2524-L2526 | the eta_k-th step adds the blue triangle at x_k, so x_k is a vertex of m_{0,eta_k}
EDGE: def:fui-mullin-triangulation#properties | source/paper.txt#lem:4.2@L2528-L2536 | red, blue, green edges of t_{0,infinity} do not cross; boundary of t_{0,eta_k} in five parts; black edges cross exactly one blue edge
EDGE: def:shifted-maps | source/paper.txt#lem:4.2@L2524-L2526 | sub-maps m_{0,eta_k}, m_{eta_k,infinity}
EDGE: def:time-pair#window-rule | source/paper.txt#lem:4.2@L2543-L2549 | darts of E_{0,infinity} outside E_{0,eta_k} are darts of E_{eta_k,infinity}
NOTE: Transcript note: the overline/underline of the boundary arcs is lost in paper.txt (all print as dL); the TeX (Increments.tex L121-122) has pll, pul, plr. The cycle P_C uses pul t_{0,eta_k} (the red arc ending at x_k). The printed 'some point on P_k after x_k that also lies on pll' (TeX) is a typo for pul. SOURCE_GAP: S3-T6: that the part of P_k from x_k to z is a directed path in (m_{0,eta_k},E_{0,eta_k}) is justified by 'the choice of z' but needs the chain structure of Lemma 3.11 (all its darts have time pairs in [0,eta_k] up to z); and that P_C is CLOCKWISE is asserted from Figure 20 right. Topological argument by contradiction; S3-P3 applies.
```

### F9 lem:4.2

Delete the EDGE line(s) to `cor:3.8` (it moves to the new step), and replace DEPS and the remaining EDGE lines by:

```
DEPS: lem:4.2#P-minus-k, lem:4.2#P-plus-k, lem:4.2#leftmost-in-submap
EDGE: lem:4.2#P-minus-k | source/paper.txt#lem:4.2@L2509-L2522 | P_{-k} is a directed path in the tau_k-shifted map
EDGE: lem:4.2#P-plus-k | source/paper.txt#lem:4.2@L2524-L2549 | P_k is a directed path in the eta_k-shifted map
EDGE: lem:4.2#leftmost-in-submap | source/paper.txt#lem:4.2@L2557-L2560 | Conclusion: a directed path of the shifted map that is the leftmost geodesic of the full map is the leftmost infinite directed geodesic of the shifted map
```

### F10 new lem:4.2#leftmost-in-submap

```
NODE: lem:4.2#leftmost-in-submap
KIND: step
TITLE: Conclusion of Lemma 4.2: P_{-k} (resp. P_k) is the leftmost infinite directed geodesic of the tau_k- (resp. eta_k-) shifted map
STATEMENT_SOURCE: source/paper.txt#lem:4.2@L2557-L2560
PROOF_SOURCE: source/paper.txt#lem:4.2@L2557-L2560
CONTRACT_ID: D.lem-4.2-leftmost-in-submap
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); k in Z+; P_{-k} is an infinite directed path in (m_{tau_k,infinity},E_{tau_k,infinity}) and P_k an infinite directed path in (m_{eta_k,infinity},E_{eta_k,infinity})
SOURCE_QUANTIFIERS: almost surely; for every k in Z+
SOURCE_CONCLUSION: P_{-k} is the leftmost infinite directed geodesic in (m_{tau_k,infinity},E_{tau_k,infinity}) from x_{-k} and P_k is the leftmost infinite directed geodesic in (m_{eta_k,infinity},E_{eta_k,infinity}) from x_k, by uniqueness of leftmost infinite directed geodesics
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.2#P-minus-k, lem:4.2#P-plus-k, cor:3.8, ext:strong-markov-walk, def:shifted-maps, def:time-pair#window-rule
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.2#P-minus-k | source/paper.txt#lem:4.2@L2557-L2558 | P_{-k} is an infinite directed path of the tau_k-shifted map
EDGE: lem:4.2#P-plus-k | source/paper.txt#lem:4.2@L2558-L2559 | P_k is an infinite directed path of the eta_k-shifted map
EDGE: cor:3.8 | source/paper.txt#lem:4.2@L2559-L2560 | uniqueness of the leftmost infinite directed geodesic
EDGE: ext:strong-markov-walk | source/paper.txt#lem:4.2@L2559-L2560 | Cor 3.8 applies to the shifted walks Z(tau_k+.)-Z(tau_k), Z(eta_k+.)-Z(eta_k), which are copies of Z (the source states this only after the lemma, L2562-2564)
EDGE: def:shifted-maps | source/paper.txt#lem:4.2@L2557-L2560 | the shifted maps m_{tau_k,infinity}, m_{eta_k,infinity}
EDGE: def:time-pair#window-rule | source/paper.txt#lem:4.2@L2557-L2560 | E_{a,infinity} embeds in E_{0,infinity} through time pairs, so sub-map directed paths are directed paths of the full map
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-D/sonnet (proposed replacement)
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: the source says only 'the conclusion follows from the uniqueness of leftmost infinite directed geodesics'. Unstated: (a) uniqueness (and existence) in the SHIFTED map needs Cor 3.8 for the shifted walk at the stopping times tau_k, eta_k, simultaneously a.s. for all k; (b) a geodesic of the full map lying in the sub-map is a geodesic of the sub-map, and leftmost among the sub-map geodesics (S3 Part B, Lemma 4.2: 'P_k is a geodesic of the full map lying in the sub-map; sub-map distances are at least the full distances'); S3-P3: the comparison is an identity of darts via time pairs, not of vertex ids. The argument is not supplied here.
```

### F11 lem:4.3#orientation-on-Pk

```
SOURCE_CONCLUSION: every edge of P_{-k} is singly oriented along P_{-k} both in E^{-k,R}_{0,infinity} (by Definition 4.1) and in E^R_{tau_k,infinity} union E_{0,tau_k} (the requirement of Definition 4.1 is imposed on E^R_{tau_k,infinity} only, not on E_{0,tau_k}), because P_{-k} uses only edges of E_{tau_k,infinity} (Lemma 4.2) and E_{tau_k,infinity}, E_{0,tau_k} are disjoint (Lemma 2.21); this is the only subtlety in the orientation part of (4.5) for E^{-k,R}
```

### F12 lem:4.3#map-decomposition

```
DEPS: def:4.1, lem:4.2, lem:4.3#shifted-geodesic-maps, lem:4.3#cross-edges, lem:4.3#orientation-on-Pk, def:4.1#remarks, def:shifted-maps, def:time-pair#window-rule
EDGE: def:4.1 | source/paper.txt#lem:4.3@L2625-L2626 | definitions of the left/right geodesic maps for the unshifted map
EDGE: lem:4.2 | source/paper.txt#lem:4.3@L2625-L2626 | the geodesic P_{-k} (P_k) is the same in the shifted map, so the left and right sets agree
EDGE: lem:4.3#shifted-geodesic-maps | source/paper.txt#lem:4.3@L2561-L2577 | maps of the shifted objects and E^cross
EDGE: lem:4.3#cross-edges | source/paper.txt#lem:4.3@L2594-L2594 | the term E^cross_{tau_k} in the orientation of M^{-k,R}
EDGE: lem:4.3#orientation-on-Pk | source/paper.txt#lem:4.3@L2626-L2638 | the orientations of edges on P_{-k} agree
EDGE: def:4.1#remarks | source/paper.txt#lem:4.3@L2476-L2480 | remark (2): half edges at x_k go to M^{k,L} if in blue triangles of t_{0,eta_k}
EDGE: def:shifted-maps | source/paper.txt#lem:4.3@L2600-L2621 | sub-maps m_{0,tau_k}, m_{0,eta_k}, shifted maps
EDGE: def:time-pair#window-rule | source/paper.txt#lem:4.3@L2600-L2621 | the unions in (4.5) are taken through the identification of darts of m_{0,tau_k}, m_{tau_k,infinity} (resp. eta_k) with darts of m_{0,infinity} by time pairs (S3-P3)
NOTE: SOURCE_GAP: S3-P3 (identification of sub-maps via darts and time pairs, gluing along boundary identifications) and an unstated point that for the index -k (k in Z+) I_{-k} lies in m_{tau_k,infinity} union the left boundary so the left sets agree. S3-T2: the Figure 21 caption says 'cross pul', the text before Lemma 4.3 says pur; pur is right (at time tau_k the red arc is empty).
```

### F13 thm:1.7.2#increment-determined

```
TITLE: X(k)-X(k-1) is a k-independent function of (M^{k,L},E^{k,L}) for k<=0 and of (M^{k-1,R},E^{k-1,R}) for k>0, given P_k, P_{k-1} read from the map
DEPS: def:4.1#noncrossing-geodesics, def:4.1#Pj-determined-by-map, lem:4.3, cor:3.10, def:IsBusemann
EDGE: def:4.1#noncrossing-geodesics | source/paper.txt#thm1.7.2-proof@L2648-L2652 | P_j (j<=k) lie in (M^{k,L},E^{k,L}), P_j (j>=k) lie in (M^{k,R},E^{k,R})
EDGE: def:4.1#Pj-determined-by-map | source/paper.txt#thm1.7.2-proof@L2652-L2656 | P_k and P_{k-1} are determined by the geodesic map in a manner that does not depend on k
EDGE: lem:4.3 | source/paper.txt#thm1.7.2-proof@L2652-L2656 | (4.4)-(4.5) identify M^{-k,L}, M^{k,R} with the maps of the shifted walks, used for the k-independence
EDGE: cor:3.10 | source/paper.txt#thm1.7.2-proof@L2656-L2658 | X(k)-X(k-1) is determined by P_k and P_{k-1} in a manner independent of k
EDGE: def:IsBusemann | source/paper.txt#thm1.7.2-proof@L2656-L2658 | X is the (measurable, a.s.-Busemann) function whose increments are read off
NOTE: The bridge 'P_k, P_{k-1} are determined by the geodesic map' is now the separate SOURCE_GAP node def:4.1#Pj-determined-by-map; this node only composes it with Cor 3.10 and Lemma 4.3 and asserts that the resulting functionals F_L, F_R are measurable (SOURCE_GAP: measurability of F_L, F_R is not discussed in the source).
```

### F14 thm:1.7.2#proof

```
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
```

### F15 eq:4.6

```
DEPS: def:simultaneousRunningMinTimes, def:3.3#T-k, eq:4.3
EDGE: def:simultaneousRunningMinTimes | source/paper.txt#eq4.6@L2733-L2737 | simultaneous running minimum times (the set S)
EDGE: def:3.3#T-k | source/paper.txt#eq4.6@L2733-L2737 | T_k the k-th element of S (T_0=0), k>=0
EDGE: eq:4.3 | source/paper.txt#eq4.6@L2735-L2737 | tau_m the first time L hits -m
```

### F16 lem:4.5#conditional-law

```
DEPS: lem:4.5#factorization, lem:4.5#setup, lem:2.18#c-finite
EDGE: lem:4.5#factorization | source/paper.txt#lem:4.5-proof@L2811-L2846 | summing (4.14) over A gives (4.15), (4.16); dividing yields the density w.r.t. E, hence (4.17) by the defining property of conditional probability
EDGE: lem:4.5#setup | source/paper.txt#lem:4.5-proof@L2811-L2833 | the set A_{l,r} and the event H_l
EDGE: lem:2.18#c-finite | source/paper.txt#lem:4.5-proof@L2836-L2853 | the normalizing sum over A_{l,r} of 4^{-len(w)} equals C_{l,r} and lies in (0,infinity), so (4.17) is a probability law
NOTE: Defining-property argument for conditional probability on a countable set of prefixes. (4.15)-(4.17) mapped here. Notation: Z_m in (4.13) is the future shifted to start at (0,0), while the conditioning sigma-algebra Z|[T_{k_m},infinity) of the lemma and of (4.18) is the unshifted future Z(T_{k_m}+.) (it contains Z(T_{k_m})); the two generate the same sigma-algebra together with Z(T_{k_m}).
```

### F17 lem:4.5#mullin-restriction

```
DEPS: prop:2.7, lem:2.8, def:boltzmannLaw, def:MMap.size, def:orientation, lem:4.5#setup, lem:4.5#conditional-law, lem:2.18#c-finite
EDGE: prop:2.7 | source/paper.txt#lem:4.5-proof@L2873-L2876 | the Mullin bijection between walks and Mullin maps
EDGE: lem:2.8 | source/paper.txt#lem:4.5-proof@L2870-L2875 | boundary lengths of the Mullin map encoded by w
EDGE: def:boltzmannLaw | source/paper.txt#lem:4.5-proof@L2876-L2881 | Definition 2.17: Boltzmann Mullin map with parameter (l,r), weights 4^{-size}
EDGE: def:MMap.size | source/paper.txt#lem:4.5-proof@L2877-L2879 | size of the Mullin map equals len(w)
EDGE: def:orientation | source/paper.txt#lem:4.5-proof@L2880-L2881 | orientation is determined by the map (Def 2.9)
EDGE: lem:4.5#setup | source/paper.txt#lem:4.5-proof@L2859-L2876 | the trajectory class A_{l,r} put in bijection with Mullin maps of boundary lengths (l,r,0,0)
EDGE: lem:4.5#conditional-law | source/paper.txt#lem:4.5-proof@L2877-L2879 | weights 4^{-len(w)} on the set A_{l,r}
EDGE: lem:2.18#c-finite | source/paper.txt#lem:4.5-proof@L2878-L2879 | the normalization C_{l,r} of Definition 2.17 is finite and positive, so proportionality to 4^{-s(m)} identifies the law
NOTE: Carrier change walk <-> Mullin map. S3 Q1: the law obtained is the FREE Boltzmann law (2.18) (all walks of A_{l,r}), not the E1-restricted law; the restricted Lemma 2.18 is NOT used, only the normalization claim lem:2.18#c-finite of Definition 2.17 (the part of Lemma 2.18 that L1594 attributes well-definedness to).
```

### F18 lem:4.5

```
DEPS: eq:4.6, lem:4.5#conditional-law, lem:4.5#mullin-restriction, def:boltzmannLaw, lem:2.18#c-finite
EDGE: eq:4.6 | source/paper.txt#lem:4.5@L2744-L2747 | definition of T_{k_m}
EDGE: lem:4.5#conditional-law | source/paper.txt#lem:4.5-proof@L2850-L2857 | conditional law of the walk prefix given the future
EDGE: lem:4.5#mullin-restriction | source/paper.txt#lem:4.5-proof@L2859-L2883 | translation to directed Boltzmann Mullin maps
EDGE: def:boltzmannLaw | source/paper.txt#lem:4.5@L2745-L2747 | Definition 2.17
EDGE: lem:2.18#c-finite | source/paper.txt#lem:4.5@L2745-L2747 | hypothesis C_{l,r} in (0,infinity) of def:boltzmannLaw for the parameter (-L(T_{k_m}),-R(T_{k_m}))
```

### F19 lem:4.6#restriction-well-defined

```
STATEMENT_SOURCE: source/paper.txt#lem:4.6-pre@L2890-L2903
DEPS: lem:2.3, lem:2.8, def:simultaneousRunningMinTimes, eq:4.6, def:4.1, def:time-pair#window-rule
EDGE: lem:2.3 | source/paper.txt#lem:4.6-pre@L2900-L2902 | dR t_{0,T} is a single point at a simultaneous running minimum time
EDGE: lem:2.8 | source/paper.txt#lem:4.6-pre@L2900-L2903 | boundary lengths of m_{0,T}: the upper right boundary is empty
EDGE: def:simultaneousRunningMinTimes | source/paper.txt#lem:4.6-pre@L2900-L2901 | T_{k_m} is a simultaneous running minimum time
EDGE: eq:4.6 | source/paper.txt#lem:4.6-pre@L2900-L2901 | T_{k_m} is one of the T_k
EDGE: def:4.1 | source/paper.txt#lem:4.6-pre@L2891-L2896 | the infinite geodesic maps being restricted
EDGE: def:time-pair#window-rule | source/paper.txt#lem:4.6-pre@L2902-L2903 | restriction to m_{0,T} is read on darts through time pairs; no black dart has one half edge inside m_{0,T} and one outside
```

### F20 lem:4.6#identify-finite-maps

```
DEPS: lem:4.6#restriction-well-defined, lem:4.6#P0-prefix, def:4.1, def:geodesicCutMaps, lem:3.2, prop:3.5#cut-vertices, def:2.15#left-right-sets, def:time-pair#window-rule
EDGE: lem:4.6#restriction-well-defined | source/paper.txt#lem:4.6@L2914-L2916 | the restrictions are unambiguous
EDGE: lem:4.6#P0-prefix | source/paper.txt#lem:4.6@L2909-L2914 | the cutting geodesic is P_0(u_0,u_{T_{k_m}})
EDGE: def:4.1 | source/paper.txt#lem:4.6@L2914-L2916 | Definition 4.1 for k=0
EDGE: def:geodesicCutMaps | source/paper.txt#lem:4.6@L2914-L2916 | Definition 2.15: left/right geodesic maps of a finite directed Mullin map
EDGE: lem:3.2 | source/paper.txt#lem:4.6@L2914-L2916 | u_{T_{k_m}} separates the finite part from the rest
EDGE: prop:3.5#cut-vertices | source/paper.txt#lem:4.6@L2914-L2916 | premise of Lemma 3.2: lambda_{T_{k_m}} is a critical edge, u_{T_{k_m}} a boundary cut vertex
EDGE: def:2.15#left-right-sets | source/paper.txt#lem:4.6@L2914-L2916 | left and right sets in the finite map
EDGE: def:time-pair#window-rule | source/paper.txt#lem:4.6@L2914-L2918 | orientations agree: E_{0,infinity} restricted to m_{0,T_{k_m}} equals E_{0,T_{k_m}} through time pairs
```

### F21 lem:4.7#shift-recursion

```
DEPS: def:simultaneousRunningMinTimes, def:3.3#T-k, eq:4.3, eq:4.6
EDGE: def:simultaneousRunningMinTimes | source/paper.txt#lem:4.7-proof@L2938-L2940 | cone/simultaneous running minimum times of Z and of Z_m (T_{k_m} is itself such a time)
EDGE: def:3.3#T-k | source/paper.txt#lem:4.7-proof@L2938-L2940 | T(Z_m) is the largest such time before tau(Z_m); T_{k_{m+1}}=T_{k_m}+T(Z_m)
EDGE: eq:4.3 | source/paper.txt#lem:4.7-proof@L2938-L2940 | tau_{m+1} for Z as tau(Z_m) after the shift
EDGE: eq:4.6 | source/paper.txt#lem:4.7-proof@L2938-L2940 | definition of k_m, k_{m+1}
```

### F22 lem:4.7#sdp-additivity

```
DEPS: lem:3.2, prop:3.5#cut-vertices, def:time-pair#window-rule, def:shifted-maps, prop:2.7, def:2.14
EDGE: lem:3.2 | source/paper.txt#lem:4.7-proof@L2942-L2946 | every directed path from u_0 to u_{T_{k_{m+1}}} passes the cut vertex u_{T_{k_m}}; a geodesic leaving m_{0,T_{k_m}} returns to u_{T_{k_m}}
EDGE: prop:3.5#cut-vertices | source/paper.txt#lem:4.7-proof@L2942-L2944 | premise of Lemma 3.2: lambda_{T_{k_m}} is critical, u_{T_{k_m}} a boundary cut vertex
EDGE: def:time-pair#window-rule | source/paper.txt#lem:4.7-proof@L2948-L2953 | geodesics outside m_{0,T_{k_m}} consist of darts of E_{T_{k_m},infinity} (identification through time pairs)
EDGE: def:shifted-maps | source/paper.txt#lem:4.7-proof@L2948-L2953 | m_{T_{k_m},infinity} determined by Z restricted to [T_{k_m},infinity)
EDGE: prop:2.7 | source/paper.txt#lem:4.7-proof@L2952-L2953 | the shifted map is a function of Z restricted to [T_{k_m},infinity)
EDGE: def:2.14 | source/paper.txt#lem:4.7-proof@L2948-L2951 | directed geodesic: minimal length, hence no repeated vertex
NOTE: S3-P3: containment of geodesics in m_{T,infinity} is an identification via darts (time pairs). SOURCE_GAP: Lemma 3.2 is applied to u'=u_{T_{k_{m+1}}}, which must be a vertex outside m_{0,T_{k_m}}; if L(T_{k_{m+1}})=L(T_{k_m}) then u_{T_{k_{m+1}}}=u_{T_{k_m}} (the running minimum need not decrease) and the identity (4.22) is trivial (second term 0); the case split is not stated in the source.
```

### F23 lem:4.7#iid-excursions

```
DEPS: lem:3.4, prop:3.5#cut-vertices, def:3.3#T-k, ext:hewitt-savage, eq:4.18
EDGE: lem:3.4 | source/paper.txt#lem:4.7-proof@L2955-L2958 | the excursions X_j between consecutive simultaneous running minimum times are i.i.d. given T_{j-1}<infinity
EDGE: prop:3.5#cut-vertices | source/paper.txt#lem:4.7-proof@L2955-L2958 | T_j<infinity almost surely for all j and T_j->infinity, so the X_j are (unconditionally) i.i.d. and sigma(X_j, j>=1)=sigma(Z)
EDGE: def:3.3#T-k | source/paper.txt#lem:4.7-proof@L2955-L2958 | T_j, T_{j-1} in the definition (4.23) of X_j
EDGE: ext:hewitt-savage | source/paper.txt#lem:4.7-proof@L2958-L2961 | Hewitt-Savage 0-1 law applied to the i.i.d. sequence X_j
EDGE: eq:4.18 | source/paper.txt#lem:4.7-proof@L2959-L2961 | F_m measurable w.r.t. sigma(Z)
NOTE: S3-P5: Hewitt-Savage is applied to the excursions X_j (countable state space), not to the steps of Z. SOURCE_GAP: S3-P5(b): the events of F_m are events of Omega; Z<->(X_j)_j is a bijection on the full-measure set {T_j<infinity for all j}, and 'unchanged after the permutation' is meant as invariance of the set of sequences; not stated in the source.
```

### F24 lem:4.7#permutation-invariance-event

```
DEPS: eq:4.6, def:simultaneousRunningMinTimes, lem:4.7#iid-excursions
EDGE: eq:4.6 | source/paper.txt#lem:4.7-proof@L2972-L2975 | definition of k_m
EDGE: def:simultaneousRunningMinTimes | source/paper.txt#lem:4.7-proof@L2975-L2977 | T_k and min L on [0,T_k] are sums/minima over the excursions X_1..X_k (each excursion ends at its own running minimum)
EDGE: lem:4.7#iid-excursions | source/paper.txt#lem:4.7-proof@L2975-L2977 | the excursions X_1..X_k and the action of a finite permutation on Z
```

### F25 lem:4.7#sdp-sum

```
DEPS: lem:3.2, prop:3.5#cut-vertices, lem:4.7#sdp-additivity, def:time-pair#window-rule, prop:2.7, def:shifted-maps
EDGE: lem:3.2 | source/paper.txt#lem:4.7-proof@L2979-L2985 | every directed path to u_{T_{k_{m'}}} passes the cut vertices u_{T_j}, 0<=j<=k_{m'}
EDGE: prop:3.5#cut-vertices | source/paper.txt#lem:4.7-proof@L2979-L2982 | premise of Lemma 3.2 at each T_j: lambda_{T_j} critical
EDGE: lem:4.7#sdp-additivity | source/paper.txt#lem:4.7-proof@L2982-L2985 | the same containment argument as (4.22), iterated over j
EDGE: def:time-pair#window-rule | source/paper.txt#lem:4.7-proof@L2983-L2985 | the part from u_{T_{j-1}} to u_{T_j} lies in E_{T_{j-1},T_j} (darts identified through time pairs)
EDGE: prop:2.7 | source/paper.txt#lem:4.7-proof@L2992-L2994 | each term is a function of the excursion X_j via the Mullin bijection
EDGE: def:shifted-maps | source/paper.txt#lem:4.7-proof@L2983-L2985 | windows m_{T_{j-1},T_j}
```

### F26 lem:4.7#permutation-invariance-F

```
DEPS: lem:4.7#permutation-invariance-event, lem:4.7#sdp-sum, lem:4.7#iid-excursions, eq:4.18, eq:4.6
EDGE: lem:4.7#permutation-invariance-event | source/paper.txt#lem:4.7-proof@L2972-L2977 | {k_m>=k} unchanged
EDGE: lem:4.7#sdp-sum | source/paper.txt#lem:4.7-proof@L2979-L2996 | SDP term sum unchanged since k_{m'}>=k_m>=k
EDGE: lem:4.7#iid-excursions | source/paper.txt#lem:4.7-proof@L2962-L2965 | the permutation of X_1..X_k acts on Z; Z after T_k is unchanged
EDGE: eq:4.18 | source/paper.txt#lem:4.7-proof@L2997-L2998 | definition of F_{m'}
EDGE: eq:4.6 | source/paper.txt#lem:4.7-proof@L2977-L2979 | k_{m'}>=k_m for m'>=m, so Z after T_{k_{m'}} is unchanged
NOTE: S3-P5(a): the index k_{m'} itself is unchanged by the permutation on {k_m>=k} (tau_{m'}>T_k because min_{[0,T_k]}L>-m>=-m', and the walk after T_k is untouched); used silently in (4.26) and in 'Z|[T_{k_{m'}},infinity) remains unchanged'.
```

### F27 lem:4.7#limit-event-cap

```
DEPS: lem:4.7#permutation-invariance-F, lem:4.7#decreasing, prop:3.5#cut-vertices, eq:4.3
EDGE: lem:4.7#permutation-invariance-F | source/paper.txt#lem:4.7-proof@L2999-L3003 | invariance for each m'>=m
EDGE: lem:4.7#decreasing | source/paper.txt#lem:4.7-proof@L2999-L3002 | F_{m'} decreasing in m' gives equality of the intersections
EDGE: prop:3.5#cut-vertices | source/paper.txt#lem:4.7-proof@L3006-L3008 | T_k<infinity for every k, so k_m>=k as soon as tau_m>T_k
EDGE: eq:4.3 | source/paper.txt#lem:4.7-proof@L3006-L3008 | tau_m increases to infinity, so k_m increases to infinity almost surely
```

### F28 prop:4.4#sub-maps

```
DEPS: def:4.1, prop:3.5#cut-vertices, cor:3.9, def:fui-mullin-map
EDGE: def:4.1 | source/paper.txt#prop:4.4-proof@L3012-L3047 | the infinite geodesic maps being intersected with regions
EDGE: prop:3.5#cut-vertices | source/paper.txt#prop:4.4-proof@L3016-L3019 | infinitely many critical edges lambda_{T_m} with boundary cut vertices u_{T_m}
EDGE: cor:3.9 | source/paper.txt#prop:4.4-proof@L3016-L3019 | P_0 visits every u_{T_m}, so the smallest k>=s with x_{-k} on P_0 exists; the blue endpoint of lambda_{T_m} is joined to u_{T_m} on P_0 by a green edge, so the smallest k>=s with y_k joined to P_0 exists
EDGE: def:fui-mullin-map | source/paper.txt#prop:4.4-proof@L3036-L3047 | boundary arcs dL, dR of t_{0,infinity}, green edges of t_{0,infinity}
```

### F29 prop:4.4#submap-determined

```
DEPS: prop:4.4#sub-maps, prop:4.4#event-Em, lem:4.6#restriction-well-defined, prop:3.5#cut-vertices, cor:3.9
EDGE: prop:4.4#sub-maps | source/paper.txt#prop:4.4-proof@L3052-L3064 | the submaps of the construction
EDGE: prop:4.4#event-Em | source/paper.txt#prop:4.4-proof@L3052-L3059 | the event E_m
EDGE: lem:4.6#restriction-well-defined | source/paper.txt#prop:4.4-proof@L3055-L3058 | restrictions of the geodesic maps to m_{0,T_{k_m}}
EDGE: prop:3.5#cut-vertices | source/paper.txt#prop:4.4-proof@L3058-L3060 | u_{T_{k_m}}=x_{-l} with l>=s is a boundary cut vertex, so the smallest k is at most k_m
EDGE: cor:3.9 | source/paper.txt#prop:4.4-proof@L3058-L3060 | P_0 visits u_{T_{k_m}}
```

### F30 prop:4.4#exhaustion-s

```
DEPS: prop:4.4#sub-maps, prop:4.4#independence-at-s, prop:3.5#cut-vertices, cor:3.9
EDGE: prop:4.4#sub-maps | source/paper.txt#prop:4.4-proof@L3088-L3091 | the increasing family of submaps
EDGE: prop:4.4#independence-at-s | source/paper.txt#prop:4.4-proof@L3088-L3091 | independence at each finite s
EDGE: prop:3.5#cut-vertices | source/paper.txt#prop:4.4-proof@L3088-L3091 | infinitely many boundary cut vertices exhaust the infinite maps
EDGE: cor:3.9 | source/paper.txt#prop:4.4-proof@L3088-L3091 | the cut vertices lie on P_0
```

### F31 thm:1.7.1#measurability

```
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); k in Z; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
DEPS: def:4.1#noncrossing-geodesics, def:4.1#Pj-determined-by-map, cor:3.10, def:IsBusemann
EDGE: def:4.1#noncrossing-geodesics | source/paper.txt#thm1.7.1-proof@L2675-L2679 | P_j (j<=k) lie in the left map; P_j (j>=k) lie in the right map
EDGE: def:4.1#Pj-determined-by-map | source/paper.txt#thm1.7.1-proof@L2679-L2686 | P_j, P_{j-1} are recoverable from the geodesic map, so functions of them are measurable w.r.t. the map
EDGE: cor:3.10 | source/paper.txt#thm1.7.1-proof@L2679-L2680 | X(j)-X(j-1) is determined by P_j and P_{j-1}
EDGE: def:IsBusemann | source/paper.txt#thm1.7.1-proof@L2679-L2680 | the Busemann property of the given measurable X, used through Cor 3.10
```

### F32 thm:1.7.1#proof

```
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
```

### F33 new def:4.1#Pj-determined-by-map

```
NODE: def:4.1#Pj-determined-by-map
KIND: step
TITLE: The geodesics P_j, j<=k (resp. j>=k), are determined by the directed left (resp. right) geodesic map at k in a manner that does not depend on k
STATEMENT_SOURCE: source/paper.txt#thm1.7.2-proof@L2650-L2660
PROOF_SOURCE: source/paper.txt#thm1.7.2-proof@L2652-L2656
CONTRACT_ID: D.def-4.1-Pj-determined-by-map
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); k in Z
SOURCE_QUANTIFIERS: almost surely; for every k in Z
SOURCE_CONCLUSION: for every k in Z, the infinite directed paths P_j, j<=k, are recovered from (M^{k,L}_{0,infinity},E^{k,L}) and P_j, j>=k, from (M^{k,R}_{0,infinity},E^{k,R}), by a rule (a function of the directed map) which for k<=0 (left map) and for k>0 (right map of index k-1) does not depend on k; in particular P_k and P_{k-1} are so determined
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:4.1#noncrossing-geodesics, lem:4.2, lem:4.3, cor:3.8, ext:strong-markov-walk, def:time-pair#window-rule
ROUTES: -
ROUTE_FOR: -
EDGE: def:4.1#noncrossing-geodesics | source/paper.txt#thm1.7.2-proof@L2648-L2651 | the P_j lie in the geodesic map at k
EDGE: lem:4.2 | source/paper.txt#thm1.7.2-proof@L2652-L2656 | P_{-k}, P_k are the leftmost infinite geodesics of the shifted maps, so they are read inside the map in the same way as P_0
EDGE: lem:4.3 | source/paper.txt#thm1.7.2-proof@L2652-L2656 | (4.4)-(4.5): the maps M^{-k,L}, M^{k,R} are the geodesic maps of the shifted maps, which have the law of the k=0 maps
EDGE: cor:3.8 | source/paper.txt#thm1.7.2-proof@L2652-L2656 | uniqueness of the leftmost infinite directed geodesic singles out P_j inside the map
EDGE: ext:strong-markov-walk | source/paper.txt#thm1.7.2-proof@L2652-L2656 | Lemma 4.2 and Cor 3.8 applied to the shifted walks at tau_{|k|}, eta_k, in particular for P_{k-1}
EDGE: def:time-pair#window-rule | source/paper.txt#thm1.7.2-proof@L2652-L2656 | identification of the paths of the map with paths of m_{0,infinity} through time pairs (S3-P3)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-D/sonnet (proposed replacement)
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: the source says only 'it follows from Lemma 4.3 that Pk and Pk-1 are determined by (M^{k,L},E^{k,L}) in a manner that does not depend on k' and, in the Thm 1.7(1) proof, that the increments are 'measurable with respect to' the maps. Unstated: that the leftmost infinite geodesic from x_j computed INSIDE the map (M^{k,L},E^{k,L}) (with geodesic distances of that map, a priori larger than in m_{0,infinity}) coincides with P_j, and that for the index k-1 of the right map (resp. -(k+1) of the left map) one needs Lemma 4.2 for the walk shifted at tau_k (resp. eta_{k-1}) together with tau_{k+1}=tau_k+tau_1' (S3-P3, dart identification). Shared by thm:1.7.1#measurability and thm:1.7.2#increment-determined. No argument supplied here.
```

### F34 inv:proof:L2313

```
DISPOSITION: NODE thm:1.7.3#proof, thm:1.7.3#green-edge-chain, thm:1.7.3#edges-oriented, thm:1.7.3#directed-path-bound, thm:1.7.3#d-count, thm:1.7.3#geometric-tail, sec4#boundary-arcs-directed
```

### F35 inv:proof:L2509

```
DISPOSITION: NODE lem:4.2#P-minus-k, lem:4.2#P-plus-k, lem:4.2#leftmost-in-submap, lem:4.2
```

### F36 inv:proof:L2648

```
DISPOSITION: NODE thm:1.7.2#proof, thm:1.7.2#increment-determined, thm:1.7.2#equal-laws, def:4.1#noncrossing-geodesics, def:4.1#Pj-determined-by-map
```

### F37 inv:proof:L2675

```
DISPOSITION: NODE thm:1.7.1#proof, thm:1.7.1#measurability, thm:1.7.1#strong-markov-split, thm:1.7.1#joint-independence-at-stopping-times, thm:1.7.1#cut-independence, thm:1.7.1#induction-mutual, def:4.1#noncrossing-geodesics, def:4.1#Pj-determined-by-map
```

### F38 inv:proof:L2924

```
DISPOSITION: NODE lem:4.7, lem:4.7#shift-recursion, lem:4.7#sdp-additivity, lem:4.7#decreasing, lem:4.7#iid-excursions, lem:4.7#permutation-invariance-event, lem:4.7#sdp-sum, lem:4.7#permutation-invariance-F, lem:4.7#limit-event-cap
```

### F39 inv:L2900:restriction-no-ambiguity

```
SOURCE: source/paper.txt#inv:L2900:restriction-no-ambiguity@L2890-L2903
```
