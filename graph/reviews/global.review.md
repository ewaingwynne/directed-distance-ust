# Global root-closure review

REVIEWER: reviewer-global/sonnet
DATE: 2026-11-21

## 0. Header

Scope: the merged `DEPGRAPH.md` (474 nodes, 1450 edges, GRAPH_VERSION 4) and `DEPGRAPH_COVERAGE.md` (619 items) after the seven fresh slice reviews A-G were applied. All 21 frozen theorem roots were traced backward through their closure (computed with `tools/proof_depgraph.py --json` and an independent closure script over DEPS+ROUTES). The four source-statement fields of every root were reconstructed from `source/paper.txt` / the TeX and compared with the node and with the *statement* of the frozen anchor file. The 10 PROPOSED graph records and 10 PROPOSED coverage items named in the task were reviewed with the full slice-review checklist of `graph/REVIEWER_BRIEF.md`. No Lean was run; nothing but this report was written.

Spans re-read: `source/paper.txt` L405-L535 (Def 1.4, Thms 1.5-1.8), L556-L650 (Thms 1.10, 1.12), L1216-L1700 (Sections 2.4-2.6, Lemmas 2.11-2.19), L1818-L1915 (Section 2.7), L1962-L2273 (Section 3 in full), L2311-L2372, L2404-L2760 (Section 4 setup, Lemmas 4.2, 4.3, proofs of Thm 1.7(1),(2), statement of Prop 4.4), L2726-L2731, L2955-L2962, L3076-L3084, L3405-L3428, L3606-L3881 (Section 6.1), L3740-L3747, L3830-L3836, L3882-L4175 (Section 6.2, Thm 6.4), L4238-L4262 (Prop 7.1), L4393-L4822 (Prop 7.2, Lemma 7.3, Section 7.3); `source/arxiv-2609.22514v1/Finite.tex` L148-L262, `Universality.tex` L33, `Exponent.tex` L319-L326; `ERRATA.md` (E1, AUTO-4/5/8/12), `review/source-audit/S3.md` Part B; `graph/EXTRACTION_SPEC.md`, `graph/anchor-table.md`, `frozen-anchor-manifest.json`; the statements (docstring + theorem line only) of `Prop_2_7`, `Lemma_2_10`, `Lemma_2_18`, `Lemma_2_18_Restricted`, `Lemma_2_19`, `Prop_3_5`, `Thm_1_5`..`Thm_1_12`, `Thm_6_1/2/4`, `Prop_7_1/2`, `Lemma_7_3` and the auxiliary sealed `CompEvent.lean` definition.

Mechanical checks (scripts):
- `proof_depgraph.py --check` passes. 474/474 nodes lie in the closure of some root; `outside_root_closure = []`, `uncovered_nodes = []`.
- Anchor identity: for all 54 nodes with a `FROZEN_ANCHOR_ID`, `FROZEN_FILE`, `FROZEN_DECL`, `FROZEN_ABI_SHA256`, `CONTRACT_ID`, `CONTRACT_VERSION` equal the manifest entry exactly; each of the other 420 nodes has `FROZEN_*: -`. The 21 theorem anchors are `AUTHOR_APPROVED` (state `DRAFT_SORRY`, approved 2026-11-21), the 33 definition anchors `SEALED`.
- Every DEPS/ROUTES entry has exactly one EDGE line and conversely; every EDGE has three fields.
- Coverage: 609 items REVIEWED, 10 PROPOSED (exactly the ten of this review).
- EDGE locators: 65 edges cite a range outside the consumer's own STATEMENT/PROOF range; all were inspected. Only the one in F10 is a wrong use site; the others cite the preceding sentence of the same proof or the paragraph where the proof sub-step is written (cosmetic, see G7).

Tally. Rule for roots: a root is FAIL iff its closure contains a topology-affecting defect (a frozen definition consumed outside the scope of its Lean anchor, or a missing prerequisite edge); wording, locator and NOTE-tag defects in closure nodes are reported in sections 2-3 and do not fail roots.
- Roots: 21 checked, 12 PASS, 9 FAIL. All nine fail for one finding (F1-F4): the leftmost directed geodesic between non-apex boundary vertices is modelled by the frozen anchor `def:leftmostGeodesic`, which in Lean is only the x1->x2 Mullin-map instance.
- Reviewer-authored graph records (task 5): 10 checked, 5 PASS, 5 FAIL (all minor record-level defects: a missing or misplaced edge, a premise in SOURCE_HYPOTHESES, a missing SOURCE_GAP tag; none changes a source statement).
- Coverage items (task 5): 10 checked, 9 PASS, 1 FAIL.
- Fixes: 14 (F1-F14), of which one brand-new node (F1). F1-F4 are the topology-affecting fixes. No node has to be deleted.
- Other findings: section 3 (G1-G8). Unresolved author questions: section 5 (Q1-Q3).

## 1. Root verdicts

For all 21 roots the four source fields agree with the source as modified by the rulings (E1, AUTO-1, -3, -5, -6, -8, -10, -13, R1, R4) and with the frozen statement; the `FROZEN_*` fields equal the manifest. Sizes in parentheses are closure sizes.

PASS prop:2.7 (24 nodes; the AUTO-1 form (a)-(c) matches the three conjuncts of the frozen statement; the simple-arc repair AUTO-3 is in the hypotheses)
PASS lem:2.10 (29; the source's separate uniformity of v and e is strengthened to the frozen joint uniformity, declared in NOTE; conditioning on the isomorphism class of the unmarked data matches)
PASS lem:2.18 (37; E1 corrected form: (i) 0<C_{l,r}<infinity for all l,r, (ii) the printed identification only at l=0; the printed l>=1 claim is correctly not a node; the closure child lem:2.18#l0-identification has the wording defect F6)
PASS lem:2.18.restricted (35; conditional law of Z|[0,tau-1] on first-passage walks, 4P[E_{l,r}] = total restricted mass; the sealed support definitions boltzmannLawFirst/firstPassageWeight/EEvent are manifest anchors, not graph nodes, and are carried by the SOURCE fields)
PASS lem:2.19 (61; the leftmost geodesic used is the x1->x2 instance, exactly the Lean scope of def:leftmostGeodesic; premises of Lemmas 2.11/2.12/2.16 are supplied in the lem:2.19#Phi-* children; the free Boltzmann law is used, as E1 requires)
PASS prop:3.5 (21; the frozen statement is the first claim only, the cut-vertex consequence is prop:3.5#cut-vertices; the two routes are an OR via ROUTES, the shared steps expectation-diverges and renewal are AND; F7 is a NOTE tag)
PASS thm:1.5 (84; uniqueness, existence and the AUTO-8 measurable version; quantifier order omega, X, k,k',(w_j), j large is kept; the non-vacuity footnote is thm:1.5#admissible-sequence)
FAIL thm:1.6: closure contains cor:3.8#geodesics-nested and cor:3.9#leftmost-identification, which consume the instance-scoped frozen anchor def:leftmostGeodesic for leftmost geodesics from non-apex boundary vertices x_k (Fix F1-F4; also F5, F8, F9 in its closure)
FAIL thm:1.7.1: closure contains cor:3.8#geodesics-nested and cor:3.9#leftmost-identification, which consume the instance-scoped frozen anchor def:leftmostGeodesic for leftmost geodesics from non-apex boundary vertices x_k (Fix F1-F4; also F5, F8, F9; AUTO-6 induction thm:1.7.1#induction-mutual is present and its premises Prop 4.4, Lemma 4.3, measurability are discharged in thm:1.7.1#cut-independence and #measurability)
FAIL thm:1.7.2: closure contains cor:3.8#geodesics-nested and cor:3.9#leftmost-identification, which consume the instance-scoped frozen anchor def:leftmostGeodesic for leftmost geodesics from non-apex boundary vertices x_k (Fix F1-F4; also F8, F9)
PASS thm:1.7.3 (71; the printed "x in R+" is realised by (3/4)^ceil(x) <= exp(-c_1 x) for all x>=0; the directed path x_k->x_{k+1} and the geometric domination of d are separate steps; the admissible-sequence premise of the Busemann property is supplied by thm:1.5#admissible-sequence)
PASS thm:1.7.4 (64; deterministic, via the directed left boundary arc and the admissible sequence)
FAIL thm:1.8: closure contains cor:3.8#geodesics-nested and cor:3.9#leftmost-identification, which consume the instance-scoped frozen anchor def:leftmostGeodesic for leftmost geodesics from non-apex boundary vertices x_k (Fix F1-F4; also F5, F8, F9; the only external of its proof is ext:bg25-tauberian whose premises are discharged in thm:1.8#apply-tauberian, see G4)
FAIL thm:6.1: closure contains cor:3.8#geodesics-nested and cor:3.9#leftmost-identification, which consume the instance-scoped frozen anchor def:leftmostGeodesic for leftmost geodesics from non-apex boundary vertices x_k (Fix F1-F4; also F5, F8, F9, F14; the premise of the cut-probability bound P[k in S] >= c/k is the OR node thm:6.1#cut-probability with the [DW15] and AUTO-5 routes, the concentration lemma is an OR of the [GM21a] and in-project mgf routes; hB/hX of Theorem 1.5 are discharged at thm:6.1#increment-input and eq:6.9 by an edge to thm:1.5)
FAIL thm:6.2: closure contains cor:3.8#geodesics-nested and cor:3.9#leftmost-identification, which consume the instance-scoped frozen anchor def:leftmostGeodesic for leftmost geodesics from non-apex boundary vertices x_k (Fix F1-F4; also F5, F8, F9, F14; the conditioning on E_n uses thm:2.2 + prop:2.7 + claim:st-map-mullin-map and the Mullin count ext:mullin-count / ext:stirling as external leaves, which is the R1 boundary)
FAIL thm:6.4: closure contains cor:3.8#geodesics-nested and cor:3.9#leftmost-identification, which consume the instance-scoped frozen anchor def:leftmostGeodesic for leftmost geodesics from non-apex boundary vertices x_k (Fix F1-F4; also F5, F8, F9; the joint statement with probability 1-delta is thm:6.4#joint = parts (1),(2) each at delta/2; Cases A/B are the repaired split of S5-P2 and both stochastic-boundedness steps now carry non-display labels)
PASS prop:7.1 (89; the two routes for the degree bound are OR under prop:7.1#degree-bound: ext:ghs20-degree via prop:7.1#ghs20-transfer, and the AUTO-9 route; the parenthesisation c_7 log n (SDP+1) was checked against Universality.tex L33)
PASS prop:7.2 (56; the frozen quantifier order (couplings first, then p, then c) is kept; prop:7.2#apply-lemma-7.3 supplies C0=C0(p) and both premises of the frozen Lemma 7.3 are discharged by prop:7.2#coupling-existence; the deterministic comparison is for every C0>=1; F10 is a locator fix)
PASS lem:7.3 (19; uniform in the coupling and in c>=c_0(p,b_0,b_1); the AUTO-10 reading of condition (3) is realised by lem:7.3#cond3-reduction, where the settled off-by-one s = C0 log n/36 - 1/r^2 with r = 6 C0 log n gives s r^2 = C0^3 (log n)^3 - 1 cells in (0,T_r] plus the cell j=i1, i.e. exactly the literal bound of def:Cond3)
FAIL thm:1.10: closure contains cor:3.8#geodesics-nested and cor:3.9#leftmost-identification, which consume the instance-scoped frozen anchor def:leftmostGeodesic for leftmost geodesics from non-apex boundary vertices x_k (Fix F1-F4; also F5, F8, F9, F10, F14; see also G6 for the template edges eq:7.32 -> thm:1.12#upper-bound)
FAIL thm:1.12: closure contains cor:3.8#geodesics-nested and cor:3.9#leftmost-identification, which consume the instance-scoped frozen anchor def:leftmostGeodesic for leftmost geodesics from non-apex boundary vertices x_k (Fix F1-F4; also F5, F8, F9, F10, F14)

## 2. Reviewer-added records

Graph records (task 5, EXTRACTOR a slice reviewer, TOPOLOGY_STATUS PROPOSED). Spans re-read are given per line.

PASS def:2.15 (source L1470-L1535; arbitrary-P Definition 2.15 with left/right sets, T^R = P union T restricted, E^R with P singly oriented, degenerate x1=x2 case; consumers lem:2.16 and the anchor def:geodesicCutMaps; the anchor edge to def:2.15 is the instance relation)
FAIL lem:2.18#l0-identification: SOURCE_HYPOTHESES names "the restricted computation of lem:2.18#conditioning-identity", a proof ingredient (it is a DEPS entry, not a premise of the source statement); the vacuity argument itself is right (for l=0, L>=0 on [0,n] so no m<=n has L(m)=min_{j<m}L(j)-1<=-1) and the SOURCE_GAP tag is correct (Fix F6; source L1603-L1640 re-read)
PASS lem:3.4#shift-invariance (L2031-L2050; n>T_k: n in S(Z) iff n-T_k in S(Z') holds because both coordinates are at their running minimum at T_k, so L(n)<=min_{[0,T_k]}L is implied by L'(n-T_k)=min L'; for k=0 it is trivial; the NOTE claim that Lemmas 4.5/4.7 use it is true only of lem:4.7#shift-recursion, which lacks the edge, Fix F5)
FAIL prop:3.5#ballot-formula: the closed form is asserted without proof in S3 (and is correct: p(1)=1/2, p(2)=1/2, p(3)=3/8) but the NOTE does not carry the SOURCE_GAP tag, so the node is missing from the gap register (Fix F7). The arithmetic downstream was re-derived: p(2j-1)=p(2j)=C(2j,j)4^{-j} >= 1/sqrt(4j) >= 1/sqrt(2(k+1)), and AM-GM gives p(K)p(n-K) >= 1/(n+2)
PASS lem:3.11#m1-witness (L2227-L2273; the SOURCE_GAP is genuine: T_m->infinity alone does not give x_k != u_{T_m}; one needs L(T_m)->-infinity via (2.27), which is eq:2.27 -> eq:2.27#almost-sure, and that x_k equals at most one x_{-j}; the only-if part of lem:3.11#vertex-membership is not needed since the exhaustion V(m_{0,j}) increasing to {x_k} suffices, which vertex-membership also states)
FAIL lem:4.2#leftmost-in-submap: DEPS lack eq:4.3 (tau_k, eta_k define the shifted maps and are the stopping times used for the strong Markov step) and def:3.7 (the conclusion is Definition 3.7 applied to the shifted infinite directed map); the SOURCE_GAP content is correct (existence/uniqueness in the shifted map, sub-map distances dominate, dart identification via time pairs) (Fix F8; L2504-L2564 re-read)
FAIL def:4.1#Pj-determined-by-map: DEPS lack eq:4.3 (the shifts tau_k, eta_k) (Fix F9; L2641-L2700 re-read). Remark: the node asserts that all P_j, j<=k, are recovered from M^{k,L}; the source supports this only for P_k, P_{k-1} (Thm 1.7(2) proof via Lemma 4.3); for j<k the source says only that P_j are infinite directed paths in the map. This is exactly the unsupplied bridge and is correctly flagged SOURCE_GAP; see Q2
PASS thm:6.4#case-A-bounded (L4076-L4111; RHS of (6.37) is X(k) + normalising difference - X^n(-k^n); (6.31) covers the index ranges because 0<=k^n<=sigma_up^L_n lies inside [-sigma_up^L_n-1, sigma_up^R_n+1] and k lies inside [-sigma_lo^L_n-1, sigma_lo^R_n+1]; (6.36) covers the difference; uniformity in x_k holds because neither (6.31) nor (6.36) mentions k; the old display ids eq:6.37/eq:6.38 are gone from DEPGRAPH.md and the coverage items were re-mapped. Cosmetic: STATEMENT_SOURCE still uses the label #eq:6.37 for L4104-L4108 while thm:6.4#case-A uses it for L4076-L4087; harmless)
PASS thm:6.4#case-B-bounded (same span; the -1 term is deterministic; same remark on the label #eq:6.38)
FAIL prop:7.2#apply-lemma-7.3: the EDGE to def:GoodEvent cites L4545-L4549, where the event is introduced, instead of the use site L4579-L4582 where Lemma 7.3 and the choice of C0 are stated (Fix F10). Content PASS: the frozen Lemma 7.3 is for every c>=c_0(p,b_0,b_1) and the node takes C0=max(c_0,1), so both Lemma 7.3 and the C0>=1 needed by prop:7.2#deterministic-comparison are met; the coupling does not depend on p, only C0 does (matches the frozen order of quantifiers)

Coverage items (task 5).

FAIL inv:L1219:cw-convention: the convention (unbounded component to the right = counterclockwise, left = clockwise) is already a node, def:planar-map-boundary (it is also the disposition of inv:L892:loop-orientation); the item maps to lem:2.11 with the reason "recorded in the conclusions of lem:2.11 and lem:2.12", but lem:2.12 states no convention and neither lem:2.11 nor lem:2.12 has an edge to def:planar-map-boundary, although both statements are about clockwise objects (Fix F11, F12, F13)
PASS inv:remark:L1285:endpoint-hypotheses (L1281-L1292; motivating remark for Lemma 2.13, both endpoint hypotheses are in the statement of lem:2.13 and the definitions of V and V-bar are L1293-L1303 in def:boundary-sets; the claim "false without hypotheses" is a verification of S2 and is not an input of any later proof)
PASS inv:remark:L1667:T-information-2.19 (L1665-L1672; the content (M^L records which edges of P are in T, M^R does not) is the definition of T^R, E^R in def:geodesicCutMaps / def:2.15; no proof uses the remark as a claim)
PASS inv:L1906:walk-law (L1900-L1915 and L1818-L1830; the one-sided walk Z with increments (2.26) is the anchor def:walkLaw, which lists the range L1817-L1840)
PASS inv:L2562:strong-markov (L2560-L2566; strong Markov at tau_k, eta_k; ext:strong-markov-walk is consumed at thm:1.7.1#strong-markov-split, lem:4.3 and lem:3.4 as the other uses cited)
PASS inv:L2728:hewitt-savage (L2726-L2731 is the roadmap sentence; the use is L2955-L2962 in lem:4.7#iid-excursions, the only consumer of ext:hewitt-savage; correct)
PASS inv:L3079:backward-martingale (L3076-L3084; sole consumer prop:4.4#limit-m; the SOURCE_GAP on Levy's downward theorem is carried there)
PASS inv:L3408:slln (L3405-L3428; the i.i.d. increments k<=0 resp. k>=1 and the law of large numbers; consumers lem:5.3#left-slln, #right-slln)
PASS inv:L3743:hoeffding (L3740-L3747 and L3950-L3956; consumers eq:6.11 and eq:6.30; a maximal form is needed for (6.30), recorded as a SOURCE_GAP at eq:6.30)
PASS inv:L3832:stirling (L3830-L3836 and L4815-L4820; consumers eq:6.20 and thm:1.10#dyck-probability)

## 3. Other findings

G1 Reachability (task 4). Every one of the 474 nodes is in the closure of at least one root (no node outside every closure). Closure sizes: prop:2.7 24, lem:2.10 29, lem:2.18 37, lem:2.18.restricted 35, lem:2.19 61, prop:3.5 21, thm:1.5 84, thm:1.6 283, thm:1.7.1 203, thm:1.7.2 145, thm:1.7.3 71, thm:1.7.4 64, thm:1.8 275, thm:1.10 446, thm:1.12 437, thm:6.1 311, thm:6.2 329, thm:6.4 318, prop:7.1 89, prop:7.2 56, lem:7.3 19. Nodes reached only through one alternative of an OR (for example prop:3.5#route-dw15 / #dw15-bound / ext:dw15-cone, thm:6.1#route-gm21a / ext:gm21a-concentration, prop:7.1#route-ghs20 / ext:ghs20-degree) are legitimately in the closure: each is a ROUTES alternative whose sibling route closes the root without it. The 8 alternative routes are all consistent (ROUTES on the parent, ROUTE_FOR on the route, premises shared by both routes as AND siblings). The 19 external leaves are exactly the canonical IDs of EXTRACTION_SPEC section 5 plus ext:backward-martingale; the 39 dependency leaves are definitions, externals, and the in-project leaves eq:6.27, eq:6.39 (the O_P / Omega_P conventions), eq:7.7, lem:7.3#bad-cell-counting, lem:7.3#ghs20-reading, prop:3.5#ballot-formula, thm:6.1#mgf-bound.

G2 Leftmost geodesic scope (global-notes item from review C; Fix F1-F4). The anchor `def:leftmostGeodesic` is, in Lean, the leftmost geodesic of the directed Mullin map of an encoding walk from x1 to x2 (anchor table: "Def 2.14 (literal, AUTO-12)"; the node records this in NOTE). Cors 3.8 and 3.9 use leftmost geodesics from x_k (k in Z, not an apex of a corner) to u_{T_m}, in the infinite map m_{0,inf} and in the finite maps m_{0,T_m}; cor:3.8#geodesics-nested and cor:3.9#leftmost-identification consumed the anchor for these. Review C recorded this only as a SOURCE_GAP text. It is not enough: a Lean worker cannot discharge those two nodes from the frozen anchor, and the 9 roots whose closure contains them (thm:1.6, 1.7.1, 1.7.2, 1.8, 1.10, 1.12, 6.1, 6.2, 6.4) inherit the mismatch. Consistency check, graph-wide: the other users of `def:leftmostGeodesic` are the lem:2.19 family, def:geodesicCutMaps and the x1->x2 use of P_0 (u_0 is the apex of C^1, u_k the apex of C^2, L3652-L3655), which are inside the anchor's scope; def:3.7, cor:3.9#visits-once and lem:4.7#sdp-additivity only use the generic def:2.14. Fix: one new ordinary definition node carrying the general printed leftmost geodesic (F1), re-pointing the two consumers (F2, F3), and adding it to the inventory disposition (F4).

G3 Global-notes items, ruled:
- review A (F2 note), thm:1.5 edges where the AUTO-8 premise is discharged: PASS. Consumers of thm:1.6 (thm:6.4#tightness-of-X, thm:6.4#regularity-zero, eq:6.40) all have an edge to thm:1.5; the consumers of thm:1.7.x/1.8 in slice E carry the AUTO-8 hypothesis in their own SOURCE_HYPOTHESES (they are statements about "X any measurable ... Busemann", discharged at the slice F/G consumers), and slice F nodes that use X (thm:6.1#increment-input, eq:6.9, eq:6.44, thm:6.4#shifted-busemann, lem:5.1#shifted-busemann, eq:5.1) carry thm:1.5. No consumer applies thm:1.6/1.7.*/1.8 to a concrete X without a thm:1.5 edge or a carried hypothesis.
- review B: lem:4.5 and lem:4.5#mullin-restriction have the edge to lem:2.18#c-finite (and use the free law, not the E1-restricted one): PASS. lem:4.2#P-plus-k cites lem:2.11 and lem:2.12 directly, but only for the finite map (m_{0,eta_k},E_{0,eta_k}), which is what both lemmas are about (the EDGE texts say so); the infinite-map uses go through def:fui-mullin-map#topological-lemmas (sec4#boundary-arcs-directed, thm:1.7.3#edges-oriented): PASS.
- review C: leftmost scope: G2 above. The PROPOSED records lem:3.4#shift-invariance, prop:3.5#ballot-formula, lem:3.11#m1-witness: section 2.
- review D, E, F, G records: section 2. Review E: the explicit Tauberian constant a = -Im(c_2)/sqrt(2 pi) at nu = 1/2 of ext:bg25-tauberian equals -(nu/Gamma(1-nu))/cos(pi nu/2) Im c_2 at nu=1/2 (nu/Gamma(1/2)=1/(2 sqrt(pi)), 1/cos(pi/4)=sqrt 2, product 1/sqrt(2 pi)), i.e. the DLQG1 form quoted in the notes; consistent. The equality Im(conj(w_F)) = Im(w_G) < 0 that Exponent.tex L326 attributes to Case 2 is modelled correctly in thm:1.8#same-constant as the combination of 'each Im < 0' with w_G = +-conj(w_F) from (5.49); c_2 = conj(w_F) for Y_F is right. Review F: eq:6.34 and eq:6.30 SOURCE_GAPs are genuine; no further edge is missing there. Review G: lem:7.3#cond3-count/#cond3-reduction checked, the off-by-one repair is consistent with def:Cond3 (see lem:7.3 verdict).

G4 Evidence and coverage (task 2). Statement-level reconstruction of the seven AUTO-8 roots (thm:1.5-thm:1.8) and of the others shows that no source premise is dropped and none is added; the notable global points: Thm 1.8's mean-zero part and both tail asymptotics hang on one Tauberian external; Thm 1.7(3) in the printed form (x in R+) needs (3/4)^ceil(x) <= (3/4)^x, correct; Thm 6.4 (2) is about V (lower vertices) as in the TeX (LV, UV) and the frozen statement. Substantive proof paragraphs: the sampled paragraphs of Sections 3, 4, 6, 7 that carry an obligation (L2250-L2262 m_1(k) and chain limit, L2504-L2564 Lemma 4.2, L2641-L2700 independence induction, L3990-L4111 Thm 6.4 first part, L4579-L4691 Prop 7.2 steps (1)-(4), L4693-L4822 Section 7.3) all appear as nodes with SOURCE_GAP where the text is silent. No unexcluded paragraph without a node was found in those spans.

G5 Missing edges found while tracing (Fix F5, F12-F14). (a) lem:4.7#shift-recursion uses precisely the deterministic shift property proved in lem:3.4#shift-invariance but has no edge (F5). (b) lem:2.11 and lem:2.12 state "clockwise" and have no edge to the convention node def:planar-map-boundary (F12, F13, with F11). (c) thm:6.1#cut-probability states a bound on P[k in S] with no direct edge to def:simultaneousRunningMinTimes / def:walkLaw (F14).

G6 Template edges in thm:1.10. eq:7.32 and eq:7.33 depend on thm:1.12#upper-bound resp. #lower-bound (the source says "the verbatim proof in (1)/(2)"), so the closure of thm:1.10 contains Brownian nodes (def:IsTwoSidedPlanarBM, eq:7.23-7.26) that the statement of Theorem 1.10 does not use. This over-approximates the dependencies (safe for topology) but could mislead Lean scheduling. No fix is proposed because the source gives no separate argument and splitting eq:7.32/7.33 into MS-version steps would invent nodes; see Q3.

G7 Cosmetic locator drift (no fix proposed): thm:6.4#case-A-bounded/#case-B-bounded reuse the display labels eq:6.37/eq:6.38 inside their locator fragments; prop:7.2#deterministic-comparison cites its sub-steps at L4584-L4691 while its own range is L4545-L4549 and L4581-L4582; thm:1.5#measurable-version cites the definition paragraph L2086-L2099 before its own range L2110-L2134; lem:3.11#m1-witness cites L2241-L2246 for two edges (recall paragraph) and L2250-L2253 for the witness. All point to the correct paragraph of the proof.

G8 Frozen-anchor consumption. The roots that are conditional on the Lean statement (thm:1.6, 1.7.x, 1.8 take hX, hB; prop:7.2 takes IsCouplingSeq / KMTMoment through lem:7.3; thm:1.12 takes IsTwoSidedPlanarBM) have the premise supplied at every application: thm:1.5 and the consumer's own hypotheses for X; prop:7.2#coupling-existence for the coupling; def:IsTwoSidedPlanarBM at thm:1.12#window-law, #marginal-transfer and eq:7.31. Non-graph sealed support definitions (CompEvent, EEvent, boltzmannLawFirst, firstPassageWeight, tauOf) are used by the frozen statements but have no graph node; their content is in the SOURCE fields of prop:7.2, lem:2.18, lem:2.18.restricted, which is consistent with the anchor table listing only 54 graph anchors.
## 4. Fixes

### F1 new def:2.14#leftmost-general

```
NODE: def:2.14#leftmost-general
KIND: definition
TITLE: Leftmost directed geodesic between two boundary vertices of a directed planar map with boundary (Definition 2.14, general form)
STATEMENT_SOURCE: source/paper.txt#def:2.14#leftmost-general@L1454-L1460
PROOF_SOURCE: -
CONTRACT_ID: B.def.2.14.leftmost-general
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (M,E) a directed map that is a planar map with boundary; x, x' vertices of M lying on dM (not necessarily distinct); the union U of all directed geodesics of (M,E) from x to x' is neither empty nor a single vertex (or x = x', in which case the geodesic is the single point x)
SOURCE_QUANTIFIERS: for every such directed planar map with boundary and every such pair x, x'
SOURCE_CONCLUSION: U is a directed planar map with boundary and the leftmost directed geodesic in (M,E) from x to x' is the clockwise boundary arc of U from x to x' (a single point if x = x')
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.14, def:planar-map-boundary
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-global/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: scope of the frozen anchor. The anchor def:leftmostGeodesic (and its step def:2.14#boundary-arc-directed, S2-P1) is the Mullin-map instance x = x1, x' = x2 of a finite Mullin map; that is all the Lean file carries and all S2 verified. Cors 3.8 and 3.9 use the leftmost geodesic from x_k (not an apex) to u_{T_m}, in the infinite map m_{0,inf} and in the finite map m_{0,T_m}; for those pairs the printed claims (U is a planar map with boundary; its clockwise arc is a directed geodesic; uniqueness) are asserted without argument and are not covered by the anchor. This node carries the general printed definition (second half of Definition 2.14, L1454-L1460) so that cor:3.8#geodesics-nested and cor:3.9#leftmost-identification no longer consume the instance-scoped anchor. The anchor stays the dependency of the x1->x2 uses (lem:2.19 family, def:geodesicCutMaps).
EDGE: def:2.14 | source/paper.txt#def:2.14#leftmost-general@L1450-L1454 | geodesics whose union U is taken
EDGE: def:planar-map-boundary | source/paper.txt#def:2.14#leftmost-general@L1454-L1460 | planar map with boundary, dM, clockwise boundary arc
```

### F2 cor:3.8#geodesics-nested

delete the EDGE line(s) to `def:leftmostGeodesic` (the block lists the full remaining set).

```
DEPS: sec3#branch-through-cut, prop:3.5#cut-vertices, sec3#m1-witness, lem:3.2, def:2.14#leftmost-general, def:2.14
EDGE: sec3#branch-through-cut | source/paper.txt#cor:3.8#proof@L2172-L2176 | existence of finite directed paths from x_k to u_{T_m}, so P_{k,m} is defined
EDGE: lem:3.2 | source/paper.txt#cor:3.8#proof@L2178-L2179 | every path from x_k to u_{T_{m'}} passes through u_{T_m}
EDGE: def:2.14 | source/paper.txt#cor:3.8#proof@L2176-L2181 | directed geodesic
EDGE: prop:3.5#cut-vertices | source/paper.txt#cor:3.8#proof@L2162-L2164 | lambda_{T_m} critical, the premise of Lemma 3.2
EDGE: sec3#m1-witness | source/paper.txt#cor:3.8#proof@L2164-L2167 | the range m>=m_1(k)
EDGE: def:2.14#leftmost-general | source/paper.txt#cor:3.8#proof@L2176-L2181 | P_{k,m} is the leftmost directed geodesic from the boundary vertex x_k (not an apex) to u_{T_m} (Def 2.14, general form) and is unique
```

### F3 cor:3.9#leftmost-identification

delete the EDGE line(s) to `def:leftmostGeodesic` (the block lists the full remaining set).

```
DEPS: cor:3.9#containment, def:2.14#leftmost-general, def:3.7#leftmost-well-defined, cor:3.8#geodesics-nested
EDGE: cor:3.9#containment | source/paper.txt#cor:3.9#proof@L2203-L2203 | both parts lie in the sub-maps
EDGE: def:3.7#leftmost-well-defined | source/paper.txt#cor:3.9#proof@L2203-L2203 | uniqueness of the leftmost infinite directed geodesic in the shifted map
EDGE: cor:3.8#geodesics-nested | source/paper.txt#cor:3.9#proof@L2203-L2203 | P_k(x_k,u_T) equals P_{k,m} as defined in Cor 3.8
EDGE: def:2.14#leftmost-general | source/paper.txt#cor:3.9#proof@L2203-L2203 | uniqueness of the leftmost directed geodesic in the finite map from x_k (not an apex) to u_{T_m}
```

### F4 inv:definition:2.14

```
DISPOSITION: NODE def:2.14, def:2.14#leftmost-general, def:leftmostGeodesic, def:2.14#boundary-arc-directed
REASON: geodesic, the general printed leftmost geodesic (def:2.14#leftmost-general, used by Cors 3.8/3.9 from non-apex vertices), its Lean anchor instance x1->x2 (def:leftmostGeodesic), and the unproved directedness of the boundary arc
```

### F5 lem:4.7#shift-recursion

```
DEPS: def:simultaneousRunningMinTimes, def:3.3#T-k, eq:4.3, eq:4.6, lem:3.4#shift-invariance
EDGE: def:simultaneousRunningMinTimes | source/paper.txt#lem:4.7-proof@L2938-L2940 | cone/simultaneous running minimum times of Z and of Z_m (T_{k_m} is itself such a time)
EDGE: eq:4.3 | source/paper.txt#lem:4.7-proof@L2938-L2940 | tau_{m+1} for Z as tau(Z_m) after the shift
EDGE: eq:4.6 | source/paper.txt#lem:4.7-proof@L2938-L2940 | definition of k_m, k_{m+1}
EDGE: def:3.3#T-k | source/paper.txt#lem:4.7-proof@L2938-L2940 | T(Z_m) is the largest such time before tau(Z_m); T_{k_{m+1}}=T_{k_m}+T(Z_m)
EDGE: lem:3.4#shift-invariance | source/paper.txt#lem:4.7-proof@L2938-L2940 | n > T_{k_m} is a simultaneous running minimum time of Z iff n-T_{k_m} is one of the shifted walk Z_m, hence T_{k_{m+1}} = T_{k_m} + T(Z_m)
```

### F6 lem:2.18#l0-identification

```
SOURCE_HYPOTHESES: l = 0, r in Z>=0; Z, tau and E_{0,r} as in def:2.18.tau-E
```

### F7 prop:3.5#ballot-formula

```
NOTE: SOURCE_GAP: AUTO-5 / S3 (review/source-audit/S3.md L84): the closed form p(k) = C(k,floor(k/2)) 2^{-k} is stated in the source audit without proof and is not in the paper. Reflection principle / ballot theorem for simple random walk on Z; the formula is not in Mathlib in this form. Leaf step with no in-graph prerequisite (the author may prefer to cite it as an ext: leaf).
```

### F8 lem:4.2#leftmost-in-submap

```
DEPS: lem:4.2#P-minus-k, lem:4.2#P-plus-k, cor:3.8, def:3.7, eq:4.3, ext:strong-markov-walk, def:shifted-maps, def:time-pair#window-rule
EDGE: lem:4.2#P-minus-k | source/paper.txt#lem:4.2@L2557-L2558 | P_{-k} is an infinite directed path of the tau_k-shifted map
EDGE: lem:4.2#P-plus-k | source/paper.txt#lem:4.2@L2558-L2559 | P_k is an infinite directed path of the eta_k-shifted map
EDGE: cor:3.8 | source/paper.txt#lem:4.2@L2559-L2560 | uniqueness of the leftmost infinite directed geodesic
EDGE: ext:strong-markov-walk | source/paper.txt#lem:4.2@L2559-L2560 | Cor 3.8 applies to the shifted walks Z(tau_k+.)-Z(tau_k), Z(eta_k+.)-Z(eta_k), which are copies of Z (the source states this only after the lemma, L2562-2564)
EDGE: def:shifted-maps | source/paper.txt#lem:4.2@L2557-L2560 | the shifted maps m_{tau_k,infinity}, m_{eta_k,infinity}
EDGE: def:time-pair#window-rule | source/paper.txt#lem:4.2@L2557-L2560 | E_{a,infinity} embeds in E_{0,infinity} through time pairs, so sub-map directed paths are directed paths of the full map
EDGE: def:3.7 | source/paper.txt#lem:4.2@L2557-L2560 | leftmost infinite directed geodesic of the infinite directed map (m_{tau_k,infinity},E_{tau_k,infinity}) (resp. eta_k)
EDGE: eq:4.3 | source/paper.txt#lem:4.2@L2557-L2560 | tau_k, eta_k: the stopping times defining the shifted maps; needed for the strong Markov step
```

### F9 def:4.1#Pj-determined-by-map

```
DEPS: def:4.1#noncrossing-geodesics, lem:4.2, lem:4.3, cor:3.8, eq:4.3, ext:strong-markov-walk, def:time-pair#window-rule
EDGE: def:4.1#noncrossing-geodesics | source/paper.txt#thm1.7.2-proof@L2648-L2651 | the P_j lie in the geodesic map at k
EDGE: lem:4.2 | source/paper.txt#thm1.7.2-proof@L2652-L2656 | P_{-k}, P_k are the leftmost infinite geodesics of the shifted maps, so they are read inside the map in the same way as P_0
EDGE: lem:4.3 | source/paper.txt#thm1.7.2-proof@L2652-L2656 | (4.4)-(4.5): the maps M^{-k,L}, M^{k,R} are the geodesic maps of the shifted maps, which have the law of the k=0 maps
EDGE: cor:3.8 | source/paper.txt#thm1.7.2-proof@L2652-L2656 | uniqueness of the leftmost infinite directed geodesic singles out P_j inside the map
EDGE: ext:strong-markov-walk | source/paper.txt#thm1.7.2-proof@L2652-L2656 | Lemma 4.2 and Cor 3.8 applied to the shifted walks at tau_{len(k)}, eta_k, in particular for P_{k-1}
EDGE: def:time-pair#window-rule | source/paper.txt#thm1.7.2-proof@L2652-L2656 | identification of the paths of the map with paths of m_{0,infinity} through time pairs (S3-P3)
EDGE: eq:4.3 | source/paper.txt#thm1.7.2-proof@L2652-L2656 | tau_k, eta_k: the stopping times at which Lemma 4.2 and Cor 3.8 are applied to the shifted walks
```

### F10 prop:7.2#apply-lemma-7.3

delete the EDGE line(s) to `def:GoodEvent` (the block lists the full remaining set).

```
DEPS: lem:7.3, prop:7.2#coupling-existence, def:GoodEvent
EDGE: lem:7.3 | source/paper.txt#prop7.2-proof@L4579-L4582 | Lemma 7.3 with C0 chosen large depending on p
EDGE: prop:7.2#coupling-existence | source/paper.txt#prop7.2-proof@L4579-L4582 | discharges both conditional premises of Lemma 7.3: IsCouplingSeq and KMTMoment (b_0,b_1)
EDGE: def:GoodEvent | source/paper.txt#prop7.2-proof@L4579-L4582 | the event E^n(C0) whose probability is 1-O_n(n^{-p}) for the chosen C0 (statement of Lemma 7.3 and the choice of C0)
```

### F11 inv:L1219:cw-convention

```
DISPOSITION: NODE def:planar-map-boundary, lem:2.11
REASON: convention "counterclockwise (resp. clockwise) = unbounded component to the right (resp. left)" is recorded in def:planar-map-boundary (the same convention as inv:L892:loop-orientation) and used in the statements of lem:2.11 (no clockwise directed simple cycle) and lem:2.12; both carry an edge to def:planar-map-boundary
```

### F12 lem:2.11

```
DEPS: def:orientation, def:MMap.IsMullin, lem:2.11#first-crossing, def:planar-map-boundary
EDGE: def:orientation | source/paper.txt#lem:2.11#proof@L1233-L1236 | Def 2.9: each edge of M minus T is singly oriented from first to second crossing of the contour exploration
EDGE: def:MMap.IsMullin | source/paper.txt#lem:2.11#proof@L1231-L1237 | Mullin map data: ST T, contour exploration eta keeping T to its left, starting at a corner of the external face
EDGE: lem:2.11#first-crossing | source/paper.txt#lem:2.11#proof@L1238-L1245 | proof body: first crossing of eta with the cycle is from unbounded to bounded component, forcing counterclockwise
EDGE: def:planar-map-boundary | source/paper.txt#lem:2.11@L1219-L1225 | clockwise / counterclockwise for a simple loop (unbounded component to the left / right) used in the statement
```

### F13 lem:2.12

```
DEPS: lem:2.11, def:orientation, lem:2.12#uniqueness, lem:2.12#ccw-arc-directed, def:planar-map-boundary
EDGE: lem:2.11 | source/paper.txt#lem:2.12#proof@L1257-L1259 | E_m satisfies requirement (4) by Lemma 2.11 (existence half of (a))
EDGE: def:orientation | source/paper.txt#lem:2.12#proof@L1257-L1259 | E_m satisfies (1)-(3) by construction in Def 2.9
EDGE: lem:2.12#uniqueness | source/paper.txt#lem:2.12#proof@L1260-L1272 | uniqueness half of (a)
EDGE: lem:2.12#ccw-arc-directed | source/paper.txt#lem:2.12#proof@L1273-L1283 | second claim (b)
EDGE: def:planar-map-boundary | source/paper.txt#lem:2.12@L1249-L1256 | clockwise/counterclockwise arcs and clockwise directed simple cycles in the statement
```

### F14 thm:6.1#cut-probability

```
DEPS: def:simultaneousRunningMinTimes, def:walkLaw
ROUTES: thm:6.1#cut-probability-route-dw15, thm:6.1#cut-probability-route-ballot
EDGE: def:simultaneousRunningMinTimes | source/paper.txt#thm:6.1#cut-probability@L3712-L3716 | the event k in S (Definition 3.3) whose probability is bounded below
EDGE: def:walkLaw | source/paper.txt#thm:6.1#cut-probability@L3712-L3716 | probability under the law of the one-sided walk Z
EDGE: thm:6.1#cut-probability-route-dw15 | source/paper.txt#thm:6.1#cut-probability@L3712-L3716 | source route: (3.4) with the [DW15] cone bound
EDGE: thm:6.1#cut-probability-route-ballot | source/paper.txt#thm:6.1#cut-probability@L3712-L3716 | AUTO-5 route: ballot bound instead of [DW15]
```

## 5. Unresolved questions

Q1 (G2). Definition 2.14 asserts, for any planar map with boundary and any two boundary vertices x, x', that the union of directed geodesics is a directed planar map with boundary whose clockwise arc is a directed geodesic, and that this arc is unique. S2 verified it numerically only for the Mullin-map pair x1->x2 (S2-P1). Corollaries 3.8-3.10, hence Theorems 1.5-1.8, 6.1, 6.4, 1.10, 1.12, use it for the pairs (x_k, u_{T_m}) with x_k a general boundary vertex of m_{0,inf} or of m_{0,T_m}. Does the author want a frozen Lean statement for this general case (a second anchor), or should the Lean side prove it from the Mullin-instance anchor by a separate unfrozen lemma (the graph models it as an unfrozen SOURCE_GAP definition node after F1)?

Q2 (def:4.1#Pj-determined-by-map). The source proves measurability of X(j)-X(j-1), j<=k, with respect to (M^{k,L},E^{k,L}) by "P_j, j<=k, are infinite directed paths in the map" plus Cor 3.10; it does not say that P_j, j<k, can be read off from the map (as opposed to P_k, P_{k-1}), nor that the leftmost infinite geodesic computed with the sub-map distances is the full-map P_j. Lemma 4.2 only gives this for the shifted maps at tau_k, eta_k. Is a separate argument (or a different reading, e.g. via the shifted map at tau_{|j|}) intended?

Q3 (G6). Should the IMS statements (7.32), (7.33) be modelled as the "verbatim" repetitions of (7.22)-(7.26) and (7.28)-(7.31) with their own nodes (cleaner Lean scheduling), or is the current template edge to thm:1.12#upper-bound/#lower-bound acceptable?
