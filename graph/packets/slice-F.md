# Slice F packet: source/paper.txt L3588-L4173 (Section 6) and slice-F theorem anchors

## Nodes

NODE: ext:hoeffding
KIND: external
TITLE: Hoeffding's inequality
STATEMENT_SOURCE: external:standard#hoeffding
PROOF_SOURCE: -
CONTRACT_ID: F.ext.hoeffding
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X_1..X_k independent with X_i in [a_i,b_i]
SOURCE_QUANTIFIERS: for k, t > 0
SOURCE_CONCLUSION: P[sum (X_i - E X_i) <= -t] <= exp(-2 t^2 / sum (b_i-a_i)^2) (used for steps of range 2: exponent 2t^2/(4k))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Canonical ID from EXTRACTION_SPEC section 5; first cited in slice F (L3743 Thm 6.1 (6.11), L3954 Thm 6.4 (6.30)). Statement transcribed from the paper's use; the paper cites no reference.

NODE: ext:gm21a-concentration
KIND: external
TITLE: Concentration for i.i.d. sums bounded above [GM21a, Lemma 5.4]
STATEMENT_SOURCE: external:GM21a#lem5.4
PROOF_SOURCE: -
CONTRACT_ID: F.ext.gm21a-concentration
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: D_i i.i.d. real random variables bounded above (the paper uses: mean 0, D <= 1, left tail of order x^{-3/2})
SOURCE_QUANTIFIERS: for the law of D, then m and lambda
SOURCE_CONCLUSION: maximal partial sums max_{0<=j<=m} sum_{i<=j} D_i satisfy an exponential-in-lambda bound at scale m^{2/3} (the paper uses P[max >= lambda m^{2/3}] <= c exp(-c lambda)); exact statement not available locally (TeX key GM21b, compiled label GM21a)
CONSTANT_SCOPE: c, c' depend only on the law of D
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Canonical ID from EXTRACTION_SPEC section 5; first cited in slice F (L3755). The cited statement is not available in the corpus: the precise needed statement is S5-P1 (node thm:6.1#concentration-lemma); S5 recommends the in-project route thm:6.1#route-mgf instead of this external.

NODE: ext:mullin-count
KIND: external
TITLE: Number of ST maps with n edges [Mul67, Eq. (4.7)]
STATEMENT_SOURCE: external:Mul67#eq4.7
PROOF_SOURCE: -
CONTRACT_ID: F.ext.mullin-count
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z>=0
SOURCE_QUANTIFIERS: for n
SOURCE_CONCLUSION: the number of spanning-tree-decorated (tree-rooted) planar maps with n edges is (2n)!(2n+2)!/(n!(n+1)!^2(n+2)!) = C_n C_{n+1} (6.19)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Canonical ID from EXTRACTION_SPEC section 5; first cited in slice F (L3823). S5 verified the formula exactly for n<=400.

NODE: ext:stirling
KIND: external
TITLE: Stirling's formula
STATEMENT_SOURCE: external:standard#stirling
PROOF_SOURCE: -
CONTRACT_ID: F.ext.stirling
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: k -> infinity
SOURCE_CONCLUSION: lim_{k->inf} k! / (k^k e^{-k} sqrt(2 pi k)) = 1 (6.20)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Canonical ID from EXTRACTION_SPEC section 5; first cited in slice F (L3832). Also used in slice G (L4818) which refers to this ID.

NODE: eq:6.2
KIND: definition
TITLE: N_L(m) and N_R(m) and the fibre count of an unmarked Mullin map
STATEMENT_SOURCE: source/paper.txt#eq:6.2@L3636-L3647
PROOF_SOURCE: -
CONTRACT_ID: F.eq.6.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: finite Mullin map m=(M,T,C^1,C^2,v,e)
SOURCE_QUANTIFIERS: for m
SOURCE_CONCLUSION: N_L(m)=1+#pll m+#pul m and N_R(m)=1+#plr m+#pur m depend only on (M,T,C^1,C^2) (#pll+#pul = number of edges of the clockwise arc of dM from the apex of C^1 to the apex of C^2; #plr+#pur = number of half edges of M); the number of Mullin maps with the same first four coordinates is N_L N_R (v any arc vertex, e empty or any half edge)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:mullin-map-boundaries, def:mullinMap, def:orientation
ROUTES: -
ROUTE_FOR: -
EDGE: def:mullin-map-boundaries | source/paper.txt#eq:6.2@L3636-L3647 | N_L, N_R are defined through the boundary pieces and their counts #D
EDGE: def:mullinMap | source/paper.txt#eq:6.2@L3640-L3647 | the marked vertex v and marked half edge e ranges in Definition 2.5 give the factor N_L N_R
EDGE: def:orientation | source/paper.txt#eq:6.2@L3636-L3647 | arc edges are exactly the singly oriented boundary edges; counts of arc edges/half edges are intrinsic
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Statement and proof coincide with the definition plus a count; the identification of the counts is immediate from Def 2.5/2.6.

NODE: eq:6.3
KIND: definition
TITLE: The event E_k that SDP_{m_{0,k}}(u_0,u_k) >= Ctilde k^{1/3}
STATEMENT_SOURCE: source/paper.txt#eq:6.3@L3649-L3656
PROOF_SOURCE: -
CONTRACT_ID: F.eq.6.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; k in Z+; Ctilde>0
SOURCE_QUANTIFIERS: k in Z+, Ctilde > 0
SOURCE_CONCLUSION: E_k=E_k(m_{0,k}):={SDP_{m_{0,k}}(u_0,u_k) >= Ctilde k^{1/3}}; u_0 is the apex of C^1_{0,k} and u_k the apex of C^2_{0,k}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:shifted-maps, def:sdpE, def:MullinVertex
ROUTES: -
ROUTE_FOR: -
EDGE: def:shifted-maps | source/paper.txt#eq:6.3@L3649-L3656 | the finite directed Mullin map (m_{0,k},E_{0,k}) in which E_k lives
EDGE: def:sdpE | source/paper.txt#eq:6.3@L3649-L3656 | SDP in the definition of E_k
EDGE: def:MullinVertex | source/paper.txt#eq:6.3@L3649-L3656 | u_0,u_k are red vertices / apexes of the marked corners
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:6.1#fibre-map
KIND: step
TITLE: Map phi: M_k -> M_k^cut has fibres of size N_L N_R with a common orientation set
STATEMENT_SOURCE: source/paper.txt#thm:6.1#fibre-map@L3657-L3676
PROOF_SOURCE: source/paper.txt#thm:6.1#fibre-map@L3657-L3676
CONTRACT_ID: F.thm.6.1.fibre-map
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M_k = Mullin maps of size k; M_k^cut = those of size k with #pul m = #pur m = 0 (upper-left and upper-right boundary pieces empty)
SOURCE_QUANTIFIERS: k in Z+
SOURCE_CONCLUSION: phi(m_k)=(M,T,C^1,C^2,x_{2k},empty) with x_{2k} the apex of C^2 maps M_k to M_k^cut; each element of M_k^cut has exactly N_L N_R preimages, all sharing the orientation set of the image (Lemma 2.10)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.2, lem:2.10
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.2 | source/paper.txt#thm:6.1#fibre-map@L3657-L3665 | fibre cardinality N_L N_R
EDGE: lem:2.10 | source/paper.txt#thm:6.1#fibre-map@L3666-L3676 | all preimages have the same orientation set E (orientation depends only on (M,T,C^1,C^2))
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Construction step (map phi). The overline/underline notation of the transcript is read from the TeX: pll,plr lower pieces, pul,pur upper pieces; M_k^cut requires the upper pieces to vanish.

NODE: eq:6.4
KIND: step
TITLE: P[E_k] as a fibre-weighted ratio over M_k^cut
STATEMENT_SOURCE: source/paper.txt#eq:6.4@L3674-L3682
PROOF_SOURCE: source/paper.txt#eq:6.4@L3674-L3682
CONTRACT_ID: F.eq.6.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; m_{0,k} uniform on M_k
SOURCE_QUANTIFIERS: k in Z+, Ctilde > 0
SOURCE_CONCLUSION: P[E_k] = sum_{m in M_k^cut} 1_{E_k}(m) N_L(m) N_R(m) / sum_{m in M_k^cut} N_L(m) N_R(m)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:6.1#fibre-map, prop:2.7, eq:6.3
ROUTES: -
ROUTE_FOR: -
EDGE: thm:6.1#fibre-map | source/paper.txt#eq:6.4@L3674-L3682 | counting preimages of phi with equal orientation hence equal E_k-indicator
EDGE: prop:2.7 | source/paper.txt#eq:6.4@L3674-L3682 | m_{0,k} is uniform on M_k (Mullin bijection)
EDGE: eq:6.3 | source/paper.txt#eq:6.4@L3674-L3682 | the event E_k
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The indicator 1_{E_k} is constant on fibres because SDP(u_0,u_k) is determined by (M,T,C^1,C^2) and the orientation (Lemma 2.10), verified in S5 B.1 item 1.

NODE: eq:6.5
KIND: step
TITLE: N_L, N_R <= 4k via the encoding walk
STATEMENT_SOURCE: source/paper.txt#eq:6.5@L3689-L3700
PROOF_SOURCE: source/paper.txt#eq:6.5@L3689-L3700
CONTRACT_ID: F.eq.6.5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m in M_k^cut with encoding walk Z=(L,R) started from (0,0)
SOURCE_QUANTIFIERS: k in Z+
SOURCE_CONCLUSION: N_L(m)=1+L(k)-2 min_{0<=j<=k} L(j) <= 4k and N_R(m)=1+R(k)-2 min R <= 4k (so N_L N_R <= 16k^2 and both >= 1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.8, eq:6.2, prop:2.7
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.8 | source/paper.txt#eq:6.5@L3689-L3700 | boundary lengths #pll=-min L, #pul=L(k)-min L etc. in terms of the encoding walk
EDGE: eq:6.2 | source/paper.txt#eq:6.5@L3689-L3700 | N_L, N_R definitions
EDGE: prop:2.7 | source/paper.txt#eq:6.5@L3689-L3700 | existence of the encoding walk of an arbitrary Mullin map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:6.1#cut-iff-S
KIND: step
TITLE: Event {m_{0,k} in M_k^cut} equals {k in S}
STATEMENT_SOURCE: source/paper.txt#thm:6.1#cut-iff-S@L3707-L3713
PROOF_SOURCE: source/paper.txt#thm:6.1#cut-iff-S@L3707-L3713
CONTRACT_ID: F.thm.6.1.cut-iff-S
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}
SOURCE_QUANTIFIERS: k in Z+
SOURCE_CONCLUSION: m_{0,k} in M_k^cut iff #pul m_{0,k}=#pur m_{0,k}=0 iff L(k)=min_{0<=j<=k}L(j) and R(k)=min R iff k in S
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.8, def:simultaneousRunningMinTimes
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.8 | source/paper.txt#thm:6.1#cut-iff-S@L3707-L3713 | upper boundary lengths L(k)-min L and R(k)-min R
EDGE: def:simultaneousRunningMinTimes | source/paper.txt#thm:6.1#cut-iff-S@L3707-L3713 | S = set of simultaneous running minimum times (Def 3.3)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:6.1#cut-probability
KIND: step
TITLE: P[k in S] >= c/k (AUTO-5: >= 1/(k+2))
STATEMENT_SOURCE: source/paper.txt#eq:3.4@L3712-L3716
PROOF_SOURCE: source/paper.txt#thm:6.1#cut-probability@L3712-L3716
CONTRACT_ID: F.thm.6.1.cut-probability
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}
SOURCE_QUANTIFIERS: exists c>0, for all k in Z+
SOURCE_CONCLUSION: P[k in S] >= c/k (the source cites (3.4); AUTO-5 gives c-free 1/(k+2) via the ballot bound)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:simultaneousRunningMinTimes, def:walkLaw
ROUTES: thm:6.1#cut-probability-route-dw15, thm:6.1#cut-probability-route-ballot
ROUTE_FOR: -
EDGE: thm:6.1#cut-probability-route-dw15 | source/paper.txt#thm:6.1#cut-probability@L3712-L3716 | source route: (3.4) with the [DW15] cone bound
EDGE: thm:6.1#cut-probability-route-ballot | source/paper.txt#thm:6.1#cut-probability@L3712-L3716 | AUTO-5 route: ballot bound instead of [DW15]
EDGE: def:simultaneousRunningMinTimes | source/paper.txt#thm:6.1#cut-probability@L3712-L3716 | the event k in S (Definition 3.3) whose probability is bounded below
EDGE: def:walkLaw | source/paper.txt#thm:6.1#cut-probability@L3712-L3716 | probability under the law of the one-sided walk Z
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Two routes, same shape as prop:3.5; consumed here for every k, not only the divergence of the sum. Slice C does not own a node stating P[k in S] >= c/k itself, so this step packages its uses.

NODE: thm:6.1#cut-probability-route-dw15
KIND: route
TITLE: Route 1 (source): P[k in S]=P[min L=min R=0 on [0,k]] >= c/k by [DW15]
STATEMENT_SOURCE: source/paper.txt#eq:3.4@L3712-L3716
PROOF_SOURCE: source/paper.txt#thm:6.1#cut-probability@L3712-L3716
CONTRACT_ID: F.thm.6.1.cut-probability-route-dw15
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}
SOURCE_QUANTIFIERS: for k in Z+
SOURCE_CONCLUSION: P[k in S] >= c/k
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:3.5#reversal, prop:3.5#dw15-bound
ROUTES: -
ROUTE_FOR: thm:6.1#cut-probability
EDGE: prop:3.5#reversal | source/paper.txt#thm:6.1#cut-probability-route-dw15@L3712-L3716 | (3.4): P[k in S]=P[min L=min R=0] by time reversal
EDGE: prop:3.5#dw15-bound | source/paper.txt#thm:6.1#cut-probability-route-dw15@L3712-L3716 | the c/k lower bound from [DW15]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:6.1#cut-probability-route-ballot
KIND: route
TITLE: Route 2 (AUTO-5): P[k in S] >= 1/(k+2) via the ballot bound
STATEMENT_SOURCE: source/paper.txt#eq:3.4@L3712-L3716
PROOF_SOURCE: source/paper.txt#thm:6.1#cut-probability@L3712-L3716
CONTRACT_ID: F.thm.6.1.cut-probability-route-ballot
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}
SOURCE_QUANTIFIERS: for k in Z+
SOURCE_CONCLUSION: P[k in S] >= 1/(k+2) >= c/k (c=1/3)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:3.5#amgm-bound
ROUTES: -
ROUTE_FOR: thm:6.1#cut-probability
EDGE: prop:3.5#amgm-bound | source/paper.txt#thm:6.1#cut-probability-route-ballot@L3712-L3716 | AUTO-5: P[k in S] = E[p(K)p(k-K)] >= 1/(k+2) (this node proves the bound; the conditional independence of L and R is inside it)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:6.7
KIND: step
TITLE: P[E_k] <= (k^3/c') P[E_k, k in S]
STATEMENT_SOURCE: source/paper.txt#eq:6.7@L3701-L3719
PROOF_SOURCE: source/paper.txt#eq:6.7@L3701-L3719
CONTRACT_ID: F.eq.6.7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}
SOURCE_QUANTIFIERS: k in Z+, Ctilde>0
SOURCE_CONCLUSION: P[E_k] <= 16k^2 P[E_k | m_{0,k} in M_k^cut] = 16k^2 P[E_k,k in S]/P[k in S] <= (k^3/c') P[E_k,k in S] (6.6)-(6.7)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.4, eq:6.5, thm:6.1#cut-iff-S, thm:6.1#cut-probability
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.4 | source/paper.txt#eq:6.7@L3701-L3706 | ratio formula
EDGE: eq:6.5 | source/paper.txt#eq:6.7@L3701-L3706 | N_L,N_R>=1 and N_L,N_R<=4k on the cut class give (6.6)
EDGE: thm:6.1#cut-iff-S | source/paper.txt#eq:6.7@L3712-L3716 | identify the conditioning event with {k in S}
EDGE: thm:6.1#cut-probability | source/paper.txt#eq:6.7@L3712-L3718 | lower bound for P[k in S]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Covers inventory items eq:6.6 and eq:6.7.

NODE: eq:6.8
KIND: step
TITLE: On {k in S}, u_k = x_{L(k)} is a boundary cut vertex of m_{0,inf}
STATEMENT_SOURCE: source/paper.txt#eq:6.8@L3720-L3727
PROOF_SOURCE: source/paper.txt#eq:6.8@L3720-L3727
CONTRACT_ID: F.eq.6.8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; k in S
SOURCE_QUANTIFIERS: k in Z+
SOURCE_CONCLUSION: on {k in S}: #pul m_{0,k}=0 and #pll m_{0,k}=-min L=-L(k), u_k = x_{L(k)} (u_0=x_0), and this vertex is a boundary cut vertex of m_{0,inf}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.8, lem:2.20, eq:3.1, def:3.1, def:xk-yk-ek, def:simultaneousRunningMinTimes
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.8 | source/paper.txt#eq:6.8@L3720-L3724 | (6.8): #pll = -min L(j) = -L(k) on {k in S}
EDGE: lem:2.20 | source/paper.txt#eq:6.8@L3720-L3727 | x_{-k}=u_n exactly when L(n)=min L=-k
EDGE: eq:3.1 | source/paper.txt#eq:6.8@L3725-L3727 | lambda_k critical iff k in S
EDGE: def:3.1 | source/paper.txt#eq:6.8@L3725-L3727 | critical edge gives boundary cut vertex
EDGE: def:xk-yk-ek | source/paper.txt#eq:6.8@L3720-L3727 | notation x_{L(k)}
EDGE: def:simultaneousRunningMinTimes | source/paper.txt#eq:6.8@L3720-L3724 | k in S means L(k)=min L (and R(k)=min R), which gives #pul=0 and #pll=-L(k) through lem:2.8
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:6.9
KIND: step
TITLE: On {k in S}: SDP_{m_{0,k}}(u_0,u_k) = -X(L(k))
STATEMENT_SOURCE: source/paper.txt#eq:6.9@L3728-L3736
PROOF_SOURCE: source/paper.txt#eq:6.9@L3728-L3736
CONTRACT_ID: F.eq.6.9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; k in S; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0
SOURCE_QUANTIFIERS: k in Z+
SOURCE_CONCLUSION: on {k in S}: SDP_{m_{0,k}}(u_0,u_k) = X(0)-X(L(k)) = -X(L(k)); hence P[E_k,k in S]=P[-X(L(k))>=Ctilde k^{1/3},k in S]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.8, cor:3.9, cor:3.10, thm:1.5, def:3.3#T-k
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.8 | source/paper.txt#eq:6.9@L3728-L3732 | u_0=x_0 and u_k=x_{L(k)} is a boundary cut vertex
EDGE: cor:3.9 | source/paper.txt#eq:6.9@L3728-L3732 | P_{L(k)} passes u_k once and its initial part is the leftmost geodesic of m_{0,k}, so SDP in m_{0,k} equals the length of that part
EDGE: cor:3.10 | source/paper.txt#eq:6.9@L3728-L3732 | Busemann increment as length difference of P_0 and P_{L(k)} up to the coalescence point u_k
EDGE: thm:1.5 | source/paper.txt#eq:6.9@L3728-L3732 | normalisation X(0)=0 and the Busemann function
EDGE: def:3.3#T-k | source/paper.txt#eq:6.9@L3728-L3732 | k in S is T_m for some m, which is the form in which cor:3.9 and cor:3.10 are stated
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S5 B.1 item 3 verified numerically (620 pairs, 0 failures).

NODE: eq:6.10
KIND: step
TITLE: Split P[E_k,k in S] by whether L(k) <= -Ctilde^{3/8} sqrt(k)
STATEMENT_SOURCE: source/paper.txt#eq:6.10@L3735-L3741
PROOF_SOURCE: source/paper.txt#eq:6.10@L3735-L3741
CONTRACT_ID: F.eq.6.10
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
SOURCE_QUANTIFIERS: k in Z+, Ctilde>0
SOURCE_CONCLUSION: P[E_k,k in S] <= P[L(k) <= -Ctilde^{3/8} sqrt k] + P[0>=L(k)>=-Ctilde^{3/8} sqrt k, -X(L(k)) >= Ctilde k^{1/3}]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.9
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.9 | source/paper.txt#eq:6.10@L3735-L3741 | rewrite E_k on {k in S} as {-X(L(k))>=Ctilde k^{1/3}}; L(k)<=0 on {k in S}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:6.11
KIND: step
TITLE: Hoeffding bound P[L(k) <= -Ctilde^{3/8} sqrt k] <= exp(-Ctilde^{3/4}/2)
STATEMENT_SOURCE: source/paper.txt#eq:6.11@L3742-L3747
PROOF_SOURCE: source/paper.txt#eq:6.11@L3742-L3747
CONTRACT_ID: F.eq.6.11
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}
SOURCE_QUANTIFIERS: k in Z+, Ctilde>0
SOURCE_CONCLUSION: L(k) is a sum of k i.i.d. variables in [-1,1], so P[L(k)<=-Ctilde^{3/8} sqrt k] <= exp(-2 Ctilde^{3/4} k/(4k)) = exp(-Ctilde^{3/4}/2)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:hoeffding, def:walkLaw
ROUTES: -
ROUTE_FOR: -
EDGE: ext:hoeffding | source/paper.txt#eq:6.11@L3742-L3747 | Hoeffding with range 2 and t=Ctilde^{3/8} sqrt k
EDGE: def:walkLaw | source/paper.txt#eq:6.11@L3742-L3745 | increments of L are i.i.d. with values in [-1,1] (Z one-sided simple random walk)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:6.1#increment-input
KIND: step
TITLE: Busemann increments D_i=X(i)-X(i-1), i<=0, are i.i.d., mean 0, <=1, with polynomial left tail
STATEMENT_SOURCE: source/paper.txt#thm:6.1#increment-input@L3748-L3753
PROOF_SOURCE: source/paper.txt#thm:6.1#increment-input@L3748-L3753
CONTRACT_ID: F.thm.6.1.increment-input
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
SOURCE_QUANTIFIERS: for i<=0
SOURCE_CONCLUSION: (D_i)_{i<=0} are i.i.d.; E D=0; D<=1; there is K with P[D<=-x]<=K x^{-3/2} for all x>=1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.7.1, thm:1.7.2, thm:1.7.4, thm:1.8, thm:1.5
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.1 | source/paper.txt#thm:6.1#increment-input@L3748-L3750 | independence of the increments (AUTO-6: mutual independence)
EDGE: thm:1.7.2 | source/paper.txt#thm:6.1#increment-input@L3748-L3750 | identical distribution of increments for i<=0
EDGE: thm:1.7.4 | source/paper.txt#thm:6.1#increment-input@L3748-L3750 | D_i <= 1 for i<=0
EDGE: thm:1.8 | source/paper.txt#thm:6.1#increment-input@L3748-L3753 | mean 0 and the x^{-3/2} tail of X(0)-X(-1)
EDGE: thm:1.5 | source/paper.txt#thm:6.1#increment-input@L3748-L3750 | supplies a measurable a.s.-Busemann X, so the AUTO-8 form of thm:1.7.x and thm:1.8 is applied to a non-vacuous X
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S5-P1 lists these as the inputs. Passing from the asymptotic (1.9) c_2 x^{-3/2}+o(x^{-3/2}) to a bound K x^{-3/2} for all x>=1 is immediate (the probability is at most 1 for small x).

NODE: thm:6.1#mgf-bound
KIND: step
TITLE: Exponential-moment bound E exp(theta D) <= exp(K' theta^{3/2}) for theta in (0,1]
STATEMENT_SOURCE: review/source-audit/S5.md#S5-P1@L116-L116
PROOF_SOURCE: review/source-audit/S5.md#S5-P1@L116-L116
CONTRACT_ID: F.thm.6.1.mgf-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: D with E D=0, D<=1, P[D<=-x]<=K x^{-3/2} for x>=1
SOURCE_QUANTIFIERS: for theta in (0,1]
SOURCE_CONCLUSION: E e^{theta D} <= exp(K' theta^{3/2}) with K' depending only on K
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S5-P1 (in-project repair of the unavailable [GM21a, Lemma 5.4]). Split D>=0 using e^y<=1+y+y^2 and D<0 using e^{-y}<=1-y+min(y^2/2,y) and the tail; integrate P[abs(D)>x] min(theta^2 x, theta).

NODE: thm:6.1#doob-optimise
KIND: step
TITLE: Doob maximal inequality for exp(theta S_j) and choice theta ~ (x/m)^2
STATEMENT_SOURCE: review/source-audit/S5.md#S5-P1@L116-L116
PROOF_SOURCE: review/source-audit/S5.md#S5-P1@L116-L116
CONTRACT_ID: F.thm.6.1.doob-optimise
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S_j=sum_{i<=j} D_i with the mgf bound; m>=1; lambda>0
SOURCE_QUANTIFIERS: for all m, lambda
SOURCE_CONCLUSION: P[max_{0<=j<=m} S_j >= lambda m^{2/3}] <= c_a exp(-c_b lambda); trivial (probability 0) when lambda m^{2/3} > m since S_j<=j
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:6.1#mgf-bound
ROUTES: -
ROUTE_FOR: -
EDGE: thm:6.1#mgf-bound | review/source-audit/S5.md#S5-P1@L116-L116 | Doob applied to e^{theta S_j}, bound exp(-theta x + K' m theta^{3/2}), optimise theta
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S5-P1 (repair route; Doob is a Mathlib-level martingale inequality, not given an ext node because the source does not cite it).

NODE: thm:6.1#concentration-lemma
KIND: claim
TITLE: Concentration of maximal partial sums of i.i.d. variables bounded above with x^{-3/2} left tail
STATEMENT_SOURCE: review/source-audit/S5.md#S5-P1@L116-L116
PROOF_SOURCE: source/paper.txt#eq:6.12@L3754-L3766
CONTRACT_ID: F.thm.6.1.concentration-lemma
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: D_i i.i.d. with E D=0, D<=1, P[D<=-x]<=K x^{-3/2} for all x>=1 (K fixed)
SOURCE_QUANTIFIERS: exists c_a,c_b>0 depending only on K; then for all m>=1, lambda>0
SOURCE_CONCLUSION: P[max_{0<=j<=m} sum_{i<=j} D_i >= lambda m^{2/3}] <= c_a exp(-c_b lambda)
CONSTANT_SCOPE: c_a, c_b depend only on K, precede m and lambda
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: thm:6.1#route-gm21a, thm:6.1#route-mgf
ROUTE_FOR: -
EDGE: thm:6.1#route-gm21a | source/paper.txt#thm:6.1#concentration-lemma@L3754-L3756 | source route: cite [GM21a, Lemma 5.4]
EDGE: thm:6.1#route-mgf | source/paper.txt#thm:6.1#concentration-lemma@L3754-L3756 | S5-P1 in-project route: mgf bound + Doob + optimisation
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S5-P1. The source cites a basic concentration bound [GM21a, Lemma 5.4] that is not available in the corpus; the exact needed statement and a self-contained proof route are in S5-P1 (S5 B.1 item 5; true, even with exp(-c lambda^3) in the main regime). The sums are taken over a window [0,m]: sums S_j=X(0)-X(-j)=sum_{i=-j+1}^0 D_i.

NODE: thm:6.1#route-gm21a
KIND: route
TITLE: Route 1 (source): cite [GM21a, Lemma 5.4]
STATEMENT_SOURCE: external:GM21a#lem5.4
PROOF_SOURCE: external:GM21a#lem5.4
CONTRACT_ID: F.thm.6.1.route-gm21a
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: D_i i.i.d., bounded above, mean 0, with tail of order x^{-3/2}
SOURCE_QUANTIFIERS: for m, lambda
SOURCE_CONCLUSION: the bound of thm:6.1#concentration-lemma
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:gm21a-concentration
ROUTES: -
ROUTE_FOR: thm:6.1#concentration-lemma
EDGE: ext:gm21a-concentration | source/paper.txt#thm:6.1#route-gm21a@L3754-L3756 | the cited lemma gives the exponential concentration at scale m^{2/3}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The precise statement of [GM21a, Lemma 5.4] is not available locally; adequacy for the stated form is unverified (S5-P1).

NODE: thm:6.1#route-mgf
KIND: route
TITLE: Route 2 (S5-P1): mgf bound, Doob maximal inequality, optimisation of theta
STATEMENT_SOURCE: review/source-audit/S5.md#S5-P1@L116-L116
PROOF_SOURCE: review/source-audit/S5.md#S5-P1@L116-L116
CONTRACT_ID: F.thm.6.1.route-mgf
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: D_i i.i.d., E D=0, D<=1, P[D<=-x]<=K x^{-3/2}
SOURCE_QUANTIFIERS: for m, lambda
SOURCE_CONCLUSION: the bound of thm:6.1#concentration-lemma
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:6.1#mgf-bound, thm:6.1#doob-optimise
ROUTES: -
ROUTE_FOR: thm:6.1#concentration-lemma
EDGE: thm:6.1#mgf-bound | review/source-audit/S5.md#S5-P1@L116-L116 | exponential moment of one increment
EDGE: thm:6.1#doob-optimise | review/source-audit/S5.md#S5-P1@L116-L116 | maximal inequality and choice of theta
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Added by the S5 audit, not in the source.

NODE: eq:6.12
KIND: application
TITLE: Apply the concentration lemma to the Busemann increments: P[0>=L(k)>=-Ctilde^{3/8}sqrt k, -X(L(k))>=Ctilde k^{1/3}] <= c exp(-c' Ctilde^{3/4})
STATEMENT_SOURCE: source/paper.txt#eq:6.12@L3754-L3766
PROOF_SOURCE: source/paper.txt#eq:6.12@L3754-L3766
CONTRACT_ID: F.eq.6.12
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; D_i=X(i)-X(i-1), i<=0 as in thm:6.1#increment-input; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
SOURCE_QUANTIFIERS: k in Z+, Ctilde>0
SOURCE_CONCLUSION: P[0>=L(k)>=-Ctilde^{3/8}sqrt k, -X(L(k))>=Ctilde k^{1/3}] <= P[max_{0<=j<=Ctilde^{3/8}sqrt k} -X(-j) >= Ctilde^{3/4}(Ctilde^{3/8}sqrt k)^{2/3}] <= c exp(-c' Ctilde^{3/4})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:6.1#concentration-lemma, thm:6.1#increment-input
ROUTES: -
ROUTE_FOR: -
EDGE: thm:6.1#concentration-lemma | source/paper.txt#eq:6.12@L3754-L3766 | m=Ctilde^{3/8}sqrt k, lambda=Ctilde^{3/4}; note Ctilde k^{1/3}=lambda m^{2/3}
EDGE: thm:6.1#increment-input | source/paper.txt#eq:6.12@L3748-L3766 | hypotheses of the lemma for D_i, i<=0 (S_j=X(0)-X(-j))
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The first inequality (max over all 0<=j<=x instead of j=-L(k)) needs no independence between L and X (S5 B.1 item 5).

NODE: eq:6.13
KIND: step
TITLE: P[E_k,k in S] <= c exp(-c' Ctilde^{3/4})
STATEMENT_SOURCE: source/paper.txt#eq:6.13@L3770-L3773
PROOF_SOURCE: source/paper.txt#eq:6.13@L3770-L3773
CONTRACT_ID: F.eq.6.13
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}
SOURCE_QUANTIFIERS: k in Z+, Ctilde>0
SOURCE_CONCLUSION: P[E_k,k in S] <= c exp(-c' Ctilde^{3/4}) with c,c'>0 universal
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.10, eq:6.11, eq:6.12
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.10 | source/paper.txt#eq:6.13@L3770-L3773 | two-term split
EDGE: eq:6.11 | source/paper.txt#eq:6.13@L3770-L3773 | first term
EDGE: eq:6.12 | source/paper.txt#eq:6.13@L3770-L3773 | second term
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:6.14
KIND: step
TITLE: Fixed-k bound P[SDP_{m_{0,k}}(u_0,u_k) >= Ctilde k^{1/3}] <= c k^3 exp(-c' Ctilde^{3/4})
STATEMENT_SOURCE: source/paper.txt#eq:6.14@L3774-L3779
PROOF_SOURCE: source/paper.txt#eq:6.14@L3774-L3779
CONTRACT_ID: F.eq.6.14
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}
SOURCE_QUANTIFIERS: k in Z+, Ctilde>0
SOURCE_CONCLUSION: P[SDP_{m_{0,k}}(u_0,u_k) >= Ctilde k^{1/3}] <= c k^3 exp(-c' Ctilde^{3/4})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.7, eq:6.13
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.7 | source/paper.txt#eq:6.14@L3774-L3777 | P[E_k] <= (k^3/c') P[E_k,k in S]
EDGE: eq:6.13 | source/paper.txt#eq:6.14@L3774-L3777 | bound for P[E_k,k in S]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:6.15
KIND: step
TITLE: Stationarity: (m_{i,j},E_{i,j}) has the law of (m_{0,j-i},E_{0,j-i})
STATEMENT_SOURCE: source/paper.txt#eq:6.15@L3780-L3786
PROOF_SOURCE: source/paper.txt#eq:6.15@L3780-L3786
CONTRACT_ID: F.eq.6.15
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; i<j positive integers
SOURCE_QUANTIFIERS: i<j, Ctilde>0
SOURCE_CONCLUSION: P[SDP_{m_{i,j}}(u_i,u_j) >= Ctilde (j-i)^{1/3}] <= c (j-i)^3 exp(-c' Ctilde^{3/4})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:shifted-maps, def:walkLaw, eq:6.14
ROUTES: -
ROUTE_FOR: -
EDGE: def:shifted-maps | source/paper.txt#eq:6.15@L3780-L3786 | m_{i,j} encoded by Z/[i,j], a walk of j-i steps
EDGE: def:walkLaw | source/paper.txt#eq:6.15@L3780-L3786 | stationarity of the one-sided walk Z (increments i.i.d.), so Z(i+.)-Z(i) has the law of Z
EDGE: eq:6.14 | source/paper.txt#eq:6.15@L3780-L3786 | apply (6.14) with k=j-i
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source prints "positive integers i < j"; (6.16) uses i=0, so read as integers 0<=i<j (typo, same proof: the map m_{i,j} is encoded by a walk of j-i steps). Edge to (6.14) at k=j-i.

NODE: thm:6.1#submap-monotone
KIND: step
TITLE: SDP_{m_{0,n}}(u_i,u_j) <= SDP_{m_{i,j}}(u_i,u_j) (m_{i,j} submaps of m_{0,n})
STATEMENT_SOURCE: source/paper.txt#thm:6.1#submap-monotone@L3787-L3792
PROOF_SOURCE: source/paper.txt#thm:6.1#submap-monotone@L3787-L3792
CONTRACT_ID: F.thm.6.1.submap-monotone
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; 0<=i<=j<=n
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: directed paths of (m_{i,j},E_{i,j}) from u_i to u_j map to directed paths of (m_{0,n},E_{0,n}) of the same length, hence SDP_{m_{0,n}}(u_i,u_j) <= SDP_{m_{i,j}}(u_i,u_j)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:time-pair#window-rule, def:shifted-maps
ROUTES: -
ROUTE_FOR: -
EDGE: def:time-pair#window-rule | source/paper.txt#thm:6.1#submap-monotone@L3787-L3792 | E_{i,j} embeds in E_{0,n} through time pairs (AUTO-4 window rule)
EDGE: def:shifted-maps | source/paper.txt#thm:6.1#submap-monotone@L3787-L3792 | the maps m_{i,j}, m_{0,n} and their orientations
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P3 (reading of S5 B.1 item 7). The source asserts "m_{i,j} are submaps of m_{0,n} and E_{i,j} subsets of E_{0,n}". The embedding exists on darts via time pairs and is a graph homomorphism on vertices (vertices of the submap may be identified in the big map), which is all that is needed here; the vertices u_i, u_j are time-indexed vertices of both maps. Verified numerically in S5.

NODE: eq:6.16
KIND: step
TITLE: P[SDP_{m_{0,n}}(u_i,u_j) >= Ctilde n^{1/3}] <= c n^3 exp(-c' Ctilde^{3/4})
STATEMENT_SOURCE: source/paper.txt#eq:6.16@L3793-L3797
PROOF_SOURCE: source/paper.txt#eq:6.16@L3793-L3797
CONTRACT_ID: F.eq.6.16
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; 0<=i<j<=n
SOURCE_QUANTIFIERS: n in Z+, Ctilde>0
SOURCE_CONCLUSION: P[SDP_{m_{0,n}}(u_i,u_j) >= Ctilde n^{1/3}] <= P[SDP_{m_{i,j}}(u_i,u_j) >= Ctilde (j-i)^{1/3}] <= c n^3 exp(-c' Ctilde^{3/4})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:6.1#submap-monotone, eq:6.15
ROUTES: -
ROUTE_FOR: -
EDGE: thm:6.1#submap-monotone | source/paper.txt#eq:6.16@L3793-L3797 | first inequality
EDGE: eq:6.15 | source/paper.txt#eq:6.16@L3793-L3797 | second inequality, with (j-i)<=n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:6.17
KIND: step
TITLE: Union bound over 0<=i<=j<=n at Ctilde=C(log n)^2
STATEMENT_SOURCE: source/paper.txt#eq:6.17@L3798-L3808
PROOF_SOURCE: source/paper.txt#eq:6.17@L3798-L3808
CONTRACT_ID: F.eq.6.17
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}
SOURCE_QUANTIFIERS: n>=2, C>0
SOURCE_CONCLUSION: P[max_{0<=i<=j<=n} SDP_{m_{0,n}}(u_i,u_j) >= C n^{1/3}(log n)^2] <= c exp(-c' C^{3/4}(log n)^{3/2} + 5 log n) (SDP(u_i,u_i)=0)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.16
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.16 | source/paper.txt#eq:6.17@L3798-L3806 | single-pair bound at Ctilde=C(log n)^2 and a union bound over at most n^2 pairs
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used again at size 2n in Thm 6.2 (L3840-3845) with the threshold C n^{1/3}(log n)^2 in place of C(2n)^{1/3}(log 2n)^2 (S5-T2: constants change by 2^{1/3}).

NODE: thm:6.1#constants-all-n
KIND: step
TITLE: Passing from (6.17) to c_3 exp(-c_4 C^{3/4}) for all n>=2 and C>0
STATEMENT_SOURCE: source/paper.txt#thm:6.1#constants-all-n@L3806-L3808
PROOF_SOURCE: source/paper.txt#thm:6.1#constants-all-n@L3806-L3808
CONTRACT_ID: F.thm.6.1.constants-all-n
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}
SOURCE_QUANTIFIERS: exists c_3,c_4>0; for all n>=2, C>0
SOURCE_CONCLUSION: min(1, c exp(-c' C^{3/4}(log n)^{3/2}+5 log n)) <= c_3 exp(-c_4 C^{3/4}) uniformly in n>=2, C>0
CONSTANT_SCOPE: c_3, c_4 depend only on c, c' and precede n and C
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.17
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.17 | source/paper.txt#thm:6.1#constants-all-n@L3806-L3808 | the bound whose minimum with 1 is estimated
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter/constant choice with a case split in b=c' C^{3/4}(log n)^{3/2} versus 10 log n (S5 B.1 item 8); needs log n>0, hence n>=2.

NODE: thm:6.1
KIND: theorem
TITLE: Uniform upper bound for directed distances in the uniform Mullin map (Theorem 6.1)
STATEMENT_SOURCE: source/paper.txt#thm:6.1@L3626-L3640
PROOF_SOURCE: source/paper.txt#thm:6.1#proof@L3634-L3808
CONTRACT_ID: paper.thm_6_1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: there are constants c_3,c_4>0 (before n and C); (m_{0,n},E_{0,n}) the directed uniform Mullin map of size n (image of the one-sided walk Z|[0,n]; Prop 2.7)
SOURCE_QUANTIFIERS: exists c_3,c_4>0; for all n>=2; for all C>0
SOURCE_CONCLUSION: P[max_{0<=i<=j<=n} SDP_{m_{0,n}}(u_i,u_j) >= C n^{1/3}(log n)^2] <= c_3 exp(-c_4 C^{3/4}) (6.1)
CONSTANT_SCOPE: c_3, c_4 universal; fixed before n and C
FROZEN_FILE: DirectedUST/Frozen/Anchors/Thm_6_1.lean
FROZEN_DECL: DirectedUST.thm_6_1
FROZEN_ANCHOR_ID: thm.thm_6_1.v1
FROZEN_ABI_SHA256: 8c8375ea2114748279d13a1b8d0a93e8e285eaba354a5bd92922ab451901972b
DEPS: eq:6.17, thm:6.1#constants-all-n, def:shifted-maps, def:uniformWalk
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.17 | source/paper.txt#thm:6.1@L3798-L3805 | the union-bound estimate
EDGE: thm:6.1#constants-all-n | source/paper.txt#thm:6.1@L3806-L3808 | conversion of (6.17) into the stated form with constants c_3,c_4
EDGE: def:shifted-maps | source/paper.txt#thm:6.1@L3626-L3640 | the directed Mullin map (m_{0,n},E_{0,n}) and the vertices u_i
EDGE: def:uniformWalk | source/paper.txt#thm:6.1@L3626-L3640 | the uniform Mullin map of size n is the image of the walk law (note 5 / Prop 2.7)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Root; the frozen statement is over walkLaw. The proof is carried by the steps eq:6.2 ... thm:6.1#constants-all-n.

NODE: thm:6.2#En-probability
KIND: step
TITLE: P[E_n] = (number of ST maps with n edges)/4^{2n}
STATEMENT_SOURCE: source/paper.txt#thm:6.2#En-probability@L3816-L3822
PROOF_SOURCE: source/paper.txt#thm:6.2#En-probability@L3816-L3822
CONTRACT_ID: F.thm.6.2.En-probability
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; E_n:={m_{0,2n} can be realised as an ST map with n edges}
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: P[E_n] = #{ST maps with n edges} / 4^{2n} (quadrant excursions of length 2n among the 4^{2n} walks of length 2n)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:2.2, prop:2.7, claim:st-map-mullin-map
ROUTES: -
ROUTE_FOR: -
EDGE: thm:2.2 | source/paper.txt#thm:6.2#En-probability@L3818-L3822 | Mullin bijection: ST maps with n edges <-> quadrant excursions of length 2n
EDGE: prop:2.7 | source/paper.txt#thm:6.2#En-probability@L3818-L3822 | m_{0,2n} is the uniform Mullin map of size 2n, i.e. the walk is uniform on 4^{2n} walks
EDGE: claim:st-map-mullin-map | source/paper.txt#thm:6.2#En-probability@L3816-L3822 | an ST map with n edges is a Mullin map of size 2n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:6.19
KIND: display
TITLE: Mullin count: #ST maps with n edges = (2n)!(2n+2)!/(n!(n+1)!^2(n+2)!)
STATEMENT_SOURCE: source/paper.txt#eq:6.19@L3823-L3830
PROOF_SOURCE: -
CONTRACT_ID: F.eq.6.19
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z>=0
SOURCE_QUANTIFIERS: for n
SOURCE_CONCLUSION: (2n)!(2n+2)!/(n![(n+1)!]^2(n+2)!) = (1/(n+1)^2) (2n)!/(n!)^2 (2n+2)!/(n!(n+2)!) (equal to C_n C_{n+1}, S5 B.2)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:mullin-count
ROUTES: -
ROUTE_FOR: -
EDGE: ext:mullin-count | source/paper.txt#eq:6.19@L3823-L3830 | quoted from [Mul67, Eq. (4.7)] ("well-known")
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Reads (6.19) from TeX (the transcript garbles the fraction). Statement is a citation; no proof in the paper.

NODE: eq:6.20
KIND: display
TITLE: Stirling's formula
STATEMENT_SOURCE: source/paper.txt#eq:6.20@L3831-L3835
PROOF_SOURCE: -
CONTRACT_ID: F.eq.6.20
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: k -> infinity
SOURCE_CONCLUSION: lim k!/(k^k e^{-k} sqrt(2 pi k)) = 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:stirling
ROUTES: -
ROUTE_FOR: -
EDGE: ext:stirling | source/paper.txt#eq:6.20@L3831-L3835 | quoted
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:6.21
KIND: step
TITLE: Lower bound P[E_n] >= c n^{-3}
STATEMENT_SOURCE: source/paper.txt#eq:6.21@L3836-L3839
PROOF_SOURCE: source/paper.txt#eq:6.21@L3836-L3839
CONTRACT_ID: F.eq.6.21
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}
SOURCE_QUANTIFIERS: exists c>0; for all n in Z+
SOURCE_CONCLUSION: P[E_n] >= c n^{-3} for every n in Z+
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:6.2#En-probability, eq:6.19, eq:6.20
ROUTES: -
ROUTE_FOR: -
EDGE: thm:6.2#En-probability | source/paper.txt#eq:6.21@L3836-L3839 | P[E_n] = count/4^{2n}
EDGE: eq:6.19 | source/paper.txt#eq:6.21@L3836-L3839 | explicit count
EDGE: eq:6.20 | source/paper.txt#eq:6.21@L3836-L3839 | asymptotics for large n; finitely many small n have positive probability
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S5 B.2: n^3 P[E_n] >= 1/8 for all n>=1 numerically (-> 4/pi).

NODE: eq:6.22
KIND: application
TITLE: Apply (6.17) at size 2n: P[max_{0<=i<=j<=2n} SDP_{m_{0,2n}}(u_i,u_j) >= C n^{1/3}(log n)^2] <= c exp(-c' C^{3/4}(log n)^{3/2}+5 log n)
STATEMENT_SOURCE: source/paper.txt#eq:6.22@L3840-L3845
PROOF_SOURCE: source/paper.txt#eq:6.22@L3840-L3845
CONTRACT_ID: F.eq.6.22
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}
SOURCE_QUANTIFIERS: n>=2, C>0
SOURCE_CONCLUSION: the displayed bound for size 2n and threshold C n^{1/3}(log n)^2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.17
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.17 | source/paper.txt#eq:6.22@L3840-L3845 | (6.17) at size 2n; the printed text says "proved in (6.17)"
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S5-T2: (6.17) is stated for threshold C(2n)^{1/3}(log 2n)^2 not C n^{1/3}(log n)^2; the change only affects constants (factor 2^{1/3}); typo-level, read as corrected.

NODE: thm:6.2#ust-conditioning
KIND: step
TITLE: Given E_n, m_{0,2n} is a uniform ST map and its orientation is that of Definition 2.9
STATEMENT_SOURCE: source/paper.txt#thm:6.2#ust-conditioning@L3846-L3857
PROOF_SOURCE: source/paper.txt#thm:6.2#ust-conditioning@L3846-L3857
CONTRACT_ID: F.thm.6.2.ust-conditioning
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; n in Z+
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: conditioned on E_n, the Mullin map m_{0,2n} realised as an ST map (M_n,e_n,T_n) is uniform among ST maps with n edges, with orientation E_{M_n} of Definition 2.9 (equal to that of Definition 1.2); u_0=u_{2n} is the terminal endpoint of e_n
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: claim:st-map-mullin-map, thm:2.2, def:ustWalkLaw, thm:6.2#En-probability
ROUTES: -
ROUTE_FOR: -
EDGE: claim:st-map-mullin-map | source/paper.txt#thm:6.2#ust-conditioning@L3846-L3857 | ST map = Mullin map of size 2n; orientations agree
EDGE: thm:2.2 | source/paper.txt#thm:6.2#ust-conditioning@L3846-L3857 | bijection with excursions, so the conditioned walk is uniform on excursions
EDGE: def:ustWalkLaw | source/paper.txt#thm:6.2#ust-conditioning@L3846-L3857 | law of the UST map walk (R1: the UST map is built from the uniform excursion)
EDGE: thm:6.2#En-probability | source/paper.txt#thm:6.2#ust-conditioning@L3846-L3857 | the conditioning event
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier change (walk <-> ST map). Under R1 the UST map is the Mullin construction of the uniform quadrant excursion, so this is an identification of laws.

NODE: eq:6.23
KIND: step
TITLE: P[max_{0<=i<=j<=2n} SDP_{M_n}(u_i,u_j) >= C n^{1/3}(log n)^2] <= P[...]/P[E_n]
STATEMENT_SOURCE: source/paper.txt#eq:6.23@L3858-L3863
PROOF_SOURCE: source/paper.txt#eq:6.23@L3858-L3863
CONTRACT_ID: F.eq.6.23
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}
SOURCE_QUANTIFIERS: n>=2, C>0
SOURCE_CONCLUSION: P[max_{0<=i<=j<=2n} SDP_{M_n}(u_i,u_j) >= C n^{1/3}(log n)^2] <= c exp(-c' C^{3/4}(log n)^{3/2}+5 log n) c^{-1} n^3
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:6.2#ust-conditioning, eq:6.22, eq:6.21
ROUTES: -
ROUTE_FOR: -
EDGE: thm:6.2#ust-conditioning | source/paper.txt#eq:6.23@L3858-L3863 | rewrite the UST probability as a conditional probability given E_n
EDGE: eq:6.22 | source/paper.txt#eq:6.23@L3858-L3863 | numerator bound
EDGE: eq:6.21 | source/paper.txt#eq:6.23@L3858-L3863 | denominator lower bound
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:6.2#concatenation
KIND: step
TITLE: SDP_{M_n}(u_i,u_j) <= SDP_{M_n}(u_i,u_{2n}) + SDP_{M_n}(u_0,u_j) for all 0<=i,j<=2n; every vertex is some u_i
STATEMENT_SOURCE: source/paper.txt#thm:6.2#concatenation@L3864-L3875
PROOF_SOURCE: source/paper.txt#thm:6.2#concatenation@L3864-L3875
CONTRACT_ID: F.thm.6.2.concatenation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; on E_n (u_0=u_{2n})
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: every vertex of M_n equals u_i for some 0<=i<=2n; on E_n directed paths u_i -> u_{2n} and u_0 -> u_j concatenate (u_0=u_{2n}), so SDP(u_i,u_j)<=SDP(u_i,u_{2n})+SDP(u_0,u_j); hence SDP(u_i,u_j) large implies one of the two terms is at least half as large
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:6.2#ust-conditioning, def:MullinVertex, def:sdpE
ROUTES: -
ROUTE_FOR: -
EDGE: thm:6.2#ust-conditioning | source/paper.txt#thm:6.2#concatenation@L3864-L3868 | u_0=u_{2n} on E_n
EDGE: def:MullinVertex | source/paper.txt#thm:6.2#concatenation@L3864-L3868 | vertices of the Mullin map are exactly the red vertices u_i
EDGE: def:sdpE | source/paper.txt#thm:6.2#concatenation@L3868-L3875 | SDP of concatenated directed paths
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S5-T2: the threshold must be halved (P[max over all pairs >= T] <= P[max_{i<=j} >= T/2]); the factor 2 changes c_6 only.

NODE: eq:6.24
KIND: step
TITLE: P[max_{x,x' in V(M_n)} SDP_{M_n}(x,x') >= C n^{1/3}(log n)^2] <= c~ exp(-c~' C^{3/4}(log n)^{3/2}+8 log n)
STATEMENT_SOURCE: source/paper.txt#eq:6.24@L3876-L3880
PROOF_SOURCE: source/paper.txt#eq:6.24@L3876-L3880
CONTRACT_ID: F.eq.6.24
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}
SOURCE_QUANTIFIERS: n>=2, C>0
SOURCE_CONCLUSION: displayed bound over all pairs of vertices (exponent 5+3=8)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.23, thm:6.2#concatenation
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.23 | source/paper.txt#eq:6.24@L3876-L3880 | bound for i<=j at threshold C/2
EDGE: thm:6.2#concatenation | source/paper.txt#eq:6.24@L3876-L3880 | reduction of arbitrary pairs (i,j), including i>j, to pairs (i,2n) and (0,j)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:6.2#constants-all-n
KIND: step
TITLE: Passing from (6.24) to c_5 exp(-c_6 C^{3/4}) for all n>=2 and C>0
STATEMENT_SOURCE: source/paper.txt#thm:6.2#constants-all-n@L3877-L3881
PROOF_SOURCE: source/paper.txt#thm:6.2#constants-all-n@L3877-L3881
CONTRACT_ID: F.thm.6.2.constants-all-n
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}
SOURCE_QUANTIFIERS: exists c_5,c_6>0; for all n>=2, C>0
SOURCE_CONCLUSION: min(1,c~ exp(-c~' C^{3/4}(log n)^{3/2}+8 log n)) <= c_5 exp(-c_6 C^{3/4})
CONSTANT_SCOPE: c_5, c_6 universal, before n and C
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.24
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.24 | source/paper.txt#thm:6.2#constants-all-n@L3877-L3881 | estimated bound
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Same constant-absorption argument as thm:6.1#constants-all-n (S5 B.2).

NODE: thm:6.2
KIND: theorem
TITLE: Uniform upper bound for directed distances in the directed UST map (Theorem 6.2)
STATEMENT_SOURCE: source/paper.txt#thm:6.2@L3809-L3820
PROOF_SOURCE: source/paper.txt#thm:6.2#proof@L3816-L3881
CONTRACT_ID: paper.thm_6_2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: there are constants c_5,c_6>0; (M_n,E_{M_n}) a directed UST map with n edges
SOURCE_QUANTIFIERS: exists c_5,c_6>0; for all n>=2; for all C>0
SOURCE_CONCLUSION: P[max_{x,x' in V(M_n)} SDP_{M_n}(x,x') >= C n^{1/3}(log n)^2] <= c_5 exp(-c_6 C^{3/4}) (6.18)
CONSTANT_SCOPE: c_5, c_6 universal; fixed before n and C
FROZEN_FILE: DirectedUST/Frozen/Anchors/Thm_6_2.lean
FROZEN_DECL: DirectedUST.thm_6_2
FROZEN_ANCHOR_ID: thm.thm_6_2.v1
FROZEN_ABI_SHA256: fc0cd37f87c6055ced39c0a6c32245f06bc96ff30f271841f325456e57b8af44
DEPS: thm:6.2#constants-all-n, def:ustWalkLaw
ROUTES: -
ROUTE_FOR: -
EDGE: thm:6.2#constants-all-n | source/paper.txt#thm:6.2@L3877-L3881 | final form of the bound
EDGE: def:ustWalkLaw | source/paper.txt#thm:6.2@L3809-L3820 | the directed UST map with n edges is the Mullin construction of the uniform excursion (R1)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Root; the frozen statement is over ustWalkLaw n.

NODE: eq:6.27
KIND: definition
TITLE: Stochastic boundedness X_n = O_P(f(n))
STATEMENT_SOURCE: source/paper.txt#eq:6.27@L3917-L3923
PROOF_SOURCE: -
CONTRACT_ID: F.eq.6.27
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: {X_n}_{n>=1} random variables in Z>=0; f:Z>=1 -> R_+
SOURCE_QUANTIFIERS: for sequences X_n and f
SOURCE_CONCLUSION: X_n = O_P(f(n)) means inf_{n>=1} P[X_n <= C f(n)] -> 1 as C -> infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Convention; consumed by the steps of the proof of Thm 6.4(1). The paper takes inf over all n>=1; S5-Q2 notes a limsup/liminf form for n>=N suffices for the frozen statement.

NODE: eq:6.39
KIND: definition
TITLE: With high probability stochastically bounded away: X_n = Omega_P(g(n))
STATEMENT_SOURCE: source/paper.txt#eq:6.39@L4114-L4123
PROOF_SOURCE: -
CONTRACT_ID: F.eq.6.39
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: {X_n}_{n>=1} random variables in Z>=0; g:Z>=1 -> R
SOURCE_QUANTIFIERS: for sequences X_n and g
SOURCE_CONCLUSION: X_n = Omega_P(g(n)) means inf_{n>=1} P[X_n+1 >= c g(n)] -> 1 as c -> 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Convention; consumed by the steps of the proof of Thm 6.4(2).

NODE: eq:6.28
KIND: definition
TITLE: Boundary lengths sigma_lo^L_n, sigma_lo^R_n (lower) and sigma_up^L_n, sigma_up^R_n (upper) of t_{0,n}
STATEMENT_SOURCE: source/paper.txt#eq:6.28@L3938-L3947
PROOF_SOURCE: -
CONTRACT_ID: F.eq.6.28
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; n in Z+
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: sigma_lo^L_n=#pll t_{0,n}, sigma_lo^R_n=#plr t_{0,n}, sigma_up^L_n=#pul t_{0,n}, sigma_up^R_n=#pur t_{0,n} (TeX: slo, sro, sln, srn)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.3, def:shifted-maps
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.3 | source/paper.txt#eq:6.28@L3938-L3947 | boundaries of the finite Mullin triangulation t_{0,n} and their edge/half-edge counts
EDGE: def:shifted-maps | source/paper.txt#eq:6.28@L3938-L3947 | t_{0,n}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Underline/overline superscripts are lost in the transcript (read from TeX): underline = lower pieces (pll, plr), overline = upper pieces (pul, pur).

NODE: eq:6.29
KIND: step
TITLE: max of the four boundary lengths <= 2 max_{0<=j<=n} abs(Z(j))
STATEMENT_SOURCE: source/paper.txt#eq:6.29@L3948-L3953
PROOF_SOURCE: source/paper.txt#eq:6.29@L3948-L3953
CONTRACT_ID: F.eq.6.29
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: max(sigma_lo^L_n,sigma_lo^R_n,sigma_up^L_n,sigma_up^R_n) <= 2 max_{0<=j<=n} abs(Z(j))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.3, eq:6.28
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.3 | source/paper.txt#eq:6.29@L3948-L3953 | boundary lengths -min L, -min R, L(n)-min L, R(n)-min R, each <= 2 max abs(Z)
EDGE: eq:6.28 | source/paper.txt#eq:6.29@L3948-L3953 | the lengths
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:6.30
KIND: step
TITLE: max of the four boundary lengths = O_P(sqrt n)
STATEMENT_SOURCE: source/paper.txt#eq:6.30@L3954-L3961
PROOF_SOURCE: source/paper.txt#eq:6.30@L3954-L3961
CONTRACT_ID: F.eq.6.30
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: max(sigma_lo^L_n,sigma_lo^R_n,sigma_up^L_n,sigma_up^R_n) = O_P(sqrt n)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.29, ext:hoeffding, eq:6.27
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.29 | source/paper.txt#eq:6.30@L3954-L3961 | reduce to max abs(Z)
EDGE: ext:hoeffding | source/paper.txt#eq:6.30@L3954-L3961 | Hoeffding for the i.i.d. bounded increments, with a union bound over the n times
EDGE: eq:6.27 | source/paper.txt#eq:6.30@L3954-L3961 | meaning of O_P
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: not flagged by S5. The source writes 'applying Hoeffding's inequality yields max = O_P(sqrt n)'. Hoeffding (ext:hoeffding) bounds a sum at one fixed time; the bound for max_{0<=j<=n} abs(Z(j)) needs a maximal form (Doob on the exponential martingale, or a reflection/Levy argument), or a union bound that loses a log factor. The maximal step is not given; no argument supplied here.

NODE: thm:6.4#shifted-busemann
KIND: step
TITLE: Shifted Busemann function X^n and counterpart objects x^n_k, y^n_k, P^n_k have the law of X, x_k, y_k, P_k
STATEMENT_SOURCE: source/paper.txt#thm:6.4#shifted-busemann@L3924-L3937
PROOF_SOURCE: source/paper.txt#thm:6.4#shifted-busemann@L3970-L3981
CONTRACT_ID: F.thm.6.4.shifted-busemann
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; n in Z+; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: (m_{n,inf},E_{n,inf}) has the same law as (m_{0,inf},E_{0,inf}); hence X^n (Busemann function of m_{n,inf}) exists and has the law of X; x^n_k, y^n_k (vertices of t_{n,inf}) and P^n_k (leftmost infinite directed geodesic of m_{n,inf} from x^n_k) are defined and have the laws of x_k, y_k, P_k, jointly with X^n
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:shifted-maps, def:walkLaw, thm:1.5, def:xk-yk-ek, def:3.7, cor:3.8, lem:5.1#shifted-busemann, thm:1.5#measurable-version
ROUTES: -
ROUTE_FOR: -
EDGE: def:shifted-maps | source/paper.txt#thm:6.4#shifted-busemann@L3924-L3937 | m_{n,inf} for n>=0
EDGE: def:walkLaw | source/paper.txt#thm:6.4#shifted-busemann@L3924-L3937 | stationarity of Z
EDGE: thm:1.5 | source/paper.txt#thm:6.4#shifted-busemann@L3924-L3937 | existence/uniqueness (and measurable version, AUTO-8) of the Busemann function of the shifted map
EDGE: def:xk-yk-ek | source/paper.txt#thm:6.4#shifted-busemann@L3970-L3981 | counterpart vertices x^n_k, y^n_k
EDGE: def:3.7 | source/paper.txt#thm:6.4#shifted-busemann@L3970-L3981 | leftmost infinite directed geodesics P_k and P^n_k
EDGE: cor:3.8 | source/paper.txt#thm:6.4#shifted-busemann@L3970-L3981 | existence of P_k
EDGE: lem:5.1#shifted-busemann | source/paper.txt#thm:6.4#shifted-busemann@L3924-L3937 | canonical slice-E node for the AUTO-8 form of the shifted Busemann function X^k (rule X applied to the walk shifted by k steps) and its law; used here with k=n
EDGE: thm:1.5#measurable-version | source/paper.txt#thm:6.4#shifted-busemann@L3924-L3937 | X^n is the measurable rule X applied to the shifted walk
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Stationarity step for the infinite objects; only the equality of laws is used here, the coupling of X and X^n through the same walk is used in eq:6.34-6.36.

NODE: thm:6.4#tightness-of-X
KIND: claim
TITLE: Tightness of sup_{abs(j)<=a sqrt n} abs(X(j))/n^{1/3} for each fixed a>0
STATEMENT_SOURCE: source/paper.txt#thm:6.4#tightness-of-X@L3962-L3969
PROOF_SOURCE: review/source-audit/S5.md#S5-Q1@L123-L123
CONTRACT_ID: F.thm.6.4.tightness-of-X
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Thm 1.6 convergence of k^{-2/3} X(floor(kt)); a>0 fixed; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
SOURCE_QUANTIFIERS: for a>0; then n
SOURCE_CONCLUSION: for each a>0 the family n^{-1/3} sup_{abs(j)<=a sqrt n} abs(X(j)), n>=1, is tight (sup over both signs); same for X^n
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.6, thm:6.4#shifted-busemann, thm:1.5
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.6 | source/paper.txt#thm:6.4#tightness-of-X@L3962-L3969 | convergence of the rescaled Busemann function (continuous mapping on D[-a,a], local J1)
EDGE: thm:6.4#shifted-busemann | source/paper.txt#thm:6.4#tightness-of-X@L3962-L3969 | X^n has the law of X
EDGE: thm:1.5 | source/paper.txt#thm:6.4#tightness-of-X@L3962-L3969 | supplies the measurable a.s.-Busemann X to which thm:1.6 is applied (AUTO-8 premise of thm:1.6)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S5-Q1(a). The source passes from Thm 1.6 to the O_P statement (6.31) in one sentence; the needed intermediate claim (tightness of the sup of abs(X) on a deterministic window a sqrt n) is stated and justified in S5-Q1(a).

NODE: eq:6.31
KIND: step
TITLE: Busemann values at the boundary indices are O_P(n^{1/3})
STATEMENT_SOURCE: source/paper.txt#eq:6.31@L3962-L3969
PROOF_SOURCE: source/paper.txt#eq:6.31@L3962-L3969
CONTRACT_ID: F.eq.6.31
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; n in Z+; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: max(max_{-sigma_lo^L_n-1<=j<=sigma_lo^R_n+1} abs(X(j)), max_{-sigma_up^L_n-1<=j<=sigma_up^R_n+1} abs(X^n(j))) = O_P((sqrt n)^{2/3}) = O_P(n^{1/3})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.30, thm:6.4#tightness-of-X, thm:6.4#shifted-busemann, eq:6.28, eq:6.27
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.30 | source/paper.txt#eq:6.31@L3962-L3969 | indices range over [-O_P(sqrt n), O_P(sqrt n)]
EDGE: thm:6.4#tightness-of-X | source/paper.txt#eq:6.31@L3962-L3969 | tightness of the Busemann function on windows of size a sqrt n
EDGE: thm:6.4#shifted-busemann | source/paper.txt#eq:6.31@L3962-L3969 | treat X^n identically
EDGE: eq:6.28 | source/paper.txt#eq:6.31@L3962-L3969 | the random range
EDGE: eq:6.27 | source/paper.txt#eq:6.31@L3962-L3969 | meaning of O_P
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The range is random and depends on the same walk; S5 B.3 item 5: a union of {range <= a sqrt n} and the tightness event suffices.

NODE: eq:6.32
KIND: step
TITLE: Boundary-branch identification x_{-k-sigma_lo^L_n} = x^n_{-k-sigma_up^L_n} and y_{k+sigma_lo^R_n} = y^n_{k+sigma_up^R_n}
STATEMENT_SOURCE: source/paper.txt#eq:6.32@L3980-L3985
PROOF_SOURCE: source/paper.txt#eq:6.32@L3980-L3985
CONTRACT_ID: F.eq.6.32
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; n in Z+
SOURCE_QUANTIFIERS: k>=0
SOURCE_CONCLUSION: x_{-k-sigma_lo^L_n} = x^n_{-k-sigma_up^L_n} and y_{k+sigma_lo^R_n} = y^n_{k+sigma_up^R_n} for k>=0 (as vertices of M_{0,inf})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.28, lem:2.3, def:xk-yk-ek, def:time-pair#window-rule
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.28 | source/paper.txt#eq:6.32@L3980-L3985 | sigma_lo^L_n=#pll t_{0,n}, sigma_up^L_n=#pul t_{0,n}
EDGE: lem:2.3 | source/paper.txt#eq:6.32@L3980-L3985 | the left boundary of t_{n,inf} from u_n consists of sigma_up^L_n red edges of t_{0,n}, then the future boundary of t_{0,inf}
EDGE: def:xk-yk-ek | source/paper.txt#eq:6.32@L3980-L3985 | x_k, y_k on the left and right branches
EDGE: def:time-pair#window-rule | source/paper.txt#eq:6.32@L3980-L3985 | S3-P3: the vertices x^n_k of t_{n,inf} are compared with vertices of t_{0,inf} through the time-pair identification of darts (window rule), not as the same vertex ids
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Tree-structure identification (S5 B.3 item 2, verified). The vertices are identified as vertices of M_{0,inf}, not of M_{n,inf} (S3-P3).

NODE: eq:6.33
KIND: step
TITLE: x_{-k-sigma_lo^L_n}=x^n_{-k-sigma_up^L_n} (k>=0) and x_{k+sigma_lo^R_n}=x^n_{k+sigma_up^R_n} (k>=1)
STATEMENT_SOURCE: source/paper.txt#eq:6.33@L3986-L3992
PROOF_SOURCE: source/paper.txt#eq:6.33@L3986-L3992
CONTRACT_ID: F.eq.6.33
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; n in Z+
SOURCE_QUANTIFIERS: k>=0 resp. k>=1
SOURCE_CONCLUSION: x_{-k-sigma_lo^L_n} = x^n_{-k-sigma_up^L_n}, k>=0, and x_{k+sigma_lo^R_n} = x^n_{k+sigma_up^R_n}, k>=1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.32, def:xk-yk-ek
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.32 | source/paper.txt#eq:6.33@L3986-L3992 | the y-identification gives the identification of the edges e_k crossing the right branch, hence of the x_k, k>=1
EDGE: def:xk-yk-ek | source/paper.txt#eq:6.33@L3986-L3992 | x_k is the endpoint inside M_{0,inf} of the edge crossing e_k
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:6.4#coalescence-time
KIND: step
TITLE: Choice of m(n) with all x_j, x^n_j in m_{0,T_{m(n)}} and T_{m(n)} >= n
STATEMENT_SOURCE: source/paper.txt#thm:6.4#coalescence-time@L3993-L3998
PROOF_SOURCE: source/paper.txt#thm:6.4#coalescence-time@L3993-L3998
CONTRACT_ID: F.thm.6.4.coalescence-time
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; n in Z+; T_m (m>=0) the simultaneous running minimum times of Def 3.3, almost surely finite (Prop 3.5)
SOURCE_QUANTIFIERS: n in Z+; exists m(n) in Z+ (random)
SOURCE_CONCLUSION: there is m(n) such that all vertices x_j (-sigma_lo^L_n-1<=j<=sigma_lo^R_n) and x^n_j (-sigma_up^L_n-1<=j<=sigma_up^R_n) lie in m_{0,T_{m(n)}} and T_{m(n)} >= n
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.3#T-k, prop:3.5, def:fui-mullin-map#V-exhaustion, eq:6.33
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.3#T-k | source/paper.txt#thm:6.4#coalescence-time@L3993-L3998 | the times T_m
EDGE: prop:3.5 | source/paper.txt#thm:6.4#coalescence-time@L3993-L3998 | all T_m are almost surely finite and T_m -> infinity
EDGE: def:fui-mullin-map#V-exhaustion | source/paper.txt#thm:6.4#coalescence-time@L3993-L3998 | finitely many vertices lie in m_{0,T} for T large (V(m_{0,n}) exhaust x_k)
EDGE: eq:6.33 | source/paper.txt#thm:6.4#coalescence-time@L3993-L3998 | the vertices x_j and x^n_j to be absorbed coincide as vertices of M_{0,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S5-P3. The source only requires "all x_j lie in m_{0,T}", which does not imply T_{m(n)} >= n; the needed extra requirement T_{m(n)} >= n (trivially achievable by taking m larger since T_m -> infinity) is used silently in the next step (u_T on the left boundary of t_{n,inf} and cut vertex of m_{n,inf}).

NODE: thm:6.4#shifted-cut-vertex
KIND: step
TITLE: u_{T_{m(n)}} is a boundary cut vertex of both m_{0,inf} and m_{n,inf}
STATEMENT_SOURCE: source/paper.txt#thm:6.4#shifted-cut-vertex@L3999-L4007
PROOF_SOURCE: source/paper.txt#thm:6.4#shifted-cut-vertex@L3999-L4007
CONTRACT_ID: F.thm.6.4.shifted-cut-vertex
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; m=m(n) as in thm:6.4#coalescence-time
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: u_{T_{m(n)}} lies in dL t_{0,inf} and dL t_{n,inf}, v_{T_{m(n)}} lies in dR t_{0,inf} and dR t_{n,inf}; hence u_{T_{m(n)}} is a boundary cut vertex of m_{0,inf} and of m_{n,inf} (Def 3.1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:6.4#coalescence-time, prop:3.5#cut-vertices, def:3.1, eq:3.1, def:simultaneousRunningMinTimes
ROUTES: -
ROUTE_FOR: -
EDGE: thm:6.4#coalescence-time | source/paper.txt#thm:6.4#shifted-cut-vertex@L3999-L4007 | T_{m(n)}>=n makes lambda_T lie in the shifted time window, so T is a simultaneous running minimum time of the shifted walk too (L(T)=min_{[0,T]}L<=min_{[n,T]}L)
EDGE: prop:3.5#cut-vertices | source/paper.txt#thm:6.4#shifted-cut-vertex@L3999-L4007 | u_{T_m} is a boundary cut vertex of m_{0,inf}
EDGE: def:3.1 | source/paper.txt#thm:6.4#shifted-cut-vertex@L3999-L4007 | critical edge / boundary cut vertex definition, applied to both t_{0,inf} and t_{n,inf}
EDGE: eq:3.1 | source/paper.txt#thm:6.4#shifted-cut-vertex@L3999-L4007 | critical iff both coordinates are running minima
EDGE: def:simultaneousRunningMinTimes | source/paper.txt#thm:6.4#shifted-cut-vertex@L3999-L4007 | T is a simultaneous running minimum time of Z restricted to [n,infinity)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S5-P3 (second half): "boundary cut vertex of M_{n,inf}" needs T>=n; verified in S5 B.3 item 3.

NODE: eq:6.34
KIND: step
TITLE: Coalescence at u_{T_{m(n)}} and Busemann increments as length differences in m_{0,inf} and m_{n,inf}
STATEMENT_SOURCE: source/paper.txt#eq:6.34@L4004-L4010
PROOF_SOURCE: source/paper.txt#eq:6.34@L4004-L4010
CONTRACT_ID: F.eq.6.34
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; m=m(n); X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
SOURCE_QUANTIFIERS: -sigma_lo^L_n-1<=j<=sigma_lo^R_n (X) resp. -sigma_up^L_n-1<=j<=sigma_up^R_n (X^n)
SOURCE_CONCLUSION: P_j (-sigma_lo^L_n-1<=j<=sigma_lo^R_n) and P^n_j (-sigma_up^L_n-1<=j<=sigma_up^R_n) coalesce at u_{T_{m(n)}}; X(j)=SDP_{m_{0,inf}}(x_j,u_T)-SDP_{m_{0,inf}}(x_0,u_T) and X^n(j)=SDP_{m_{n,inf}}(x^n_j,u_T)-SDP_{m_{n,inf}}(x^n_0,u_T)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:6.4#shifted-cut-vertex, cor:3.9, cor:3.10, thm:6.4#shifted-busemann
ROUTES: -
ROUTE_FOR: -
EDGE: thm:6.4#shifted-cut-vertex | source/paper.txt#eq:6.34@L4004-L4010 | common cut vertex u_T
EDGE: cor:3.9 | source/paper.txt#eq:6.34@L4004-L4010 | P_j visits u_T once, its initial part to u_T is a geodesic of the sub-map
EDGE: cor:3.10 | source/paper.txt#eq:6.34@L4004-L4010 | coalescence and Busemann increments as length differences (for m_{0,inf} and, by stationarity, m_{n,inf})
EDGE: thm:6.4#shifted-busemann | source/paper.txt#eq:6.34@L4004-L4010 | Cor 3.10 applied to the shifted map and X^n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S5-new (reviewer-F). Cor 3.9 and Cor 3.10 are applied to the shifted map (m_{n,inf},E_{n,inf}) at the cone time T_{m(n)}-n of the shifted walk, which needs x^n_j to be a vertex of m_{n,T_{m(n)}}. The source (L3993-L3998) only secures that x^n_j lies in m_{0,T_{m(n)}}, and m_{n,T} is a sub-map of m_{0,T}. The step 'x^n_j in m_{0,T} implies x^n_j in m_{n,T}' (and the passage from T to a cone time of the shifted walk) is not given. No argument supplied here.

NODE: eq:6.35
KIND: step
TITLE: SDP_{m_{0,inf}}(x_{-sigma_lo^L_n-1},u_T) = SDP_{m_{n,inf}}(x^n_{-sigma_up^L_n-1},u_T)
STATEMENT_SOURCE: source/paper.txt#eq:6.35@L4011-L4030
PROOF_SOURCE: source/paper.txt#eq:6.35@L4011-L4030
CONTRACT_ID: F.eq.6.35
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; m=m(n)
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: P_{-sigma_lo^L_n-1} = P^n_{-sigma_up^L_n-1}, hence the SDP from the common vertex x_{-sigma_lo^L_n-1}=x^n_{-sigma_up^L_n-1} to u_T agree
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:4.3, lem:2.3, lem:2.20, lem:4.2, def:time-pair#window-rule, cor:3.8, eq:6.33, eq:6.34, cor:3.9
ROUTES: -
ROUTE_FOR: -
EDGE: eq:4.3 | source/paper.txt#eq:6.35@L4011-L4030 | tau_k=min{n:L(n)=-k}, here tau_{sigma_lo^L_n+1}>n
EDGE: lem:2.3 | source/paper.txt#eq:6.35@L4011-L4030 | x_{-sigma_lo^L_n-1} is not a vertex of t_{0,n}, so tau_{sigma_lo^L_n+1}>n
EDGE: lem:2.20 | source/paper.txt#eq:6.35@L4011-L4030 | tau_k times characterise when x_{-k} appears
EDGE: lem:4.2 | source/paper.txt#eq:6.35@L4011-L4030 | P_{-k} is also the leftmost infinite geodesic of (m_{tau_k,inf},E_{tau_k,inf})
EDGE: def:time-pair#window-rule | source/paper.txt#eq:6.35@L4011-L4030 | orientation inclusions E_{0,inf} contains E_{n,inf} contains E_{tau,inf} (window rule, AUTO-4)
EDGE: cor:3.8 | source/paper.txt#eq:6.35@L4011-L4030 | uniqueness of the leftmost infinite directed geodesic
EDGE: eq:6.33 | source/paper.txt#eq:6.35@L4011-L4030 | x_{-sigma_lo^L_n-1}=x^n_{-sigma_up^L_n-1}
EDGE: eq:6.34 | source/paper.txt#eq:6.35@L4011-L4030 | express SDP as the sum along the common geodesic
EDGE: cor:3.9 | source/paper.txt#eq:6.35@L4011-L4030 | SDP from x to u_T equals the length of the initial part of the leftmost geodesic P (it visits u_T once and its initial part is a geodesic of the sub-map), in m_{0,inf} and, for the shifted walk, in m_{n,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S5 B.3 item 4: ig_{-sigma-1}=ig^n_{-sigma-1} by uniqueness and O_{0,inf} contains O_{n,inf} contains O_{tau,inf}; verified.

NODE: eq:6.36
KIND: step
TITLE: Difference of normalising terms SDP_{m_{n,inf}}(x^n_0,u_T)-SDP_{m_{0,inf}}(x_0,u_T) is O_P(n^{1/3})
STATEMENT_SOURCE: source/paper.txt#eq:6.36@L4031-L4039
PROOF_SOURCE: source/paper.txt#eq:6.36@L4031-L4039
CONTRACT_ID: F.eq.6.36
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; m=m(n); X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: abs(SDP_{m_{n,inf}}(x^n_0,u_T)-SDP_{m_{0,inf}}(x_0,u_T)) <= abs(X^n(-sigma_up^L_n-1))+abs(X(-sigma_lo^L_n-1)) = O_P(n^{1/3})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.35, eq:6.34, eq:6.31
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.35 | source/paper.txt#eq:6.36@L4031-L4039 | common term cancels: x_{-sigma-1}
EDGE: eq:6.34 | source/paper.txt#eq:6.36@L4031-L4039 | rewrite both SDPs as Busemann values at -sigma_lo^L_n-1
EDGE: eq:6.31 | source/paper.txt#eq:6.36@L4031-L4039 | O_P(n^{1/3}) for X and X^n at the index -sigma_lo^L_n-1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S5 B.3 item 4: |sdp_n(x^n_0,u_T)-sdp_0(x_0,u_T)| <= |Bu^n(-sigma_up^L-1)|+|Bu(-sigma_lo^L-1)|; the printed chain (with a first inequality sign) is read as triangle inequalities.

NODE: thm:6.4#first-exit-dart
KIND: step
TITLE: First dart e of P_k not in E_{0,n}; parametrisation x_k, -sigma_lo^L_n<=k<=sigma_lo^R_n; e from u_{a_T} to u_{b_T} in m_{n,inf}
STATEMENT_SOURCE: source/paper.txt#thm:6.4#first-exit-dart@L4040-L4052
PROOF_SOURCE: source/paper.txt#thm:6.4#first-exit-dart@L4040-L4052
CONTRACT_ID: F.thm.6.4.first-exit-dart
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; n in Z+; a vertex of V(m_{0,n})
SOURCE_QUANTIFIERS: n in Z+; k with x_k in V(m_{0,n})
SOURCE_CONCLUSION: every vertex of V(m_{0,n}) is some x_k with -sigma_lo^L_n<=k<=sigma_lo^R_n; P_k leaves E_{0,n} at a first dart e (the T-th dart, T=T(k,n)) from u_{a_T} to u_{b_T}; u_{a_T} is a vertex of m_{0,n} and the rest of P_k after u_{b_T} is an infinite directed path in (m_{n,inf},E_{n,inf})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:fui-mullin-map#V-exhaustion, def:boundary-sets, def:3.7, lem:3.11, def:time-pair#infinite, eq:6.28
ROUTES: -
ROUTE_FOR: -
EDGE: def:fui-mullin-map#V-exhaustion | source/paper.txt#thm:6.4#first-exit-dart@L4040-L4046 | V(m_{0,n}) increases to {x_k}
EDGE: def:boundary-sets | source/paper.txt#thm:6.4#first-exit-dart@L4040-L4046 | V(m_{0,n}) = x_1-apex and vertices at pll, plr
EDGE: def:3.7 | source/paper.txt#thm:6.4#first-exit-dart@L4044-L4048 | P_k infinite directed geodesic from x_k
EDGE: lem:3.11 | source/paper.txt#thm:6.4#first-exit-dart@L4048-L4052 | the part of P_k after the first dart outside E_{0,n} is an infinite path in (m_{n,inf},E_{n,inf})
EDGE: def:time-pair#infinite | source/paper.txt#thm:6.4#first-exit-dart@L4044-L4048 | darts of E_{0,inf} have time pairs (a,b)
EDGE: eq:6.28 | source/paper.txt#thm:6.4#first-exit-dart@L4040-L4046 | the range -sigma_lo^L_n<=k<=sigma_lo^R_n of the indices of the vertices of V(m_{0,n}) uses #pll and #plr of t_{0,n}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:6.4#case-split
KIND: step
TITLE: Case split on the first exit dart: Case A (e in E_{n,inf}) versus Case B (black e with a<=n<b)
STATEMENT_SOURCE: source/paper.txt#thm:6.4#case-split@L4053-L4075
PROOF_SOURCE: source/paper.txt#thm:6.4#case-split@L4053-L4075
CONTRACT_ID: F.thm.6.4.case-split
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; e the first dart of P_k not in E_{0,n}, time pair (a,b)
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: Case A (repaired): e in E_{n,inf} (red with b>n and a=b-1>=n, or black with n<a<b): then u_{a_T} lies in m_{0,n} and m_{n,inf} on the upper-left boundary of t_{0,n}, equal to x^n_{-k^n} for some 0<=k^n<=sigma_up^L_n, and the rest of P_k after u_{a_T} is P^n_{-k^n}. Case B: black with a<=n<b: e crosses a blue edge of pur t_{0,n}, u_{a_T} in V-overline(m_{0,n}), u_{b_T}=x^n_{k^n} for some 1<=k^n<=sigma_up^R_n and the rest of P_k after u_{b_T} is P^n_{k^n}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:time-pair, def:time-pair#window-rule, lem:2.21, def:boundary-sets, eq:6.33, cor:3.8, thm:6.4#first-exit-dart
ROUTES: -
ROUTE_FOR: -
EDGE: def:time-pair | source/paper.txt#thm:6.4#case-split@L4053-L4075 | time pair of e; red dart gets (b-1,b), black dart (a,b)
EDGE: def:time-pair#window-rule | source/paper.txt#thm:6.4#case-split@L4053-L4062 | window rule: red darts lie in E_{0,n} iff b<=n, in E_{n,inf} iff b>n (a>=n); black in E_{n,inf} iff a>n
EDGE: lem:2.21 | source/paper.txt#thm:6.4#case-split@L4053-L4062 | E_{0,a} and E_{a,inf} disjoint
EDGE: def:boundary-sets | source/paper.txt#thm:6.4#case-split@L4068-L4075 | V-overline(m_{0,n}) via blue triangles on dR t_{0,n}
EDGE: eq:6.33 | source/paper.txt#thm:6.4#case-split@L4053-L4075 | identification of the boundary vertices with x^n_k
EDGE: cor:3.8 | source/paper.txt#thm:6.4#case-split@L4053-L4075 | uniqueness of the leftmost infinite directed geodesic gives the tail of P_k = P^n_{k^n}
EDGE: thm:6.4#first-exit-dart | source/paper.txt#thm:6.4#case-split@L4053-L4075 | the dart e
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S5-P2. The printed dichotomy ("Case A: e red; Case B: e black, hence crosses a blue edge of pur t_{0,n}") is incomplete: a black dart with n<a<b whose tail lies in m_{0,n} and m_{n,inf} is neither red nor crossing a blue edge (S5 example n=2, walk EE|WNES). Repair (S5 B.3 item 6): Case A := e in E_{n,inf}; Case B := black with a<=n<b. The estimates (6.37),(6.38) are unchanged (in Case A only the inequality "<=" in the equality for SDP_{m_{0,n}}(x_k,u_a) is used). Figure 25 illustrates Cases A and B.

NODE: thm:6.4#case-A
KIND: step
TITLE: Case A bound: SDP_{m_{0,n}}(x_k,u_{a_T}) in terms of X(k), the normalising difference and X^n(-k^n)
STATEMENT_SOURCE: source/paper.txt#eq:6.37@L4076-L4087
PROOF_SOURCE: source/paper.txt#eq:6.37@L4076-L4087
CONTRACT_ID: F.thm.6.4.case-A
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; Case A of thm:6.4#case-split; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
SOURCE_QUANTIFIERS: x_k in V(m_{0,n})
SOURCE_CONCLUSION: SDP_{m_{0,n}}(x_k,u_{a_T}) <= X(k)+[SDP_{m_{0,inf}}(x_0,u_T)-SDP_{m_{n,inf}}(x^n_0,u_T)]-X^n(-k^n) (equality in the source)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:6.4#case-split, cor:3.9, eq:6.34
ROUTES: -
ROUTE_FOR: -
EDGE: thm:6.4#case-split | source/paper.txt#thm:6.4#case-A@L4076-L4080 | Case A identification of u_{a_T} and of the tail of P_k
EDGE: cor:3.9 | source/paper.txt#thm:6.4#case-A@L4076-L4080 | initial part of P_k is a directed path in m_{0,n} so SDP_{m_{0,n}} is bounded by the length of P_k up to u_a, i.e. SDP_{m_{0,inf}}(x_k,u_T)-SDP(u_a,u_T)
EDGE: eq:6.34 | source/paper.txt#thm:6.4#case-A@L4081-L4087 | Busemann values as length differences, for X and X^n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:6.4#case-B
KIND: step
TITLE: Case B bound: SDP_{m_{0,n}}(x_k,u_{a_T}) = -1 + X(k) + normalising difference - X^n(k^n)
STATEMENT_SOURCE: source/paper.txt#eq:6.38@L4088-L4103
PROOF_SOURCE: source/paper.txt#eq:6.38@L4088-L4103
CONTRACT_ID: F.thm.6.4.case-B
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; Case B of thm:6.4#case-split; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
SOURCE_QUANTIFIERS: x_k in V(m_{0,n})
SOURCE_CONCLUSION: SDP_{m_{0,n}}(x_k,u_{a_T}) <= -1+X(k)+[SDP_{m_{0,inf}}(x_0,u_T)-SDP_{m_{n,inf}}(x^n_0,u_T)]-X^n(k^n)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:6.4#case-split, cor:3.9, eq:6.34
ROUTES: -
ROUTE_FOR: -
EDGE: thm:6.4#case-split | source/paper.txt#thm:6.4#case-B@L4088-L4092 | Case B identification of u_{b_T}=x^n_{k^n} and of the tail
EDGE: cor:3.9 | source/paper.txt#thm:6.4#case-B@L4088-L4092 | P_k passes through u_{a_T} then the dart e then u_{b_T}: SDP(x_k,u_T)=SDP_{m_{0,n}}(x_k,u_a)+1+SDP(u_b,u_T)
EDGE: eq:6.34 | source/paper.txt#thm:6.4#case-B@L4093-L4103 | Busemann values as length differences
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:6.4#part1-conclusion
KIND: step
TITLE: Union over the two cases and conclusion: max over x_k in V(m_{0,n}) of min_{u_j} SDP(x_k,u_j) = O_P(n^{1/3})
STATEMENT_SOURCE: source/paper.txt#thm:6.4#part1-conclusion@L4104-L4111
PROOF_SOURCE: source/paper.txt#thm:6.4#part1-conclusion@L4104-L4111
CONTRACT_ID: F.thm.6.4.part1-conclusion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: for every vertex x_k of V(m_{0,n}) (-sigma_lo^L_n<=k<=sigma_lo^R_n) the first exit dart e of P_k has its tail u_{a_T} in V-overline(m_{0,n}) in both cases (Case A: u_{a_T}=x^n_{-k^n} on pul t_{0,n}; Case B: u_{a_T} in V-overline by the source), and SDP_{m_{0,n}}(x_k,u_{a_T}) is bounded by the Case A resp. Case B right-hand side; hence sup over x_k in V(m_{0,n}) of min over u_j in V-overline(m_{0,n}) of SDP_{m_{0,n}}(x_k,u_j) = O_P(n^{1/3})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:6.4#case-A-bounded, thm:6.4#case-B-bounded, thm:6.4#case-split, def:boundary-sets
ROUTES: -
ROUTE_FOR: -
EDGE: thm:6.4#case-split | source/paper.txt#thm:6.4#part1-conclusion@L4104-L4111 | exhaustiveness of the two cases (repaired Case A/B)
EDGE: thm:6.4#case-A-bounded | source/paper.txt#thm:6.4#part1-conclusion@L4104-L4111 | Case A
EDGE: thm:6.4#case-B-bounded | source/paper.txt#thm:6.4#part1-conclusion@L4104-L4111 | Case B
EDGE: def:boundary-sets | source/paper.txt#thm:6.4#part1-conclusion@L4104-L4111 | the target u_{a_T} lies in V-overline(m_{0,n}): in Case A because x^n_{-k^n}, 0<=k^n<=sigma_up^L_n, is a vertex of pul t_{0,n}; the source states this only for Case B (extractor uncertainty 6, accepted with this edge)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Target vertex: in Case B u_{a_T} is in V-overline(m_{0,n}) by the source; in Case A u_{a_T}=x^n_{-k^n} lies on the upper-left boundary pul t_{0,n} (0<=k^n<=sigma_up^L_n), hence in V-overline(m_{0,n}) by def:boundary-sets (not stated explicitly in the source).

NODE: thm:6.4#part1
KIND: claim
TITLE: Theorem 6.4(1): with high probability every vertex of V(m_{0,n}) is within directed distance A n^{1/3} of V-overline(m_{0,n})
STATEMENT_SOURCE: source/paper.txt#thm:6.4@L3898-L3907
PROOF_SOURCE: source/paper.txt#thm:6.4#proof1@L3917-L4111
CONTRACT_ID: F.thm.6.4.part1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; n in Z+ large
SOURCE_QUANTIFIERS: n>=N; delta in (0,1)
SOURCE_CONCLUSION: for each delta there are A>1, N: for n>=N, with probability >= 1-delta, every u_i in V(m_{0,n}) has some u_j in V-overline(m_{0,n}) with SDP_{m_{0,n}}(u_i,u_j) <= A n^{1/3}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:6.4#part1-conclusion, eq:6.27
ROUTES: -
ROUTE_FOR: -
EDGE: thm:6.4#part1-conclusion | source/paper.txt#thm:6.4#part1@L4104-L4111 | O_P(n^{1/3}) bound uniform in the starting vertex
EDGE: eq:6.27 | source/paper.txt#thm:6.4#part1@L4104-L4111 | unfolding O_P into the probability statement
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Intermediate (non-frozen) statement; the frozen theorem is the joint statement thm:6.4. O_P gives inf_n P[..<=C n^{1/3}]->1 as C->infinity, so for delta/2 there is A and all n>=1 (S5-Q2).

NODE: thm:6.4#regularity-zero
KIND: claim
TITLE: 0 is regular for (-infinity,0) for the strictly stable mean-zero spectrally positive 3/2-stable Levy process
STATEMENT_SOURCE: source/paper.txt#eq:6.40@L4124-L4130
PROOF_SOURCE: review/source-audit/S5.md#S5-Q1@L123-L123
CONTRACT_ID: F.thm.6.4.regularity-zero
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X a strictly stable mean-zero 3/2-stable Levy process started at 0 with only upward jumps (the limit of Thm 1.6); X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
SOURCE_QUANTIFIERS: none beyond those of SOURCE_HYPOTHESES (a single deterministic or almost-sure statement)
SOURCE_CONCLUSION: P[inf_{0<t<epsilon} X_t < 0]=1 for every epsilon>0 (almost surely hits a negative number instantaneously); equivalently min over [0,1] of X is negative a.s., so P[min_{[0,1]} X < -c] -> 1 as c -> 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:IsStrictStableUpwardLevyLaw, thm:1.6, thm:1.5
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsStrictStableUpwardLevyLaw | source/paper.txt#thm:6.4#regularity-zero@L4124-L4130 | the strictly stable mean-zero 3/2-stable upward-jumping law
EDGE: thm:1.6 | source/paper.txt#thm:6.4#regularity-zero@L4124-L4130 | the limit process of the rescaled Busemann function
EDGE: thm:1.5 | source/paper.txt#thm:6.4#regularity-zero@L4124-L4130 | ruling (b): the limit process is that of thm:1.6 for a measurable a.s.-Busemann X, which thm:1.5 supplies; the regularity statement itself only uses the law
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S5-Q1(b). Asserted in one sentence ("such a Levy process satisfies that 0 is regular for (-infinity,0)"); proof sketch in S5-Q1(b) (Blumenthal 0-1 + scaling: q=P[inf_{[0,eps]}X<0] is independent of eps and in {0,1}; q=0 would force X>=0 on every [0,eps], impossible for a mean-zero non-subordinator).

NODE: eq:6.40
KIND: step
TITLE: -min_{0<=j<=n} X(-j) = Omega_P(n^{2/3})
STATEMENT_SOURCE: source/paper.txt#eq:6.40@L4124-L4135
PROOF_SOURCE: source/paper.txt#eq:6.40@L4124-L4135
CONTRACT_ID: F.eq.6.40
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; n in Z+; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: -min_{0<=j<=n} X(-j) = Omega_P(n^{2/3})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.6, thm:6.4#regularity-zero, eq:6.39, thm:1.5
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.6 | source/paper.txt#eq:6.40@L4124-L4135 | rescaled X(-floor(kt)), t>=0, converges in law to the stable Levy process
EDGE: thm:6.4#regularity-zero | source/paper.txt#eq:6.40@L4124-L4135 | limit negative a.s., giving lim inf P[-min>=c n^{2/3}]->1 as c->0
EDGE: eq:6.39 | source/paper.txt#eq:6.40@L4124-L4135 | meaning of Omega_P
EDGE: thm:1.5 | source/paper.txt#eq:6.40@L4124-L4135 | supplies the measurable a.s.-Busemann X to which thm:1.6 is applied
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Needs Portmanteau applied to the open event {min_{[0,1]} X < -c} (S5-Q1(b), S5-Q2).

NODE: eq:6.41
KIND: step
TITLE: #pll m_{0,n} = -min_{0<=j<=n} L(j)
STATEMENT_SOURCE: source/paper.txt#eq:6.41@L4136-L4142
PROOF_SOURCE: source/paper.txt#eq:6.41@L4136-L4142
CONTRACT_ID: F.eq.6.41
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: #pll m_{0,n} = -min_{0<=j<=n} L(j)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.8
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.8 | source/paper.txt#eq:6.41@L4136-L4142 | boundary lengths of m_{0,n} via the encoding walk
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: eq:6.42
KIND: step
TITLE: #pll m_{0,n} = Omega_P(sqrt n)
STATEMENT_SOURCE: source/paper.txt#eq:6.42@L4143-L4148
PROOF_SOURCE: source/paper.txt#eq:6.42@L4143-L4148
CONTRACT_ID: F.eq.6.42
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: #pll m_{0,n} = -min_{0<=j<=n} L(j) = Omega_P(sqrt n)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.41, eq:6.39, def:walkLaw
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.41 | source/paper.txt#eq:6.42@L4143-L4148 | identify with -min L
EDGE: eq:6.39 | source/paper.txt#eq:6.42@L4143-L4148 | meaning of Omega_P
EDGE: def:walkLaw | source/paper.txt#eq:6.42@L4143-L4148 | L is a lazy one-dimensional simple random walk (steps -1,0,0,+1)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: unproved standard fact (not flagged by S5): -min_{0<=j<=n} L(j) >= c sqrt n with probability -> 1 as c -> 0 (random-walk functional CLT / reflection principle); the paper asserts "So we get" with no justification. The infimum over all n>=1 in Omega_P is also not discussed.

NODE: eq:6.43
KIND: step
TITLE: -min_{0<=j<=#pll m_{0,n}} X(-j) = Omega_P(n^{1/3})
STATEMENT_SOURCE: source/paper.txt#eq:6.43@L4149-L4153
PROOF_SOURCE: source/paper.txt#eq:6.43@L4149-L4153
CONTRACT_ID: F.eq.6.43
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: -min_{0<=j<=#pll m_{0,n}} X(-j) = Omega_P((sqrt n)^{2/3}) = Omega_P(n^{1/3})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.40, eq:6.42
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.40 | source/paper.txt#eq:6.43@L4149-L4153 | Omega_P(m^{2/3}) for the window [0,m]
EDGE: eq:6.42 | source/paper.txt#eq:6.43@L4149-L4153 | the window length #pll m_{0,n} is at least c sqrt n with high probability; min over [0,m] of -X is monotone in m
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The window is random; S5 B.4: it is >= a sqrt n w.h.p. and the min over [0,a sqrt n] is monotone in the range.

NODE: eq:6.44
KIND: step
TITLE: Triangle inequality SDP_{m_{0,n}}(x_0,x_{-j}) >= -X(-j) for 1<=j<=#pll m_{0,n}
STATEMENT_SOURCE: source/paper.txt#eq:6.44@L4154-L4167
PROOF_SOURCE: source/paper.txt#eq:6.44@L4154-L4167
CONTRACT_ID: F.eq.6.44
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
SOURCE_QUANTIFIERS: 1<=j<=#pll m_{0,n}
SOURCE_CONCLUSION: SDP_{m_{0,n}}(x_0,x_{-j}) >= X(0)-X(-j) = -X(-j)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:orientation, def:mullin-map-boundaries, def:time-pair#window-rule, cor:3.8, thm:1.5, thm:1.5#admissible-sequence
ROUTES: -
ROUTE_FOR: -
EDGE: def:orientation | source/paper.txt#eq:6.44@L4154-L4162 | the red path along pll from x_0 to x_{-j} consists of arc edges oriented along the arc, hence a directed path in (m_{0,n},E_{0,n})
EDGE: def:mullin-map-boundaries | source/paper.txt#eq:6.44@L4154-L4162 | the lower-left red boundary pll m_{0,n} and its vertices x_0,...,x_{-j}
EDGE: def:time-pair#window-rule | source/paper.txt#eq:6.44@L4154-L4162 | directed path in m_{0,n} is a directed path in m_{0,inf} (E_{0,n} contained in E_{0,inf})
EDGE: cor:3.8 | source/paper.txt#eq:6.44@L4154-L4162 | P_{-j} the leftmost infinite directed geodesic from x_{-j}
EDGE: thm:1.5 | source/paper.txt#eq:6.44@L4154-L4167 | Busemann property: X(0)-X(-j) <= length of any directed path from x_0 to x_{-j} (compare cor:3.10)
EDGE: thm:1.5#admissible-sequence | source/paper.txt#eq:6.44@L4154-L4167 | (1.5) is applied with the sequence w_j of distinct vertices of P_{-j} reachable from both x_0 and x_{-j}; footnote 3 non-vacuity
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S5 B.4: the argument is: directed path in m_{0,n} from x_0 to x_{-j} followed by P_{-j} is an infinite directed path from x_0, hence of length >= the geodesic length difference X(0)-X(-j) (Thm 1.5 with a point w_j on P_{-j}).

NODE: eq:6.45
KIND: step
TITLE: max_{0<=j<=#pll m_{0,n}} SDP_{m_{0,n}}(x_0,x_{-j}) = Omega_P(n^{1/3})
STATEMENT_SOURCE: source/paper.txt#eq:6.45@L4168-L4173
PROOF_SOURCE: source/paper.txt#eq:6.45@L4168-L4173
CONTRACT_ID: F.eq.6.45
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: max_{0<=j<=#pll m_{0,n}} SDP_{m_{0,n}}(x_0,x_{-j}) = Omega_P(n^{1/3}); the vertices x_{-j} belong to V(m_{0,n})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.44, eq:6.43, def:boundary-sets
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.44 | source/paper.txt#eq:6.45@L4168-L4173 | lower bound by -X(-j)
EDGE: eq:6.43 | source/paper.txt#eq:6.45@L4168-L4173 | Omega_P(n^{1/3}) for the max of -X
EDGE: def:boundary-sets | source/paper.txt#eq:6.45@L4168-L4173 | x_{-j}, 0<=j<=#pll, belong to V(m_{0,n})
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:6.4#part2
KIND: claim
TITLE: Theorem 6.4(2): with high probability some vertex of V(m_{0,n}) is at directed distance at least A^{-1} n^{1/3} from u_0
STATEMENT_SOURCE: source/paper.txt#thm:6.4@L3898-L3910
PROOF_SOURCE: source/paper.txt#thm:6.4#proof2@L4114-L4173
CONTRACT_ID: F.thm.6.4.part2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; n in Z+ large
SOURCE_QUANTIFIERS: n>=N; delta in (0,1)
SOURCE_CONCLUSION: for each delta there are A>1, N: for n>=N, with probability >= 1-delta, some u_i in V(m_{0,n}) has SDP_{m_{0,n}}(u_0,u_i) >= A^{-1} n^{1/3}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:6.45, eq:6.39, lem:2.20
ROUTES: -
ROUTE_FOR: -
EDGE: eq:6.45 | source/paper.txt#thm:6.4#part2@L4168-L4173 | Omega_P(n^{1/3}) bound
EDGE: eq:6.39 | source/paper.txt#thm:6.4#part2@L4168-L4173 | unfolding Omega_P into the probability statement
EDGE: lem:2.20 | source/paper.txt#thm:6.4#part2@L4168-L4173 | u_0=x_0 and the vertices x_{-j} are red vertices u_i: the statement is about u_0 and u_i while (6.45) is about x_0 and x_{-j}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Intermediate (non-frozen) statement.

NODE: thm:6.4#joint
KIND: step
TITLE: Conjunction of (1) and (2) with the same A(delta), N(delta): apply each with delta/2 and take the larger A and N
STATEMENT_SOURCE: source/paper.txt#thm:6.4#joint@L3898-L3910
PROOF_SOURCE: review/source-audit/S5.md#S5-Q2@L124-L124
CONTRACT_ID: F.thm.6.4.joint
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 6 setting, L3606-3608); t_{a,b}, t_{a,inf}, m_{a,b}, m_{a,inf}, E_{a,b}, E_{a,inf} as in Section 2.7; u_i the red endpoint of the i-th active edge lambda_i of t_{0,inf}; delta in (0,1)
SOURCE_QUANTIFIERS: delta in (0,1); exists A>1, N; all n>=N
SOURCE_CONCLUSION: P[(1) and (2)] >= 1-delta: with delta/2 for each part, A=max(A_1,A_2) (the bounds are monotone in A) and N=max(N_1,N_2), union bound on the complements
CONSTANT_SCOPE: A=A(delta)>1 and N=N(delta) fixed before n
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:6.4#part1, thm:6.4#part2
ROUTES: -
ROUTE_FOR: -
EDGE: thm:6.4#part1 | source/paper.txt#thm:6.4#joint@L3898-L3910 | event (1) with probability >= 1-delta/2
EDGE: thm:6.4#part2 | source/paper.txt#thm:6.4#joint@L3898-L3910 | event (2) with probability >= 1-delta/2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter choice (renaming delta). The paper states the theorem as one probability for both items (L3898-3900); S5 (statement list) notes that the proof gives each item w.p. >= 1-delta/2. The remark on time reversal (1') and (2') (L3911-3914) is not used.

NODE: thm:6.4
KIND: theorem
TITLE: Up-to-constant upper and lower bounds for directed distances in the uniform Mullin map (Theorem 6.4)
STATEMENT_SOURCE: source/paper.txt#thm:6.4@L3898-L3910
PROOF_SOURCE: source/paper.txt#thm:6.4#proof@L3917-L4173
CONTRACT_ID: paper.thm_6_4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: delta in (0,1); (m_{0,n},E_{0,n}) the directed uniform Mullin map of size n (Prop 2.7); V(m_{0,n}), V-overline(m_{0,n}) as below Lemma 2.12
SOURCE_QUANTIFIERS: for all delta in (0,1); exists A=A(delta)>1 and N=N(delta); for all n>=N
SOURCE_CONCLUSION: with probability >= 1-delta: (1) for every u_i in V(m_{0,n}) there is u_j in V-overline(m_{0,n}) with SDP_{m_{0,n}}(u_i,u_j) <= A n^{1/3} (6.25); (2) there is u_i in V(m_{0,n}) with SDP_{m_{0,n}}(u_0,u_i) >= A^{-1} n^{1/3} (6.26)
CONSTANT_SCOPE: A and N depend only on delta; fixed before n
FROZEN_FILE: DirectedUST/Frozen/Anchors/Thm_6_4.lean
FROZEN_DECL: DirectedUST.thm_6_4
FROZEN_ANCHOR_ID: thm.thm_6_4.v1
FROZEN_ABI_SHA256: 259dafc80da672973b1930e32d387a80e7bb1fc81c0ff710fc3f8ef8b98f19f9
DEPS: thm:6.4#joint, def:boundary-sets, def:uniformWalk
ROUTES: -
ROUTE_FOR: -
EDGE: thm:6.4#joint | source/paper.txt#thm:6.4@L3898-L3910 | the joint statement with the same A and N
EDGE: def:boundary-sets | source/paper.txt#thm:6.4@L3898-L3910 | V(m_{0,n}) and V-overline(m_{0,n})
EDGE: def:uniformWalk | source/paper.txt#thm:6.4@L3898-L3910 | uniform Mullin map of size n (note 6)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Root; the frozen statement is the joint statement over walkLaw with V(m)=lowerVertices and V-overline(m)=upperVertices.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-F/sonnet
REVIEWER: reviewer-global/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Renamed from eq:6.37 (reviewer-F): in the paper (6.37) is the Case A display itself (node thm:6.4#case-A); this node is the stochastic-boundedness sentence L4104-L4108 and must not carry the display label. Uniformity in x_k: the bound does not depend on the position of x_k.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-F/sonnet
REVIEWER: reviewer-global/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Renamed from eq:6.38 (reviewer-F): in the paper (6.38) is the Case B display itself (node thm:6.4#case-B).

## Coverage

ITEM: inv:heading:L3588
KIND: heading
SOURCE: source/paper.txt#heading:L3588@L3588-L3588
DISPOSITION: EXCLUDED
REASON: section heading and overview paragraph (announces results; EXTRACTION_SPEC section 7)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:cite:L3611:BG25
KIND: citation
SOURCE: source/paper.txt#cite:L3611:BG25@L3611-L3611
DISPOSITION: EXCLUDED
REASON: attribution of the analogy with [BG25, Thm 1.13]; no result is consumed
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:heading:L3619
KIND: heading
SOURCE: source/paper.txt#heading:L3619@L3619-L3619
DISPOSITION: EXCLUDED
REASON: subsection heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:theorem:6.1
KIND: theorem
SOURCE: source/paper.txt#theorem:6.1@L3626-L3626
DISPOSITION: NODE thm:6.1
REASON: root; statement (6.1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.1
KIND: display
SOURCE: source/paper.txt#eq:6.1@L3630-L3630
DISPOSITION: NODE thm:6.1
REASON: display (6.1) is the conclusion of Theorem 6.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:proof:L3634
KIND: proof-region
SOURCE: source/paper.txt#proof:L3634@L3634-L3634
DISPOSITION: NODE eq:6.2, eq:6.3, thm:6.1#fibre-map, eq:6.4, eq:6.5, thm:6.1#cut-iff-S, thm:6.1#cut-probability, thm:6.1#cut-probability-route-dw15, thm:6.1#cut-probability-route-ballot, eq:6.7, eq:6.8, eq:6.9, eq:6.10, eq:6.11, thm:6.1#increment-input, thm:6.1#concentration-lemma, thm:6.1#route-gm21a, thm:6.1#route-mgf, thm:6.1#mgf-bound, thm:6.1#doob-optimise, eq:6.12, eq:6.13, eq:6.14, eq:6.15, thm:6.1#submap-monotone, eq:6.16, eq:6.17, thm:6.1#constants-all-n, thm:6.1
REASON: proof of Theorem 6.1: class bookkeeping, cut-class conditioning, Busemann identity, Hoeffding and concentration, stationarity, submaps, union bound and constants
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.2
KIND: display
SOURCE: source/paper.txt#eq:6.2@L3638-L3638
DISPOSITION: NODE eq:6.2
REASON: display used in the proof of Theorem 6.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.3
KIND: display
SOURCE: source/paper.txt#eq:6.3@L3649-L3649
DISPOSITION: NODE eq:6.3
REASON: display used in the proof of Theorem 6.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.4
KIND: display
SOURCE: source/paper.txt#eq:6.4@L3677-L3677
DISPOSITION: NODE eq:6.4
REASON: display used in the proof of Theorem 6.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.5
KIND: display
SOURCE: source/paper.txt#eq:6.5@L3693-L3693
DISPOSITION: NODE eq:6.5
REASON: display used in the proof of Theorem 6.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.6
KIND: display
SOURCE: source/paper.txt#eq:6.6@L3704-L3704
DISPOSITION: NODE eq:6.7
REASON: display used in the proof of Theorem 6.1 (eq:6.6 and eq:6.7 share one step node)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.7
KIND: display
SOURCE: source/paper.txt#eq:6.7@L3717-L3717
DISPOSITION: NODE eq:6.7
REASON: display used in the proof of Theorem 6.1 (eq:6.6 and eq:6.7 share one step node)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.8
KIND: display
SOURCE: source/paper.txt#eq:6.8@L3723-L3723
DISPOSITION: NODE eq:6.8
REASON: display used in the proof of Theorem 6.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.9
KIND: display
SOURCE: source/paper.txt#eq:6.9@L3730-L3730
DISPOSITION: NODE eq:6.9
REASON: display used in the proof of Theorem 6.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.10
KIND: display
SOURCE: source/paper.txt#eq:6.10@L3737-L3737
DISPOSITION: NODE eq:6.10
REASON: display used in the proof of Theorem 6.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.11
KIND: display
SOURCE: source/paper.txt#eq:6.11@L3746-L3746
DISPOSITION: NODE eq:6.11
REASON: display used in the proof of Theorem 6.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:cite:L3755:GM21a
KIND: citation
SOURCE: source/paper.txt#cite:L3755:GM21a@L3755-L3755
DISPOSITION: NODE ext:gm21a-concentration, thm:6.1#route-gm21a, thm:6.1#concentration-lemma
REASON: citation of [GM21a, Lemma 5.4]; external leaf, source route and the needed statement (SOURCE_GAP S5-P1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.12
KIND: display
SOURCE: source/paper.txt#eq:6.12@L3763-L3763
DISPOSITION: NODE eq:6.12
REASON: display used in the proof of Theorem 6.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.13
KIND: display
SOURCE: source/paper.txt#eq:6.13@L3772-L3772
DISPOSITION: NODE eq:6.13
REASON: display used in the proof of Theorem 6.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.14
KIND: display
SOURCE: source/paper.txt#eq:6.14@L3777-L3777
DISPOSITION: NODE eq:6.14
REASON: display used in the proof of Theorem 6.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.15
KIND: display
SOURCE: source/paper.txt#eq:6.15@L3785-L3785
DISPOSITION: NODE eq:6.15
REASON: display used in the proof of Theorem 6.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.16
KIND: display
SOURCE: source/paper.txt#eq:6.16@L3793-L3793
DISPOSITION: NODE eq:6.16
REASON: display used in the proof of Theorem 6.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.17
KIND: display
SOURCE: source/paper.txt#eq:6.17@L3803-L3803
DISPOSITION: NODE eq:6.17
REASON: display used in the proof of Theorem 6.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:theorem:6.2
KIND: theorem
SOURCE: source/paper.txt#theorem:6.2@L3809-L3809
DISPOSITION: NODE thm:6.2
REASON: root; statement (6.18)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.18
KIND: display
SOURCE: source/paper.txt#eq:6.18@L3813-L3813
DISPOSITION: NODE thm:6.2
REASON: display (6.18) is the conclusion of Theorem 6.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:proof:L3816
KIND: proof-region
SOURCE: source/paper.txt#proof:L3816@L3816-L3816
DISPOSITION: NODE thm:6.2#En-probability, eq:6.19, eq:6.20, eq:6.21, eq:6.22, thm:6.2#ust-conditioning, eq:6.23, thm:6.2#concatenation, eq:6.24, thm:6.2#constants-all-n, thm:6.2
REASON: proof of Theorem 6.2: ST maps as Mullin maps, count and Stirling, Theorem 6.1 at size 2n, conditioning, concatenation, constants
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:cite:L3823:Mul67
KIND: citation
SOURCE: source/paper.txt#cite:L3823:Mul67@L3823-L3823
DISPOSITION: NODE ext:mullin-count
REASON: citation of the enumeration [Mul67, Eq. (4.7)]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.19
KIND: display
SOURCE: source/paper.txt#eq:6.19@L3826-L3826
DISPOSITION: NODE eq:6.19
REASON: display used in the proof of Theorem 6.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.20
KIND: display
SOURCE: source/paper.txt#eq:6.20@L3834-L3834
DISPOSITION: NODE eq:6.20
REASON: display used in the proof of Theorem 6.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.21
KIND: display
SOURCE: source/paper.txt#eq:6.21@L3838-L3838
DISPOSITION: NODE eq:6.21
REASON: display used in the proof of Theorem 6.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.22
KIND: display
SOURCE: source/paper.txt#eq:6.22@L3843-L3843
DISPOSITION: NODE eq:6.22
REASON: display used in the proof of Theorem 6.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.23
KIND: display
SOURCE: source/paper.txt#eq:6.23@L3858-L3858
DISPOSITION: NODE eq:6.23
REASON: display used in the proof of Theorem 6.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.24
KIND: display
SOURCE: source/paper.txt#eq:6.24@L3876-L3876
DISPOSITION: NODE eq:6.24
REASON: display used in the proof of Theorem 6.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:remark:6.3
KIND: claim
SOURCE: source/paper.txt#remark:6.3@L3882-L3882
DISPOSITION: EXCLUDED
REASON: Remark 6.3 (LQG comment; EXTRACTION_SPEC section 7); feeds no root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:figure:25
KIND: display
SOURCE: source/paper.txt#figure:25@L3889-L3889
DISPOSITION: EXCLUDED
REASON: illustration of Cases A and B; the case split is restated in text (L4053-4075) and mapped to thm:6.4#case-split
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:heading:L3892
KIND: heading
SOURCE: source/paper.txt#heading:L3892@L3892-L3892
DISPOSITION: EXCLUDED
REASON: subsection heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:theorem:6.4
KIND: theorem
SOURCE: source/paper.txt#theorem:6.4@L3898-L3898
DISPOSITION: NODE thm:6.4, thm:6.4#joint
REASON: root; frozen anchor is the joint statement of (1) and (2) (6.25)-(6.26)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.25
KIND: display
SOURCE: source/paper.txt#eq:6.25@L3905-L3905
DISPOSITION: NODE thm:6.4#part1, thm:6.4
REASON: display (6.25) is the conclusion of Theorem 6.4(1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.26
KIND: display
SOURCE: source/paper.txt#eq:6.26@L3909-L3909
DISPOSITION: NODE thm:6.4#part2, thm:6.4
REASON: display (6.26) is the conclusion of Theorem 6.4(2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:cite:L3915:BG25
KIND: citation
SOURCE: source/paper.txt#cite:L3915:BG25@L3915-L3915
DISPOSITION: EXCLUDED
REASON: attribution: "similar to [BG25, Lemma 7.8]"; no result is consumed
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:proof:L3917
KIND: proof-region
SOURCE: source/paper.txt#proof:L3917@L3917-L3917
DISPOSITION: NODE eq:6.27, eq:6.28, eq:6.29, eq:6.30, thm:6.4#shifted-busemann, thm:6.4#tightness-of-X, eq:6.31, eq:6.32, eq:6.33, thm:6.4#coalescence-time, thm:6.4#shifted-cut-vertex, eq:6.34, eq:6.35, eq:6.36, thm:6.4#first-exit-dart, thm:6.4#case-split, thm:6.4#case-A, thm:6.4#case-B, thm:6.4#case-A-bounded, thm:6.4#case-B-bounded, thm:6.4#part1-conclusion, thm:6.4#part1
REASON: proof of Theorem 6.4(1): bounds for X and X^n, relation to SDP, coalescence point, normalising terms, Cases A/B with the S5 repair
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.27
KIND: display
SOURCE: source/paper.txt#eq:6.27@L3922-L3922
DISPOSITION: NODE eq:6.27
REASON: convention O_P
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.31
KIND: display
SOURCE: source/paper.txt#eq:6.31@L3963-L3963
DISPOSITION: NODE eq:6.31, thm:6.4#tightness-of-X
REASON: O_P(n^{1/3}) bound via Thm 1.6 (SOURCE_GAP S5-Q1(a))
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.32
KIND: display
SOURCE: source/paper.txt#eq:6.32@L3982-L3982
DISPOSITION: NODE eq:6.32
REASON: boundary-branch identification
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.33
KIND: display
SOURCE: source/paper.txt#eq:6.33@L3989-L3989
DISPOSITION: NODE eq:6.33
REASON: identification of x_k, k>=1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.35
KIND: display
SOURCE: source/paper.txt#eq:6.35@L4027-L4027
DISPOSITION: NODE eq:6.35
REASON: equality of SDPs at x_{-sigma-1}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:cite:L4112:BG25
KIND: citation
SOURCE: source/paper.txt#cite:L4112:BG25@L4112-L4112
DISPOSITION: EXCLUDED
REASON: attribution: "similar to [BG25, Lemma 7.6]"; no result is consumed
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:proof:L4114
KIND: proof-region
SOURCE: source/paper.txt#proof:L4114@L4114-L4114
DISPOSITION: NODE eq:6.39, thm:6.4#regularity-zero, eq:6.40, eq:6.41, eq:6.42, eq:6.43, eq:6.44, eq:6.45, thm:6.4#part2
REASON: proof of Theorem 6.4(2): Omega_P convention, regularity, boundary length, triangle inequality, conclusion
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.39
KIND: display
SOURCE: source/paper.txt#eq:6.39@L4120-L4120
DISPOSITION: NODE eq:6.39
REASON: convention Omega_P
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.40
KIND: display
SOURCE: source/paper.txt#eq:6.40@L4131-L4131
DISPOSITION: NODE eq:6.40, thm:6.4#regularity-zero
REASON: display used in the proof of Theorem 6.4(2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.41
KIND: display
SOURCE: source/paper.txt#eq:6.41@L4140-L4140
DISPOSITION: NODE eq:6.41
REASON: display used in the proof of Theorem 6.4(2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.42
KIND: display
SOURCE: source/paper.txt#eq:6.42@L4145-L4145
DISPOSITION: NODE eq:6.42
REASON: display used in the proof of Theorem 6.4(2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.43
KIND: display
SOURCE: source/paper.txt#eq:6.43@L4151-L4151
DISPOSITION: NODE eq:6.43
REASON: display used in the proof of Theorem 6.4(2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.44
KIND: display
SOURCE: source/paper.txt#eq:6.44@L4164-L4164
DISPOSITION: NODE eq:6.44
REASON: display used in the proof of Theorem 6.4(2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:eq:6.45
KIND: display
SOURCE: source/paper.txt#eq:6.45@L4168-L4168
DISPOSITION: NODE eq:6.45
REASON: display used in the proof of Theorem 6.4(2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L3640:setting
KIND: proof-region
SOURCE: source/paper.txt#L3640:setting@L3640-L3647
DISPOSITION: NODE eq:6.2
REASON: definition of N_L, N_R and the fibre count of an unmarked Mullin map
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L3657:phi-fibres
KIND: proof-region
SOURCE: source/paper.txt#L3657:phi-fibres@L3657-L3676
DISPOSITION: NODE thm:6.1#fibre-map, eq:6.4
REASON: the map phi: M_k -> M_k^cut with N_L N_R preimages of common orientation
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L3707:cut-class
KIND: proof-region
SOURCE: source/paper.txt#L3707:cut-class@L3707-L3718
DISPOSITION: NODE thm:6.1#cut-iff-S, thm:6.1#cut-probability, thm:6.1#cut-probability-route-dw15, thm:6.1#cut-probability-route-ballot, eq:6.7
REASON: M_k^cut = {k in S}; P[k in S]>=c/k via (3.4) (two routes)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L3720:Ek-and-S
KIND: proof-region
SOURCE: source/paper.txt#L3720:Ek-and-S@L3720-L3741
DISPOSITION: NODE eq:6.8, eq:6.9, eq:6.10
REASON: u_k=x_{L(k)} on {k in S}, SDP identity, two-term split
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L3748:increments
KIND: proof-region
SOURCE: source/paper.txt#L3748:increments@L3748-L3753
DISPOSITION: NODE thm:6.1#increment-input
REASON: Busemann increments i.i.d., mean 0, bounded above, tail x^{-3/2} from Thms 1.7 and 1.8 (AUTO-6)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L3774:conclusion
KIND: proof-region
SOURCE: source/paper.txt#L3774:conclusion@L3774-L3779
DISPOSITION: NODE eq:6.14
REASON: Conclusion paragraph combining (6.7) and (6.13)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L3788:submaps
KIND: proof-region
SOURCE: source/paper.txt#L3788:submaps@L3788-L3797
DISPOSITION: NODE thm:6.1#submap-monotone, eq:6.16
REASON: m_{i,j} are submaps of m_{0,n} with E_{i,j} subset of E_{0,n} (SOURCE_GAP S3-P3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L3798:union-bound
KIND: proof-region
SOURCE: source/paper.txt#L3798:union-bound@L3798-L3808
DISPOSITION: NODE eq:6.17, thm:6.1#constants-all-n
REASON: union bound with Ctilde=C(log n)^2 and absorption of the minimum with 1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L3846:ust-conditioning
KIND: proof-region
SOURCE: source/paper.txt#L3846:ust-conditioning@L3846-L3863
DISPOSITION: NODE thm:6.2#ust-conditioning, eq:6.23
REASON: conditioning on E_n identifies m_{0,2n} with a uniform ST map
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L3864:concatenation
KIND: proof-region
SOURCE: source/paper.txt#L3864:concatenation@L3864-L3881
DISPOSITION: NODE thm:6.2#concatenation, eq:6.24, thm:6.2#constants-all-n
REASON: pairs i>j via concatenation; final constants
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L3911:time-reversal
KIND: proof-region
SOURCE: source/paper.txt#L3911:time-reversal@L3911-L3914
DISPOSITION: EXCLUDED
REASON: remark that (1') and (2') hold by time reversal; used by no later result (feeds no root)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L3924:shifted-busemann
KIND: proof-region
SOURCE: source/paper.txt#L3924:shifted-busemann@L3924-L3937
DISPOSITION: NODE thm:6.4#shifted-busemann
REASON: stationarity: X^n has the law of X
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L3938:eq6.28
KIND: display
SOURCE: source/paper.txt#L3938:eq6.28@L3938-L3947
DISPOSITION: NODE eq:6.28
REASON: definition of sigma_lo/sigma_up (display (6.28), not in the inventory)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L3948:eq6.29
KIND: display
SOURCE: source/paper.txt#L3948:eq6.29@L3948-L3953
DISPOSITION: NODE eq:6.29
REASON: display (6.29) not in the inventory
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L3954:eq6.30
KIND: display
SOURCE: source/paper.txt#L3954:eq6.30@L3954-L3961
DISPOSITION: NODE eq:6.30
REASON: display (6.30) not in the inventory; Hoeffding
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L3970:relating
KIND: proof-region
SOURCE: source/paper.txt#L3970:relating@L3970-L3981
DISPOSITION: NODE thm:6.4#shifted-busemann
REASON: counterpart objects x^n_k, y^n_k, P^n_k
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L3993:coalescence
KIND: proof-region
SOURCE: source/paper.txt#L3993:coalescence@L3993-L4010
DISPOSITION: NODE thm:6.4#coalescence-time, thm:6.4#shifted-cut-vertex, eq:6.34
REASON: choice of m(n) and coalescence at u_{T_{m(n)}} (SOURCE_GAP S5-P3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L4004:eq6.34
KIND: display
SOURCE: source/paper.txt#L4004:eq6.34@L4004-L4010
DISPOSITION: NODE eq:6.34
REASON: display (6.34) not in the inventory
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L4011:normalising
KIND: proof-region
SOURCE: source/paper.txt#L4011:normalising@L4011-L4039
DISPOSITION: NODE eq:6.35, eq:6.36
REASON: difference of normalising terms
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L4031:eq6.36
KIND: display
SOURCE: source/paper.txt#L4031:eq6.36@L4031-L4039
DISPOSITION: NODE eq:6.36
REASON: display (6.36) not in the inventory
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L4040:conclusion
KIND: proof-region
SOURCE: source/paper.txt#L4040:conclusion@L4040-L4052
DISPOSITION: NODE thm:6.4#first-exit-dart
REASON: first dart of P_k outside E_{0,n}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L4053:case-A
KIND: proof-region
SOURCE: source/paper.txt#L4053:case-A@L4053-L4067
DISPOSITION: NODE thm:6.4#case-split, thm:6.4#case-A
REASON: Case A (repaired, SOURCE_GAP S5-P2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L4068:case-B
KIND: proof-region
SOURCE: source/paper.txt#L4068:case-B@L4068-L4075
DISPOSITION: NODE thm:6.4#case-split, thm:6.4#case-B
REASON: Case B (repaired, SOURCE_GAP S5-P2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L4076:eq6.37
KIND: display
SOURCE: source/paper.txt#L4076:eq6.37@L4076-L4087
DISPOSITION: NODE thm:6.4#case-A
REASON: Case A display (6.37) is the node thm:6.4#case-A; its stochastic bound is thm:6.4#case-A-bounded (covered by inv:L4104:part1-end)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L4088:eq6.38
KIND: display
SOURCE: source/paper.txt#L4088:eq6.38@L4088-L4103
DISPOSITION: NODE thm:6.4#case-B
REASON: Case B display (6.38) is the node thm:6.4#case-B; its stochastic bound is thm:6.4#case-B-bounded (covered by inv:L4104:part1-end)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L4104:part1-end
KIND: proof-region
SOURCE: source/paper.txt#L4104:part1-end@L4104-L4111
DISPOSITION: NODE thm:6.4#case-A-bounded, thm:6.4#case-B-bounded, thm:6.4#part1-conclusion, thm:6.4#part1
REASON: conclusion of Theorem 6.4(1): union over cases, uniform in x_k
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L4124:regularity
KIND: proof-region
SOURCE: source/paper.txt#L4124:regularity@L4124-L4130
DISPOSITION: NODE thm:6.4#regularity-zero, eq:6.40
REASON: Levy process regular for (-inf,0) (SOURCE_GAP S5-Q1(b))
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

ITEM: inv:L4154:triangle
KIND: proof-region
SOURCE: source/paper.txt#L4154:triangle@L4154-L4167
DISPOSITION: NODE eq:6.44
REASON: directed path from x_0 to x_{-j} followed by P_{-j}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-F/sonnet
REVIEWER: reviewer-F/sonnet

## Report

**Source ranges read.** `source/paper.txt` L3588-L4173 in full (Section 6; the lines L3626-3808 Thm 6.1 with proof, L3809-3881 Thm 6.2, L3882-3891 Remark 6.3 and Figure 25 (excluded), L3892-4173 Thm 6.4); the TeX `source/arxiv-2609.22514v1/Finite.tex` (formulas, macro reading: slo/sro = lower pll/plr lengths, sln/srn = upper pul/pur lengths; M_k^cut = #pul=#pur=0); `review/source-audit/S5.md` (section 6 findings S5-P1, P2, P3, Q1, Q2, T2, B.1-B.4); `graph/INVENTORY.md` slice F rows; `graph/anchor-table.md` and the three frozen files `Thm_6_1/6_2/6_4.lean` (statements only, to copy identity fields); the packets A-D only for node IDs (and one-line TITLE/CONCLUSION of the IDs cited).

**Counts.** 77 nodes owned: roots 3 (thm:6.1, thm:6.2, thm:6.4), externals 4, kinds {'external': 4, 'definition': 5, 'step': 52, 'route': 4, 'claim': 5, 'application': 2, 'theorem': 3, 'display': 2}. 198 EDGE lines (DEPS plus ROUTES). Coverage: 83 ITEM records (55 inventory items plus 28 added `inv:Lnnn:slug` items for undisplayed equations (6.28)-(6.30), (6.34), (6.36)-(6.38), unlabeled proof paragraphs, and the time-reversal remark); 74 mapped to nodes, 9 excluded (heading x3, citation x3 BG25 attributions, Remark 6.3, Figure 25, time-reversal remark L3911-3914). Every node is reachable from a root; every inventory item and every node is covered.

**Cross-slice edges** (canonical IDs not owned, with number of using nodes): def:mullin-map-boundaries (2), def:mullinMap (1), def:orientation (2), def:shifted-maps (6), def:sdpE (2), def:MullinVertex (2), lem:2.10 (1), prop:2.7 (3), lem:2.8 (4), def:simultaneousRunningMinTimes (2), prop:3.5#reversal (2), prop:3.5#dw15-bound (1), prop:3.5#ballot-bound (1), lem:2.20 (2), eq:3.1 (2), def:3.1 (2), def:xk-yk-ek (4), cor:3.9 (4), cor:3.10 (3), thm:1.5 (3), def:walkLaw (4), thm:1.7.1 (1), thm:1.7.2 (1), thm:1.7.4 (1), thm:1.8 (1), def:time-pair#window-rule (4), def:uniformWalk (2), thm:2.2 (2), claim:st-map-mullin-map (2), def:ustWalkLaw (2), lem:2.3 (4), def:3.7 (2), cor:3.8 (4), thm:1.6 (3), def:3.3#T-k (1), prop:3.5 (1), def:fui-mullin-map#V-exhaustion (2), prop:3.5#cut-vertices (1), eq:4.3 (1), lem:4.2 (1), def:boundary-sets (4), lem:3.11 (1), def:time-pair#infinite (1), def:time-pair (1), lem:2.21 (1), def:IsStrictStableUpwardLevyLaw (1).

**Alternate routes (ROUTES).** thm:6.1#cut-probability: thm:6.1#cut-probability-route-dw15 (source (3.4) with [DW15]) and thm:6.1#cut-probability-route-ballot (AUTO-5). thm:6.1#concentration-lemma: thm:6.1#route-gm21a (the cited [GM21a, Lemma 5.4]) and thm:6.1#route-mgf (S5-P1 in-project route: thm:6.1#mgf-bound + thm:6.1#doob-optimise).

**SOURCE_GAP nodes** (10): thm:6.1#mgf-bound (S5-P1), thm:6.1#doob-optimise (S5-P1), thm:6.1#concentration-lemma (S5-P1), thm:6.1#submap-monotone (S3-P3), thm:6.4#tightness-of-X (S5-Q1), thm:6.4#coalescence-time (S5-P3), thm:6.4#shifted-cut-vertex (S5-P3), thm:6.4#case-split (S5-P2), thm:6.4#regularity-zero (S5-Q1), eq:6.42 (unproved). Specifically: S5-P1 (concentration lemma and its mgf/Doob route), S5-P2 (thm:6.4#case-split, repaired Case A := e in E_{n,inf}), S5-P3 (T_{m(n)} >= n in thm:6.4#coalescence-time and thm:6.4#shifted-cut-vertex), S5-Q1(a) (thm:6.4#tightness-of-X), S5-Q1(b) (thm:6.4#regularity-zero), S3-P3 (thm:6.1#submap-monotone), plus two gaps not flagged by S5 that I recorded: eq:6.42 (-min L >= c sqrt n w.h.p. asserted) and a note on eq:6.30 (running maximum needs a maximal form of Hoeffding).

**New ext: IDs.** None. The four owned canonical externals are defined: ext:hoeffding, ext:gm21a-concentration, ext:mullin-count, ext:stirling (all from the spec table). Doob's maximal inequality is used only inside the S5 repair route and is not given an ext node (Mathlib-level).

**Uncertainty list.**
1. The frozen Thm 6.4 is the joint statement of (1) and (2); I model the source's two O_P conclusions as thm:6.4#part1, thm:6.4#part2 (delta/2 each) joined by thm:6.4#joint (step); the paper states one probability 1-delta.
2. thm:6.1#cut-probability packages P[k in S] >= c/k as a step with two route nodes because no slice-C node states it directly (prop:3.5 states only #S = infinity); orchestrator may prefer a slice-C node.
3. eq:6.37 and eq:6.38 are used as the stochastic-boundedness nodes, while the displayed Case A/B formulas are the nodes thm:6.4#case-A and thm:6.4#case-B (the inventory has no (6.37), (6.38); added as inv:L4076, inv:L4088).
4. Edge locators in the S5-repair nodes use review/source-audit/S5.md#S5-P1@L116-L116; line numbers there refer to that audit file.
5. Which slice-B/D nodes carry the vertex-identification content of eq:6.32/6.33 (S3-P3) is my reading: I cite lem:2.3, def:xk-yk-ek, lem:2.20; a dedicated sec4 node (e.g. sec4#fuist-vs-fui-mullin-map) is not cited.
6. Case A target vertex belongs to V-overline(m_{0,n}) (upper-left boundary) is my reading of def:boundary-sets; the source states it only for Case B.
7. Overline/underline superscripts of the transcript were read from TeX (e.g. eq:6.32 identifies x_{-k-sigma_lo^L} with x^n_{-k-sigma_up^L}).

**Confirmation.** No Lean evidence was sought; no file under DirectedUST/Internal, Infrastructure, review/plans, tools/ref, STATUS.md was read; the frozen anchor files were read for the statement only and no anchor ABI was edited or inferred (identity fields copied from graph/anchor-table.md); the only file written is graph/packets/slice-F.md (scratch generator scripts live in the session scratchpad).
