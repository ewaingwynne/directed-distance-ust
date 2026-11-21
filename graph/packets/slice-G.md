## Nodes

NODE: ext:kmt
KIND: external
TITLE: KMT / Zaitsev strong coupling of random walks with Brownian motion
STATEMENT_SOURCE: external:Zai98#thm1.3
PROOF_SOURCE: external:Zai98#thm1.3
CONTRACT_ID: G.ext-kmt
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X_1,X_2,... i.i.d. R^d-valued with mean zero, identity covariance matrix and a finite exponential moment (E exp(a abs(X_1)) < infinity for some a>0)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: there are positive constants b0,b1 depending only on the law of X_1 and, for every n, a coupling of the walk (X_1+...+X_j)_{j<=n} with a standard d-dimensional Brownian motion B such that E[exp(b0 max_{j in [0,n]} abs(S(j)-B(j)))] = O(n^{b1}) (multidimensional strong coupling, [Zai98, Theorem 1.3], the higher-dimensional analogue of [KMT76])
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited at L4177 (KMT strong coupling, attribution), L4393, L4440 and used at L4528-4543 (proof of Prop 7.2, 'Coupling and setup'). First cited in slice G. R2: to be proved in-project (S5-Q4: a 1-D KMT for simple +-1 walks plus the isometry (A,D)=(L+R,L-R) of sqrt2 Z suffices; log n error is genuinely required). AUTO-11 (KMT via Chatterjee) is Lean status only; topologically KMT is the external leaf cited by the paper.

NODE: ext:ghs20-degree
KIND: external
TITLE: [GHS20, Lemma 3.4]: maximal vertex degree of the bi-infinite spanning-tree decorated map is O(log n) with high probability
STATEMENT_SOURCE: external:GHS20#lem3.4
PROOF_SOURCE: external:GHS20#lem3.4
CONTRACT_ID: G.ext-ghs20-degree
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: for each p>0 there is C=C(p)>0 such that, with probability 1-O_n(n^{-p}), every vertex of M_n lies on the boundary of at most C log n triangles of T, where T is the dual cubic map of the bi-infinite Mullin triangulation t_{-infty,infty} and M_n consists of the vertices on the boundaries of triangles t(i), abs(i)<=n (S5 B.9; paper footnote 7, L4296-4305)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: First cited slice G at L4290 and footnote 7 (L4296-4305). Statement per GHS20 (planar-map-dist-final.tex L1159-1171, lem-8-deg; its proof there rests on [Che17, Lemma 6]). The paper reads it as: each red vertex of t_{-n,n} is incident to at most C log n triangles of t_{-infty,infty}. S5-P4 points out that this reading and the claim that t_{0,n}, t_{0,infty} are submaps of t_{-n,n}, t_{-infty,infty} are inaccurate; see prop:7.1#ghs20-transfer. Alternative in-project route: prop:7.1#route-auto9 (AUTO-9).

NODE: ext:dyck-arc-bijection
KIND: external
TITLE: Arc diagrams of size n correspond to Dyck paths of length 2n (standard fact)
STATEMENT_SOURCE: external:standard#arc-diagrams-dyck-paths
PROOF_SOURCE: external:standard#arc-diagrams-dyck-paths
CONTRACT_ID: G.ext-dyck-arc-bijection
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the set of upper (resp. lower) arc diagrams of size n, i.e. non-crossing perfect matchings of {1..2n}, is in bijection with the set of Dyck paths of length 2n (nearest-neighbour walks on Z of length 2n starting and ending at 0, staying non-negative); the number of Dyck paths of length 2n is binom(2n,n)/(n+1) (L4433-4437, L4817)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: L4433-4437 ('It is a standard fact') and L4817 (Catalan count). First cited in slice G. Mathlib has Catalan/Dyck words but not the arc-diagram rule (7.7) (S5 section D).

NODE: ext:brownian-strong-markov
KIND: external
TITLE: Strong Markov property and scaling of Brownian motion
STATEMENT_SOURCE: external:standard#brownian-strong-markov
PROOF_SOURCE: external:standard#brownian-strong-markov
CONTRACT_ID: G.ext-brownian-strong-markov
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: for a standard linear Brownian motion B and a stopping time tau (finite a.s.), (B(tau+t)-B(tau))_{t>=0} is a standard Brownian motion independent of the past sigma-algebra F_tau; and B(c t)/sqrt(c) is a standard Brownian motion for every c>0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used in the proof of GHS20 lem-bm-bad-cell (GHS20 L893-907, 'By the strong Markov property and Brownian scaling') and in the shift to B(i1+.)-B(i1) in condition (3) of Lemma 7.3. First cited slice G (via the secondary corpus).

NODE: ext:gaussian-tail
KIND: external
TITLE: Gaussian tail and reflection-principle bound
STATEMENT_SOURCE: external:standard#gaussian-tail
PROOF_SOURCE: external:standard#gaussian-tail
CONTRACT_ID: G.ext-gaussian-tail
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: for a standard Gaussian N, P[N>=x]<=exp(-x^2/2) (x>=0), and for a standard linear Brownian motion B, P[sup_{t in [0,1]} abs(B(t))>=x]<=4 P[N>=x] (reflection principle)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used for condition (2)/(7.11) of the event E^n: GHS20 L909-912 ('Gaussian tail bound, the reflection principle, and a union bound'); paper L4557-4558. First cited slice G.

NODE: def:MatedVertex
KIND: definition
TITLE: Vertices i* (lo<i<=hi) of the induced discrete mated map t*_{lo,hi}
STATEMENT_SOURCE: source/paper.txt#sec7.1@L4187-L4240
PROOF_SOURCE: -
CONTRACT_ID: paper.MatedVertex
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: lo<hi non-negative integers; xs a walk
SOURCE_CONCLUSION: the vertices of the induced discrete mated map t*_{lo,hi} are the dual vertices k* of the triangles Delta_k, lo<k<=hi (i.e. indexed by integers k with lo<k<=hi)
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/MatedMeandric/MatedVertex.lean
FROZEN_DECL: DirectedUST.MatedVertex
FROZEN_ANCHOR_ID: def.MatedVertex.v1
FROZEN_ABI_SHA256: f4aa2edf18b3719bd491f820e27fff673fc5d849487e638e03821c219d927307
DEPS: def:MullinTriangulation.ofWalk
ROUTES: -
ROUTE_FOR: -
EDGE: def:MullinTriangulation.ofWalk | source/paper.txt#sec7.1@L4206-L4207 | the triangle Delta_j is built in the j-th step of the Mullin procedure
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (S5-Q5: DM_{0,n} may be defined directly by (7.6) on the window; the identification with the dual of t_{0,n} is the content of def:fui-discrete-mated-map and eq:7.6). Source L4222: vertices {k*}, i+1<=k<=j.

NODE: def:fui-discrete-mated-map
KIND: definition
TITLE: FUI discrete mated map t*_{0,infty}, its orientation, and the (directed) induced discrete mated maps t*_{i,j}
STATEMENT_SOURCE: source/paper.txt#sec7.1-fui-dm@L4205-L4234
PROOF_SOURCE: -
CONTRACT_ID: G.def-fui-discrete-mated-map
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: 0<=i<j (induced maps); j in Z+ (vertices)
SOURCE_CONCLUSION: t*_{0,infty} = dual cubic map of t_{0,infty} with the dual vertex of the unbounded external face and all its edges removed; its vertices are j*, j in Z+ (dual vertex of the triangle Delta_j built in step j); orientation E*_{0,infty} = all directed edges i*->j* with 1<=i<j; induced maps t*_{i,j} = submap on {k*: i+1<=k<=j} with inherited orientation E*_{i,j}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:fui-mullin-triangulation, def:MatedVertex
ROUTES: -
ROUTE_FOR: -
EDGE: def:fui-mullin-triangulation | source/paper.txt#sec7.1-fui-dm@L4205-L4207 | t_{0,infty} and the triangles Delta_j (one per step of the Mullin procedure)
EDGE: def:MatedVertex | source/paper.txt#sec7.1-fui-dm@L4213-L4223 | vertex set {k*: i+1<=k<=j} of the induced map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source defines it in unlabeled prose (L4205-4234, figure 26). Figure 26 content is also in the text; not a proof dependency. Dual of a cubic map: parallel edges possible (multigraph); distances unaffected (S5-Q5).

NODE: eq:7.4
KIND: display
TITLE: Red edge shared by Delta_i and Delta_j characterized by L(i-1)=L(j)<min_{i<=k<=j-1} L(k)
STATEMENT_SOURCE: source/paper.txt#eq7.4@L4398-L4408
PROOF_SOURCE: source/paper.txt#eq7.4@L4398-L4408
CONTRACT_ID: G.eq-7.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: 1<=i<j
SOURCE_CONCLUSION: Delta_i and Delta_j (1<=i<j) share a red edge e of t_{0,infty} iff L(i-1)=L(j)<min_{i<=k<=j-1}L(k) (e is added at step i with Z(i)-Z(i-1)=(1,0), stays in the left boundary of t_{0,k} for i<=k<j and is removed at step j with Z(j)-Z(j-1)=(-1,0); the equality/strict inequality come from Lemma 2.3 applied to the number of edges of the left boundary)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:fui-mullin-triangulation, lem:2.3, def:mullin-terminology
ROUTES: -
ROUTE_FOR: -
EDGE: def:fui-mullin-triangulation | source/paper.txt#eq7.4@L4399-L4404 | one-sided Mullin procedure: adding/removing the red edge at steps i and j
EDGE: lem:2.3 | source/paper.txt#eq7.4@L4404-L4406 | applied to the number of edges in the left boundary of t_{0,k}, i<=k<=j
EDGE: def:mullin-terminology | source/paper.txt#eq7.4@L4398-L4400 | boundary arcs of a finite Mullin triangulation
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: Paper: only 'it follows' (L4404-4406). The direction 'shared red edge => L(i-1)=L(j)<min' is derived from Lemma 2.3 (counts of the left boundary); the converse 'inequality => Delta_i and Delta_j share a red edge', which eq:7.6 (an iff) and the frozen walk-defined DM_{0,n} need, is asserted but not argued. S5 B.5 item 2 verified (7.6) = dual of t_{0,n} for all 87,381 walks n<=8 numerically.

NODE: eq:7.5
KIND: display
TITLE: Blue edge shared by Delta_i and Delta_j characterized by R(i-1)=R(j)<min_{i<=k<=j-1} R(k)
STATEMENT_SOURCE: source/paper.txt#eq7.5@L4412-L4416
PROOF_SOURCE: source/paper.txt#eq7.5@L4412-L4416
CONTRACT_ID: G.eq-7.5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: 1<=i<j
SOURCE_CONCLUSION: Delta_i and Delta_j (1<=i<j) share a blue edge of t_{0,infty} iff R(i-1)=R(j)<min_{i<=k<=j-1}R(k)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:7.4, lem:2.3, def:fui-mullin-triangulation, def:mullin-terminology
ROUTES: -
ROUTE_FOR: -
EDGE: eq:7.4 | source/paper.txt#eq7.5@L4412-L4413 | 'Similarly': same argument with the colours swapped
EDGE: lem:2.3 | source/paper.txt#eq7.5@L4412-L4416 | right-boundary count R(k)-min R of the upper-right arc, used as in (7.4)
EDGE: def:fui-mullin-triangulation | source/paper.txt#eq7.5@L4412-L4415 | blue edge added at step i (Z(i)-Z(i-1)=(0,1)) and removed at step j ((0,-1))
EDGE: def:mullin-terminology | source/paper.txt#eq7.5@L4412-L4413 | boundary arcs of t_{0,k}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Same as eq:7.4 with red/left replaced by blue/right (uses right-boundary version of Lemma 2.3, via eq:7.4's deps).

NODE: eq:7.6#green-edge
KIND: step
TITLE: Delta_i and Delta_j share a green edge iff j-i=1
STATEMENT_SOURCE: source/paper.txt#eq7.6@L4418-L4419
PROOF_SOURCE: source/paper.txt#eq7.6@L4418-L4419
CONTRACT_ID: G.eq-7.6-green-edge
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: 1<=i<j
SOURCE_CONCLUSION: two triangles Delta_i, Delta_j (1<=i<j) share a green edge of t_{0,infty} iff j-i=1 ('clear from the Mullin procedure')
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:fui-mullin-triangulation
ROUTES: -
ROUTE_FOR: -
EDGE: def:fui-mullin-triangulation | source/paper.txt#eq7.6@L4418-L4419 | each step glues the new triangle to the previous one along a green edge (Mullin procedure of Def 2.1)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Asserted as clear; step node because it is the third case of the adjacency characterization.

NODE: eq:7.6
KIND: display
TITLE: Adjacency of i* and j* in t*_{0,infty}: (7.6)
STATEMENT_SOURCE: source/paper.txt#eq7.6@L4418-L4426
PROOF_SOURCE: source/paper.txt#eq7.6@L4418-L4426
CONTRACT_ID: G.eq-7.6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: 1<=i<j
SOURCE_CONCLUSION: i* and j* are connected by an edge of t*_{0,infty} iff L(i-1)=L(j)<min_{i<=k<=j-1}L(k), or R(i-1)=R(j)<min_{i<=k<=j-1}R(k), or j-i=1; the three cases correspond to the dual edge being dual to a red/blue/green edge of t_{0,infty}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:7.4, eq:7.5, eq:7.6#green-edge, def:fui-discrete-mated-map
ROUTES: -
ROUTE_FOR: -
EDGE: eq:7.4 | source/paper.txt#eq7.6@L4420-L4422 | red case
EDGE: eq:7.5 | source/paper.txt#eq7.6@L4420-L4422 | blue case
EDGE: eq:7.6#green-edge | source/paper.txt#eq7.6@L4418-L4422 | green case
EDGE: def:fui-discrete-mated-map | source/paper.txt#eq7.6@L4419-L4426 | edges of the dual map are dual to edges of t_{0,infty} shared by two finite faces
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Discrete analogue of (1.11) (def:matedCond). Multigraph reading: both inequalities may hold simultaneously (two edges), see S5-Q5.

NODE: eq:7.6#window-determined
KIND: step
TITLE: The directed induced discrete mated map t*_{i,j} is determined by Z|[i,j]
STATEMENT_SOURCE: source/paper.txt#eq7.6-window@L4428-L4431
PROOF_SOURCE: source/paper.txt#eq7.6-window@L4428-L4431
CONTRACT_ID: G.eq-7.6-window-determined
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: i<j in Z+
SOURCE_CONCLUSION: every directed edge of E*(t*_{0,infty}) from a* to b* with 1<=a<b is characterized by Z|[a-1,b]; hence (t*_{i,j},E*_{i,j}) is determined by Z|[i,j] (and depends only on the increments of Z on [i,j])
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:7.6
ROUTES: -
ROUTE_FOR: -
EDGE: eq:7.6 | source/paper.txt#eq7.6-window@L4428-L4430 | edge criterion (7.6) reads Z only on [a-1,b]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source: 'So for all i<j in Z+ ...'. Carrier change: infinite map t*_{0,infty} -> window map determined by finitely many increments. Mild off-by-one: the induced map on {k*: i+1<=k<=j} uses Z on [i,j] since edges a*->b* need a-1>=i.

NODE: eq:7.7
KIND: display
TITLE: Arc criterion (7.7) for the uniform infinite meandric system
STATEMENT_SOURCE: source/paper.txt#eq7.7@L4462-L4468
PROOF_SOURCE: -
CONTRACT_ID: G.eq-7.7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z=(L,R) pair of independent bi-infinite simple random walks on Z equal to (0,0) at time 0
SOURCE_QUANTIFIERS: integers i<j
SOURCE_CONCLUSION: the point i is joined to j in the infinite upper (resp. lower) arc diagram iff L(i-1)=L(j)<min_{i<=k<=j-1}L(k) (resp. R(i-1)=R(j)<min_{i<=k<=j-1}R(k))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Definition by display. The same form as (7.6) with Z replaced by independent 1-D walks. S5-Q6: infinite matching is a.s. perfect (recurrence); only finite windows are consumed, so Lean may define IMS_{i,j} directly from the walk on [i-1... j].

NODE: def:infinite-meandric-system
KIND: definition
TITLE: (Directed) infinite meandric system, uniform infinite meandric system and induced open meandric systems MS~_{i,j}
STATEMENT_SOURCE: source/paper.txt#sec7.2-ims@L4445-L4490
PROOF_SOURCE: -
CONTRACT_ID: G.def-infinite-meandric-system
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: L,R independent bi-infinite simple random walks on Z, (L(0),R(0))=(0,0)
SOURCE_QUANTIFIERS: i<j integers
SOURCE_CONCLUSION: an infinite arc diagram is a non-crossing perfect matching of Z embedded in H+ or H-; MS~_{-infty,infty} = pair (upper, lower) as planar map with vertices Z and edges = segments [i,i+1], upper arcs, lower arcs; orientation = all directed edges i->j with i<j; uniform infinite meandric system: arcs given by (7.7) from independent walks L,R; induced open meandric system MS~_{i,j} = finite submap on vertices [i+1,j] with inherited orientation; MS~_{0,16} in Figure 28
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:7.7, def:1.9
ROUTES: -
ROUTE_FOR: -
EDGE: eq:7.7 | source/paper.txt#sec7.2-ims@L4462-L4468 | arc criterion defining the uniform infinite meandric system
EDGE: def:1.9 | source/paper.txt#sec7.2-ims@L4449-L4455 | finite analogue: planar map and orientation of a meandric system
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Unlabeled definition paragraph L4445-4490. Figure 28 content in text. S5-Q6: only windows are consumed. The 'infinite' perfect-matching property is not used by any root; windows only.

NODE: claim:7.2#arc-dyck-bijection
KIND: step
TITLE: Arc diagrams of size n correspond to Dyck paths of length 2n via the rule (7.7)
STATEMENT_SOURCE: source/paper.txt#sec7.2-dyck@L4433-L4439
PROOF_SOURCE: source/paper.txt#sec7.2-dyck@L4433-L4439
CONTRACT_ID: G.claim-7.2-arc-dyck-bijection
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: upper (resp. lower) arc diagrams of size n on {1..2n}; Dyck paths of length 2n
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: the standard bijection between arc diagrams of size n and Dyck paths of length 2n is given by the rule (7.7): points i<j are joined iff D(i-1)=D(j)<min_{i<=k<=j-1}D(k)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dyck-arc-bijection, eq:7.7
ROUTES: -
ROUTE_FOR: -
EDGE: ext:dyck-arc-bijection | source/paper.txt#sec7.2-dyck@L4434-L4437 | the standard bijection
EDGE: eq:7.7 | source/paper.txt#sec7.2-dyck@L4437-L4438 | 'this bijection has the same form as (7.6)' (it is (7.7))
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S5-Q6/B.8: the source only asserts that the standard bijection 'has the same form as (7.6)'; that Dyck path D with (7.7) gives exactly the non-crossing perfect matching of size n (and conversely) was verified numerically for n<=5 in S5 (check_meandric_bijection) but is not proved in the source. Needed in thm:1.10#dyck-conditioning.

NODE: prop:7.1#case-red
KIND: step
TITLE: Edge e* from a* to b* dual to a red edge: u_a=u_{b-1}, u_b=u_{a-1}, dart u_a->u_b in E_{0,n}
STATEMENT_SOURCE: source/paper.txt#prop7.1-proof@L4267-L4270
PROOF_SOURCE: source/paper.txt#prop7.1-proof@L4267-L4270
CONTRACT_ID: G.prop-7.1-case-red
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: n in Z+; 1<=a<b<=n; directed edge e* in E*_{0,n} from a* to b* whose crossed edge e is red
SOURCE_CONCLUSION: the endpoints of e are u_a=u_{b-1} and u_b=u_{a-1}, and the directed edge associated with e pointing from u_a to u_b belongs to E_{0,n} (since b<=n)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:time-pair, def:time-pair#window-rule, def:fui-discrete-mated-map, def:fui-mullin-triangulation
ROUTES: -
ROUTE_FOR: -
EDGE: def:time-pair | source/paper.txt#prop7.1-proof@L4267-L4270 | red dart has time pair (b-1,b)
EDGE: def:fui-discrete-mated-map | source/paper.txt#prop7.1-proof@L4261-L4264 | e* crosses a red edge shared by Delta_a and Delta_b
EDGE: def:fui-mullin-triangulation | source/paper.txt#prop7.1-proof@L4267-L4268 | identification of the red vertices u_j of t_{0,infty}
EDGE: def:time-pair#window-rule | source/paper.txt#prop7.1-proof@L4268-L4270 | AUTO-4: the dart with time pair (b-1,b), 0<=b-1<b<=n, belongs to E_{0,n}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-4 window reading: darts with time pair (a,b), 1<=a<b<=n, belong to E_{0,n}. Numerically verified exhaustively for n<=6 (S5 B.5.1).

NODE: prop:7.1#case-blue
KIND: step
TITLE: Edge e* dual to a blue edge: black dart u_a->u_b in E_{0,n}
STATEMENT_SOURCE: source/paper.txt#prop7.1-proof@L4272-L4275
PROOF_SOURCE: source/paper.txt#prop7.1-proof@L4272-L4275
CONTRACT_ID: G.prop-7.1-case-blue
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: 1<=a<b<=n; e blue
SOURCE_CONCLUSION: the unique red vertex of the blue triangle Delta_a (resp. Delta_b) is u_a (resp. u_b), and there is a black directed edge in E_{0,n} crossing e and pointing from u_a to u_b
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:time-pair, def:time-pair#window-rule, def:fui-discrete-mated-map
ROUTES: -
ROUTE_FOR: -
EDGE: def:time-pair | source/paper.txt#prop7.1-proof@L4272-L4275 | black dart with time pair (a,b) crossing the blue edge shared by Delta_a and Delta_b, pointing from u_a to u_b
EDGE: def:fui-discrete-mated-map | source/paper.txt#prop7.1-proof@L4261-L4264 | e* crosses the blue edge shared by Delta_a and Delta_b
EDGE: def:time-pair#window-rule | source/paper.txt#prop7.1-proof@L4273-L4275 | AUTO-4: black dart with 1<=a<b<=n (black: c<a) belongs to E_{0,n}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-4 (window rule); black darts have time pair (a,b) with 1<=a<b.

NODE: prop:7.1#case-green
KIND: step
TITLE: Edge e* dual to a green edge: b=a+1 and either dart u_{b-1}->u_b in E_{0,n} or u_a=u_b
STATEMENT_SOURCE: source/paper.txt#prop7.1-proof@L4277-L4280
PROOF_SOURCE: source/paper.txt#prop7.1-proof@L4277-L4280
CONTRACT_ID: G.prop-7.1-case-green
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: 1<=a<b<=n; e green
SOURCE_CONCLUSION: b=a+1; if Z(b)-Z(b-1) is (1,0) or (-1,0) there is a red directed edge in E_{0,n} from u_a=u_{b-1} to u_b; if it is (0,1) or (0,-1) then u_a=u_{b-1}=u_b
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:7.6#green-edge, def:time-pair, def:time-pair#window-rule
ROUTES: -
ROUTE_FOR: -
EDGE: eq:7.6#green-edge | source/paper.txt#prop7.1-proof@L4277-L4277 | green edge shared by Delta_a and Delta_b means b=a+1
EDGE: def:time-pair | source/paper.txt#prop7.1-proof@L4277-L4280 | red dart with time pair (b-1,b)
EDGE: def:time-pair#window-rule | source/paper.txt#prop7.1-proof@L4278-L4280 | AUTO-4: the red dart with time pair (b-1,b), b<=n, belongs to E_{0,n}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Blue steps (0,+-1) leave the red vertex unchanged (u_{b-1}=u_b).

NODE: prop:7.1#edge-projection
KIND: step
TITLE: Each directed edge a*->b* of E*_{0,n} satisfies u_a=u_b or there is a directed edge u_a->u_b in E_{0,n}
STATEMENT_SOURCE: source/paper.txt#prop7.1-proof@L4282-L4285
PROOF_SOURCE: source/paper.txt#prop7.1-proof@L4282-L4285
CONTRACT_ID: G.prop-7.1-edge-projection
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: 1<=a<b<=n
SOURCE_CONCLUSION: for any directed edge e* in E*_{0,n} from a* to b* with 1<=a<b<=n, either u_a=u_b or there is a directed edge in E_{0,n} from u_a to u_b
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:7.1#case-red, prop:7.1#case-blue, prop:7.1#case-green
ROUTES: -
ROUTE_FOR: -
EDGE: prop:7.1#case-red | source/paper.txt#prop7.1-proof@L4267-L4270 | case e red
EDGE: prop:7.1#case-blue | source/paper.txt#prop7.1-proof@L4272-L4275 | case e blue
EDGE: prop:7.1#case-green | source/paper.txt#prop7.1-proof@L4277-L4280 | case e green
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Case split of the source (three subcases).

NODE: prop:7.1#first-inequality
KIND: step
TITLE: First inequality in (7.1) holds almost surely: sdp_{t*_{0,n}}(i*,j*) >= sdp_{m_{0,n}}(u_i,u_j) for all 1<=i<j<=n
STATEMENT_SOURCE: source/paper.txt#prop7.1-proof@L4260-L4285
PROOF_SOURCE: source/paper.txt#prop7.1-proof@L4260-L4285
CONTRACT_ID: G.prop-7.1-first-inequality
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: n in Z+; 1<=i<j<=n
SOURCE_CONCLUSION: almost surely, for all n and all 1<=i<j<=n, SDP_{t*_{0,n}}(i*,j*) >= SDP_{m_{0,n}}(u_i,u_j)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:7.1#edge-projection, def:sdpE
ROUTES: -
ROUTE_FOR: -
EDGE: prop:7.1#edge-projection | source/paper.txt#prop7.1-proof@L4282-L4285 | project a directed path of t*_{0,n} edge by edge to a (lazy) directed path of m_{0,n}: lengths do not increase
EDGE: def:sdpE | source/paper.txt#prop7.1-proof@L4284-L4285 | sdp as infimum of lengths of directed paths
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: 'Thus the first inequality holds' - path-projection (telescoping of u_a, with lazy steps u_a=u_b) is the implicit step. Holds identically (S5 Prop 7.1 form).

NODE: prop:7.1#ghs20-transfer
KIND: step
TITLE: Reading of [GHS20, Lemma 3.4] in the one-sided setting (footnote 7)
STATEMENT_SOURCE: source/paper.txt#prop7.1-fn7@L4295-L4305
PROOF_SOURCE: source/paper.txt#prop7.1-fn7@L4295-L4305
CONTRACT_ID: G.prop-7.1-ghs20-transfer
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: p>=0, n in Z+
SOURCE_CONCLUSION: [GHS20, Lemma 3.4] says: for each p>0 there is C=C(p) with probability 1-O_n(n^{-p}) every red vertex of t_{-n,n} is incident to at most C log n triangles of t_{-infty,infty}; since t_{0,n}, t_{0,infty} are claimed to be submaps of t_{-n,n}, t_{-infty,infty}, every red vertex of t_{0,n} has at most C log n incident triangles in t_{0,infty}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:ghs20-degree
ROUTES: -
ROUTE_FOR: -
EDGE: ext:ghs20-degree | source/paper.txt#prop7.1-fn7@L4296-L4305 | the cited degree bound (bi-infinite version)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S5-P4(a),(b): footnote 7 is inaccurate. (i) 'vertex of M_n' in GHS20 means vertices on boundaries of triangles t(i), abs(i)<=n of the INFINITE map, not red vertices of the finite triangulation t_{-n,n}; (ii) t_{0,n} is NOT a submap of t_{-n,n} (counterexample: bi-infinite walk with step E at time 0 and W at time 1 consumes the old red edge, u_1=u_{-1}); what is true is a simplicial map t_{0,infty} -> bi-infinite triangulation, Delta_j -> Delta_j, injective on triangles, so degrees can only increase; (iii) the bi-infinite Mullin procedure is not constructed in this paper and GHS20's proof rests on [Che17, Lemma 6]. The conclusion (E^n has probability 1-O(n^{-p})) is true; the in-project route avoiding all this is prop:7.1#route-auto9.

NODE: prop:7.1#auto9-creation-decomposition
KIND: step
TITLE: Triangles at a red vertex created at time s: at most 2V+2, V=#{t in [s,tau): L(t)=L(s)}
STATEMENT_SOURCE: review/source-audit/S5.md#S5-P4@L119-L119
PROOF_SOURCE: review/source-audit/S5.md#S5-P4@L119-L119
CONTRACT_ID: G.prop-7.1-auto9-creation-decomposition
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: n in Z+; s in [0,n]
SOURCE_CONCLUSION: a red vertex v of t_{0,n} is created at some time s<=n (s=0, an E step, or a W step at an empty red arc); the triangles of t_{0,infty} incident to v are Delta_s and the Delta_j, s<j<=tau, with u_{j-1}=v or u_j=v, where tau is the first time after s with L(tau)=L(s)-1; u_t=v exactly when L(t)=L(s) for t in [s,tau); hence the number of triangles at v is at most 2V+2, V=#{t in [s,tau): L(t)=L(s)}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:fui-mullin-triangulation, lem:2.20
ROUTES: -
ROUTE_FOR: -
EDGE: def:fui-mullin-triangulation | review/source-audit/S5.md#S5-P4@L119-L119 | red vertex creation/removal in the one-sided Mullin procedure (red vertex popped or left through the yellow arc at time tau)
EDGE: lem:2.20 | review/source-audit/S5.md#S5-P4@L119-L119 | u_t is the red endpoint of lambda_t, times when x_{-k} is the red endpoint are the running-minimum times of L
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-9 route (degree bound in t_{0,n} instead of [GHS20, Lemma 3.4]); not in the source paper, proposed in S5-P4. Source locator is the audit note (NOT a paper locator).

NODE: prop:7.1#auto9-geometric
KIND: step
TITLE: V is geometric with parameter 1/4: P[V>=k]<=(3/4)^k
STATEMENT_SOURCE: review/source-audit/S5.md#S5-P4@L119-L119
PROOF_SOURCE: review/source-audit/S5.md#S5-P4@L119-L119
CONTRACT_ID: G.prop-7.1-auto9-geometric
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: k in N
SOURCE_CONCLUSION: by the Markov property of the simple walk at the deterministic time s (the event 'v is created at s' depends on the walk up to s only): at each time at the level the next step is lazy (N/S, prob 1/2), up (prob 1/4: excursion above the level returns a.s.) or down (prob 1/4, exit); hence P[V>=k]<=(3/4)^k
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:strong-markov-walk, def:walkLaw, prop:7.1#auto9-creation-decomposition
ROUTES: -
ROUTE_FOR: -
EDGE: ext:strong-markov-walk | review/source-audit/S5.md#S5-P4@L119-L119 | Markov property of the simple random walk (here only at deterministic times)
EDGE: def:walkLaw | review/source-audit/S5.md#S5-P4@L119-L119 | law of the walk steps (i.i.d. uniform on the four steps)
EDGE: prop:7.1#auto9-creation-decomposition | review/source-audit/S5.md#S5-P4@L119-L119 | V as the number of visits to the creation level before the exit time tau
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-9 route; recurrence of 1-D simple random walk used for 'excursion above the level returns a.s.' (not separately a node). Empirical tail ratio 0.80<sqrt(3/4) (S5 B.9).

NODE: prop:7.1#auto9-union
KIND: step
TITLE: Union bound over creation times s in [0,n]: P[D_n>2k+2]<=(n+1)(3/4)^k, choose k=C log n
STATEMENT_SOURCE: review/source-audit/S5.md#S5-P4@L119-L119
PROOF_SOURCE: review/source-audit/S5.md#S5-P4@L119-L119
CONTRACT_ID: G.prop-7.1-auto9-union
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: p>=0; n in Z+
SOURCE_CONCLUSION: for each p>=0 there is C=C(p) with P[some red vertex of t_{0,n} lies on more than C log n triangles of t_{0,infty}]<=(n+1)(3/4)^{(C log n-2)/2} = O_n(n^{-p})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:7.1#auto9-geometric, prop:7.1#auto9-creation-decomposition
ROUTES: -
ROUTE_FOR: -
EDGE: prop:7.1#auto9-geometric | review/source-audit/S5.md#S5-P4@L119-L119 | tail bound for each creation time
EDGE: prop:7.1#auto9-creation-decomposition | review/source-audit/S5.md#S5-P4@L119-L119 | triangle count of a vertex in terms of V
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-9 route; witness choice C=C(p) (constant before n): k=(C log n-2)/2 and C large so that (n+1)(3/4)^k=O(n^{-p}). The count 2V+2 of prop:7.1#auto9-creation-decomposition is for triangles of t_{0,infty}, so this is the source event (7.2), not a weaker t_{0,n}-degree event.

NODE: prop:7.1#route-ghs20
KIND: route
TITLE: Degree bound via [GHS20, Lemma 3.4] (source route)
STATEMENT_SOURCE: source/paper.txt#prop7.1-proof@L4290-L4292
PROOF_SOURCE: source/paper.txt#prop7.1-proof@L4290-L4305
CONTRACT_ID: G.prop-7.1-route-ghs20
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: p>=0
SOURCE_CONCLUSION: for every p>=0 there is C=C(p) with P[E^n]=1-O_n(n^{-p}), E^n={every red vertex in t_{0,n} has degree at most C log n in t_{0,infty}} (7.2)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:ghs20-degree, prop:7.1#ghs20-transfer
ROUTES: -
ROUTE_FOR: prop:7.1#degree-bound
EDGE: ext:ghs20-degree | source/paper.txt#prop7.1-proof@L4290-L4291 | the cited result
EDGE: prop:7.1#ghs20-transfer | source/paper.txt#prop7.1-fn7@L4295-L4305 | footnote 7: dictionary between GHS20 and the one-sided setting
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source's route. The unproved bridge (footnote 7) is recorded at prop:7.1#ghs20-transfer.

NODE: prop:7.1#route-auto9
KIND: route
TITLE: Degree bound via the in-project geometric-tail argument (AUTO-9)
STATEMENT_SOURCE: review/source-audit/S5.md#S5-P4@L119-L119
PROOF_SOURCE: review/source-audit/S5.md#S5-P4@L119-L119
CONTRACT_ID: G.prop-7.1-route-auto9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: p>=0
SOURCE_CONCLUSION: for every p>=0 there is C=C(p) with P[every red vertex in t_{0,n} lies on at most C log n triangles of t_{0,infty}] = 1-O_n(n^{-p}), i.e. the event E^n of (7.2) (the decomposition counts Delta_s and Delta_j, s<j<=tau, with tau the exit time not truncated at n, so the full t_{0,infty} degree is bounded)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:7.1#auto9-union, prop:7.1#auto9-geometric, prop:7.1#auto9-creation-decomposition
ROUTES: -
ROUTE_FOR: prop:7.1#degree-bound
EDGE: prop:7.1#auto9-union | review/source-audit/S5.md#S5-P4@L119-L119 | final probability bound
EDGE: prop:7.1#auto9-geometric | review/source-audit/S5.md#S5-P4@L119-L119 | tail of the per-vertex degree
EDGE: prop:7.1#auto9-creation-decomposition | review/source-audit/S5.md#S5-P4@L119-L119 | degree = 2V+2 count
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adopted re-route AUTO-9: avoids [GHS20, Lemma 3.4], [Che17, Lemma 6] and the bi-infinite Mullin procedure; same conclusion as prop:7.1#route-ghs20 and as prop:7.1#degree-bound.

NODE: prop:7.1#degree-bound
KIND: step
TITLE: Event E^n of (7.2) has probability 1-O_n(n^{-p})
STATEMENT_SOURCE: source/paper.txt#prop7.1-proof@L4286-L4292
PROOF_SOURCE: source/paper.txt#prop7.1-proof@L4290-L4305
CONTRACT_ID: G.prop-7.1-degree-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: p>=0; n in Z+
SOURCE_CONCLUSION: for every p>=0 there is C=C(p) such that P[E^n]=1-O_n(n^{-p}) where E^n={every red vertex in t_{0,n} has degree at most C log n in t_{0,infty}} (7.2)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: prop:7.1#route-ghs20, prop:7.1#route-auto9
ROUTE_FOR: -
EDGE: prop:7.1#route-ghs20 | source/paper.txt#prop7.1-proof@L4290-L4291 | source route via [GHS20, Lemma 3.4]
EDGE: prop:7.1#route-auto9 | review/source-audit/S5.md#S5-P4@L119-L119 | in-project route (AUTO-9)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Alternatives: route-ghs20 or route-auto9 (one suffices). 'Degree' = number of incident triangles (red or blue, in t_{0,infty}); see the S5 (B.9) dictionary degree<->triangles (<=2 deg_M).

NODE: prop:7.1#geodesic-time-pairs
KIND: step
TITLE: Directed geodesic P from u_0 to u_n in m_{0,n}, its time pairs satisfy (7.3)
STATEMENT_SOURCE: source/paper.txt#prop7.1-proof@L4293-L4328
PROOF_SOURCE: source/paper.txt#prop7.1-proof@L4293-L4328
CONTRACT_ID: G.prop-7.1-geodesic-time-pairs
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: n in Z+; k=SDP_{m_{0,n}}(u_0,u_n)
SOURCE_CONCLUSION: a directed geodesic P from u_0 to u_n exists (the clockwise boundary arc is a directed path), has length k, and with e(a_j,b_j) the j-th edge, b_0=0, a_{k+1}=n: 0=b_0<=a_1<b_1<=a_2<b_2<=...<=a_k<b_k<=a_{k+1}=n (7.3)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.13, def:time-pair, def:boundary-sets, lem:2.12
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.13 | source/paper.txt#prop7.1-proof@L4324-L4328 | applied to the directed simple path P (u_0 in V(m), u_n in V-bar(m))
EDGE: def:time-pair | source/paper.txt#prop7.1-proof@L4293-L4323 | time pair (a_j,b_j) of the j-th edge of P
EDGE: def:boundary-sets | source/paper.txt#prop7.1-proof@L4293-L4294 | vertex sets V(m), V-bar(m)
EDGE: lem:2.12 | source/paper.txt#prop7.1-proof@L4319-L4322 | the boundary arc from u_0 to u_n is a directed path, so geodesics exist
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Existence of a geodesic: S5 B.5. 'always simple' geodesic. Uses the window rule AUTO-4 for time pairs. If k=0 then u_0=u_n (empty product).

NODE: prop:7.1#neighbouring-triangles
KIND: step
TITLE: Consecutive triangles Delta_{N_l}, Delta_{N_{l+1}} incident to a red vertex are neighbouring in t*_{0,infty}
STATEMENT_SOURCE: source/paper.txt#prop7.1-resultA@L4343-L4361
PROOF_SOURCE: source/paper.txt#prop7.1-resultA@L4343-L4361
CONTRACT_ID: G.prop-7.1-neighbouring-triangles
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: red vertex u of t_{0,infty}; N_1<...<N_m increasing indices of the triangles at u
SOURCE_CONCLUSION: for each 1<=l<m, Delta_{N_l} and Delta_{N_{l+1}} share an edge of t_{0,infty}; hence there is a directed edge of E*_{0,infty} from N_l* to N_{l+1}*
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:fui-mullin-triangulation, def:fui-discrete-mated-map
ROUTES: -
ROUTE_FOR: -
EDGE: def:fui-mullin-triangulation | source/paper.txt#prop7.1-resultA@L4347-L4358 | case analysis on the Mullin steps: Z(N_l)-Z(N_l-1)=(1,0) or (-1,0)
EDGE: def:fui-discrete-mated-map | source/paper.txt#prop7.1-resultA@L4359-L4361 | neighbouring triangles correspond to a dual edge, oriented forward
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cases: N_{l+1}=N_l+1 (green edge); else Delta_{N_l} red triangle, step (1,0) with Delta_{N_{l+1}} the (-1,0) step sharing a red edge, or step (-1,0) impossible (u buried). Re-derived in S5 B.5.3.

NODE: prop:7.1#result-A
KIND: step
TITLE: Result A: u_{b_j}=u_{a_{j+1}} and, on E^n, a directed path b_j*->a_{j+1}* in t*_{0,n} of length at most C log n (also 1*->a_1* if a_1>0)
STATEMENT_SOURCE: source/paper.txt#prop7.1-resultA@L4332-L4371
PROOF_SOURCE: source/paper.txt#prop7.1-resultA@L4343-L4371
CONTRACT_ID: G.prop-7.1-result-A
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: n in Z+; 0<=j<=k; E^n holds
SOURCE_CONCLUSION: u_{b_j}=u_{a_{j+1}} for 0<=j<=k; on E^n, for 1<=j<=k there is a directed path in (t*_{0,n},E*_{0,n}) from b_j* to a*_{j+1} of length at most C log n; for j=0 with a_1>0 there is a directed path from 1* to a_1* of length at most C log n
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:7.1#neighbouring-triangles, prop:7.1#degree-bound, prop:7.1#geodesic-time-pairs, def:time-pair
ROUTES: -
ROUTE_FOR: -
EDGE: prop:7.1#neighbouring-triangles | source/paper.txt#prop7.1-resultA@L4359-L4361 | consecutive triangles at u_{b_j} are linked by directed dual edges
EDGE: prop:7.1#degree-bound | source/paper.txt#prop7.1-resultA@L4345-L4345 | m(j)<=C log n by the definition of E^n
EDGE: prop:7.1#geodesic-time-pairs | source/paper.txt#prop7.1-resultA@L4361-L4364 | b_j<=a_{j+1} from (7.3)
EDGE: def:time-pair | source/paper.txt#prop7.1-resultA@L4343-L4345 | the j-th edge points from u_{a_j} to u_{b_j} and the (j+1)-st from u_{a_{j+1}}: head of one = tail of the next, so u_{b_j}=u_{a_{j+1}}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Typo S5-T1: the printed 'u_{b_j}=u_{a_j+1}' (Result A, and the paragraph after) must read u_{b_j}=u_{a_{j+1}}; read as corrected. The indices Delta_{N_l} used satisfy N_l in [b_j,a_{j+1}] subset [1,n], so t_{0,n}-degrees suffice (S5 B.5.3).

NODE: prop:7.1#result-B
KIND: step
TITLE: Result B: e(a_j,b_j) points from u_{a_j} to u_{b_j}; a directed edge a_j*->b_j* of E*_{0,n} if a_j>0, and a_j=0 forces j=1,b_1=1
STATEMENT_SOURCE: source/paper.txt#prop7.1-resultB@L4372-L4380
PROOF_SOURCE: source/paper.txt#prop7.1-resultB@L4372-L4380
CONTRACT_ID: G.prop-7.1-result-B
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: n in Z+; 1<=j<=k
SOURCE_CONCLUSION: e(a_j,b_j) points from u_{a_j} to u_{b_j}; if a_j>0 there is a directed edge in (t*_{0,n},E*_{0,n}) from a_j* to b_j*; if a_j=0 then j=1 and b_1=1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:time-pair, prop:7.1#geodesic-time-pairs, def:fui-discrete-mated-map
ROUTES: -
ROUTE_FOR: -
EDGE: def:time-pair | source/paper.txt#prop7.1-resultB@L4372-L4376 | red dart has time pair (b-1,b); black dart (a,b) crosses the unique blue edge shared by Delta_a, Delta_b
EDGE: prop:7.1#geodesic-time-pairs | source/paper.txt#prop7.1-resultB@L4380-L4380 | 0<a_j<=b_j<=n from (7.3)
EDGE: def:fui-discrete-mated-map | source/paper.txt#prop7.1-resultB@L4377-L4380 | neighbouring triangles give a directed dual edge in E*_{0,infty}, lying in E*_{0,n} since a_j,b_j in [1,n]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Case split red/black (S5 B.5.4 verified).

NODE: prop:7.1#constant-choice
KIND: step
TITLE: Constant choice c_7=2C and n>=10
STATEMENT_SOURCE: source/paper.txt#prop7.1-concl@L4386-L4388
PROOF_SOURCE: source/paper.txt#prop7.1-concl@L4386-L4388
CONTRACT_ID: G.prop-7.1-constant-choice
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: p>=0
SOURCE_CONCLUSION: given C=C(p) from prop:7.1#degree-bound, take c_7=2C; the bound C log n (k+1)+k<=2C log n (k+1) holds for n>=10 (C log n>=1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:7.1#degree-bound
ROUTES: -
ROUTE_FOR: -
EDGE: prop:7.1#degree-bound | source/paper.txt#prop7.1-concl@L4386-L4388 | C=C(p) from the degree bound; c_7=2C
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter/witness choice (constant before n). S5 D: c log n>=1 for n>=2 after enlarging c; finite n absorbed in the O_n.

NODE: prop:7.1#second-inequality
KIND: step
TITLE: Second inequality of (7.1) on E^n: SDP_{t*_{0,n}}(1*,n*) <= c_7 log n (SDP_{m_{0,n}}(u_0,u_n)+1)
STATEMENT_SOURCE: source/paper.txt#prop7.1-concl@L4381-L4388
PROOF_SOURCE: source/paper.txt#prop7.1-concl@L4381-L4388
CONTRACT_ID: G.prop-7.1-second-inequality
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: p>=0; n>=10; E^n holds
SOURCE_CONCLUSION: on E^n there is a directed path in (t*_{0,n},E*_{0,n}) that visits b_j*,a*_{j+1} (1<=j<=k) in the order of (7.3), starts at 1*, ends at n*, and has length at most C log n (k+1)+k; hence SDP_{t*_{0,n}}(1*,n*)<=c_7 log n (SDP_{m_{0,n}}(u_0,u_n)+1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:7.1#result-A, prop:7.1#result-B, prop:7.1#geodesic-time-pairs, prop:7.1#constant-choice
ROUTES: -
ROUTE_FOR: -
EDGE: prop:7.1#result-A | source/paper.txt#prop7.1-concl@L4381-L4386 | links b_j* to a_{j+1}* (and 1* to a_1*)
EDGE: prop:7.1#result-B | source/paper.txt#prop7.1-concl@L4381-L4386 | links a_j* to b_j* (alternating with Result A)
EDGE: prop:7.1#geodesic-time-pairs | source/paper.txt#prop7.1-concl@L4385-L4387 | order (7.3) of the visited vertices; k=SDP
EDGE: prop:7.1#constant-choice | source/paper.txt#prop7.1-concl@L4387-L4388 | c_7=2C, n>=10
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Case a_1=0 (then b_1=1 by Result B; start with Result A for j=1) versus a_1>0 (Result A for j=0). Deterministic bound sdp_DM<= (D-1)(k+1)+k verified exhaustively n<=6 (S5 B.5.4). Figure 27 content is in the text.

NODE: prop:7.1
KIND: theorem
TITLE: Proposition 7.1: comparison of directed distances in m_{0,n} and t*_{0,n}
STATEMENT_SOURCE: source/paper.txt#prop7.1@L4242-L4260
PROOF_SOURCE: source/paper.txt#prop7.1-proof@L4260-L4388
CONTRACT_ID: paper.prop_7_1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: for every p>=0 there exists c_7=c_7(p), as n->infty
SOURCE_CONCLUSION: with probability 1-O_n(n^{-p}): SDP_{t*_{0,n}}(i*,j*)>=SDP_{m_{0,n}}(u_i,u_j) for all 1<=i<j<=n, and SDP_{t*_{0,n}}(1*,n*)<=c_7 log n (SDP_{m_{0,n}}(u_0,u_n)+1) (7.1)
CONSTANT_SCOPE: c_7 depends only on p and precedes n
FROZEN_FILE: DirectedUST/Frozen/Anchors/Prop_7_1.lean
FROZEN_DECL: DirectedUST.prop_7_1
FROZEN_ANCHOR_ID: thm.prop_7_1.v1
FROZEN_ABI_SHA256: f3e7ef429345e155abe2ef491b9c3de1a44bc26f5167d42d4433b6699cca02a9
DEPS: prop:7.1#first-inequality, prop:7.1#second-inequality, prop:7.1#degree-bound, def:fui-discrete-mated-map, eq:7.6, def:MullinVertex, def:sdpE, def:walkLaw
ROUTES: -
ROUTE_FOR: -
EDGE: prop:7.1#first-inequality | source/paper.txt#prop7.1-proof@L4260-L4285 | first inequality, almost surely
EDGE: prop:7.1#second-inequality | source/paper.txt#prop7.1-proof@L4286-L4388 | second inequality on E^n
EDGE: prop:7.1#degree-bound | source/paper.txt#prop7.1-proof@L4286-L4292 | P[E^n]=1-O_n(n^{-p})
EDGE: def:fui-discrete-mated-map | source/paper.txt#prop7.1@L4219-L4234 | the directed induced discrete mated map t*_{0,n}
EDGE: def:MullinVertex | source/paper.txt#prop7.1@L4235-L4237 | u_i: red vertices of t_{0,n} and m_{0,n}
EDGE: def:sdpE | source/paper.txt#prop7.1@L4242-L4248 | SDP in the directed maps
EDGE: eq:7.6 | source/paper.txt#prop7.1@L4242-L4248 | identification of the dual-map edges used in the proof with the walk-defined adjacency (7.6) of the frozen DM_{0,n} on MatedVertex (S5-Q5)
EDGE: def:walkLaw | source/paper.txt#prop7.1@L4242-L4244 | the probability is the law of the one-sided walk Z
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. Constants c_7 depends on p (constant scope: c_7 before n). Exceptional event: P[not(first and second)]<=P[not E^n]. Two routes for the degree bound: route-ghs20 (source, ext:ghs20-degree) and route-auto9 (AUTO-9), both under prop:7.1#degree-bound. Proof: 'similar to [GHS20, Section 3.1.3]' (attribution only, not a node).

NODE: def:IsCouplingSeq
KIND: definition
TITLE: A sequence of couplings of Z|[0,n], Z~|[0,n], B|[0,n]
STATEMENT_SOURCE: source/paper.txt#prop7.2@L4506-L4509
PROOF_SOURCE: -
CONTRACT_ID: paper.IsCouplingSeq
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z+; Z a simple random walk on Z^2, Z~ a pair of independent simple random walks on Z, B=(L,R) a planar Brownian motion
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: for every n a probability space carrying Z|[0,n] (law of the simple random walk on Z^2), Z~|[0,n] (pair of independent simple random walks on Z) and B|[0,n]=(L,R) (standard planar Brownian motion on [0,n]), jointly coupled
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Probability/IsCouplingSeq.lean
FROZEN_DECL: DirectedUST.IsCouplingSeq
FROZEN_ANCHOR_ID: def.IsCouplingSeq.v1
FROZEN_ABI_SHA256: 86392e02960bc99334c687a187e224b863e49cb5b8fb0b90381c17e0ae1a13aa
DEPS: def:uniformWalk, def:Step
ROUTES: -
ROUTE_FOR: -
EDGE: def:uniformWalk | source/paper.txt#prop7.2@L4506-L4508 | law of Z on [0,n]
EDGE: def:Step | source/paper.txt#prop7.2@L4506-L4508 | the steps of Z
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (frozen file also uses IsBrownianRealOn, UniformSignPair, which are not graph anchors). The frozen structure requires L,R independent Brownian paths on [0,n]; the source couples only B|[0,n] (S5-Q3). Law of the coupling is not required to be a product.

NODE: def:KMTMoment
KIND: definition
TITLE: Exponential-moment property (7.9) of a coupling sequence
STATEMENT_SOURCE: source/paper.txt#eq7.9@L4537-L4543
PROOF_SOURCE: -
CONTRACT_ID: paper.KMTMoment
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z+; couplings of Z|[0,n], Z~|[0,n], B|[0,n]
SOURCE_QUANTIFIERS: exists b_0,b_1 (positive), n large
SOURCE_CONCLUSION: E_n[exp(b_0 max_{j in [0,n]} abs(sqrt2 Z(j)-B(j)))] and E_n[exp(b_0 max_{j in [0,n]} abs(Z~(j)-B(j)))], viewed as functions of n, are both O_n(n^{b_1})
CONSTANT_SCOPE: b_0,b_1>0 depend only on the laws of the increments of sqrt2 Z and Z~; precede n
FROZEN_FILE: DirectedUST/Frozen/Probability/KMTMoment.lean
FROZEN_DECL: DirectedUST.KMTMoment
FROZEN_ANCHOR_ID: def.KMTMoment.v1
FROZEN_ABI_SHA256: 756e573ea1f1fa020c8afbf416bd0b044fc3279b09100345c316282123da3a56
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. In the source (7.9) is a pair of displayed expectations; the frozen declaration packages them as KMTMoment P Z S L R b0 b1 (hypothesis of Lemma 7.3, produced by prop:7.2#kmt-application). Euclidean norm. Constants b0,b1 depend only on the laws of the increments.

NODE: def:Cond3
KIND: definition
TITLE: Condition (3) of the event E^n for one coordinate: ((7.12), (7.13))
STATEMENT_SOURCE: source/paper.txt#eq7.12@L4561-L4573
PROOF_SOURCE: -
CONTRACT_ID: paper.Cond3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z+; b a path on [0,n]; c>0
SOURCE_QUANTIFIERS: 0<=i1<i2<=n
SOURCE_CONCLUSION: for all integers 0<=i1<i2<=n with inf_{t in [i1,i2]}(b(t)-b(i1))>=-6c log n and abs(b(i2)-b(i1))<=6c log n, the number of integers j in [i1,i2] (with cell [j-1,j] inside [0,n], i.e. j>=1: AUTO-10) with inf_{t in [j-1,j]}(b(t)-b(i1))<=7c log n is at most c^3 (log n)^3
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Brownian/Cond3.lean
FROZEN_DECL: DirectedUST.Cond3
FROZEN_ANCHOR_ID: def.Cond3.v1
FROZEN_ABI_SHA256: dbe68e3194990f645f979bb488a1e337d66ca691f0c83a0ef0bc576f2720eca1
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor (statement (7.12)-(7.13)). AUTO-10 reading: cells [j-1,j] counted only inside [0,n]. The transcript drops the absolute value bars in (7.12); the TeX (Universality.tex, eq:Brownian motion close) and GHS20 (eqn-sg-map-hyp) have abs(L(i2)-L(i1))<=6C0 log n, as in the frozen anchor. Applies to L and to R.

NODE: def:GoodEvent
KIND: definition
TITLE: The good event E^n(c): conditions (1)-(3) of (7.10)-(7.13)
STATEMENT_SOURCE: source/paper.txt#eq7.10@L4545-L4573
PROOF_SOURCE: -
CONTRACT_ID: paper.GoodEvent
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z+; c>0; Z|[0,n], Z~|[0,n], B|[0,n]
SOURCE_QUANTIFIERS: n, c
SOURCE_CONCLUSION: E^n=E^n(c) holds iff (1) max_{j in [0,n]} abs(sqrt2 Z(j)-B(j))<=(c/10) log n and max_{j in [0,n]} abs(Z~(j)-B(j))<=(c/10) log n; (2) sup_{s,t in [i-1,i]} abs(B(s)-B(t))<=log n for each i in [1,n]; (3) Cond3 for L and for R
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Probability/GoodEvent.lean
FROZEN_DECL: DirectedUST.GoodEvent
FROZEN_ANCHOR_ID: def.GoodEvent.v1
FROZEN_ABI_SHA256: 59cfb087068afddc04d4acd60c818872d92631e255f899fa9a97eb4a7bb33b70
DEPS: def:Cond3
ROUTES: -
ROUTE_FOR: -
EDGE: def:Cond3 | source/paper.txt#eq7.12@L4561-L4573 | condition (3) for each coordinate
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. Euclidean norms. (7.10)-(7.11) are conditions (1),(2); (7.12)-(7.13) condition (3). Same event as GHS20 E^n(C0,C1,C2) with constants changed and [-n,n] replaced by [0,n]; item (iv) (multiplicity) dropped (not used here, S5 B.7).

NODE: prop:7.2#kmt-application
KIND: application
TITLE: Application of the strong coupling [Zai98, Thm 1.3] to sqrt2 Z and Z~ (7.9)
STATEMENT_SOURCE: source/paper.txt#prop7.2-proof@L4528-L4543
PROOF_SOURCE: source/paper.txt#prop7.2-proof@L4528-L4543
CONTRACT_ID: G.prop-7.2-kmt-application
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: sqrt2 Z and Z~ have i.i.d. increments of mean zero, identity covariance matrix and finite exponential moment (the increments are bounded: sqrt2 Z has steps (+-sqrt2,0),(0,+-sqrt2), Z~ has steps (+-1,+-1))
SOURCE_QUANTIFIERS: exists b0,b1>0 (depending only on the laws) and for every n a coupling with B
SOURCE_CONCLUSION: there are positive constants b_0,b_1 depending only on the laws of sqrt2 Z and Z~ such that, for every n, there is a coupling of sqrt2 Z|[0,n] with a planar Brownian motion B|[0,n] and a coupling of Z~|[0,n] with a planar Brownian motion B|[0,n] satisfying (7.9)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:kmt, def:uniformWalk
ROUTES: -
ROUTE_FOR: -
EDGE: ext:kmt | source/paper.txt#prop7.2-proof@L4529-L4531 | multi-dimensional strong coupling theorem [Zai98, Thm 1.3] (higher-dimensional [KMT76])
EDGE: def:uniformWalk | source/paper.txt#prop7.2-proof@L4528-L4529 | Z simple random walk: i.i.d. steps uniform on the four steps
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Premises of ext:kmt discharged in one clause in the source ('Clearly sqrt2 Z and Z~ both have i.i.d. increments of mean zero and identity covariance matrix'); the exponential-moment premise is unstated in the source and holds because the steps are bounded (read, not a SOURCE_GAP). R2 (Lean status only, AUTO-11): S5-Q4 shows one 1-D KMT for +-1 walks suffices: (A,D)=(L+R,L-R) is a rotation of sqrt2 Z with A,D independent simple +-1 walks, Z~ is two independent 1-D walks, B=Rot^{-1}(beta1,beta2); the topology keeps the paper's multidimensional leaf ext:kmt.

NODE: prop:7.2#coupling-glue
KIND: step
TITLE: Joint coupling of Z|[0,n], Z~|[0,n], B|[0,n] with continuous B on [0,n] and independent coordinates
STATEMENT_SOURCE: source/paper.txt#prop7.2-proof@L4536-L4544
PROOF_SOURCE: source/paper.txt#prop7.2-proof@L4536-L4544
CONTRACT_ID: G.prop-7.2-coupling-glue
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: the two couplings of prop:7.2#kmt-application share the same law of B
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: there is a probability space (Omega_n,P_n) carrying Z|[0,n], Z~|[0,n] and a planar Brownian motion B|[0,n] (independent coordinates, continuous paths) such that both exponential-moment bounds (7.9) hold simultaneously, i.e. a coupling sequence satisfying IsCouplingSeq and KMTMoment
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:7.2#kmt-application, def:IsCouplingSeq
ROUTES: -
ROUTE_FOR: -
EDGE: prop:7.2#kmt-application | source/paper.txt#prop7.2-proof@L4536-L4538 | the two pairwise couplings with B
EDGE: def:IsCouplingSeq | source/paper.txt#prop7.2-proof@L4537-L4538 | the structure satisfied by the glued coupling
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S5 B.6 (coupling (7.9)): the source says 'one can construct a sequence of couplings ... of Z|[0,n], Z~|[0,n], B|[0,n]' from two pairwise KMT couplings with the same B; the gluing over the common B (conditionally independent given B, e.g. by regular conditional distributions) and the extension of B between integer times (Brownian bridges given the integer values, or a continuous-time KMT version) are not discussed. Only a per-n coupling is needed, and it does not depend on p.

NODE: prop:7.2#coupling-existence
KIND: step
TITLE: Existence of the coupling sequence with (7.9) (first part of Prop 7.2)
STATEMENT_SOURCE: source/paper.txt#prop7.2-proof@L4528-L4544
PROOF_SOURCE: source/paper.txt#prop7.2-proof@L4528-L4544
CONTRACT_ID: G.prop-7.2-coupling-existence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: exists couplings labelled by n in Z+
SOURCE_CONCLUSION: there is a sequence of couplings of Z|[0,n], Z~|[0,n], B|[0,n], with IsCouplingSeq and KMTMoment for some b_0,b_1>0 depending only on the laws
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:7.2#coupling-glue, def:KMTMoment
ROUTES: -
ROUTE_FOR: -
EDGE: prop:7.2#coupling-glue | source/paper.txt#prop7.2-proof@L4536-L4544 | the glued coupling
EDGE: def:KMTMoment | source/paper.txt#prop7.2-proof@L4538-L4543 | the moment bound (7.9)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The coupling does not depend on p; only the constant c_8 does (S5 A).

NODE: prop:7.2#path-substitution
KIND: step
TITLE: Edgewise path bounds imply the SDP inequalities (concatenation along a geodesic)
STATEMENT_SOURCE: source/paper.txt#prop7.2-proof@L4584-L4593
PROOF_SOURCE: source/paper.txt#prop7.2-proof@L4584-L4593
CONTRACT_ID: G.prop-7.2-path-substitution
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map); E^n holds
SOURCE_QUANTIFIERS: n>=2; two directed maps H1,H2 on vertex set [1,n] with orientation i->j, i<j
SOURCE_CONCLUSION: if for every directed edge i1->i2 of H1 there is a directed path in H2 from i1 to i2 of length at most m inside [i1,i2] subset [1,n], then SDP_{H2}(i,j)<=m SDP_{H1}(i,j) for all 1<=i<j<=n; the case i2=i1+1 is trivial because both maps contain the directed edge from i to i+1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:sdpE
ROUTES: -
ROUTE_FOR: -
EDGE: def:sdpE | source/paper.txt#prop7.2-proof@L4590-L4593 | SDP as infimum of directed path lengths
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Implicit in 'This will suffice to give the first lower bound in (7.8)' (L4591-4592), used for all four steps. Paths stay in [i1,i2] subset [1,n] hence are paths of the induced maps (S5 B.6).

NODE: prop:7.2#1-band
KIND: step
TITLE: Step (1): arc condition (7.14), band estimates (7.16)-(7.17) on E^n
STATEMENT_SOURCE: source/paper.txt#prop7.2-proof1@L4600-L4623
PROOF_SOURCE: source/paper.txt#prop7.2-proof1@L4600-L4623
CONTRACT_ID: G.prop-7.2-1-band
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map); E^n(C0) holds (conditions (1),(2)); n>=2
SOURCE_QUANTIFIERS: 1<=i1<i2-1, i2<=n; directed edge i1->i2 of MS~_{0,n}
SOURCE_CONCLUSION: if there is a directed edge in MS~_{0,n} from i1 to i2, then (WLOG for L) L(i1-1)=L(i2)<min_{k in [i1,i2-1]}L(k) (7.14); with VL as in (7.15), VL contains i1 and i2; inf_{t in [i1,i2]}(L(t)-L(i1))>=-3C0 log n and L(i2)-L(i1)<=3C0 log n (7.16); VL is contained in {k in [i1,i2]: L(k)-L(i1)<=7C0 log n} (7.17)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:7.7, def:GoodEvent
ROUTES: -
ROUTE_FOR: -
EDGE: eq:7.7 | source/paper.txt#prop7.2-proof1@L4601-L4607 | edge of MS~ means (7.14) for L or R
EDGE: def:GoodEvent | source/paper.txt#prop7.2-proof1@L4613-L4623 | conditions (1) and (2) of E^n (triangle inequality)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Notation (transcript loses tildes/hats): (7.14) concerns the first coordinate L~ of the walk Z~ (edges of MS~ via (7.7)); VL in (7.15) uses the walk coordinate of Z rescaled by sqrt2; (7.16),(7.17) and conditions (1)-(3) of E^n concern the Brownian coordinate B^L (called L in (7.10)-(7.13)). S5 B.6: (7.16) uses L~(i1)=L~(i1-1)+1, L~(k)>=L~(i1) on [i1,i2-1], L~(i2)=L~(i1)-1, E^n(1),(2) and C0>=1; (7.17) uses cell oscillation plus coupling error; step (1) for L; R symmetric.

NODE: prop:7.2#1-VL-cardinality
KIND: step
TITLE: Step (1): cardinality of VL at most C0^3 (log n)^3 by condition (3)
STATEMENT_SOURCE: source/paper.txt#prop7.2-proof1@L4609-L4626
PROOF_SOURCE: source/paper.txt#prop7.2-proof1@L4609-L4626
CONTRACT_ID: G.prop-7.2-1-VL-cardinality
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map); E^n(C0) holds
SOURCE_QUANTIFIERS: as prop:7.2#1-band
SOURCE_CONCLUSION: VL=(7.15) satisfies card(VL)<=C0^3 (log n)^3 since (7.16) gives the hypothesis (7.12) of condition (3) (the stronger -3C0 bound implies the -6C0 bound) and (7.17) places VL inside the set counted in (7.13)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:7.2#1-band, def:Cond3
ROUTES: -
ROUTE_FOR: -
EDGE: prop:7.2#1-band | source/paper.txt#prop7.2-proof1@L4625-L4626 | (7.16) and (7.17)
EDGE: def:Cond3 | source/paper.txt#prop7.2-proof1@L4625-L4626 | condition (3), (7.13)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-10: condition (3) counts cells inside [0,n]; here i1>=1 so no cell leaves [0,n].

NODE: prop:7.2#1-consecutive
KIND: step
TITLE: Step (1): consecutive elements k1<k2 of VL are joined by a directed edge of t*_{0,n} ((7.18) and (7.6))
STATEMENT_SOURCE: source/paper.txt#prop7.2-proof1@L4626-L4635
PROOF_SOURCE: source/paper.txt#prop7.2-proof1@L4626-L4635
CONTRACT_ID: G.prop-7.2-1-consecutive
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map); E^n(C0) holds
SOURCE_QUANTIFIERS: k1<k2 consecutive in VL
SOURCE_CONCLUSION: if k1<k2 are consecutive numbers in VL then 1<=i1<=k1<k2<=i2<=n and either k1=k2-1 or (7.18) holds; in both cases there is a directed edge in (t*_{0,n},E*_{0,n}) from k1* to k2*
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:7.6, prop:7.2#1-band
ROUTES: -
ROUTE_FOR: -
EDGE: eq:7.6 | source/paper.txt#prop7.2-proof1@L4635-L4635 | edge criterion of the discrete mated map (7.6)
EDGE: prop:7.2#1-band | source/paper.txt#prop7.2-proof1@L4626-L4632 | definition (7.15) and ordering of VL, i1,i2 in VL, VL subset [i1,i2]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S5-T3(iii): (7.17)/(7.18) as printed give only inequalities for consecutive points of VL, but (7.6) needs the EQUALITY L(k1-1)=L(k2). It holds by the lattice remark (S5 B.6): with h=sqrt2 L(i1)+3C0 log n, all cells strictly between have both endpoints above h, so L(k1-1)<=h<L(k1), L(k2-1)>h>=L(k2); each is a +-1 step on the lattice sqrt2 Z so L(k1-1) and L(k2) are the unique lattice point in (h-sqrt2,h]; hence equal, and min_{[k1,k2-1]}>h>=that value.

NODE: prop:7.2#step1-ms-to-dm
KIND: step
TITLE: Step (1): bound SDP_{t*_{0,n}} above in terms of SDP_{MS~_{0,n}} (first lower bound in (7.8))
STATEMENT_SOURCE: source/paper.txt#prop7.2-proof1@L4584-L4638
PROOF_SOURCE: source/paper.txt#prop7.2-proof1@L4584-L4638
CONTRACT_ID: G.prop-7.2-step1-ms-to-dm
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map); E^n(C0) holds
SOURCE_QUANTIFIERS: 1<=i1<i2<=n
SOURCE_CONCLUSION: for every directed edge of (MS~_{0,n},E~MS_{0,n}) from i1 to i2 there is a directed path in (t*_{0,n},E*_{0,n}) from i1* to i2* of length at most C0^3 (log n)^3; hence SDP_{t*_{0,n}}(i*,j*)<=C0^3 (log n)^3 SDP_{MS~_{0,n}}(i,j) for 1<=i<j<=n
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:7.2#1-band, prop:7.2#1-VL-cardinality, prop:7.2#1-consecutive, prop:7.2#path-substitution, def:infinite-meandric-system
ROUTES: -
ROUTE_FOR: -
EDGE: prop:7.2#1-band | source/paper.txt#prop7.2-proof1@L4600-L4623 | geometry of the arc
EDGE: prop:7.2#1-VL-cardinality | source/paper.txt#prop7.2-proof1@L4625-L4626 | path length bound
EDGE: prop:7.2#1-consecutive | source/paper.txt#prop7.2-proof1@L4626-L4638 | adjacency of consecutive points of VL
EDGE: prop:7.2#path-substitution | source/paper.txt#prop7.2-proof1@L4590-L4593 | edgewise to SDP inequality
EDGE: def:infinite-meandric-system | source/paper.txt#prop7.2-proof1@L4584-L4588 | the maps MS~_{0,n}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The path is the sequence of the points of VL in increasing order, i1=k_0<...<k_m=i2.

NODE: prop:7.2#step2-dm-to-ms
KIND: step
TITLE: Step (2): bound SDP_{MS~_{0,n}} above in terms of SDP_{t*_{0,n}} (first upper bound in (7.8))
STATEMENT_SOURCE: source/paper.txt#prop7.2-proof2@L4642-L4649
PROOF_SOURCE: source/paper.txt#prop7.2-proof2@L4642-L4649
CONTRACT_ID: G.prop-7.2-step2-dm-to-ms
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map); E^n(C0) holds
SOURCE_QUANTIFIERS: 1<=i1<i2<=n
SOURCE_CONCLUSION: for every directed edge of (t*_{0,n},E*_{0,n}) from i1* to i2* there is a directed path in (MS~_{0,n},E~MS_{0,n}) of length at most C0^3 (log n)^3 from i1 to i2; hence SDP_{MS~_{0,n}}(i,j)<=C0^3 (log n)^3 SDP_{t*_{0,n}}(i*,j*)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:7.2#step1-ms-to-dm, prop:7.2#1-band, prop:7.2#1-consecutive, prop:7.2#path-substitution, def:GoodEvent, def:infinite-meandric-system, eq:7.7, eq:7.6
ROUTES: -
ROUTE_FOR: -
EDGE: prop:7.2#step1-ms-to-dm | source/paper.txt#prop7.2-proof2@L4642-L4645 | 'verbatim argument in (1)' after swapping sqrt2 Z <-> Z~ and (t*,E*) <-> (MS~,E~MS)
EDGE: eq:7.7 | source/paper.txt#prop7.2-proof2@L4644-L4647 | edge criterion of MS~ used in place of (7.6)
EDGE: eq:7.6 | source/paper.txt#prop7.2-proof2@L4644-L4645 | hypothesis edge i1*->i2* expressed by (7.6)
EDGE: prop:7.2#1-band | source/paper.txt#prop7.2-proof2@L4642-L4645 | the band estimates (7.16)-(7.17) and i1,i2 in VL, now with VL defined from L~ and the edge hypothesis given by (7.6) for sqrt2 L
EDGE: prop:7.2#1-consecutive | source/paper.txt#prop7.2-proof2@L4642-L4645 | lattice remark (L~ has +-1 steps) giving the equality needed for (7.7) between consecutive points of VL
EDGE: prop:7.2#path-substitution | source/paper.txt#prop7.2-proof2@L4642-L4649 | edgewise paths to the SDP inequality; both maps contain the edge i->i+1
EDGE: def:GoodEvent | source/paper.txt#prop7.2-proof2@L4642-L4645 | conditions (1)-(3) of E^n, in particular the cardinality bound by condition (3)
EDGE: def:infinite-meandric-system | source/paper.txt#prop7.2-proof2@L4642-L4645 | the maps MS~_{0,n}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: 'verbatim' transfer of step (1) with the roles of the two coupled walks exchanged (Z~ now supplies VL and the lattice, sqrt2 Z supplies the hypothesis edge): the source gives no argument; S5 B.6 'Steps (2)-(4) symmetric' checks it. Both directions use the lattice remark of prop:7.2#1-consecutive (lattice Z for Z~, sqrt2 Z for the walk scaled by sqrt2).

NODE: prop:7.2#step3-g-to-dm
KIND: step
TITLE: Step (3): bound SDP_{t*_{0,n}} above in terms of SDP_{G_{0,n}} (second lower bound in (7.8)); (7.19)
STATEMENT_SOURCE: source/paper.txt#prop7.2-proof3@L4651-L4664
PROOF_SOURCE: source/paper.txt#prop7.2-proof3@L4651-L4664
CONTRACT_ID: G.prop-7.2-step3-g-to-dm
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map); E^n(C0) holds
SOURCE_QUANTIFIERS: 1<=i1<i2<=n
SOURCE_CONCLUSION: if (G_{0,n},E^G_{0,n}) has a directed edge from i1 to i2 then (7.19): inf_{t in [i1-1,i1]}L(t) v inf_{t in [i2-1,i2]}L(t)<=inf_{t in [i1,i2-1]}L(t) (or the same for R; always true if i1=i2-1); then the proof of (1) after (7.14) works verbatim, giving a directed path in t*_{0,n} from i1* to i2* of length at most C0^3 (log n)^3
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:matedCond, def:MatedCRTVertex, prop:7.2#step1-ms-to-dm, prop:7.2#1-band, prop:7.2#1-VL-cardinality, prop:7.2#1-consecutive, prop:7.2#path-substitution, def:GoodEvent, eq:7.6
ROUTES: -
ROUTE_FOR: -
EDGE: def:matedCond | source/paper.txt#prop7.2-proof3@L4656-L4659 | edge condition (1.11) of the mated-CRT map yields (7.19)
EDGE: def:MatedCRTVertex | source/paper.txt#prop7.2-proof3@L4651-L4653 | vertex set of G_{0,n}
EDGE: prop:7.2#step1-ms-to-dm | source/paper.txt#prop7.2-proof3@L4663-L4664 | 'the remaining proof of (1) after (7.14)'
EDGE: prop:7.2#1-band | source/paper.txt#prop7.2-proof3@L4663-L4664 | (7.15)-(7.17) with (7.19) replacing (7.14)
EDGE: prop:7.2#1-VL-cardinality | source/paper.txt#prop7.2-proof3@L4663-L4664 | cardinality of VL by condition (3)
EDGE: prop:7.2#1-consecutive | source/paper.txt#prop7.2-proof3@L4663-L4664 | consecutive points of VL are joined in t* (lattice remark)
EDGE: prop:7.2#path-substitution | source/paper.txt#prop7.2-proof3@L4651-L4653 | edgewise to SDP; the case i1=i2-1 is trivial because (7.19) always holds
EDGE: def:GoodEvent | source/paper.txt#prop7.2-proof3@L4663-L4664 | conditions (1)-(3) of E^n
EDGE: eq:7.6 | source/paper.txt#prop7.2-proof3@L4663-L4664 | the edge k1*->k2* of t*_{0,n}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: (7.16) (inf_{[i1,i2]}(B-B(i1))>=-3C0 log n and B(i2)-B(i1)<=3C0 log n) and 'i1,i2 in VL' must be re-derived from (7.19) instead of (7.14); the source only says the proof 'works verbatim'. (S5 B.6 checks consistency.)

NODE: prop:7.2#step4-dm-to-g
KIND: step
TITLE: Step (4): bound SDP_{G_{0,n}} above in terms of SDP_{t*_{0,n}} (second upper bound in (7.8)); (7.20),(7.21)
STATEMENT_SOURCE: source/paper.txt#prop7.2-proof4@L4666-L4691
PROOF_SOURCE: source/paper.txt#prop7.2-proof4@L4666-L4691
CONTRACT_ID: G.prop-7.2-step4-dm-to-g
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map); E^n(C0) holds
SOURCE_QUANTIFIERS: 1<=i1<i2<=n
SOURCE_CONCLUSION: if (t*_{0,n},E*_{0,n}) has a directed edge i1*->i2*, then (7.20): sqrt2 L(i1-1)=sqrt2 L(i2)<min_{i1<=k<=i2-1} sqrt2 L(k) (or R); with VL=(7.21), (7.16) holds, i1,i2 in VL, card(VL)<=C0^3 (log n)^3 by condition (3), and consecutive k1<k2 in VL are joined by a directed edge of G_{0,n} by (1.11); hence a directed path of length at most C0^3 (log n)^3 from i1 to i2 in G_{0,n}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:7.6, def:matedCond, def:GoodEvent, prop:7.2#1-band, prop:7.2#path-substitution
ROUTES: -
ROUTE_FOR: -
EDGE: eq:7.6 | source/paper.txt#prop7.2-proof4@L4675-L4678 | edge hypothesis translates to (7.20)
EDGE: def:matedCond | source/paper.txt#prop7.2-proof4@L4689-L4691 | consecutive points of VL are adjacent in G_{0,n} by (1.11)
EDGE: def:GoodEvent | source/paper.txt#prop7.2-proof4@L4686-L4688 | conditions (1),(2),(3) of E^n
EDGE: prop:7.2#1-band | source/paper.txt#prop7.2-proof4@L4686-L4687 | (7.16) obtained as in step (1)
EDGE: prop:7.2#path-substitution | source/paper.txt#prop7.2-proof4@L4666-L4671 | edgewise to SDP; the case i1=i2-1 is trivial because E^G_{0,n} contains i->i+1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S5 B.6: adjacency (1.11) for consecutive elements of VL (cells strictly between have inf>level>=inf of both end cells) verified; converse direction (7.21) cardinality verified.

NODE: prop:7.2#deterministic-comparison
KIND: step
TITLE: On E^n(C0): (7.8) holds with c_8=C0^3
STATEMENT_SOURCE: source/paper.txt#prop7.2-proof@L4545-L4549
PROOF_SOURCE: source/paper.txt#prop7.2-proof@L4581-L4582
CONTRACT_ID: G.prop-7.2-deterministic-comparison
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map); E^n(C0) holds for a constant C0>=1 (and n>=2)
SOURCE_QUANTIFIERS: 1<=i<j<=n
SOURCE_CONCLUSION: on E^n(C0), for all 1<=i<j<=n: C0^{-3}(log n)^{-3} SDP_{t*_{0,n}}(i*,j*)<=SDP_{MS~_{0,n}}(i,j)<=C0^3(log n)^3 SDP_{t*_{0,n}}(i*,j*) and C0^{-3}(log n)^{-3}SDP_{t*_{0,n}}(i*,j*)<=SDP_{G_{0,n}}(i,j)<=C0^3(log n)^3 SDP_{t*_{0,n}}(i*,j*)
CONSTANT_SCOPE: c_8=C0^3 depends only on p (and the laws); precedes n
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:7.2#step1-ms-to-dm, prop:7.2#step2-dm-to-ms, prop:7.2#step3-g-to-dm, prop:7.2#step4-dm-to-g
ROUTES: -
ROUTE_FOR: -
EDGE: prop:7.2#step1-ms-to-dm | source/paper.txt#prop7.2-proof@L4584-L4638 | (1)
EDGE: prop:7.2#step2-dm-to-ms | source/paper.txt#prop7.2-proof@L4642-L4649 | (2)
EDGE: prop:7.2#step3-g-to-dm | source/paper.txt#prop7.2-proof@L4651-L4664 | (3)
EDGE: prop:7.2#step4-dm-to-g | source/paper.txt#prop7.2-proof@L4666-L4691 | (4)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Witness choice c_8:=C0^3 (parameter before n). The comparison is deterministic on E^n(C0) for every C0>=1 (S5 B.6); the choice C0=C0(p) is made at prop:7.2#apply-lemma-7.3.

NODE: prop:7.2
KIND: theorem
TITLE: Proposition 7.2: comparison of the three directed mated maps via KMT coupling
STATEMENT_SOURCE: source/paper.txt#prop7.2@L4506-L4522
PROOF_SOURCE: source/paper.txt#prop7.2-proof@L4528-L4691
CONTRACT_ID: paper.prop_7_2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: exists a sequence of couplings (n in Z+); for each p>0 exists c_8=c_8(p)>0; as n->infty
SOURCE_CONCLUSION: there is a sequence of couplings (n-th coupling of Z|[0,n], Z~|[0,n], B|[0,n]) such that for each p>0 there is c_8=c_8(p)>0 with probability 1-O_n(n^{-p}) for all 1<=i<j<=n: c_8^{-1}(log n)^{-3}SDP_{t*_{0,n}}(i*,j*)<=SDP_{MS~_{0,n}}(i,j)<=c_8(log n)^3 SDP_{t*_{0,n}}(i*,j*) and c_8^{-1}(log n)^{-3}SDP_{t*_{0,n}}(i*,j*)<=SDP_{G_{0,n}}(i,j)<=c_8(log n)^3 SDP_{t*_{0,n}}(i*,j*) (7.8)
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Anchors/Prop_7_2.lean
FROZEN_DECL: DirectedUST.prop_7_2
FROZEN_ANCHOR_ID: thm.prop_7_2.v1
FROZEN_ABI_SHA256: 732b3b33f18057b3a739e62e9073356db808ed95a8079c2e65e90c963812b0af
DEPS: prop:7.2#coupling-existence, prop:7.2#apply-lemma-7.3, prop:7.2#deterministic-comparison, eq:7.6, def:infinite-meandric-system, def:matedCond, def:MatedCRTVertex, def:IsCouplingSeq, eq:7.6#window-determined
ROUTES: -
ROUTE_FOR: -
EDGE: prop:7.2#coupling-existence | source/paper.txt#prop7.2-proof@L4528-L4544 | the coupling sequence
EDGE: prop:7.2#deterministic-comparison | source/paper.txt#prop7.2-proof@L4581-L4582 | (7.8) on E^n with c_8=C0^3
EDGE: eq:7.6 | source/paper.txt#prop7.2@L4506-L4519 | the directed induced discrete mated map t*_{0,n}
EDGE: def:infinite-meandric-system | source/paper.txt#prop7.2@L4506-L4519 | the directed induced open meandric system MS~_{0,n}
EDGE: def:IsCouplingSeq | source/paper.txt#prop7.2@L4506-L4508 | coupling structure
EDGE: eq:7.6#window-determined | source/paper.txt#prop7.2@L4506-L4509 | t*_{0,n} is a function of Z on [0,n], so it can be coupled with Z~ on [0,n] and B on [0,n]
EDGE: prop:7.2#apply-lemma-7.3 | source/paper.txt#prop7.2-proof@L4579-L4582 | P_n[E^n(C0)]=1-O_n(n^{-p}) for C0=C0(p)
EDGE: def:matedCond | source/paper.txt#prop7.2@L4506-L4519 | the directed induced mated-CRT map G_{0,n} (edge condition (1.11))
EDGE: def:MatedCRTVertex | source/paper.txt#prop7.2@L4506-L4519 | vertex set of G_{0,n}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. The frozen conclusion is P_n[not CompEvent n c]=O(n^{-p}), where CompEvent (Frozen/Probability/CompEvent.lean) is an auxiliary frozen file that is not in the graph anchor table; its content is the display (7.8) on all 1<=i<j<=n (not a node). The anchor takes the existential over couplings first, then p, c (S5-Q3). The proof is 'very similar to [GHS20, Theorem 2.1]' (attribution; GHS20 Thm 2.1 not a node: the multiplicity part is not used).

NODE: lem:7.3#ghs20-reading
KIND: step
TITLE: Reading of [GHS20, Lemma 2.2] for E^n(C0): constants, window [0,n], two couplings, item (iv) dropped
STATEMENT_SOURCE: source/paper.txt#lem7.3-reading@L4574-L4578
PROOF_SOURCE: source/paper.txt#lem7.3-reading@L4574-L4578
CONTRACT_ID: G.lem-7.3-ghs20-reading
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: the event E^n of GHS20 is E^n(C0,C1,C2) with constants C0 (KMT), C1 (count, (6C1,7C1,C1^3)), C2 (multiplicity); here all of C0,C1 replaced by one constant C0; [-n,n] replaced by [0,n]
SOURCE_QUANTIFIERS: n in Z+, C0>=1
SOURCE_CONCLUSION: the conditions (1)-(3) of E^n(C0) in (7.10)-(7.13) coincide with items (i)-(iii) of GHS20's E^n with C0=C1 (cells counted inside [0,n]), except: two couplings (sqrt2 Z and Z~) instead of one; [0,n] instead of [-n,n]; item (iv) (multiplicity C2 (log n)^6) omitted; hence it suffices to prove GHS20's items (i)-(iii) one by one on [0,n]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S5-Q3 / B.7: the paper gives no proof ('follows from the same proof of the referenced result'); the proof content is the GHS20 argument (planar-map-dist-final.tex L909-932), extracted as lem:7.3#cond1-kmt, #cond2-oscillation, #cond3-count. AUTO-10 reading: the count in (7.13) is over cells [j-1,j] inside [0,n]. GHS20 item (iv) excluded (not used by this paper). GHS20 constants: items in GHS20 L862-873.

NODE: lem:7.3#cond1-kmt
KIND: step
TITLE: Condition (1) of E^n: KMT closeness by Chebyshev from (7.9)
STATEMENT_SOURCE: source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-sg-map-event@L850-L854
PROOF_SOURCE: source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-sg-map-event@L909-L910
CONTRACT_ID: G.lem-7.3-cond1-kmt
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: KMTMoment P Z S L R b_0 b_1 holds; p>0
SOURCE_QUANTIFIERS: n large; C0>=10(b_1+p)/b_0
SOURCE_CONCLUSION: P_n[max_{j in [0,n]} abs(sqrt2 Z(j)-B(j))>(C0/10) log n] and P_n[max_{j in [0,n]} abs(Z~(j)-B(j))>(C0/10) log n] are each at most K n^{b_1-b_0 C0/10}=O_n(n^{-p}) when C0>=10(b_1+p)/b_0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:KMTMoment
ROUTES: -
ROUTE_FOR: -
EDGE: def:KMTMoment | source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-sg-map-event@L850-L854 | exponential moment hypothesis (7.9), Markov/Chebyshev applied to exp(b_0 max)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: GHS20 item (i) 'by the Chebyshev inequality'. Two couplings here (each handled separately). Witness choice C0>=10(b_1+p)/b_0 (S5 B.6). Chebyshev/union below step threshold except for the parameter choice.

NODE: lem:7.3#cond2-oscillation
KIND: step
TITLE: Condition (2) of E^n: oscillation of B on unit cells at most log n, Gaussian tail + reflection + union over i in [1,n]
STATEMENT_SOURCE: source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-sg-map-event@L861-L864
PROOF_SOURCE: source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-sg-map-event@L909-L910
CONTRACT_ID: G.lem-7.3-cond2-oscillation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B planar Brownian motion on [0,n] (IsCouplingSeq hL,hR,hLR)
SOURCE_QUANTIFIERS: n>=2
SOURCE_CONCLUSION: P[exists i in [1,n]: sup_{s,t in [i-1,i]} abs(B(s)-B(t))>log n] decays superpolynomially in n (n e^{-c (log n)^2})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:gaussian-tail, def:IsCouplingSeq
ROUTES: -
ROUTE_FOR: -
EDGE: ext:gaussian-tail | source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-sg-map-event@L909-L910 | Gaussian tail bound and reflection principle for the oscillation over a unit interval
EDGE: def:IsCouplingSeq | source/paper.txt#eq7.11@L4557-L4558 | B/[0,n] is a planar Brownian motion with independent Brownian coordinates (hL, hR, hLR), so each coordinate is a standard linear Brownian motion on [0,n]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: GHS20 item (ii) (eqn: sup_{s,t in [i-1,i]} abs(Z_t-Z_s)<=log n). Planar B: both coordinates are standard linear Brownian motions (independent), Euclidean oscillation <= sum of coordinate oscillations. S5 B.6: 'superpolynomial'.

NODE: lem:7.3#bad-cell-counting
KIND: step
TITLE: Bad-cell counting: #cells <= K(r^2+2)<=3K r^2 with tau_k,K as in GHS20 Lemma 2.3
STATEMENT_SOURCE: source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-bm-bad-cell@L887-L898
PROOF_SOURCE: source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-bm-bad-cell@L893-L901
CONTRACT_ID: G.lem-7.3-bad-cell-counting
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B standard linear Brownian motion; c>0; r>=1; T_r=inf{t>=0: B(t)<=-r}
SOURCE_QUANTIFIERS: r>=1, s>0
SOURCE_CONCLUSION: with tau_0=0 and tau_k the smallest t>=tau_{k-1}+r^2 with B(t)<=cr, and K the smallest k with tau_k>=T_r (equivalently inf_{[tau_{k-1},tau_k]}B<=-r), the number of integers j in (0,T_r] with inf_{[j-1,j]}B<=cr is at most K(r^2+2)<=3K r^2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S5-T3 details: (i) GHS20's proof displays the middle set with 'inf<= r' where 'cr' is meant (typo read as corrected: the claim and proof use c r); (ii) the cell j=i1 in (7.13) is counted by the condition but not covered by Lemma 2.3 (cells j>=1 after i1): off-by-one handled in lem:7.3#cond3-reduction.

NODE: lem:7.3#bad-cell-trial
KIND: step
TITLE: One trial: P[inf_{[tau_{k-1},tau_k]} B<=-r | F_{tau_{k-1}}]>=p(c) by strong Markov and scaling
STATEMENT_SOURCE: source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-bm-bad-cell@L887-L904
PROOF_SOURCE: source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-bm-bad-cell@L899-L902
CONTRACT_ID: G.lem-7.3-bad-cell-trial
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B standard linear Brownian motion; c>0; r>=1
SOURCE_QUANTIFIERS: k in N
SOURCE_CONCLUSION: there is p=p(c) in (0,1) (p(c)=P[min_{[0,1]}beta<=-(1+c)] for a standard BM beta) such that for all k, P[inf_{t in [tau_{k-1},tau_k]}B(t)<=-r | B|[0,tau_{k-1}]]>=p
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:brownian-strong-markov
ROUTES: -
ROUTE_FOR: -
EDGE: ext:brownian-strong-markov | source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-bm-bad-cell@L899-L901 | strong Markov at the stopping time tau_{k-1} (B(tau_{k-1})<=cr) and scaling by r
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Monotone in the starting point <= cr. Parameter p depends only on c.

NODE: lem:7.3#bad-cell-tail
KIND: step
TITLE: Geometric tail: P[K>=s]<=(1-p)^{floor(s)} hence P[#cells > s r^2]<=a_0 e^{-a_1 s}
STATEMENT_SOURCE: source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-bm-bad-cell@L887-L905
PROOF_SOURCE: source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-bm-bad-cell@L902-L906
CONTRACT_ID: G.lem-7.3-bad-cell-tail
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as lem:7.3#bad-cell-trial
SOURCE_QUANTIFIERS: s>0
SOURCE_CONCLUSION: P[K>=s]<=(1-p)^{floor(s)}, hence P[#{j in (0,T_r]: inf_{[j-1,j]}B<=cr}>s r^2]<=a_0 e^{-a_1 s} with a_0,a_1>0 depending only on c
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:7.3#bad-cell-trial, lem:7.3#bad-cell-counting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:7.3#bad-cell-trial | source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-bm-bad-cell@L902-L903 | conditional success probability >=p at each k, iterated
EDGE: lem:7.3#bad-cell-counting | source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-bm-bad-cell@L897-L901 | bad cells <= 3K r^2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Iteration of the conditional bound (K is a geometric-type waiting time).

NODE: lem:7.3#bm-bad-cell
KIND: lemma
TITLE: GHS20 Lemma 2.3 (lem-bm-bad-cell): bad cells before hitting -r
STATEMENT_SOURCE: source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-bm-bad-cell@L887-L892
PROOF_SOURCE: source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-bm-bad-cell@L893-L907
CONTRACT_ID: G.lem-7.3-bm-bad-cell
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B standard linear Brownian motion
SOURCE_QUANTIFIERS: for each c>0 exist a_0,a_1>0 depending only on c, for all r>=1, s>0
SOURCE_CONCLUSION: P[#{j in (0,T_r]_Z: inf_{t in [j-1,j]}B(t)<=cr}>s r^2]<=a_0 e^{-a_1 s}, T_r=inf{t>=0: B(t)<=-r}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:7.3#bad-cell-tail, lem:7.3#bad-cell-counting
ROUTES: -
ROUTE_FOR: -
EDGE: lem:7.3#bad-cell-tail | source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-bm-bad-cell@L905-L906 | conclusion of the proof
EDGE: lem:7.3#bad-cell-counting | source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-bm-bad-cell@L893-L901 | decomposition into trials
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Secondary-source lemma, proof used as is (statement from [GHS20, Lemma 2.3]; paper only cites [GHS20, Lemma 2.2]). Not a root; feeds lem:7.3. Statement locator in the secondary corpus (planar-map-dist-final.tex).

NODE: lem:7.3#cond3-reduction
KIND: step
TITLE: Condition (3): reduction of the hypothesis (7.12) to {T_r>=i2-i1} for B(i1+.)-B(i1), with cells j>=1
STATEMENT_SOURCE: source/paper.txt#eq7.12@L4561-L4573
PROOF_SOURCE: source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-sg-map-event@L909-L917
CONTRACT_ID: G.lem-7.3-cond3-reduction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B coordinate (L or R) a standard linear Brownian motion on [0,n]; 0<=i1<i2<=n
SOURCE_QUANTIFIERS: pairs (i1,i2); r=6C0 log n>=1 (n>=2, C0>=1)
SOURCE_CONCLUSION: for the pair (i1,i2) put B'(t)=B(i1+t)-B(i1), a standard Brownian motion independent of the past (extended beyond time n-i1 by an independent Brownian motion; only B' on [0,i2-i1] matters); the event {inf_{t in [i1,i2]}(B(t)-B(i1))>=-6C0 log n} is contained (up to a null set) in {T_r>=i2-i1} with r=6C0 log n; the cells j with i1<j<=i2 and inf_{[j-1,j]}(B-B(i1))<=7C0 log n are the cells j'=j-i1 in (0,T_r] counted by lem:7.3#bm-bad-cell with c=7/6, and the cell j=i1 (counted by def:Cond3 when i1>=1, absent when i1=0 by AUTO-10) is added separately; hence condition (3) fails for (i1,i2) only if the number of cells j' in (0,T_r] exceeds s r^2 with s=(C0^3(log n)^3-1)/r^2=C0 log n/36-1/r^2, which makes the total count including the cell j=i1 at most C0^3(log n)^3, the literal bound of def:Cond3
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:brownian-strong-markov, def:Cond3
ROUTES: -
ROUTE_FOR: -
EDGE: ext:brownian-strong-markov | source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-sg-map-event@L909-L917 | B(i1+.)-B(i1) is a Brownian motion independent of the past (deterministic time i1, a special case)
EDGE: def:Cond3 | source/paper.txt#eq7.12@L4561-L4573 | the event to be controlled, with AUTO-10 cell reading
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S5-T3(i): off-by-one SETTLED (reviewer ruling 8): the repair is the parameter s above (no change of statement, no new constant; s>0 for C0>=2, n>=2). GHS20's own count (iii) has the same defect (j=i1 counted, Lemma 2.3 covers j>i1). Also {inf_{[i1,i2]}(B-B(i1))>=-r} versus {T_r>=i2-i1} differ on a null set (S5 B.7); r=6C0 log n>=1 needs n>=2, C0>=1. AUTO-10: cells j<1 are not counted.

NODE: lem:7.3#cond3-count
KIND: step
TITLE: Condition (3) of E^n: union bound over pairs (i1,i2) and over the two coordinates
STATEMENT_SOURCE: source/paper.txt#eq7.12@L4561-L4573
PROOF_SOURCE: source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-sg-map-event@L909-L916
CONTRACT_ID: G.lem-7.3-cond3-count
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: p>0; n>=2
SOURCE_QUANTIFIERS: C0>=2 large; r=6C0 log n, c=7/6, s=C0 log n/36-1/r^2
SOURCE_CONCLUSION: applying lem:7.3#bm-bad-cell with r=6C0 log n, c=7/6, s=C0 log n/36-1/r^2 (for each pair (i1,i2), each coordinate) and adding the cell j=i1 by lem:7.3#cond3-reduction, P[Cond3 fails for (i1,i2)]<=a_0 e^{a_1} n^{-a_1 C0/36}; a union bound over at most n^2 pairs and two coordinates gives P[Cond3(L) or Cond3(R) fails]=O_n(n^{-p}) once C0 is large
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:7.3#bm-bad-cell, lem:7.3#cond3-reduction
ROUTES: -
ROUTE_FOR: -
EDGE: lem:7.3#bm-bad-cell | source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-sg-map-event@L914-L916 | per-pair failure probability
EDGE: lem:7.3#cond3-reduction | source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-sg-map-event@L909-L916 | reduction of the hypothesis to T_r and of the cell count
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: GHS20 item (iii); witness/parameter choice: r, c, s and 'C1 sufficiently large'. The correction -1/r^2 in s (reviewer ruling 8) is what makes the count at most C0^3(log n)^3 for the frozen Cond3 (j=i1 counted when i1>=1). Constants a_0,a_1 depend only on c=7/6 (universal), so C0 depends only on p. The pair bound is uniform in (i1,i2). For every c>=c0 (frozen statement) the same bound holds with c in place of C0.

NODE: lem:7.3#union-assembly
KIND: step
TITLE: Union bound over the failure events of conditions (1),(2),(3) with C0=C0(p)
STATEMENT_SOURCE: source/paper.txt#lem7.3@L4579-L4580
PROOF_SOURCE: source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-sg-map-event@L909-L932
CONTRACT_ID: G.lem-7.3-union-assembly
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: p>0
SOURCE_QUANTIFIERS: C0 chosen large depending only on p, b_0, b_1
SOURCE_CONCLUSION: for p>0, b_0>0, b_1: there is c_0=c_0(p,b_0,b_1)>0 such that for every c>=c_0 and every coupling sequence with IsCouplingSeq and KMTMoment (b_0,b_1): P_n[not E^n(c)]=O_n(n^{-p})
CONSTANT_SCOPE: c_0 depends only on (p,b_0,b_1); precedes n and the coupling
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:7.3#cond1-kmt, lem:7.3#cond2-oscillation, lem:7.3#cond3-count, lem:7.3#ghs20-reading
ROUTES: -
ROUTE_FOR: -
EDGE: lem:7.3#cond1-kmt | source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-sg-map-event@L909-L910 | failure of (1)
EDGE: lem:7.3#cond2-oscillation | source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-sg-map-event@L909-L911 | failure of (2)
EDGE: lem:7.3#cond3-count | source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-sg-map-event@L911-L916 | failure of (3)
EDGE: lem:7.3#ghs20-reading | source/paper.txt#lem7.3-reading@L4574-L4578 | identification of the event with GHS20's E^n up to the stated changes
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Final parameter choice c_0=max of the three thresholds (constants depend only on p,b_0,b_1; not on n or the coupling).

NODE: lem:7.3
KIND: theorem
TITLE: Lemma 7.3 ([GHS20, Lemma 2.2]): P_n[E^n]=1-O_n(n^{-p}) for C0 large
STATEMENT_SOURCE: source/paper.txt#lem7.3@L4579-L4580
PROOF_SOURCE: source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-sg-map-event@L909-L932
CONTRACT_ID: paper.lemma_7_3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: coupling sequence with (7.9) (KMTMoment b_0,b_1) and IsCouplingSeq
SOURCE_QUANTIFIERS: b_0>0, b_1 and p>0; there exists C0=c_0(p,b_0,b_1)>0 chosen before the coupling and n; then for every coupling sequence with IsCouplingSeq and KMTMoment (b_0,b_1) and every C0'>=C0; as n->infty
SOURCE_CONCLUSION: P_n[E^n(C0)]=1-O_n(n^{-p})
CONSTANT_SCOPE: C0 depends only on p, b_0, b_1 (not on n and not on the coupling beyond (b_0,b_1))
FROZEN_FILE: DirectedUST/Frozen/Anchors/Lemma_7_3.lean
FROZEN_DECL: DirectedUST.lemma_7_3
FROZEN_ANCHOR_ID: thm.lemma_7_3.v1
FROZEN_ABI_SHA256: 61209fe845dfa7ba940d44ba07a7e3f3a0aa7285852e36cd6357f41ceef27b8c
DEPS: lem:7.3#union-assembly, def:GoodEvent, def:KMTMoment, def:IsCouplingSeq
ROUTES: -
ROUTE_FOR: -
EDGE: lem:7.3#union-assembly | source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-sg-map-event@L909-L932 | proof of GHS20 Lemma 2.2
EDGE: def:GoodEvent | source/paper.txt#lem7.3@L4545-L4573 | the event E^n(C0)
EDGE: def:KMTMoment | source/paper.txt#prop7.2-proof@L4537-L4543 | hypothesis (7.9) of the coupling
EDGE: def:IsCouplingSeq | source/paper.txt#prop7.2-proof@L4545-L4546 | coupling structure of Z on [0,n], Z~ on [0,n], B on [0,n]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor. Source attributes the proof to [GHS20, Lemma 2.2] ('same proof'). The frozen statement is uniform in the coupling and quantifies over every c>=c_0 with c_0 depending only on (p,b_0,b_1); GHS20's own constant choices (C1,C2) are replaced by one constant, and condition (3) counts cells inside [0,n] (AUTO-10). Chain: lem:7.3 -> union-assembly -> cond1-kmt, cond2-oscillation, cond3-count -> bm-bad-cell (GHS20 L887-907).

NODE: thm:1.12#window-law
KIND: step
TITLE: G_{i,j} is determined by B(t)-B(i), i<=t<=j; law of G_{i,j} equals that of G_{0,j-i}
STATEMENT_SOURCE: source/paper.txt#sec7.3-1@L4723-L4726
PROOF_SOURCE: source/paper.txt#sec7.3-1@L4723-L4726
CONTRACT_ID: G.thm-1.12-window-law
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B=(L,R) two-sided planar Brownian motion with identity covariance (def:IsTwoSidedPlanarBM); G_{i,j} the directed induced sqrt2-mated-CRT map on the points i+1..j via (1.11) (def:matedCond, def:MatedCRTVertex)
SOURCE_QUANTIFIERS: integers i<j
SOURCE_CONCLUSION: the directed planar map (G_{i,j},E^G_{i,j}) is determined, in the manner of (1.11), by j-i and B(t)-B(i), i<=t<=j; consequently, by stationary and independent increments of B, (G_{i,j}) has the same law as (G_{0,j-i}) (with vertices shifted by i), and maps over disjoint time blocks are independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:matedCond, def:MatedCRTVertex, def:IsTwoSidedPlanarBM
ROUTES: -
ROUTE_FOR: -
EDGE: def:matedCond | source/paper.txt#sec7.3-1@L4723-L4725 | edge condition (1.11) compares infima of L (resp. R) over cells and intervals inside [i,j]
EDGE: def:MatedCRTVertex | source/paper.txt#sec7.3-1@L4723-L4724 | vertex set {i+1..j}
EDGE: def:IsTwoSidedPlanarBM | source/paper.txt#sec7.3-1@L4725-L4726 | stationarity and independence of increments
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier change: infinite map G_{0,infty} -> window map determined by increments. Used with stationarity (7.25) and independence/stationarity (7.31).

NODE: thm:1.12#marginal-transfer
KIND: step
TITLE: Probabilities of events about Z, Z~ or B alone are the same under the coupling of Prop 7.2
STATEMENT_SOURCE: source/paper.txt#sec7.3-1@L4710-L4714
PROOF_SOURCE: source/paper.txt#sec7.3-1@L4710-L4714
CONTRACT_ID: G.thm-1.12-marginal-transfer
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n-th coupling from Prop 7.2 (def:IsCouplingSeq): Z|[0,n] has the law of the walk, Z~|[0,n] the law of a pair of independent simple random walks, B|[0,n] the law of planar Brownian motion (independent Brownian coordinates)
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: events of Prop 7.1 and of t*_{0,n} (functions of Z|[0,n]) and events about MS~_{0,n} (functions of Z~|[0,n]) have the same probability under the n-th coupling as under the law of the walk, resp. of the pair of independent walks; events about G_{0,n} (functions of B|[0,n]) have the probability computed under the law of the restriction to [0,n] of the two-sided planar Brownian motion of def:IsTwoSidedPlanarBM; hence statements about the pairs (Z,B) and (Z,Z~) obtained from Props 7.1 and 7.2 under the coupling are statements about the marginal laws
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:IsCouplingSeq, def:uniformWalk, def:walkLaw, def:IsTwoSidedPlanarBM
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsCouplingSeq | source/paper.txt#sec7.3-1@L4710-L4714 | HasLaw of Z, Z~ and Brownian marginals
EDGE: def:uniformWalk | source/paper.txt#sec7.3-1@L4710-L4713 | law of Z on [0,n]
EDGE: def:walkLaw | source/paper.txt#sec7.3-1@L4710-L4713 | law of the one-sided walk whose prefix is Z on [0,n]
EDGE: def:IsTwoSidedPlanarBM | source/paper.txt#sec7.3-1@L4710-L4714 | the Brownian marginal B/[0,n] is the restriction of the two-sided planar Brownian motion of Thm 1.12
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Implicit carrier change (coupling -> marginals). The coupling is an auxiliary device; the final statements concern G_{0,n} only. In the source the coupling is 'a coupling on Z|[0,n] and B|[0,n]' (Z~ dropped).

NODE: eq:7.22
KIND: display
TITLE: Thm 6.1 with C=(log n)^{5/3}: P[SDP_{m_{0,n}}(u_0,u_n)>=n^{1/3}(log n)^{11/3}]=O_n(n^{-p})
STATEMENT_SOURCE: source/paper.txt#eq7.22@L4705-L4708
PROOF_SOURCE: source/paper.txt#eq7.22@L4705-L4708
CONTRACT_ID: G.eq-7.22
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: p>0; n>=2
SOURCE_CONCLUSION: for each p>0, P[SDP_{m_{0,n}}(u_0,u_n)>=n^{1/3}(log n)^{11/3}]=O_n(n^{-p})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:6.1
ROUTES: -
ROUTE_FOR: -
EDGE: thm:6.1 | source/paper.txt#eq7.22@L4705-L4706 | applied with C=(log n)^{5/3}: bound c_3 exp(-c_4 (log n)^{5/4})=O_n(n^{-p}) for every p
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter choice C=(log n)^{5/3}; exponent arithmetic 2+5/3=11/3 and (5/3)(3/4)=5/4 verified (S5 B.8). u_0,u_n is a pair 0<=i<=j<=n in Thm 6.1.

NODE: eq:7.23
KIND: display
TITLE: Combination of Props 7.1 and 7.2: SDP_{G_{0,n}}(1,n)<=C(log n)^4 (SDP_{m_{0,n}}(u_0,u_n)+1)
STATEMENT_SOURCE: source/paper.txt#eq7.23@L4710-L4717
PROOF_SOURCE: source/paper.txt#eq7.23@L4710-L4717
CONTRACT_ID: G.eq-7.23
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map); B=(L,R) two-sided planar Brownian motion with identity covariance (def:IsTwoSidedPlanarBM); G_{i,j} the directed induced sqrt2-mated-CRT map on the points i+1..j via (1.11) (def:matedCond, def:MatedCRTVertex)
SOURCE_QUANTIFIERS: p>0; exists C=C(p); n-th coupling on Z|[0,n] and B|[0,n]
SOURCE_CONCLUSION: there is a sequence of couplings (n-th coupling on Z|[0,n] and B|[0,n]) such that for each p>0 there is C=C(p) with probability 1-O_n(n^{-p}): SDP_{G_{0,n}}(1,n)<=C(log n)^4(SDP_{m_{0,n}}(u_0,u_n)+1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:7.1, prop:7.2, thm:1.12#marginal-transfer
ROUTES: -
ROUTE_FOR: -
EDGE: prop:7.1 | source/paper.txt#eq7.23@L4710-L4711 | second inequality of (7.1): SDP_{t*_{0,n}}(1*,n*)<=c_7 log n (SDP_{m_{0,n}}(u_0,u_n)+1)
EDGE: prop:7.2 | source/paper.txt#eq7.23@L4710-L4711 | SDP_{G_{0,n}}(1,n)<=c_8(log n)^3 SDP_{t*_{0,n}}(1*,n*)
EDGE: thm:1.12#marginal-transfer | source/paper.txt#eq7.23@L4711-L4714 | events of Prop 7.1 and Prop 7.2 live on the same coupling space
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Intersection of the two high-probability events; C=c_7 c_8 (p-dependent). The pair (Z~) of the coupling in Prop 7.2 is dropped (the coupling restricted to Z and B).

NODE: eq:7.24
KIND: display
TITLE: P[SDP_{G_{0,n}}(1,n)>=n^{1/3}(log n)^8]=O_n(n^{-p})
STATEMENT_SOURCE: source/paper.txt#eq7.24@L4719-L4721
PROOF_SOURCE: source/paper.txt#eq7.24@L4719-L4721
CONTRACT_ID: G.eq-7.24
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B=(L,R) two-sided planar Brownian motion with identity covariance (def:IsTwoSidedPlanarBM); G_{i,j} the directed induced sqrt2-mated-CRT map on the points i+1..j via (1.11) (def:matedCond, def:MatedCRTVertex)
SOURCE_QUANTIFIERS: p>0
SOURCE_CONCLUSION: for each p>0, P[SDP_{G_{0,n}}(1,n)>=n^{1/3}(log n)^8]=O_n(n^{-p})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:7.22, eq:7.23, thm:1.12#marginal-transfer
ROUTES: -
ROUTE_FOR: -
EDGE: eq:7.22 | source/paper.txt#eq7.24@L4719-L4719 | SDP_{m_{0,n}}(u_0,u_n)<n^{1/3}(log n)^{11/3} off an O_n(n^{-p}) event
EDGE: eq:7.23 | source/paper.txt#eq7.24@L4719-L4719 | SDP_G(1,n)<=C(log n)^4(SDP_m+1)
EDGE: thm:1.12#marginal-transfer | source/paper.txt#eq7.24@L4719-L4721 | the event concerns G_{0,n} only, a function of B on [0,n]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Arithmetic 8>4+11/3 absorbs C and the +1 for n large.

NODE: eq:7.25#uniform-in-block-length
KIND: step
TITLE: Union bound over blocks needs (7.24) uniformly in the block length m, plus the trivial bound sdp<=m-1
STATEMENT_SOURCE: source/paper.txt#eq7.25@L4723-L4729
PROOF_SOURCE: source/paper.txt#eq7.25@L4723-L4729
CONTRACT_ID: G.eq-7.25-uniform-in-block-length
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B=(L,R) two-sided planar Brownian motion with identity covariance (def:IsTwoSidedPlanarBM); G_{i,j} the directed induced sqrt2-mated-CRT map on the points i+1..j via (1.11) (def:matedCond, def:MatedCRTVertex)
SOURCE_QUANTIFIERS: p>0; 0<=i<j<=n; block length m=j-i
SOURCE_CONCLUSION: for each p there is K_p such that for all m>=2: P[SDP_{G_{0,m}}(1,m)>=m^{1/3}(log m)^8]<=K_p m^{-p}; for m<n^{1/3}, SDP_{G_{i,j}}(i+1,j)<=m-1<n^{1/3}; for m>=n^{1/3}: K_p m^{-p}<=K_p n^{-p/3} and m^{1/3}(log m)^8<=n^{1/3}(log n)^8; union over at most n^2 pairs, then p large
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:7.24
ROUTES: -
ROUTE_FOR: -
EDGE: eq:7.24 | source/paper.txt#eq7.25@L4723-L4729 | per-block bound (constant K_p uniform in m, from the n-uniform form of (7.24))
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S5-P5: 'stationarity and a union bound' compresses this: the O_n(n^{-p}) bound of (7.24) is used for all block lengths m in [1,n]; the union over <=n^2 pairs needs the bound uniformly in m>=n^{1/3} and the deterministic bound sdp<=m-1 for m<n^{1/3}. The same applies to the IMS version (eq:7.32). S5-Q7: all O_n(n^{-p}) statements are 'forall p exists C exists n_0' and become 'forall n>=2' by enlarging C. Monotonicity m^{1/3}(log m)^8<=n^{1/3}(log n)^8 checked.

NODE: eq:7.25
KIND: display
TITLE: P[max_{0<=i<j<=n} SDP_{G_{i,j}}(i+1,j)>=n^{1/3}(log n)^8]=O_n(n^{-p})
STATEMENT_SOURCE: source/paper.txt#eq7.25@L4723-L4729
PROOF_SOURCE: source/paper.txt#eq7.25@L4723-L4729
CONTRACT_ID: G.eq-7.25
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B=(L,R) two-sided planar Brownian motion with identity covariance (def:IsTwoSidedPlanarBM); G_{i,j} the directed induced sqrt2-mated-CRT map on the points i+1..j via (1.11) (def:matedCond, def:MatedCRTVertex)
SOURCE_QUANTIFIERS: p>0
SOURCE_CONCLUSION: for each p>0, P[max_{0<=i<j<=n}SDP_{G_{i,j}}(i+1,j)>=n^{1/3}(log n)^8]=O_n(n^{-p})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:7.24, thm:1.12#window-law, eq:7.25#uniform-in-block-length
ROUTES: -
ROUTE_FOR: -
EDGE: eq:7.24 | source/paper.txt#eq7.25@L4726-L4727 | per-block bound
EDGE: thm:1.12#window-law | source/paper.txt#eq7.25@L4723-L4726 | G_{i,j} has the law of G_{0,j-i}: stationarity
EDGE: eq:7.25#uniform-in-block-length | source/paper.txt#eq7.25@L4726-L4728 | union bound with uniformity in the block length
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The printed '(7.25)' maximum is over 0<=i<j<=n (pairs of vertices (i+1,j)); S5-T4 confirms the shift i->i+1 is correct (vertex set of G_{i,j} is {i+1..j}).

NODE: eq:7.26
KIND: display
TITLE: SDP_{G_{i,j}}(i+1,j)=SDP_{G_{0,n}}(i+1,j) for all 0<=i<j<=n
STATEMENT_SOURCE: source/paper.txt#eq7.26@L4731-L4738
PROOF_SOURCE: source/paper.txt#eq7.26@L4731-L4738
CONTRACT_ID: G.eq-7.26
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B=(L,R) two-sided planar Brownian motion with identity covariance (def:IsTwoSidedPlanarBM); G_{i,j} the directed induced sqrt2-mated-CRT map on the points i+1..j via (1.11) (def:matedCond, def:MatedCRTVertex)
SOURCE_QUANTIFIERS: 0<=i<j<=n
SOURCE_CONCLUSION: every directed path in (G_{0,infty},E^G_{0,infty}) goes in increasing order of points, and E^G_{i,j} contains all directed edges of E^G_{0,infty} with both endpoints in [i+1,j]; hence SDP_{G_{i,j}}(i+1,j)=SDP_{G_{0,n}}(i+1,j)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:matedCond, def:MatedCRTVertex
ROUTES: -
ROUTE_FOR: -
EDGE: def:matedCond | source/paper.txt#eq7.26@L4731-L4736 | orientation i->j with i<j; edges between points of [i+1,j] are the same in G_{i,j} and G_{0,n}
EDGE: def:MatedCRTVertex | source/paper.txt#eq7.26@L4731-L4736 | vertex sets {i+1..j} subset {1..n}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Also holds for SDP between any two points a<=b of [i+1,j] (same argument), which is the form needed in thm:1.12#lower-bound (maximum over all (i,j) in a block); only the case a=i+1,b=j is printed.

NODE: thm:1.12#upper-bound
KIND: step
TITLE: Upper bound in (1.12): P[max_{1<=i<=j<=n} SDP_{G_{0,n}}(i,j)>n^{1/3}(log n)^8]=O_n(n^{-p})
STATEMENT_SOURCE: source/paper.txt#sec7.3-1@L4705-L4740
PROOF_SOURCE: source/paper.txt#sec7.3-1@L4705-L4740
CONTRACT_ID: G.thm-1.12-upper-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B=(L,R) two-sided planar Brownian motion with identity covariance (def:IsTwoSidedPlanarBM); G_{i,j} the directed induced sqrt2-mated-CRT map on the points i+1..j via (1.11) (def:matedCond, def:MatedCRTVertex)
SOURCE_QUANTIFIERS: p>0
SOURCE_CONCLUSION: for each p>0, P[max_{1<=i<=j<=n}SDP_{G_{0,n}}(i,j)>=n^{1/3}(log n)^8]=O_n(n^{-p})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:7.25, eq:7.26
ROUTES: -
ROUTE_FOR: -
EDGE: eq:7.25 | source/paper.txt#sec7.3-1@L4740-L4740 | upper bound for the blocks
EDGE: eq:7.26 | source/paper.txt#sec7.3-1@L4738-L4740 | identifies SDP_{G_{i,j}}(i+1,j) with SDP_{G_{0,n}}(i+1,j)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Pairs (i',j) with i'=i+1: all 1<=i'<=j<=n except i'>j trivial (sdp(j,j)=0).

NODE: eq:7.27#shift-u0-u1
KIND: step
TITLE: SDP_{m_{0,n}}(u_1,u_j)>=SDP_{m_{0,n}}(u_0,u_j)-1 (u_0->u_1 is a dart or u_0=u_1)
STATEMENT_SOURCE: source/paper.txt#eq7.27@L4746-L4747
PROOF_SOURCE: source/paper.txt#eq7.27@L4746-L4747
CONTRACT_ID: G.eq-7.27-shift-u0-u1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: 1<=j<=n
SOURCE_CONCLUSION: either u_0=u_1 or there is a directed edge u_0->u_1 in E_{0,n} (time pair (0,1) by AUTO-4); hence SDP(u_1,u_j)>=SDP(u_0,u_j)-1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:time-pair, def:time-pair#window-rule
ROUTES: -
ROUTE_FOR: -
EDGE: def:time-pair | source/paper.txt#eq7.27@L4746-L4747 | time pair (0,1): u_0->u_1 is the red dart (steps E, W) or u_0=u_1 (steps N, S)
EDGE: def:time-pair#window-rule | source/paper.txt#eq7.27@L4746-L4747 | AUTO-4: the dart with time pair (0,1) lies in E_{0,n} (0<=0<1<=n)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S5-T4: justifies the '-1' in (7.27). Needed because Thm 6.4(2) is about u_0 while the maximum in (7.27) is over 1<=i<=j<=n.

NODE: eq:7.27
KIND: display
TITLE: Thm 6.4(2): P[max_{1<=i<=j<=n}SDP_{m_{0,n}}(u_i,u_j)>=A^{-1}n^{1/3}-1]>=1-delta
STATEMENT_SOURCE: source/paper.txt#eq7.27@L4742-L4747
PROOF_SOURCE: source/paper.txt#eq7.27@L4742-L4747
CONTRACT_ID: G.eq-7.27
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: for each delta>0 exists A=A(delta)>1; for n>=N(delta)
SOURCE_CONCLUSION: for each delta>0 there is A=A(delta)>1 such that for each n>=N(delta), with probability at least 1-delta, max_{1<=i<=j<=n}SDP_{m_{0,n}}(u_i,u_j)>=A^{-1}n^{1/3}-1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:6.4, eq:7.27#shift-u0-u1
ROUTES: -
ROUTE_FOR: -
EDGE: thm:6.4 | source/paper.txt#eq7.27@L4742-L4744 | conclusion (2) of Theorem 6.4: exists u_i with SDP(u_0,u_i)>=A^{-1}n^{1/3}
EDGE: eq:7.27#shift-u0-u1 | source/paper.txt#eq7.27@L4746-L4747 | -1 shift from u_0 to u_1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Only conclusion (2) of Thm 6.4 is used here. S5-Q2: Thm 6.4 as frozen is the conjunction (1)&(2) with probability 1-delta; (2) alone has probability >=1-delta.

NODE: eq:7.28
KIND: display
TITLE: Props 7.1 and 7.2: SDP_{G_{0,n}}(i,j)>=C^{-1}(log n)^{-4}SDP_{m_{0,n}}(u_i,u_j) for all 1<=i<j<=n
STATEMENT_SOURCE: source/paper.txt#eq7.28@L4749-L4754
PROOF_SOURCE: source/paper.txt#eq7.28@L4749-L4754
CONTRACT_ID: G.eq-7.28
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map); B=(L,R) two-sided planar Brownian motion with identity covariance (def:IsTwoSidedPlanarBM); G_{i,j} the directed induced sqrt2-mated-CRT map on the points i+1..j via (1.11) (def:matedCond, def:MatedCRTVertex)
SOURCE_QUANTIFIERS: p>0; exists C=C(p); n-th coupling on Z|[0,n] and B|[0,n]
SOURCE_CONCLUSION: there is a sequence of couplings such that for each p>0 there is C=C(p) with probability 1-O_n(n^{-p}): SDP_{G_{0,n}}(i,j)>=C^{-1}(log n)^{-4}SDP_{m_{0,n}}(u_i,u_j) for all 1<=i<j<=n
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:7.1, prop:7.2, thm:1.12#marginal-transfer
ROUTES: -
ROUTE_FOR: -
EDGE: prop:7.1 | source/paper.txt#eq7.28@L4749-L4750 | first inequality of (7.1) (holds a.s.)
EDGE: prop:7.2 | source/paper.txt#eq7.28@L4749-L4750 | c_8^{-1}(log n)^{-3}SDP_{t*_{0,n}}(i*,j*)<=SDP_{G_{0,n}}(i,j)
EDGE: thm:1.12#marginal-transfer | source/paper.txt#eq7.28@L4750-L4752 | same coupling space for both events
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Only the first inequality of (7.1) (no log factor) and the lower bound of the G-inequality in (7.8) are used; the printed exponent (log n)^{-4} is weaker than the (log n)^{-3} that follows (S5 B.8); any exponent <17/4-... works.

NODE: eq:7.29
KIND: display
TITLE: lim_{n->infty} P[max_{1<=i<=j<=n}SDP_{G_{0,n}}(i,j)<=n^{1/3}(log n)^{-17/4}]=0
STATEMENT_SOURCE: source/paper.txt#eq7.29@L4756-L4759
PROOF_SOURCE: source/paper.txt#eq7.29@L4756-L4759
CONTRACT_ID: G.eq-7.29
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B=(L,R) two-sided planar Brownian motion with identity covariance (def:IsTwoSidedPlanarBM); G_{i,j} the directed induced sqrt2-mated-CRT map on the points i+1..j via (1.11) (def:matedCond, def:MatedCRTVertex)
SOURCE_QUANTIFIERS: n->infty
SOURCE_CONCLUSION: lim_{n->infty}P[max_{1<=i<=j<=n}SDP_{G_{0,n}}(i,j)<=n^{1/3}(log n)^{-17/4}]=0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:7.27, eq:7.28, thm:1.12#marginal-transfer
ROUTES: -
ROUTE_FOR: -
EDGE: eq:7.27 | source/paper.txt#eq7.29@L4756-L4756 | lower bound for the Mullin map with probability 1-delta
EDGE: eq:7.28 | source/paper.txt#eq7.29@L4756-L4756 | transfer to G_{0,n} with factor C^{-1}(log n)^{-4}
EDGE: thm:1.12#marginal-transfer | source/paper.txt#eq7.29@L4756-L4758 | transfer from the coupling space to the law of G_{0,n}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter choice: delta arbitrary, limsup<=delta+0 then delta->0; exponent arithmetic 17/4>4 (A^{-1}n^{1/3}-1)/(C(log n)^4)>n^{1/3}(log n)^{-17/4} for n large. Limit interchange: delta -> 0 after n -> infty.

NODE: eq:7.30
KIND: display
TITLE: Applying (7.29) with n replaced by K_n=[n/(log n)^2]: lim P[max_{1<=i<=j<=K_n}SDP_{G_{0,K_n}}(i,j)<=n^{1/3}(log n)^{-5}]=0
STATEMENT_SOURCE: source/paper.txt#eq7.30@L4765-L4769
PROOF_SOURCE: source/paper.txt#eq7.30@L4765-L4769
CONTRACT_ID: G.eq-7.30
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B=(L,R) two-sided planar Brownian motion with identity covariance (def:IsTwoSidedPlanarBM); G_{i,j} the directed induced sqrt2-mated-CRT map on the points i+1..j via (1.11) (def:matedCond, def:MatedCRTVertex)
SOURCE_QUANTIFIERS: n->infty; K_n=[n/(log n)^2]
SOURCE_CONCLUSION: lim_{n->infty}P[max_{1<=i<=j<=K_n}SDP_{G_{0,K_n}}(i,j)<=n^{1/3}(log n)^{-5}]=0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:7.29
ROUTES: -
ROUTE_FOR: -
EDGE: eq:7.29 | source/paper.txt#eq7.30@L4765-L4767 | applied along the subsequence K_n->infty
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter choice K_n; exponent arithmetic 5>17/4+2/3 (59/12<5): K_n^{1/3}(log K_n)^{-17/4}>=n^{1/3}(log n)^{-59/12}(1+o(1))>n^{1/3}(log n)^{-5} (S5 B.8).

NODE: eq:7.31
KIND: display
TITLE: Independent blocks: P[all (log n)^2 blocks have max<=n^{1/3}(log n)^{-5}]=O_n((1/2)^{(log n)^2})=O_n(n^{-p})
STATEMENT_SOURCE: source/paper.txt#eq7.31@L4771-L4780
PROOF_SOURCE: source/paper.txt#eq7.31@L4771-L4780
CONTRACT_ID: G.eq-7.31
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B=(L,R) two-sided planar Brownian motion with identity covariance (def:IsTwoSidedPlanarBM); G_{i,j} the directed induced sqrt2-mated-CRT map on the points i+1..j via (1.11) (def:matedCond, def:MatedCRTVertex)
SOURCE_QUANTIFIERS: p>0; blocks a=1..[(log n)^2], each of length K_n
SOURCE_CONCLUSION: for each p>0, P[max_{(a-1)K_n+1<=i<=j<=aK_n}SDP_{G_{(a-1)K_n,aK_n}}(i,j)<=n^{1/3}(log n)^{-5} for all 1<=a<=[(log n)^2]]=O_n((1/2)^{(log n)^2})=O_n(n^{-p})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:7.30, thm:1.12#window-law, def:IsTwoSidedPlanarBM
ROUTES: -
ROUTE_FOR: -
EDGE: eq:7.30 | source/paper.txt#eq7.31@L4774-L4776 | each block fails with probability <=1/2 for n large
EDGE: thm:1.12#window-law | source/paper.txt#eq7.31@L4771-L4774 | G_{(a-1)K_n,aK_n} determined by the increments of B in its block: same law as G_{0,K_n}, independent over disjoint blocks
EDGE: def:IsTwoSidedPlanarBM | source/paper.txt#eq7.31@L4773-L4775 | independence and stationarity of increments of B
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Disjoint blocks inside [0,n]: [(log n)^2]K_n<=n. Product of probabilities <=2^{-[(log n)^2]}=n^{-(log 2)log n}(1+o(1))=O(n^{-p}) for every p (S5 B.8).

NODE: thm:1.12#lower-bound
KIND: step
TITLE: Lower bound in (1.12): P[max_{1<=i<=j<=n}SDP_{G_{0,n}}(i,j)<=n^{1/3}(log n)^{-5}]=O_n(n^{-p})
STATEMENT_SOURCE: source/paper.txt#sec7.3-2@L4742-L4782
PROOF_SOURCE: source/paper.txt#sec7.3-2@L4742-L4782
CONTRACT_ID: G.thm-1.12-lower-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B=(L,R) two-sided planar Brownian motion with identity covariance (def:IsTwoSidedPlanarBM); G_{i,j} the directed induced sqrt2-mated-CRT map on the points i+1..j via (1.11) (def:matedCond, def:MatedCRTVertex)
SOURCE_QUANTIFIERS: p>0
SOURCE_CONCLUSION: for each p>0, P[max_{1<=i<=j<=n}SDP_{G_{0,n}}(i,j)<=n^{1/3}(log n)^{-5}]=O_n(n^{-p})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:7.31, eq:7.26
ROUTES: -
ROUTE_FOR: -
EDGE: eq:7.31 | source/paper.txt#sec7.3-2@L4782-L4782 | each block has a large distance except with probability O_n(n^{-p})
EDGE: eq:7.26 | source/paper.txt#sec7.3-2@L4782-L4782 | SDP_{G_{block}}(i,j)=SDP_{G_{0,n}}(i,j) for i,j in the block (monotone paths)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: the paragraph (7.31)+(7.26) uses SDP_{G_{block}}(i,j)=SDP_{G_{0,n}}(i,j) for all i<=j in the block (general endpoints), while the printed (7.26) is for the endpoints i+1,j only; same argument (monotone paths, edges inside [i+1,j] coincide), not written in the source. The max over (a-1)K_n+1<=i<=j<=aK_n of SDP_{G_{0,n}}(i,j) is a lower bound for the global max.

NODE: thm:1.12#proof
KIND: step
TITLE: Proof of Theorem 1.12 (§7.3 (1) and (2)): assembly
STATEMENT_SOURCE: source/paper.txt#sec7.3@L4697-L4782
PROOF_SOURCE: source/paper.txt#sec7.3@L4697-L4782
CONTRACT_ID: G.thm-1.12-proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: B=(L,R) two-sided planar Brownian motion with identity covariance (def:IsTwoSidedPlanarBM); G_{i,j} the directed induced sqrt2-mated-CRT map on the points i+1..j via (1.11) (def:matedCond, def:MatedCRTVertex)
SOURCE_QUANTIFIERS: p>0; n in Z+
SOURCE_CONCLUSION: for each p>0: P[n^{1/3}(log n)^{-5}<=max_{1<=i<=j<=n}SDP_{G_{0,n}}(i,j)<=n^{1/3}(log n)^8]=1-O_n(n^{-p})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.12#upper-bound, thm:1.12#lower-bound
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.12#upper-bound | source/paper.txt#sec7.3@L4740-L4740 | upper bound in (1.12)
EDGE: thm:1.12#lower-bound | source/paper.txt#sec7.3@L4782-L4782 | lower bound in (1.12)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node for the proof of Thm 1.12 (statement owned by slice A, thm:1.12; the root depends on this node). Union of the two failure events. Uses Theorems 6.1, 6.4 and Props 7.1, 7.2 through the nodes above. Frozen thm_1_12 states the lower bound as an existential and the upper bound as a universal over pairs of MatedCRTVertex of the process on [0,n] (vertices {1..n}).

NODE: thm:1.10#ims-window-law
KIND: step
TITLE: MS~_{i,j} is determined by Z~|[i,j]; law, independence over disjoint blocks, monotone paths
STATEMENT_SOURCE: source/paper.txt#sec7.3-3@L4784-L4789
PROOF_SOURCE: source/paper.txt#sec7.3-3@L4784-L4789
CONTRACT_ID: G.thm-1.10-ims-window-law
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z~=(L~,R~) pair of independent bi-infinite simple random walks on Z, equal to (0,0) at time 0
SOURCE_QUANTIFIERS: integers i<j
SOURCE_CONCLUSION: the directed induced open meandric system (MS~_{i,j},E~_{i,j}) is determined by the increments of Z~ on [i,j] via (7.7); it has the law of MS~_{0,j-i} shifted; maps over disjoint blocks are independent; directed paths only go in increasing order and E~_{i,j} contains all directed edges of E~_{-infty,infty} with both endpoints in [i+1,j], so SDP_{MS~_{i,j}}(a,b)=SDP_{MS~_{0,n}}(a,b) for i+1<=a<=b<=j
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:7.7, def:infinite-meandric-system
ROUTES: -
ROUTE_FOR: -
EDGE: eq:7.7 | source/paper.txt#sec7.3-3@L4784-L4789 | edge criterion reads Z~ only on [a-1,b]
EDGE: def:infinite-meandric-system | source/paper.txt#sec7.3-3@L4784-L4789 | induced open meandric system and its orientation
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Analogue of thm:1.12#window-law and eq:7.26 for MS~; implicit in 'the verbatim proof'.

NODE: eq:7.32
KIND: display
TITLE: IMS upper bound: P[max_{1<=i<=j<=2n}SDP_{MS~_{0,2n}}(i,j)>=n^{1/3}(log n)^8]=O_n(n^{-p})
STATEMENT_SOURCE: source/paper.txt#eq7.32@L4784-L4796
PROOF_SOURCE: source/paper.txt#eq7.32@L4784-L4796
CONTRACT_ID: G.eq-7.32
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z~ as in thm:1.10#ims-window-law; couplings of Prop 7.2 with n replaced by 2n; all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: p>0
SOURCE_CONCLUSION: for each p>0, P[max_{1<=i<=j<=2n}SDP_{MS~_{0,2n}}(i,j)>=n^{1/3}(log n)^8]=O_n(n^{-p})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.12#upper-bound, thm:6.1, prop:7.1, prop:7.2, thm:1.10#ims-window-law, eq:7.25#uniform-in-block-length, thm:1.12#marginal-transfer
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.12#upper-bound | source/paper.txt#eq7.32@L4784-L4791 | 'the verbatim proof in (1)' with n->2n, B->Z~, G->MS~ (template: (7.22)-(7.26) are redone for MS~ and are not logical prerequisites)
EDGE: thm:6.1 | source/paper.txt#eq7.32@L4784-L4791 | (7.22) at size 2n (threshold (2n)^{1/3}(log 2n)^{11/3}, absorbed by the slack in (log n)^8)
EDGE: prop:7.1 | source/paper.txt#eq7.32@L4784-L4791 | (7.23) at size 2n
EDGE: prop:7.2 | source/paper.txt#eq7.32@L4784-L4791 | MS~-inequality of (7.8): SDP_{MS~_{0,2n}}(1,2n)<=c_8(log n)^3 SDP_{t*_{0,2n}}(1*,(2n)*)
EDGE: thm:1.10#ims-window-law | source/paper.txt#eq7.32@L4784-L4791 | stationarity of Z~ and monotone paths, as eq:7.25 and eq:7.26
EDGE: eq:7.25#uniform-in-block-length | source/paper.txt#eq7.32@L4784-L4791 | the same uniformity step in the union over blocks
EDGE: thm:1.12#marginal-transfer | source/paper.txt#eq7.32@L4784-L4791 | events about Z/[0,2n] (Prop 7.1, Thm 6.1) and Z~/[0,2n] (MS~) live on the same coupling space
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source: 'the verbatim proof in (1)'. S5 B.8: size 2n for Thm 6.1 changes constants by 2^{1/3}, absorbed by the slack; S5 appendix: the 'verbatim' step must be read for the maximum over all pairs (via union bound), not for sdp(1,2n) of the conditioned object.

NODE: eq:7.33
KIND: display
TITLE: IMS lower bound: P[max_{1<=i<=j<=2n}SDP_{MS~_{0,2n}}(i,j)<=n^{1/3}(log n)^{-5}]=O_n(n^{-p})
STATEMENT_SOURCE: source/paper.txt#eq7.33@L4798-L4803
PROOF_SOURCE: source/paper.txt#eq7.33@L4798-L4803
CONTRACT_ID: G.eq-7.33
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z~ as in thm:1.10#ims-window-law; couplings of Prop 7.2 with n replaced by 2n; all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 via the Mullin bijection (Section 7 setting, supplied by def:fui-mullin-triangulation and def:fui-mullin-map)
SOURCE_QUANTIFIERS: p>0
SOURCE_CONCLUSION: for each p>0, P[max_{1<=i<=j<=2n}SDP_{MS~_{0,2n}}(i,j)<=n^{1/3}(log n)^{-5}]=O_n(n^{-p})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.12#lower-bound, thm:6.4, eq:7.27#shift-u0-u1, prop:7.1, prop:7.2, thm:1.10#ims-window-law, thm:1.12#marginal-transfer
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.12#lower-bound | source/paper.txt#eq7.33@L4798-L4799 | 'the verbatim proof in (2)' with n->2n, B->Z~, G->MS~ (template for (7.28)-(7.31))
EDGE: thm:6.4 | source/paper.txt#eq7.33@L4798-L4799 | (7.27) at size 2n
EDGE: prop:7.1 | source/paper.txt#eq7.33@L4798-L4799 | first inequality of (7.1) at size 2n
EDGE: prop:7.2 | source/paper.txt#eq7.33@L4798-L4799 | MS~ lower inequality of (7.8)
EDGE: thm:1.10#ims-window-law | source/paper.txt#eq7.33@L4798-L4799 | independence/stationarity over blocks; monotone paths
EDGE: eq:7.27#shift-u0-u1 | source/paper.txt#eq7.33@L4798-L4799 | the -1 shift from u_0 to u_1 in (7.27) at size 2n
EDGE: thm:1.12#marginal-transfer | source/paper.txt#eq7.33@L4798-L4799 | events about Z/[0,2n] and Z~/[0,2n] live on the same coupling space
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source: 'the verbatim proof in (2)'. Replacement of K_n-blocks of length K_{2n} inside [0,2n]; independence of blocks of Z~ (independent increments).

NODE: thm:1.10#dyck-conditioning
KIND: step
TITLE: Conditioned on both L~|[0,2n], R~|[0,2n] being Dyck paths, (MS~_{0,2n},E~) has the law of the directed uniform meandric system of size n
STATEMENT_SOURCE: source/paper.txt#sec7.3-3@L4805-L4813
PROOF_SOURCE: source/paper.txt#sec7.3-3@L4805-L4813
CONTRACT_ID: G.thm-1.10-dyck-conditioning
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z~=(L~,R~) independent simple random walks on Z with Z~(0)=(0,0); D_n = {L~|[0,2n] and R~|[0,2n] are Dyck paths of length 2n}
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: conditional on D_n, (MS~_{0,2n},E~MS_{0,2n}) has the same law as the directed uniform meandric system (MS_n,E^MS_n) of size n
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: claim:7.2#arc-dyck-bijection, def:infinite-meandric-system, def:uniformMeandricSystem, def:1.9
ROUTES: -
ROUTE_FOR: -
EDGE: claim:7.2#arc-dyck-bijection | source/paper.txt#sec7.3-3@L4805-L4813 | Dyck paths <-> arc diagrams via (7.7); uniform Dyck pair gives uniform pair of arc diagrams
EDGE: def:infinite-meandric-system | source/paper.txt#sec7.3-3@L4807-L4809 | MS~_{0,2n} and its orientation
EDGE: def:uniformMeandricSystem | source/paper.txt#sec7.3-3@L4811-L4813 | uniform meandric system of size n: uniform pair of arc diagrams
EDGE: def:1.9 | source/paper.txt#sec7.3-3@L4811-L4813 | planar map and orientation of MS_n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier change infinite -> finite meandric system. SOURCE_GAP: the source asserts the conditional-law identity without proof; needs (a) conditioned on D_n, (L~,R~) is a uniform pair of Dyck paths (all walk paths equiprobable), (b) the window arcs of (7.7) for i,j in [1,2n] coincide with those of the matching associated with the Dyck paths, (c) the orientation and vertex labels match (S5-Q6; checked n<=5).

NODE: thm:1.10#dyck-probability
KIND: step
TITLE: P[D_n]=(C_n/4^n)^2>=c n^{-3} by the Catalan count and Stirling's formula
STATEMENT_SOURCE: source/paper.txt#sec7.3-3@L4815-L4820
PROOF_SOURCE: source/paper.txt#sec7.3-3@L4815-L4820
CONTRACT_ID: G.thm-1.10-dyck-probability
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as thm:1.10#dyck-conditioning
SOURCE_QUANTIFIERS: n in Z+
SOURCE_CONCLUSION: there is an absolute constant c>0 such that for every n in Z+, P[L~|[0,2n] and R~|[0,2n] are both Dyck paths]>=c n^{-3}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dyck-arc-bijection, ext:stirling
ROUTES: -
ROUTE_FOR: -
EDGE: ext:dyck-arc-bijection | source/paper.txt#sec7.3-3@L4815-L4817 | the number of Dyck paths of length 2n is binom(2n,n)/(n+1)
EDGE: ext:stirling | source/paper.txt#sec7.3-3@L4817-L4819 | Stirling's formula (6.20): binom(2n,n)/4^n ~ 1/sqrt(pi n)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Value: P=(C_n/4^n)^2, n^3 P in {0.0625,...,0.318...} (to 1/pi), min 1/16 at n=1 (S5 B.8). 'Absolute constant c for every n' needs the finite-n values below the asymptotic regime handled by positivity.

NODE: thm:1.10#conditional-transfer
KIND: step
TITLE: Transfer of (7.32),(7.33) to the uniform meandric system: P[fail|D_n]<=P[fail]/P[D_n]=O_n(n^{3-p})
STATEMENT_SOURCE: source/paper.txt#sec7.3-3@L4819-L4820
PROOF_SOURCE: source/paper.txt#sec7.3-3@L4819-L4820
CONTRACT_ID: G.thm-1.10-conditional-transfer
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: p>0
SOURCE_QUANTIFIERS: all p (enlarge p by 3)
SOURCE_CONCLUSION: for each p>0, P[not(n^{1/3}(log n)^{-5}<=max_{1<=i<=j<=2n}SDP_{MS_n}(i,j)<=n^{1/3}(log n)^8)]<=P_{(7.32)+(7.33)}[fail]/P[D_n]=O_n(n^{3-p'}) with p'=p+3
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:7.32, eq:7.33, thm:1.10#dyck-conditioning, thm:1.10#dyck-probability
ROUTES: -
ROUTE_FOR: -
EDGE: eq:7.32 | source/paper.txt#sec7.3-3@L4819-L4820 | upper bound (7.32)
EDGE: eq:7.33 | source/paper.txt#sec7.3-3@L4819-L4820 | lower bound (7.33)
EDGE: thm:1.10#dyck-conditioning | source/paper.txt#sec7.3-3@L4805-L4813 | law of MS~_{0,2n} given D_n is MS_n
EDGE: thm:1.10#dyck-probability | source/paper.txt#sec7.3-3@L4819-L4820 | P[D_n]>=c n^{-3}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Parameter choice p'=p+3 (union with the conditioning cost n^3). Points of MS_n are 1..2n; SDP compared for all pairs 1<=i<=j<=2n.

NODE: thm:1.10#proof
KIND: step
TITLE: Proof of Theorem 1.10 (§7.3 (3)): assembly
STATEMENT_SOURCE: source/paper.txt#sec7.3-3@L4784-L4820
PROOF_SOURCE: source/paper.txt#sec7.3-3@L4784-L4820
CONTRACT_ID: G.thm-1.10-proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: directed uniform meandric system (MS_n,E^MS_n) of size n
SOURCE_QUANTIFIERS: p>0; n in Z+
SOURCE_CONCLUSION: for each p>0: P[n^{1/3}(log n)^{-5}<=max_{1<=i<=j<=2n}SDP_{MS_n}(i,j)<=n^{1/3}(log n)^8]=1-O_n(n^{-p})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.10#conditional-transfer
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.10#conditional-transfer | source/paper.txt#sec7.3-3@L4819-L4820 | combining (7.32), (7.33) with the Dyck conditioning gives the upper and lower bound in (1.10)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node for the proof of Thm 1.10 (statement owned by slice A, thm:1.10). Frozen thm_1_10 uses uniformMeandricSystem n and MeandricPoint.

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
EDGE: def:GoodEvent | source/paper.txt#prop7.2-proof@L4579-L4582 | the event E^n(C0) whose probability is 1-O_n(n^{-p}) for the chosen C0 (statement of Lemma 7.3 and the choice of C0)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-G/sonnet
REVIEWER: reviewer-global/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source: 'Choose C0=C0(p) large enough as in the statement of Lemma 7.3.' Parameter/witness choice and application of a conditional theorem: the premises of the frozen lemma_7_3 (IsCouplingSeq, KMTMoment b_0 b_1) are discharged by the coupling of prop:7.2#coupling-existence; C0=max(c_0,1) ensures C0>=1 as required by prop:7.2#deterministic-comparison. Reviewer-added node (replaces the direct lem:7.3 dependency of prop:7.2).


## Coverage

ITEM: inv:heading:L4174
KIND: heading
SOURCE: source/paper.txt#inv:heading:L4174@L4174-L4174
DISPOSITION: EXCLUDED
REASON: heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:cite:L4177:GHS20
KIND: citation
SOURCE: source/paper.txt#inv:cite:L4177:GHS20@L4177-L4177
DISPOSITION: EXCLUDED
REASON: attribution only: 'comparison argument similar to [GHS20]'; the used results of GHS20 are separately cited (ext:ghs20-degree, lem:7.3 chain)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:cite:L4177:KMT76
KIND: citation
SOURCE: source/paper.txt#inv:cite:L4177:KMT76@L4177-L4177
DISPOSITION: NODE ext:kmt
REASON: KMT strong coupling external leaf
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:heading:L4187
KIND: heading
SOURCE: source/paper.txt#inv:heading:L4187@L4187-L4187
DISPOSITION: EXCLUDED
REASON: heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:proposition:7.1
KIND: proposition
SOURCE: source/paper.txt#inv:proposition:7.1@L4190-L4190
DISPOSITION: NODE prop:7.1
REASON: frozen root; proof steps in prop:7.1#* nodes
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:figure:26
KIND: display
SOURCE: source/paper.txt#inv:figure:26@L4196-L4196
DISPOSITION: EXCLUDED
REASON: figure/caption: illustration only; its content is in the text and no proof relies on content shown only in the figure
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:cite:L4254:GHS20
KIND: citation
SOURCE: source/paper.txt#inv:cite:L4254:GHS20@L4254-L4254
DISPOSITION: EXCLUDED
REASON: attribution only: proof 'similar to [GHS20, Section 3.1.3]'; the proof steps are extracted from the paper's own text
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:proof:L4260
KIND: proof-region
SOURCE: source/paper.txt#inv:proof:L4260@L4260-L4260
DISPOSITION: NODE prop:7.1#case-red, prop:7.1#case-blue, prop:7.1#case-green, prop:7.1#edge-projection, prop:7.1#first-inequality, prop:7.1#geodesic-time-pairs, prop:7.1#neighbouring-triangles, prop:7.1#result-A, prop:7.1#result-B, prop:7.1#constant-choice, prop:7.1#second-inequality
REASON: proof of Prop 7.1 split into the first inequality (three cases + projection) and the second inequality (geodesic time pairs, Results A and B, constant choice)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.2
KIND: display
SOURCE: source/paper.txt#inv:eq:7.2@L4288-L4288
DISPOSITION: NODE prop:7.1#degree-bound, prop:7.1#route-ghs20, prop:7.1#route-auto9, prop:7.1#auto9-creation-decomposition, prop:7.1#auto9-geometric, prop:7.1#auto9-union
REASON: event E^n of (7.2); two routes for its probability
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:cite:L4290:GHS20
KIND: citation
SOURCE: source/paper.txt#inv:cite:L4290:GHS20@L4290-L4290
DISPOSITION: NODE ext:ghs20-degree, prop:7.1#route-ghs20
REASON: the cited degree bound [GHS20, Lemma 3.4]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:cite:L4296:GHS20
KIND: citation
SOURCE: source/paper.txt#inv:cite:L4296:GHS20@L4296-L4296
DISPOSITION: NODE prop:7.1#ghs20-transfer, ext:ghs20-degree
REASON: footnote 7: dictionary between [GHS20, Lemma 3.4] and the one-sided setting (SOURCE_GAP S5-P4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:cite:L4299:GHS20
KIND: citation
SOURCE: source/paper.txt#inv:cite:L4299:GHS20@L4299-L4299
DISPOSITION: NODE prop:7.1#ghs20-transfer, ext:ghs20-degree
REASON: footnote 7: dictionary between [GHS20, Lemma 3.4] and the one-sided setting (SOURCE_GAP S5-P4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:cite:L4300:GHS20
KIND: citation
SOURCE: source/paper.txt#inv:cite:L4300:GHS20@L4300-L4300
DISPOSITION: NODE prop:7.1#ghs20-transfer, ext:ghs20-degree
REASON: footnote 7: dictionary between [GHS20, Lemma 3.4] and the one-sided setting (SOURCE_GAP S5-P4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:cite:L4301:GHS20
KIND: citation
SOURCE: source/paper.txt#inv:cite:L4301:GHS20@L4301-L4301
DISPOSITION: NODE prop:7.1#ghs20-transfer, ext:ghs20-degree
REASON: footnote 7: dictionary between [GHS20, Lemma 3.4] and the one-sided setting (SOURCE_GAP S5-P4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:cite:L4302:GHS20
KIND: citation
SOURCE: source/paper.txt#inv:cite:L4302:GHS20@L4302-L4302
DISPOSITION: NODE prop:7.1#ghs20-transfer, ext:ghs20-degree
REASON: footnote 7: dictionary between [GHS20, Lemma 3.4] and the one-sided setting (SOURCE_GAP S5-P4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:cite:L4305:GHS20
KIND: citation
SOURCE: source/paper.txt#inv:cite:L4305:GHS20@L4305-L4305
DISPOSITION: NODE prop:7.1#ghs20-transfer, ext:ghs20-degree
REASON: footnote 7: dictionary between [GHS20, Lemma 3.4] and the one-sided setting (SOURCE_GAP S5-P4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:figure:27
KIND: display
SOURCE: source/paper.txt#inv:figure:27@L4309-L4309
DISPOSITION: EXCLUDED
REASON: figure/caption: illustration only; its content is in the text and no proof relies on content shown only in the figure
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.3
KIND: display
SOURCE: source/paper.txt#inv:eq:7.3@L4328-L4328
DISPOSITION: NODE prop:7.1#geodesic-time-pairs
REASON: ordering (7.3) of the time pairs of a geodesic, from Lemma 2.13
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:heading:L4390
KIND: heading
SOURCE: source/paper.txt#inv:heading:L4390@L4390-L4390
DISPOSITION: EXCLUDED
REASON: heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:cite:L4393:KMT76
KIND: citation
SOURCE: source/paper.txt#inv:cite:L4393:KMT76@L4393-L4393
DISPOSITION: NODE ext:kmt
REASON: KMT strong coupling external leaf
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.4
KIND: display
SOURCE: source/paper.txt#inv:eq:7.4@L4407-L4407
DISPOSITION: NODE eq:7.4
REASON: red-edge criterion
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.5
KIND: display
SOURCE: source/paper.txt#inv:eq:7.5@L4415-L4415
DISPOSITION: NODE eq:7.5
REASON: blue-edge criterion
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.6
KIND: display
SOURCE: source/paper.txt#inv:eq:7.6@L4422-L4422
DISPOSITION: NODE eq:7.6, eq:7.6#green-edge
REASON: adjacency criterion of the discrete mated map; green case split off
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:cite:L4440:KMT76
KIND: citation
SOURCE: source/paper.txt#inv:cite:L4440:KMT76@L4440-L4440
DISPOSITION: NODE ext:kmt
REASON: KMT strong coupling external leaf
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.7
KIND: display
SOURCE: source/paper.txt#inv:eq:7.7@L4467-L4467
DISPOSITION: NODE eq:7.7
REASON: arc criterion of the uniform infinite meandric system
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:figure:28
KIND: display
SOURCE: source/paper.txt#inv:figure:28@L4475-L4475
DISPOSITION: EXCLUDED
REASON: figure/caption: illustration only; its content is in the text and no proof relies on content shown only in the figure
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:proposition:7.2
KIND: proposition
SOURCE: source/paper.txt#inv:proposition:7.2@L4506-L4506
DISPOSITION: NODE prop:7.2, def:IsCouplingSeq
REASON: frozen root and the frozen coupling-structure definition
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:cite:L4524:GHS20
KIND: citation
SOURCE: source/paper.txt#inv:cite:L4524:GHS20@L4524-L4524
DISPOSITION: EXCLUDED
REASON: attribution only: proof 'very similar to [GHS20, Theorem 2.1]'; the steps are extracted from the paper's own proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:cite:L4526:GHS20
KIND: citation
SOURCE: source/paper.txt#inv:cite:L4526:GHS20@L4526-L4526
DISPOSITION: EXCLUDED
REASON: attribution only: 'term and notation different from [GHS20]'
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:proof:L4528
KIND: proof-region
SOURCE: source/paper.txt#inv:proof:L4528@L4528-L4528
DISPOSITION: NODE prop:7.2#kmt-application, prop:7.2#coupling-glue, prop:7.2#coupling-existence, prop:7.2#apply-lemma-7.3, prop:7.2#path-substitution, prop:7.2#deterministic-comparison, prop:7.2
REASON: proof of Prop 7.2: coupling and setup, application of Lemma 7.3 with the parameter choice C0=C0(p), c_8=C0^3, and the four steps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:cite:L4531:KMT76
KIND: citation
SOURCE: source/paper.txt#inv:cite:L4531:KMT76@L4531-L4531
DISPOSITION: NODE ext:kmt, prop:7.2#kmt-application
REASON: [Zai98, Theorem 1.3] applied to sqrt2 Z and Z~
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.9
KIND: display
SOURCE: source/paper.txt#inv:eq:7.9@L4540-L4540
DISPOSITION: NODE def:KMTMoment
REASON: exponential-moment property of the coupling
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.10
KIND: display
SOURCE: source/paper.txt#inv:eq:7.10@L4552-L4552
DISPOSITION: NODE def:GoodEvent
REASON: condition (1) of E^n
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.11
KIND: display
SOURCE: source/paper.txt#inv:eq:7.11@L4557-L4557
DISPOSITION: NODE def:GoodEvent, lem:7.3#cond2-oscillation, ext:gaussian-tail
REASON: condition (2) of E^n and its probability bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.12
KIND: display
SOURCE: source/paper.txt#inv:eq:7.12@L4563-L4563
DISPOSITION: NODE def:Cond3
REASON: hypothesis of condition (3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.13
KIND: display
SOURCE: source/paper.txt#inv:eq:7.13@L4570-L4570
DISPOSITION: NODE def:Cond3
REASON: conclusion of condition (3), AUTO-10 cell reading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:cite:L4575:GHS20
KIND: citation
SOURCE: source/paper.txt#inv:cite:L4575:GHS20@L4575-L4575
DISPOSITION: NODE lem:7.3#ghs20-reading
REASON: E^n is that of [GHS20] with changes of constants
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:cite:L4576:GHS20
KIND: citation
SOURCE: source/paper.txt#inv:cite:L4576:GHS20@L4576-L4576
DISPOSITION: NODE lem:7.3#ghs20-reading
REASON: interval [-n,n] changed to [0,n]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:cite:L4577:GHS20
KIND: citation
SOURCE: source/paper.txt#inv:cite:L4577:GHS20@L4577-L4577
DISPOSITION: NODE lem:7.3#ghs20-reading, lem:7.3#union-assembly
REASON: 'follows from the same proof' of [GHS20, Lemma 2.2]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:lemma:7.3
KIND: lemma
SOURCE: source/paper.txt#inv:lemma:7.3@L4579-L4579
DISPOSITION: NODE lem:7.3, lem:7.3#union-assembly, lem:7.3#cond1-kmt, lem:7.3#cond2-oscillation, lem:7.3#cond3-reduction, lem:7.3#cond3-count, lem:7.3#bm-bad-cell, lem:7.3#bad-cell-counting, lem:7.3#bad-cell-trial, lem:7.3#bad-cell-tail
REASON: frozen root with the GHS20 proof extracted from planar-map-dist-final.tex (lem-sg-map-event, lem-bm-bad-cell)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:cite:L4579:GHS20
KIND: citation
SOURCE: source/paper.txt#inv:cite:L4579:GHS20@L4579-L4579
DISPOSITION: NODE lem:7.3
REASON: statement of Lemma 7.3 is [GHS20, Lemma 2.2]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:figure:29
KIND: display
SOURCE: source/paper.txt#inv:figure:29@L4596-L4596
DISPOSITION: EXCLUDED
REASON: figure/caption: illustration only; its content is in the text and no proof relies on content shown only in the figure
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.14
KIND: display
SOURCE: source/paper.txt#inv:eq:7.14@L4605-L4605
DISPOSITION: NODE prop:7.2#1-band
REASON: arc condition for L~
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.15
KIND: display
SOURCE: source/paper.txt#inv:eq:7.15@L4611-L4611
DISPOSITION: NODE prop:7.2#1-VL-cardinality
REASON: the set VL
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.16
KIND: display
SOURCE: source/paper.txt#inv:eq:7.16@L4617-L4617
DISPOSITION: NODE prop:7.2#1-band
REASON: band estimate on E^n
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.17
KIND: display
SOURCE: source/paper.txt#inv:eq:7.17@L4623-L4623
DISPOSITION: NODE prop:7.2#1-band
REASON: inclusion of VL in the level set
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.18
KIND: display
SOURCE: source/paper.txt#inv:eq:7.18@L4630-L4630
DISPOSITION: NODE prop:7.2#1-consecutive
REASON: consecutive points of VL; equality via the lattice remark (SOURCE_GAP S5-T3(iii))
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.19
KIND: display
SOURCE: source/paper.txt#inv:eq:7.19@L4660-L4660
DISPOSITION: NODE prop:7.2#step3-g-to-dm
REASON: edge of G_{0,n} implies (7.19)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.20
KIND: display
SOURCE: source/paper.txt#inv:eq:7.20@L4677-L4677
DISPOSITION: NODE prop:7.2#step4-dm-to-g
REASON: edge of t*_{0,n} implies (7.20)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.21
KIND: display
SOURCE: source/paper.txt#inv:eq:7.21@L4683-L4683
DISPOSITION: NODE prop:7.2#step4-dm-to-g
REASON: the set VL of step (4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:heading:L4693
KIND: heading
SOURCE: source/paper.txt#inv:heading:L4693@L4693-L4693
DISPOSITION: EXCLUDED
REASON: heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:proof:L4697
KIND: proof-region
SOURCE: source/paper.txt#inv:proof:L4697@L4697-L4697
DISPOSITION: NODE thm:1.12#proof, thm:1.10#proof, thm:1.12#upper-bound, thm:1.12#lower-bound, thm:1.12#window-law, thm:1.12#marginal-transfer, thm:1.10#ims-window-law, thm:1.10#dyck-conditioning, thm:1.10#dyck-probability, thm:1.10#conditional-transfer, eq:7.27#shift-u0-u1, eq:7.25#uniform-in-block-length
REASON: proof of Theorems 1.10 and 1.12: three parts (1),(2),(3) with assembly nodes
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.22
KIND: display
SOURCE: source/paper.txt#inv:eq:7.22@L4708-L4708
DISPOSITION: NODE eq:7.22
REASON: Theorem 6.1 with C=(log n)^{5/3}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.24
KIND: display
SOURCE: source/paper.txt#inv:eq:7.24@L4721-L4721
DISPOSITION: NODE eq:7.24, eq:7.23
REASON: combination of (7.22) and (7.23) (the unnumbered display (7.23) is eq:7.23)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.25
KIND: display
SOURCE: source/paper.txt#inv:eq:7.25@L4728-L4728
DISPOSITION: NODE eq:7.25, eq:7.25#uniform-in-block-length
REASON: stationarity and union bound (SOURCE_GAP S5-P5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.26
KIND: display
SOURCE: source/paper.txt#inv:eq:7.26@L4738-L4738
DISPOSITION: NODE eq:7.26
REASON: SDP equality for the induced map
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.27
KIND: display
SOURCE: source/paper.txt#inv:eq:7.27@L4746-L4746
DISPOSITION: NODE eq:7.27, eq:7.27#shift-u0-u1
REASON: Thm 6.4(2) with the -1 shift (S5-T4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.28
KIND: display
SOURCE: source/paper.txt#inv:eq:7.28@L4754-L4754
DISPOSITION: NODE eq:7.28
REASON: Props 7.1 and 7.2 lower bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.29
KIND: display
SOURCE: source/paper.txt#inv:eq:7.29@L4758-L4758
DISPOSITION: NODE eq:7.29
REASON: limit statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.30
KIND: display
SOURCE: source/paper.txt#inv:eq:7.30@L4768-L4768
DISPOSITION: NODE eq:7.30
REASON: K_n subsequence
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.31
KIND: display
SOURCE: source/paper.txt#inv:eq:7.31@L4778-L4778
DISPOSITION: NODE eq:7.31
REASON: independent blocks
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.32
KIND: display
SOURCE: source/paper.txt#inv:eq:7.32@L4793-L4793
DISPOSITION: NODE eq:7.32
REASON: IMS upper bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:eq:7.33
KIND: display
SOURCE: source/paper.txt#inv:eq:7.33@L4801-L4801
DISPOSITION: NODE eq:7.33
REASON: IMS lower bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:L4181:setting
KIND: proof-region
SOURCE: source/paper.txt#inv:L4181:setting@L4181-L4185
DISPOSITION: EXCLUDED
REASON: section-wide setting (all maps coupled through the same one-sided walk Z): recorded as the hypothesis package SOURCE_HYPOTHESES at each consuming node (EXTRACTION_SPEC section 4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:L4205:fui-discrete-mated-map
KIND: definition
SOURCE: source/paper.txt#inv:L4205:fui-discrete-mated-map@L4205-L4234
DISPOSITION: NODE def:fui-discrete-mated-map, def:MatedVertex
REASON: unlabeled definition of the FUI discrete mated map, its orientation and the induced discrete mated maps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:L4247:eq-7.1
KIND: display
SOURCE: source/paper.txt#inv:L4247:eq-7.1@L4244-L4248
DISPOSITION: NODE prop:7.1
REASON: display (7.1) is the conclusion of Prop 7.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:L4295:footnote-7
KIND: proof-region
SOURCE: source/paper.txt#inv:L4295:footnote-7@L4295-L4305
DISPOSITION: NODE prop:7.1#ghs20-transfer, prop:7.1#route-ghs20
REASON: footnote 7: explanation of [GHS20, Lemma 3.4]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:L4332:result-A
KIND: proof-region
SOURCE: source/paper.txt#inv:L4332:result-A@L4332-L4371
DISPOSITION: NODE prop:7.1#result-A, prop:7.1#neighbouring-triangles
REASON: Result A and its proof (consecutive triangles are neighbouring)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:L4338:result-B
KIND: proof-region
SOURCE: source/paper.txt#inv:L4338:result-B@L4338-L4380
DISPOSITION: NODE prop:7.1#result-B
REASON: Result B and its proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:L4381:conclusion-7.1
KIND: proof-region
SOURCE: source/paper.txt#inv:L4381:conclusion-7.1@L4381-L4388
DISPOSITION: NODE prop:7.1#second-inequality, prop:7.1#constant-choice
REASON: conclusion of the second inequality, c_7=2C
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:L4428:window-determined
KIND: proof-region
SOURCE: source/paper.txt#inv:L4428:window-determined@L4428-L4431
DISPOSITION: NODE eq:7.6#window-determined
REASON: induced discrete mated maps are determined by Z on [i,j]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:L4433:dyck-standard-fact
KIND: proof-region
SOURCE: source/paper.txt#inv:L4433:dyck-standard-fact@L4433-L4439
DISPOSITION: NODE claim:7.2#arc-dyck-bijection, ext:dyck-arc-bijection
REASON: arc diagrams <-> Dyck paths (standard fact), form (7.7)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:L4445:infinite-meandric-system
KIND: definition
SOURCE: source/paper.txt#inv:L4445:infinite-meandric-system@L4445-L4490
DISPOSITION: NODE def:infinite-meandric-system, eq:7.7
REASON: unlabeled definition of the (uniform) infinite meandric system and the induced open meandric systems
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:L4492:three-maps
KIND: proof-region
SOURCE: source/paper.txt#inv:L4492:three-maps@L4492-L4504
DISPOSITION: EXCLUDED
REASON: summary of the three directed mated maps and announcement of Prop 7.2; no new claim (definitions are def:fui-discrete-mated-map, def:infinite-meandric-system, def:1.11)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:L4516:eq-7.8
KIND: display
SOURCE: source/paper.txt#inv:L4516:eq-7.8@L4511-L4519
DISPOSITION: NODE prop:7.2
REASON: display (7.8) is the conclusion of Prop 7.2 (CompEvent of the frozen anchor)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:L4545:event-E-n
KIND: proof-region
SOURCE: source/paper.txt#inv:L4545:event-E-n@L4545-L4549
DISPOSITION: NODE def:GoodEvent, prop:7.2#deterministic-comparison
REASON: construction of the event E^n(C0) and the plan (1) probability, (2) comparison on E^n with c_8=C0^3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:L4584:step-1
KIND: proof-region
SOURCE: source/paper.txt#inv:L4584:step-1@L4584-L4638
DISPOSITION: NODE prop:7.2#step1-ms-to-dm, prop:7.2#1-band, prop:7.2#1-VL-cardinality, prop:7.2#1-consecutive
REASON: step (1): MS~ -> t*
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:L4642:step-2
KIND: proof-region
SOURCE: source/paper.txt#inv:L4642:step-2@L4642-L4649
DISPOSITION: NODE prop:7.2#step2-dm-to-ms
REASON: step (2): t* -> MS~, verbatim
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:L4651:step-3
KIND: proof-region
SOURCE: source/paper.txt#inv:L4651:step-3@L4651-L4664
DISPOSITION: NODE prop:7.2#step3-g-to-dm
REASON: step (3): G -> t*
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:L4666:step-4
KIND: proof-region
SOURCE: source/paper.txt#inv:L4666:step-4@L4666-L4691
DISPOSITION: NODE prop:7.2#step4-dm-to-g
REASON: step (4): t* -> G
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:L4717:eq-7.23
KIND: display
SOURCE: source/paper.txt#inv:L4717:eq-7.23@L4715-L4717
DISPOSITION: NODE eq:7.23
REASON: display (7.23) (unnumbered in the transcript's inventory): combination of Props 7.1 and 7.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:L4723:g-window-law
KIND: proof-region
SOURCE: source/paper.txt#inv:L4723:g-window-law@L4723-L4726
DISPOSITION: NODE thm:1.12#window-law
REASON: G_{i,j} determined by B(t)-B(i), i<=t<=j
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:L4805:dyck-conditioning
KIND: proof-region
SOURCE: source/paper.txt#inv:L4805:dyck-conditioning@L4805-L4820
DISPOSITION: NODE thm:1.10#dyck-conditioning, thm:1.10#dyck-probability, thm:1.10#conditional-transfer
REASON: Dyck conditioning and the Catalan/Stirling estimate
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:ghs20:lem-sg-map-event
KIND: lemma
SOURCE: source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-sg-map-event@L876-L880
DISPOSITION: NODE lem:7.3#ghs20-reading, lem:7.3#union-assembly
REASON: secondary source: [GHS20, Lemma 2.2] statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:ghs20:proof-lem-sg-map-event
KIND: proof-region
SOURCE: source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-sg-map-event-proof@L909-L932
DISPOSITION: NODE lem:7.3#cond1-kmt, lem:7.3#cond2-oscillation, lem:7.3#cond3-reduction, lem:7.3#cond3-count, lem:7.3#union-assembly
REASON: secondary source: proof of [GHS20, Lemma 2.2]; item (iv) (multiplicity) is not used by this paper and is not a node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:ghs20:lem-bm-bad-cell
KIND: lemma
SOURCE: source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-bm-bad-cell@L887-L907
DISPOSITION: NODE lem:7.3#bm-bad-cell, lem:7.3#bad-cell-counting, lem:7.3#bad-cell-trial, lem:7.3#bad-cell-tail, ext:brownian-strong-markov
REASON: secondary source: [GHS20, Lemma 2.3] with its proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet

ITEM: inv:ghs20:lem-8-deg
KIND: lemma
SOURCE: source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex#lem-8-deg@L1159-L1171
DISPOSITION: NODE ext:ghs20-degree, prop:7.1#ghs20-transfer
REASON: secondary source: [GHS20, Lemma 3.4] taken as external leaf; in-project alternative prop:7.1#route-auto9 (AUTO-9)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-G/sonnet
REVIEWER: reviewer-G/sonnet
## Report

**Extractor:** extractor-G/sonnet. Output file: `/home/ewain/directed-distance-ust/graph/packets/slice-G.md` (sections `## Nodes`, `## Coverage`, `## Report`).

**Source ranges read:** `source/paper.txt` L4174-L4822 in full (formulas cross-checked in `Universality.tex` L40-60, L160-190, L240-304); `source/secondary/ghs20-arxiv-1711.00723/planar-map-dist-final.tex` L840-945 (`lem-sg-map-event` L876-880 with proof L909-932, `lem-bm-bad-cell` L887-907) and `lem-8-deg` L1159-1171; `review/source-audit/S5.md` in full; statements of the frozen files for `prop:7.1`, `prop:7.2`, `lem:7.3`, `def:MatedVertex`, `def:IsCouplingSeq`, `def:KMTMoment`, `def:Cond3`, `def:GoodEvent` (statement text only), and of `thm:1.10`, `thm:1.12` (statement only); paper statements of Thms 1.10, 1.12, 6.1, 6.4 and Def of time pairs (L1304-1349); `graph/anchor-table.md`, `graph/INVENTORY.md` (slice G rows), the five packets A-E (node IDs only).

**Counts:** 86 nodes (51 step, 16 display, 7 definition, 5 external, 3 theorem, 2 route, 1 application, 1 lemma) and 190 `EDGE:` lines (188 DEPS plus 2 ROUTES). 8 frozen anchors owned and copied from the anchor table: `prop:7.1`, `prop:7.2`, `lem:7.3`, `def:MatedVertex`, `def:IsCouplingSeq`, `def:KMTMoment`, `def:Cond3`, `def:GoodEvent`. Assembly nodes `thm:1.10#proof`, `thm:1.12#proof`. Every node reaches a slice-G root or assembly node (checked mechanically; no orphans); every `DEPS` id has exactly one `EDGE:` line (checked).

**Coverage:** 63 inventory items of slice G plus 24 added items (`inv:Lnnn:slug`: setting, FUI mated map definition, eq (7.1), footnote 7, Results A/B, conclusion of 7.1, window-determined, the Dyck standard fact, the infinite meandric system definition, three-maps summary, eq (7.8), event E^n, steps (1)-(4) of Prop 7.2, unnumbered (7.23), G window law, Dyck conditioning, and four secondary-source items for GHS20 Lemmas 2.2, 2.3, 3.4 and the proof of 2.2). Total 87 items: 73 mapped to nodes, 14 EXCLUDED (4 headings, 5 figures, 4 attribution-only citations of GHS20, 1 setting paragraph, 1 summary paragraph). Every node is covered by at least one item.

**Cross-slice edges (canonical IDs I do not own):** `def:1.9`, `def:IsTwoSidedPlanarBM`, `def:MatedCRTVertex`, `def:MullinTriangulation.ofWalk`, `def:MullinVertex`, `def:Step`, `def:boundary-sets`, `def:fui-mullin-triangulation`, `def:matedCond`, `def:mullin-terminology`, `def:sdpE`, `def:time-pair`, `def:uniformMeandricSystem`, `def:uniformWalk`, `def:walkLaw`, `lem:2.3`, `lem:2.12`, `lem:2.13`, `lem:2.20`, `ext:strong-markov-walk` (slice C), `thm:6.1`, `thm:6.4`, `ext:stirling` (slice F canonical ID; not present in packets A-E, so presumably owned by F). Note `thm:1.10` and `thm:1.12` (slice A) should list `thm:1.10#proof` / `thm:1.12#proof` in DEPS (they already do in slice A's convention); `def:fui-mullin-map` is not used by any edge (the setting is recorded as the hypothesis package `H7` text in SOURCE_HYPOTHESES, which names it).

**Alternate routes:** `prop:7.1#degree-bound` has ROUTES `prop:7.1#route-ghs20` (source: `ext:ghs20-degree` plus footnote-7 dictionary `prop:7.1#ghs20-transfer`) and `prop:7.1#route-auto9` (AUTO-9: `prop:7.1#auto9-creation-decomposition`, `#auto9-geometric`, `#auto9-union`, from S5-P4, with degrees counted among Delta_j, j<=n). No other route nodes; Lemma 7.3 has a single route (GHS20 proof).

**SOURCE_GAP nodes (NOTE starts with `SOURCE_GAP:`):** `claim:7.2#arc-dyck-bijection` (Dyck-arc bijection has "the same form as (7.6)", S5-Q6), `prop:7.1#ghs20-transfer` (footnote 7 inaccurate, S5-P4), `prop:7.2#coupling-glue` (gluing the two KMT couplings over a common B and extending B between integers, S5-B.6/Q4), `prop:7.2#1-consecutive` (equality in (7.18) via the lattice remark, S5-T3(iii)), `lem:7.3#ghs20-reading` (no proof in the paper, S5-Q3), `lem:7.3#bad-cell-counting` (typo `<= r` for `<= cr`, S5-T3(ii)), `lem:7.3#cond3-reduction` (off-by-one cell count, S5-T3(i); AUTO-10 reading), `eq:7.25#uniform-in-block-length` (S5-P5; reused by `eq:7.32`), `thm:1.10#dyck-conditioning` (conditional-law identity asserted). NOTE-level items: S5-T1 (Result A typo) at `prop:7.1#result-A`; S5-T4 (-1 shift) at `eq:7.27#shift-u0-u1`; R2 1-D reduction of (7.9) at `ext:kmt` / `prop:7.2#kmt-application`; footnote 7 and the (log n)^{-4} versus (log n)^{-3} slack at `eq:7.28`; "verbatim proof" for MS~ (S5 appendix) at `eq:7.32`, `eq:7.33`.

**New `ext:` IDs:** none beyond the five assigned: `ext:kmt` (statement `external:Zai98#thm1.3`), `ext:ghs20-degree`, `ext:dyck-arc-bijection`, `ext:brownian-strong-markov`, `ext:gaussian-tail`. I did not create `ext:stirling` or `ext:strong-markov-walk` (cited from other slices); `ext:dyck-arc-bijection` also stands for the Catalan count binom(2n,n)/(n+1) (L4817).

**Uncertainty list:**
1. `def:fui-discrete-mated-map` and `def:infinite-meandric-system` are unlabeled definitions given non-frozen IDs; the frozen `def:MatedVertex` carries only the vertex set.
2. `prop:7.2` frozen conclusion uses `CompEvent` (Frozen/Probability/CompEvent.lean), which is not in the anchor table; I recorded (7.8) as the source conclusion and noted this, without creating a node.
3. `def:IsCouplingSeq` frozen file requires independent Brownian coordinates `L`, `R` (S5-Q3), stronger than the planar-BM-with-identity-covariance reading; noted in the node.
4. The four "verbatim" claims in Prop 7.2 (steps 2-4) and in §7.3(3) are modelled as steps depending on the first one; the transfer of the lattice remark to steps (3) and (4) is not spelled out in the source (noted).
5. `prop:7.1#auto9-*` nodes locate their proof in the audit note `review/source-audit/S5.md#S5-P4@L119` (not a paper locator), as the AUTO-9 route has no paper text.
6. `def:time-pair` window rule (AUTO-4) is assumed in the case nodes of `prop:7.1`; I did not check slice B's wording.
7. The E^n of (7.2) counts triangles in `t_{0,infty}` while route-auto9 proves the bound for triangles among Delta_j, j<=n; I treat the weaker event as sufficient for Results A/B (S5-B.5.3) but the node `prop:7.1#degree-bound` keeps the source's statement.
8. The off-by-one fix (S5-T3(i)) changes the exact bound `C0^3 (log n)^3` of `def:Cond3` by one cell; recorded in `lem:7.3#cond3-reduction` as unresolved wording (frozen statement is `<= c^3 (log n)^3`), to be settled by the proof owner (slightly smaller `s` or larger `C0`).
9. Locator anchors (`#prop7.1-proof` etc.) are descriptive names; line ranges are exact.

**Confirmation:** no Lean evidence was sought (only the statement headers of the eight owned anchors and of Thms 1.10/1.12 were read for identity/statement text); no anchor ABI was edited or inferred (FROZEN fields copied from `graph/anchor-table.md` by script); the only file written in the project is `graph/packets/slice-G.md` (scratch generator files lived in the session scratchpad).
