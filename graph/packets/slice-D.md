# Slice D packet (paper.txt L2274-L3093, Section 4)

## Nodes

NODE: sec4#fuist-vs-fui-mullin-map
KIND: step
TITLE: Section 4 setup: FUIST map = FUI Mullin map without half edges; same orientation and directed distances; red/blue triangle structure
STATEMENT_SOURCE: source/paper.txt#sec4-setup@L2295-L2308
PROOF_SOURCE: source/paper.txt#sec4-setup@L2295-L2308
CONTRACT_ID: D.sec4-fuist-vs-fui-mullin-map
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); t_{0,infinity}, m_{0,infinity}=(M,T,C) the FUI Mullin triangulation and map of Section 2.7; x_k (k in Z), y_k (k>=0) the vertices of Def 1.4
SOURCE_QUANTIFIERS: for the single fixed walk Z
SOURCE_CONCLUSION: x_0 (resp. y_0) is the red (resp. blue) endpoint of lambda_0; x_{-k} (resp. y_k) is the (k+1)-th point of dL t_{0,infinity} (resp. dR t_{0,infinity}); every triangle of t_{0,infinity} has exactly two green edges and one red or blue edge; for k>=1 the vertices x_k, y_{k-1}, y_k form a blue triangle; deleting the half edges of m_{0,infinity} gives the FUIST map (M_{0,infinity}, lambda_0, T_{0,infinity}) with the same orientation E_{0,infinity}, so directed distances (SDP) agree and SDP_{M_{0,infinity}} may be read as SDP_{m_{0,infinity}}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:fui-mullin-map, def:fui-mullin-triangulation#properties, def:FutureVertex, def:xVertex, def:sdpE
ROUTES: -
ROUTE_FOR: -
EDGE: def:fui-mullin-map | source/paper.txt#sec4-setup@L2304-L2308 | definition of m_{0,infinity}, its orientation and the FUIST map as m_{0,infinity} with half edges deleted
EDGE: def:fui-mullin-triangulation#properties | source/paper.txt#sec4-setup@L2299-L2303 | red/blue/green triangle structure and boundary arcs of t_{0,infinity}
EDGE: def:FutureVertex | source/paper.txt#sec4-setup@L2304-L2306 | FUIST map of Def 1.4 (R1: built from Z)
EDGE: def:xVertex | source/paper.txt#sec4-setup@L2295-L2300 | the vertices x_k, y_k of Def 1.4
EDGE: def:sdpE | source/paper.txt#sec4-setup@L2306-L2308 | directed distance SDP on the two maps
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: R1: the identification FUIST map = FUI Mullin map minus half edges is by construction in the walk-built reading, but the carrier change (distances read on m_{0,infinity}) is used by every proof of Section 4, so it is exposed once here. Carrier change rule of EXTRACTION_SPEC s6.

NODE: sec4#boundary-arcs-directed
KIND: step
TITLE: The left boundary arc dL t_{0,infinity} and the right boundary arc of m_{0,infinity} (half edges excluded) are infinite directed paths from x_0 in E_{0,infinity}
STATEMENT_SOURCE: source/paper.txt#sec4-arcs@L2344-L2349
PROOF_SOURCE: source/paper.txt#sec4-arcs@L2344-L2349
CONTRACT_ID: D.sec4-boundary-arcs-directed
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294)
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: viewed as infinite directed paths started from x_0, the left boundary arc dL t_{0,infinity} and the right boundary arc of m_{0,infinity} with half edges deleted are infinite directed paths in (m_{0,infinity}, E_{0,infinity})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.12, def:fui-mullin-map, def:orientation, def:fui-mullin-map#topological-lemmas
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.12 | source/paper.txt#sec4-arcs@L2346-L2349 | last claim of Lemma 2.12 (ccw boundary arc is a directed path) applied to m_{0,n}
EDGE: def:fui-mullin-map | source/paper.txt#sec4-arcs@L2347-L2349 | m_{0,infinity} and E_{0,infinity} as the n to infinity limit of m_{0,n}, E_{0,n} (increasing union)
EDGE: def:orientation | source/paper.txt#sec4-arcs@L2331-L2336 | orientation convention: edges of dL singly oriented away from x_0
EDGE: def:fui-mullin-map#topological-lemmas | source/paper.txt#sec4-arcs@L2346-L2349 | the conclusion of Lemma 2.12 for m_{0,n} is transferred to m_{0,infinity} by sending n to infinity
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P2/S3-P3 flavour: the right-arc claim is argued by Lemma 2.12 for m_{0,n} then n to infinity (a limit passage not spelled out); the left-arc claim (used at L2369-2372 and in footnote 3 of Section 1) is simply asserted. Both are folded here as one bridge node.

NODE: thm:1.7.3#green-edge-chain
KIND: step
TITLE: Green edges at y_k and the connecting edges e_j between consecutive red endpoints u_{k,j-1}, u_{k,j}
STATEMENT_SOURCE: source/paper.txt#thm1.7.3-proof@L2313-L2329
PROOF_SOURCE: source/paper.txt#thm1.7.3-proof@L2313-L2329
CONTRACT_ID: D.thm-1.7.3-green-edge-chain
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); k in Z>=0
SOURCE_QUANTIFIERS: almost surely; for each k>=0 (and j in 1..d)
SOURCE_CONCLUSION: with g_0..g_d (d>=0) the green edges at y_k in clockwise order from the edge to x_k to the edge to x_{k+1} and u_{k,j} the red endpoint of g_j (u_{k,0}=x_k, u_{k,d}=x_{k+1}): for each 1<=j<=d there is an edge e_j of m_{0,infinity} joining u_{k,j-1} and u_{k,j}, red if the triangle A left of g_{j-1} is red, black (crossing the shared blue edge of A and A-prime) if A is blue
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec4#fuist-vs-fui-mullin-map, def:fui-mullin-map
ROUTES: -
ROUTE_FOR: -
EDGE: sec4#fuist-vs-fui-mullin-map | source/paper.txt#thm1.7.3-proof@L2313-L2317 | blue vertex y_k joined by green edges to the red vertices x_k, x_{k+1}; triangle structure of t_{0,infinity}
EDGE: def:fui-mullin-map | source/paper.txt#thm1.7.3-proof@L2322-L2329 | red edges of t_{0,infinity} are edges of m_{0,infinity}; black edges cross blue edges
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Two-case construction (A red / A blue); Figure 17 left. The statement that the blue edge of A cannot lie on the boundary (else g_j would not exist) is a local topological fact inside this node.

NODE: thm:1.7.3#edges-oriented
KIND: step
TITLE: Each directed edge e_j (from u_{k,j-1} to u_{k,j}) lies in E_{0,infinity}
STATEMENT_SOURCE: source/paper.txt#thm1.7.3-proof@L2330-L2349
PROOF_SOURCE: source/paper.txt#thm1.7.3-proof@L2330-L2349
CONTRACT_ID: D.thm-1.7.3-edges-oriented
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); e_j as in thm:1.7.3#green-edge-chain
SOURCE_QUANTIFIERS: almost surely; for each k>=0 and 1<=j<=d
SOURCE_CONCLUSION: the directed edge e_j from u_{k,j-1} to u_{k,j} belongs to the orientation set E_{0,infinity} (three cases: e_j red on dL t_{0,infinity}; e_j red off dL t_{0,infinity} hence doubly oriented; e_j black with an infinite path from y_k to infinity in the external face, so e_j lies on the right boundary arc which is a directed path)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.7.3#green-edge-chain, sec4#boundary-arcs-directed, def:orientation, def:fui-mullin-map
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.3#green-edge-chain | source/paper.txt#thm1.7.3-proof@L2330-L2333 | the edges e_j and the red/black case distinction
EDGE: sec4#boundary-arcs-directed | source/paper.txt#thm1.7.3-proof@L2345-L2349 | black case: right boundary arc of m_{0,infinity} is an infinite directed path (Lemma 2.12 limit)
EDGE: def:orientation | source/paper.txt#thm1.7.3-proof@L2333-L2338 | doubly oriented red edges off dL; dL edges oriented toward infinity
EDGE: def:fui-mullin-map | source/paper.txt#thm1.7.3-proof@L2339-L2345 | orientation E_{0,infinity} of the FUI map; y_k on the right boundary gives an infinite path in the external face
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: the third case (e_j black, crossing a blue edge at y_k) is argued only from Figure 17 right: an infinite path from y_k to infinity in the external face of t_{0,infinity} is turned into an infinite path from the right side of e_j to infinity in the external face of m_{0,infinity}, whence e_j lies on the right boundary arc (a directed path by sec4#boundary-arcs-directed). In case 1 the order of u_{k,j-1}, u_{k,j} along dL t_{0,infinity} is read off the clockwise order of g_{j-1}, g_j and not proved. Planar-topology content, no argument supplied here.

NODE: thm:1.7.3#directed-path-bound
KIND: step
TITLE: Deterministic bound X(k+1)-X(k) >= -d (4.1)
STATEMENT_SOURCE: source/paper.txt#eq4.1@L2351-L2354
PROOF_SOURCE: source/paper.txt#thm1.7.3-proof@L2351-L2354
CONTRACT_ID: D.thm-1.7.3-directed-path-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); X the Busemann function of Theorem 1.5 (AUTO-8: any measurable a.s.-Busemann X); d=d_k as above
SOURCE_QUANTIFIERS: almost surely; k>=0
SOURCE_CONCLUSION: e_1 e_2 ... e_d is a directed path in (m_{0,infinity}, E_{0,infinity}) from x_k to x_{k+1}, so X(k) <= X(k+1)+d, i.e. X(k+1)-X(k) >= -d
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.7.3#edges-oriented, thm:1.5#admissible-sequence, def:IsBusemann, def:sdpE
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.3#edges-oriented | source/paper.txt#thm1.7.3-proof@L2350-L2352 | concatenation of the directed edges e_1..e_d is a directed path x_k to x_{k+1}
EDGE: def:IsBusemann | source/paper.txt#thm1.7.3-proof@L2352-L2354 | (1.5) for the pair k, k+1 along such a sequence: X(k+1)-X(k)=SDP(x_{k+1},w_j)-SDP(x_k,w_j)
EDGE: def:sdpE | source/paper.txt#thm1.7.3-proof@L2352-L2354 | triangle inequality SDP(x_k,w_j)<=d+SDP(x_{k+1},w_j) via the explicit path of length d
EDGE: thm:1.5#admissible-sequence | source/paper.txt#thm1.7.3-proof@L2352-L2354 | an admissible sequence (w_j), each w_j reachable from x_k and x_{k+1}, exists (footnote 3), so (1.5) can be instantiated for the pair k, k+1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The source writes "X(k) <= X(k+1)+d" directly (4.1). It is the Busemann identity (1.5) for the pair (k,k+1) plus the triangle inequality for directed distances along the path e_1...e_d; non-vacuity of (1.5) is footnote 3 (S3-P2(a)). k=0 and k>=1 are treated uniformly (Theorem 1.7(3) is for k=0).

NODE: thm:1.7.3#d-count
KIND: step
TITLE: d+1 equals the number of times n with R(n)=min_{j<=n} R(j)=-k (4.2)
STATEMENT_SOURCE: source/paper.txt#eq4.2@L2357-L2361
PROOF_SOURCE: source/paper.txt#thm1.7.3-proof@L2357-L2361
CONTRACT_ID: D.thm-1.7.3-d-count
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); k>=0
SOURCE_QUANTIFIERS: almost surely; k>=0
SOURCE_CONCLUSION: the active edges (lambda_n) enumerate all green edges of t_{0,infinity}, hence d+1 is the number of n>=0 with R(n)=min_{0<=j<=n}R(j)=-k
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.20, def:fui-mullin-triangulation#properties, thm:1.7.3#green-edge-chain
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.20 | source/paper.txt#thm1.7.3-proof@L2357-L2361 | times n at which y_k is the blue endpoint of lambda_n are exactly those with R(n)=min R=-k (2.29)
EDGE: def:fui-mullin-triangulation#properties | source/paper.txt#thm1.7.3-proof@L2357-L2358 | (lambda_n) enumerate all green edges of t_{0,infinity}
EDGE: thm:1.7.3#green-edge-chain | source/paper.txt#thm1.7.3-proof@L2358-L2359 | g_0..g_d are exactly the green edges at y_k, so d+1 counts them
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:1.7.3#geometric-tail
KIND: step
TITLE: d is stochastically dominated by a Geometric(1/4) variable; exponential tail
STATEMENT_SOURCE: source/paper.txt#thm1.7.3-proof@L2362-L2367
PROOF_SOURCE: source/paper.txt#thm1.7.3-proof@L2362-L2367
CONTRACT_ID: D.thm-1.7.3-geometric-tail
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); R the second coordinate of Z (a lazy random walk)
SOURCE_QUANTIFIERS: k>=0; x in R_+
SOURCE_CONCLUSION: there is c_1>0 (absolute) with P[d>=x] <= exp(-c_1 x) for all x>=0: each time (4.2) holds there is chance 1/4 that the next step is downward for R, after which (4.2) never holds again, so d+1 is dominated by a geometric variable on Z>=1 with success probability 1/4
CONSTANT_SCOPE: c_1 absolute, independent of k and x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.7.3#d-count, def:walkLaw
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.3#d-count | source/paper.txt#thm1.7.3-proof@L2362-L2364 | d+1 counts the times n with (4.2)
EDGE: def:walkLaw | source/paper.txt#thm1.7.3-proof@L2363-L2366 | law of the simple walk: R moves down with probability 1/4 at each step, independently of the past (Markov at deterministic times, strong Markov at the visit times)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The geometric domination uses the strong Markov property of R at the successive visit times; standard facts (geometric large deviation) are below the step threshold. The constant c_1 is absolute (does not depend on k).

NODE: thm:1.7.3#proof
KIND: step
TITLE: Proof of Theorem 1.7(3): exponential negative tail for k>=1
STATEMENT_SOURCE: source/paper.txt#thm1.7.3@L464-L491
PROOF_SOURCE: source/paper.txt#thm1.7.3-proof@L2313-L2367
CONTRACT_ID: D.thm-1.7.3-proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
SOURCE_QUANTIFIERS: none beyond those of SOURCE_HYPOTHESES (a single deterministic or almost-sure statement)
SOURCE_CONCLUSION: there is c_1>0 with P[X(1)-X(0) <= -x] <= exp(-c_1 x) for all x in R_+ (1.6)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.7.3#directed-path-bound, thm:1.7.3#geometric-tail, sec4#fuist-vs-fui-mullin-map
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.3#directed-path-bound | source/paper.txt#thm1.7.3-proof@L2351-L2356 | (4.1) reduces the tail of X(k+1)-X(k) to that of d
EDGE: thm:1.7.3#geometric-tail | source/paper.txt#thm1.7.3-proof@L2356-L2367 | exponential tail of d
EDGE: sec4#fuist-vs-fui-mullin-map | source/paper.txt#thm1.7.3-proof@L2313-L2317 | setup: FUIST map, x_k, y_k and distances read on m_{0,infinity}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node for the proof of Theorem 1.7(3). The statement is the frozen anchor thm:1.7.3 (slice A).

NODE: thm:1.7.4#proof
KIND: step
TITLE: Proof of Theorem 1.7(4): X(k)-X(k-1) <= 1 for k<=0
STATEMENT_SOURCE: source/paper.txt#thm1.7.4@L464-L491
PROOF_SOURCE: source/paper.txt#thm1.7.4-proof@L2369-L2372
CONTRACT_ID: D.thm-1.7.4-proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
SOURCE_QUANTIFIERS: none beyond those of SOURCE_HYPOTHESES (a single deterministic or almost-sure statement)
SOURCE_CONCLUSION: X(k)-X(k-1) <= 1 for all k in Z<=0 (1.7)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec4#boundary-arcs-directed, thm:1.5#admissible-sequence, def:IsBusemann, sec4#fuist-vs-fui-mullin-map
ROUTES: -
ROUTE_FOR: -
EDGE: sec4#boundary-arcs-directed | source/paper.txt#thm1.7.4-proof@L2370-L2372 | dL t_{0,infinity} viewed as an infinite directed path from x_0 gives a directed edge from x_k to x_{k-1} for each k<=0
EDGE: def:IsBusemann | source/paper.txt#thm1.7.4-proof@L2369-L2370 | Busemann property: X(k)-X(k-1)=SDP(x_k,w_j)-SDP(x_{k-1},w_j)<=SDP(x_k,x_{k-1})<=1
EDGE: sec4#fuist-vs-fui-mullin-map | source/paper.txt#thm1.7.4-proof@L2370-L2372 | x_k for k<=0 are the successive vertices of dL t_{0,infinity}; distances read on m_{0,infinity}
EDGE: thm:1.5#admissible-sequence | source/paper.txt#thm1.7.4-proof@L2369-L2370 | an admissible sequence for the pair (k-1,k) exists (footnote 3), so (1.5) is non-vacuous
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The one-line proof; the arc statement is the bridge sec4#boundary-arcs-directed.

NODE: eq:4.3
KIND: display
TITLE: Stopping times tau_k = min{n: L(n)=-k}, eta_k = min{n: R(n)=-k}
STATEMENT_SOURCE: source/paper.txt#eq4.3@L2390-L2394
PROOF_SOURCE: -
CONTRACT_ID: D.eq-4.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294)
SOURCE_QUANTIFIERS: k>=0
SOURCE_CONCLUSION: tau_k, eta_k are a.s. finite stopping times of Z, tau_0=eta_0=0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:walkLaw
ROUTES: -
ROUTE_FOR: -
EDGE: def:walkLaw | source/paper.txt#eq4.3@L2390-L2394 | Z a one-sided simple random walk from (0,0); L, R its coordinates
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Almost-sure finiteness (recurrence of the marginals) is elementary and not a node.

NODE: eq:4.3#active-edge-times
KIND: step
TITLE: tau_k (resp. eta_k) is the first time x_{-k} (resp. y_k) is the red (resp. blue) endpoint of lambda_n; the eta_k-th step adds the blue triangle with red vertex x_k and blue vertices y_{k-1}, y_k
STATEMENT_SOURCE: source/paper.txt#eq4.3@L2396-L2400
PROOF_SOURCE: source/paper.txt#eq4.3@L2396-L2400
CONTRACT_ID: D.eq-4.3-active-edge-times
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294)
SOURCE_QUANTIFIERS: k>=0 (k in Z+ for the blue-triangle claim)
SOURCE_CONCLUSION: tau_k (resp. eta_k) is the first n at which x_{-k} (resp. y_k) is the red (resp. blue) endpoint of lambda_n; for k in Z+, step eta_k of the Mullin procedure adds the blue triangle of t_{0,infinity} with red vertex x_k and blue vertices y_{k-1}, y_k
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:4.3, lem:2.20, sec4#fuist-vs-fui-mullin-map, def:MullinTriangulation.ofWalk
ROUTES: -
ROUTE_FOR: -
EDGE: eq:4.3 | source/paper.txt#eq4.3@L2396-L2397 | definition of tau_k, eta_k
EDGE: lem:2.20 | source/paper.txt#eq4.3@L2396-L2397 | times at which x_{-k} is the red (resp. y_k blue) endpoint of lambda_n
EDGE: sec4#fuist-vs-fui-mullin-map | source/paper.txt#eq4.3@L2398-L2400 | for k>=1, x_k, y_{k-1}, y_k form a blue triangle of t_{0,infinity}
EDGE: def:MullinTriangulation.ofWalk | source/paper.txt#eq4.3@L2398-L2400 | Mullin procedure (Def 2.1): the eta_k-th step (a downward step of R to a new minimum) adds exactly this blue triangle
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: def:4.1#interface-sets
KIND: step
TITLE: Interface set I_k and the left and right sets with respect to P_k (cases k<=0 and k>0)
STATEMENT_SOURCE: source/paper.txt#def:4.1@L2436-L2464
PROOF_SOURCE: source/paper.txt#def:4.1@L2436-L2464
CONTRACT_ID: D.def-4.1-interface-sets
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); k in Z; P_k leftmost infinite directed geodesic from x_k to infinity in (m_{0,infinity}, E_{0,infinity})
SOURCE_QUANTIFIERS: for each k in Z
SOURCE_CONCLUSION: for k<=0, I_k = P_k union (part of dL t_{0,infinity} from x_k to infinity); for k>0, I_k = P_k union green edge lambda_{eta_k} union (part of dR t_{0,infinity} from y_k to y_0) union lambda_0 union dL t_{0,infinity}; left set = P_k union closure of the bounded components of C minus I_k; right set = P_k union the unbounded component of C minus I_k
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.7, cor:3.8, prop:3.5#cut-vertices, cor:3.9, def:fui-mullin-map, eq:4.3, def:2.15#left-right-sets
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.7 | source/paper.txt#def:4.1@L2410-L2413 | P_k is a leftmost infinite directed geodesic (Definition 3.7)
EDGE: cor:3.8 | source/paper.txt#def:4.1@L2404-L2408 | existence and uniqueness of the leftmost infinite directed geodesic P_k from x_k
EDGE: def:fui-mullin-map | source/paper.txt#def:4.1@L2436-L2464 | boundary arcs dL, dR of t_{0,infinity}, edge lambda_0
EDGE: eq:4.3 | source/paper.txt#def:4.1@L2461-L2463 | lambda_{eta_k} is the green active edge with red endpoint x_k and blue endpoint y_k
EDGE: def:2.15#left-right-sets | source/paper.txt#def:4.1@L2436-L2440 | infinite analogue of the left/right sets of Def 2.15
EDGE: prop:3.5#cut-vertices | source/paper.txt#def:4.1@L2408-L2410 | boundary cut vertices u_{T_m} of m_{0,infinity} are infinitely many
EDGE: cor:3.9 | source/paper.txt#def:4.1@L2408-L2410 | P_k visits every u_{T_m}, hence meets dL t_{0,infinity} infinitely often, so I_k separates C into bounded components and one unbounded component
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-12: ordinary node, not an anchor; AUTO-7: Lean defines left/right sets on the common refinement of t_{0,infinity} and the map. Topological definition by planar regions.

NODE: def:4.1#edge-conventions
KIND: step
TITLE: Vertices, edges, half edges, tree and orientation of the left and right geodesic maps
STATEMENT_SOURCE: source/paper.txt#def:4.1@L2441-L2459
PROOF_SOURCE: source/paper.txt#def:4.1@L2441-L2459
CONTRACT_ID: D.def-4.1-edge-conventions
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); k in Z; the left/right sets of def:4.1#interface-sets
SOURCE_QUANTIFIERS: for each k in Z
SOURCE_CONCLUSION: M^{k,L} (resp. M^{k,R}) has the vertices, edges and half edges of M_{0,infinity} in the left (resp. right) set (those on P_k in both); T^{k,L} is the restriction of T_{0,infinity}, T^{k,R} is P_k union the restriction of T_{0,infinity}; E^{k,L}, E^{k,R} are the restrictions of E_{0,infinity} except that edges of P_k are only singly oriented along P_k in E^{k,R} and half edges are not oriented; the corner C_{0,infinity} is forgotten
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:4.1#interface-sets, def:fui-mullin-map
ROUTES: -
ROUTE_FOR: -
EDGE: def:4.1#interface-sets | source/paper.txt#def:4.1@L2441-L2445 | the left and right sets cut out the vertex/edge/half-edge sets
EDGE: def:fui-mullin-map | source/paper.txt#def:4.1@L2441-L2459 | M_{0,infinity}, T_{0,infinity}, E_{0,infinity} being restricted
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Planar maps with boundary and half edges, marked tree edges and a marked boundary path P_k (cf. Def 2.5, Def 2.15).

NODE: def:4.1
KIND: definition
TITLE: Left and right geodesic maps (M^{k,L}_{0,infinity},E^{k,L}) and (M^{k,R}_{0,infinity},E^{k,R}) cut by P_k
STATEMENT_SOURCE: source/paper.txt#def:4.1@L2410-L2464
PROOF_SOURCE: -
CONTRACT_ID: D.def-4.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); FUI Mullin map m_{0,infinity} with orientation E_{0,infinity}; P_k the leftmost infinite directed geodesic from x_k to infinity
SOURCE_QUANTIFIERS: k in Z (for k=0 write (M^L,E^L),(M^R,E^R))
SOURCE_CONCLUSION: directed left geodesic map (M^{k,L}_{0,infinity}, E^{k,L}_{0,infinity}) and directed right geodesic map (M^{k,R}_{0,infinity}, E^{k,R}_{0,infinity}) of (m_{0,infinity}, E_{0,infinity}) cut by P_k, with M^{k,L}=(M^{k,L},T^{k,L},P_k), M^{k,R}=(M^{k,R},T^{k,R},P_k)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.7, cor:3.8, def:4.1#interface-sets, def:4.1#edge-conventions
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.7 | source/paper.txt#def:4.1@L2412-L2413 | leftmost infinite directed geodesic
EDGE: cor:3.8 | source/paper.txt#def:4.1@L2404-L2408 | P_k exists and is unique
EDGE: def:4.1#interface-sets | source/paper.txt#def:4.1@L2436-L2464 | left and right sets for k<=0 and k>0
EDGE: def:4.1#edge-conventions | source/paper.txt#def:4.1@L2441-L2459 | vertex/edge/half edge sets, tree, orientations
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-12: Def 4.1 is an ordinary definition node. Mirrors Def 2.15 (def:geodesicCutMaps) for the infinite map.

NODE: def:4.1#remarks
KIND: step
TITLE: Remarks (1)-(3) after Definition 4.1: coincident x_k, half edges at x_k, interface visibility of T
STATEMENT_SOURCE: source/paper.txt#def:4.1@L2466-L2491
PROOF_SOURCE: source/paper.txt#def:4.1@L2466-L2491
CONTRACT_ID: D.def-4.1-remarks
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); k in Z
SOURCE_QUANTIFIERS: k in Z
SOURCE_CONCLUSION: (1) x_k, k<=0, are distinct while x_k, k>0, may coincide with each other or with x_{-l}; if x_k=x_{k-prime} then P_k=P_{k-prime} but the geodesic maps may differ since I_k differs; (2) for k>=1 the half edges at x_k in m_{0,infinity} lying in a blue triangle of t_{0,eta_k} belong to M^{k,L}, all other half edges at x_k belong to M^{k,R}; (3) for edges of P_k, membership in T_{0,infinity} is visible from the left map but not from the right map
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:4.1, eq:4.3#active-edge-times
ROUTES: -
ROUTE_FOR: -
EDGE: def:4.1 | source/paper.txt#def:4.1@L2466-L2491 | consequences of the choice of I_k in Definition 4.1
EDGE: eq:4.3#active-edge-times | source/paper.txt#def:4.1@L2476-L2480 | blue triangle added at step eta_k with red vertex x_k
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Remark (2) is flagged by the source as important for Lemma 4.3 and Prop 4.4; remark (3) mirrors Def 2.15. Remark (1) is context but included here as one node.

NODE: def:4.1#noncrossing-geodesics
KIND: step
TITLE: The leftmost infinite geodesics P_j (j<=k) lie in (M^{k,L},E^{k,L}) and P_j (j>=k) lie in (M^{k,R},E^{k,R})
STATEMENT_SOURCE: source/paper.txt#thm1.7.2-proof@L2648-L2651
PROOF_SOURCE: source/paper.txt#thm1.7.2-proof@L2648-L2651
CONTRACT_ID: D.def-4.1-noncrossing-geodesics
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); k in Z
SOURCE_QUANTIFIERS: almost surely; for every k in Z
SOURCE_CONCLUSION: because leftmost directed geodesics are unique the P_j do not cross each other; hence for each k, P_j (j<=k) are infinite directed paths in (M^{k,L},E^{k,L}) and P_j (j>=k) are infinite directed paths in (M^{k,R},E^{k,R})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:4.1, cor:3.8
ROUTES: -
ROUTE_FOR: -
EDGE: def:4.1 | source/paper.txt#thm1.7.2-proof@L2648-L2651 | the left and right geodesic maps cut by P_k
EDGE: cor:3.8 | source/paper.txt#thm1.7.2-proof@L2648-L2649 | uniqueness of the leftmost infinite directed geodesic implies non-crossing
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used in both proofs, Thm 1.7(1) (L2675-2678) and Thm 1.7(2) (L2648-2651); a planar-topology claim stated without proof (non-crossing from uniqueness; cf. S3-P3 darts via time pairs).

NODE: lem:4.2#P-minus-k
KIND: step
TITLE: P_{-k} is an infinite directed path in (m_{tau_k,infinity},E_{tau_k,infinity})
STATEMENT_SOURCE: source/paper.txt#lem:4.2@L2509-L2522
PROOF_SOURCE: source/paper.txt#lem:4.2@L2509-L2522
CONTRACT_ID: D.lem-4.2-P-minus-k
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); k in Z+
SOURCE_QUANTIFIERS: almost surely; k in Z+
SOURCE_CONCLUSION: P_{-k} is an infinite directed path in (m_{tau_k,infinity}, E_{tau_k,infinity}): by Lemma 3.11 applied to x_{-k} in m_{0,tau_k} it suffices that the first directed edge of P_{-k} is not in E_{0,tau_k}, because the only edge of m_{0,tau_k} at x_{-k} is the edge of dL t_{0,infinity} between x_{-k} and x_{-k+1}, singly oriented from x_{-k+1} to x_{-k}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.11, cor:3.8, eq:4.3#active-edge-times, def:MullinTriangulation.ofWalk, def:fui-mullin-triangulation#properties, def:orientation, def:shifted-maps, def:time-pair#window-rule
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.11 | source/paper.txt#lem:4.2@L2510-L2513 | reduction: a geodesic through a vertex x_{-k} of m_{0,tau_k} whose first edge is not in E_{0,tau_k} stays in m_{tau_k,infinity}
EDGE: eq:4.3#active-edge-times | source/paper.txt#lem:4.2@L2514-L2517 | tau_k is the first time x_{-k} is the red endpoint of the active edge, so x_{-k} is a vertex of m_{0,tau_k}
EDGE: def:fui-mullin-triangulation#properties | source/paper.txt#lem:4.2@L2517-L2518 | the only edge of m_{0,tau_k} at x_{-k} is the edge of dL t_{0,infinity} between x_{-k} and x_{-k+1}
EDGE: def:shifted-maps | source/paper.txt#lem:4.2@L2509-L2511 | sub-maps m_{0,tau_k}, m_{tau_k,infinity} inside m_{0,infinity}
EDGE: cor:3.8 | source/paper.txt#lem:4.2@L2509-L2511 | P_{-k} exists (and is the P_k of Lemma 3.11 for the vertex x_{-k})
EDGE: def:MullinTriangulation.ofWalk | source/paper.txt#lem:4.2@L2515-L2517 | Mullin procedure: x_{-k} is not red in t_{0,tau_k-1} and is added at step tau_k
EDGE: def:orientation | source/paper.txt#lem:4.2@L2518-L2520 | that edge is only singly oriented from x_{-k+1} to x_{-k} in E_{0,infinity}
EDGE: def:time-pair#window-rule | source/paper.txt#lem:4.2@L2520-L2522 | a directed edge of E_{0,infinity} not in E_{0,tau_k} is an edge of E_{tau_k,infinity} (darts identified through time pairs)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3-P3: comparison of sub-map and full-map objects holds only as an identity of darts via time pairs, not of vertex ids (see def:time-pair#infinite). Lean statement should be via darts.

NODE: lem:4.2#P-plus-k
KIND: step
TITLE: P_k is an infinite directed path in (m_{eta_k,infinity},E_{eta_k,infinity})
STATEMENT_SOURCE: source/paper.txt#lem:4.2@L2524-L2549
PROOF_SOURCE: source/paper.txt#lem:4.2@L2524-L2549
CONTRACT_ID: D.lem-4.2-P-plus-k
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); k in Z+
SOURCE_QUANTIFIERS: almost surely; k in Z+
SOURCE_CONCLUSION: P_k is an infinite directed path in (m_{eta_k,infinity}, E_{eta_k,infinity}): by Lemma 3.11 applied to x_k in m_{0,eta_k} it suffices that the first directed edge of P_k is not in E_{0,eta_k}; otherwise (the boundary of t_{0,eta_k} being lambda_0, the lower-left arc pll t_{0,eta_k} in pll t_{0,infinity}, the upper-left red arc pul t_{0,eta_k}, lambda_{eta_k}, and the lower-right arc plr t_{0,eta_k} in plr t_{0,infinity}) P_k can only exit t_{0,eta_k} through pul t_{0,eta_k}; let z be its first hitting point of pul t_{0,eta_k} after x_k; the loop P_k from x_k to z followed by pul t_{0,eta_k} from z to x_k would be a clockwise directed simple cycle in (m_{0,eta_k},E_{0,eta_k}), contradicting Lemma 2.11
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.11, cor:3.8, lem:2.11, lem:2.12, eq:4.3#active-edge-times, def:fui-mullin-triangulation#properties, def:shifted-maps, def:time-pair#window-rule
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.11 | source/paper.txt#lem:4.2@L2524-L2526 | reduction to the first directed edge not lying in E_{0,eta_k}
EDGE: lem:2.11 | source/paper.txt#lem:4.2@L2545-L2547 | no clockwise directed simple cycle in the FINITE map (m_{0,eta_k},E_{0,eta_k})
EDGE: eq:4.3#active-edge-times | source/paper.txt#lem:4.2@L2524-L2526 | the eta_k-th step adds the blue triangle at x_k, so x_k is a vertex of m_{0,eta_k}
EDGE: def:fui-mullin-triangulation#properties | source/paper.txt#lem:4.2@L2528-L2536 | red, blue, green edges of t_{0,infinity} do not cross; boundary of t_{0,eta_k} in five parts; black edges cross exactly one blue edge
EDGE: def:shifted-maps | source/paper.txt#lem:4.2@L2524-L2526 | sub-maps m_{0,eta_k}, m_{eta_k,infinity}
EDGE: lem:2.12 | source/paper.txt#lem:4.2@L2541-L2543 | edges of pul t_{0,eta_k} are singly oriented towards x_k in E_{0,eta_k} (finite map, direct use)
EDGE: cor:3.8 | source/paper.txt#lem:4.2@L2524-L2526 | P_k exists (premise of Lemma 3.11)
EDGE: def:time-pair#window-rule | source/paper.txt#lem:4.2@L2543-L2549 | darts of E_{0,infinity} outside E_{0,eta_k} are darts of E_{eta_k,infinity}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Transcript note: the overline/underline of the boundary arcs is lost in paper.txt (all print as dL); the TeX (Increments.tex L121-122) has pll, pul, plr. The cycle P_C uses pul t_{0,eta_k} (the red arc ending at x_k). The printed 'some point on P_k after x_k that also lies on pll' (TeX) is a typo for pul. SOURCE_GAP: S3-T6: that the part of P_k from x_k to z is a directed path in (m_{0,eta_k},E_{0,eta_k}) is justified by 'the choice of z' but needs the chain structure of Lemma 3.11 (all its darts have time pairs in [0,eta_k] up to z); and that P_C is CLOCKWISE is asserted from Figure 20 right. Topological argument by contradiction; S3-P3 applies.

NODE: lem:4.2
KIND: lemma
TITLE: Leftmost infinite geodesics are preserved in the shifted maps
STATEMENT_SOURCE: source/paper.txt#lem:4.2@L2504-L2507
PROOF_SOURCE: source/paper.txt#lem:4.2@L2509-L2560
CONTRACT_ID: D.lem-4.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294)
SOURCE_QUANTIFIERS: almost surely; for every k in Z+
SOURCE_CONCLUSION: P_{-k} is also the leftmost infinite directed geodesic in (m_{tau_k,infinity},E_{tau_k,infinity}) from x_{-k}, and P_k is also the leftmost infinite directed geodesic in (m_{eta_k,infinity},E_{eta_k,infinity}) from x_k
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.2#P-minus-k, lem:4.2#P-plus-k, lem:4.2#leftmost-in-submap
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.2#P-minus-k | source/paper.txt#lem:4.2@L2509-L2522 | P_{-k} is a directed path in the tau_k-shifted map
EDGE: lem:4.2#P-plus-k | source/paper.txt#lem:4.2@L2524-L2549 | P_k is a directed path in the eta_k-shifted map
EDGE: lem:4.2#leftmost-in-submap | source/paper.txt#lem:4.2@L2557-L2560 | Conclusion: a directed path of the shifted map that is the leftmost geodesic of the full map is the leftmost infinite directed geodesic of the shifted map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Conclusion step (paths in sub-map plus uniqueness; geodesic in the sub-map because sub-map distances dominate). S3-P3: dart-level identification.

NODE: lem:4.3#shifted-geodesic-maps
KIND: definition
TITLE: Geodesic maps of the shifted maps and the crossing set E^cross_{tau_k}
STATEMENT_SOURCE: source/paper.txt#lem:4.3-setup@L2561-L2577
PROOF_SOURCE: -
CONTRACT_ID: D.lem-4.3-shifted-geodesic-maps
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); k in Z+; Lemma 4.2
SOURCE_QUANTIFIERS: k in Z+
SOURCE_CONCLUSION: the directed left/right geodesic maps (M^L_{tau_k,infinity},E^L_{tau_k,infinity}), (M^R_{tau_k,infinity},E^R_{tau_k,infinity}) of (m_{tau_k,infinity},E_{tau_k,infinity}) cut by P_{-k}, and (M^L_{eta_k,infinity},E^L_{eta_k,infinity}), (M^R_{eta_k,infinity},E^R_{eta_k,infinity}) of (m_{eta_k,infinity},E_{eta_k,infinity}) cut by P_k; E^cross_{tau_k} the set of directed edges of E_{0,infinity} crossing dR t_{0,tau_k}, each black, one half edge in m_{0,tau_k} and one in m_{tau_k,infinity}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:4.1, lem:4.2, ext:strong-markov-walk, def:shifted-maps, eq:4.3
ROUTES: -
ROUTE_FOR: -
EDGE: def:4.1 | source/paper.txt#lem:4.3-setup@L2567-L2573 | Definition 4.1 applied to the shifted maps
EDGE: lem:4.2 | source/paper.txt#lem:4.3-setup@L2564-L2567 | P_{-k} (resp. P_k) plays the role of P_0 in the tau_k- (resp. eta_k-) shifted map
EDGE: ext:strong-markov-walk | source/paper.txt#lem:4.3-setup@L2562-L2564 | the shifted maps have the same law as the unshifted map (strong Markov of Z at tau_k, eta_k)
EDGE: def:shifted-maps | source/paper.txt#lem:4.3-setup@L2561-L2563 | m_{tau_k,infinity}, E_{tau_k,infinity}
EDGE: eq:4.3 | source/paper.txt#lem:4.3-setup@L2561-L2563 | tau_k, eta_k stopping times
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Unlabeled paragraph preceding Lemma 4.3. The claim that each crossing edge is black with half edges in both sub-maps is asserted (Figure 21); it is the content of lem:4.3#cross-edges.

NODE: lem:4.3#law-claim
KIND: step
TITLE: The left/right geodesic maps of the shifted maps have the law of (M^L_{0,infinity},E^L),(M^R_{0,infinity},E^R) jointly (4.4)
STATEMENT_SOURCE: source/paper.txt#eq4.4@L2578-L2586
PROOF_SOURCE: source/paper.txt#lem:4.3@L2624-L2625
CONTRACT_ID: D.lem-4.3-law-claim
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); k in Z+
SOURCE_QUANTIFIERS: k in Z+
SOURCE_CONCLUSION: the pairs ((M^L_{tau_k,infinity},E^L_{tau_k,infinity}),(M^R_{tau_k,infinity},E^R_{tau_k,infinity})) and ((M^L_{eta_k,infinity},E^L_{eta_k,infinity}),(M^R_{eta_k,infinity},E^R_{eta_k,infinity})) each have the same law as ((M^L_{0,infinity},E^L_{0,infinity}),(M^R_{0,infinity},E^R_{0,infinity}))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:strong-markov-walk, lem:4.2, lem:4.3#shifted-geodesic-maps, def:shifted-maps
ROUTES: -
ROUTE_FOR: -
EDGE: ext:strong-markov-walk | source/paper.txt#lem:4.3@L2624-L2625 | strong Markov property of Z at tau_k, eta_k: Z(tau_k+.)-Z(tau_k) is a copy of Z independent of the past
EDGE: lem:4.2 | source/paper.txt#lem:4.3@L2624-L2625 | P_{-k}, P_k play the role of P_0 in the shifted maps, so Def 4.1 applies
EDGE: lem:4.3#shifted-geodesic-maps | source/paper.txt#lem:4.3@L2624-L2625 | the maps whose law is computed
EDGE: def:shifted-maps | source/paper.txt#lem:4.3@L2624-L2625 | the shifted maps are the maps of the shifted walk
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Measurability of the shifted maps as functions of the shifted walk is part of the strong-Markov step.

NODE: lem:4.3#cross-edges
KIND: step
TITLE: Edges of E_{0,infinity} crossing dR t_{0,tau_k} are black with one half edge in m_{0,tau_k} and one in m_{tau_k,infinity}
STATEMENT_SOURCE: source/paper.txt#lem:4.3-setup@L2574-L2577
PROOF_SOURCE: source/paper.txt#lem:4.3-setup@L2574-L2577
CONTRACT_ID: D.lem-4.3-cross-edges
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); k in Z+
SOURCE_QUANTIFIERS: almost surely; k in Z+
SOURCE_CONCLUSION: every directed edge of E_{0,infinity} crossing dR t_{0,tau_k} is black and consists of one half edge in m_{0,tau_k} and one half edge in m_{tau_k,infinity}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:fui-mullin-triangulation#properties, def:time-pair#window-rule
ROUTES: -
ROUTE_FOR: -
EDGE: def:fui-mullin-triangulation#properties | source/paper.txt#lem:4.3-setup@L2575-L2577 | black edges cross exactly one blue edge; no red or green edge is crossed
EDGE: def:time-pair#window-rule | source/paper.txt#lem:4.3-setup@L2575-L2577 | time-pair window rule locates the half edges before/after tau_k
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: asserted with only Figure 21 as justification (the rest of Lemma 4.3 relies on it through E^cross_{tau_k}).

NODE: lem:4.3#orientation-on-Pk
KIND: step
TITLE: Edges of P_{-k} are oriented identically in E^{-k,R}_{0,infinity} and in E^R_{tau_k,infinity} union E_{0,tau_k}
STATEMENT_SOURCE: source/paper.txt#lem:4.3@L2626-L2638
PROOF_SOURCE: source/paper.txt#lem:4.3@L2626-L2638
CONTRACT_ID: D.lem-4.3-orientation-on-Pk
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); k in Z+
SOURCE_QUANTIFIERS: almost surely; k in Z+
SOURCE_CONCLUSION: every edge of P_{-k} is singly oriented along P_{-k} both in E^{-k,R}_{0,infinity} (by Definition 4.1) and in E^R_{tau_k,infinity} union E_{0,tau_k} (the requirement of Definition 4.1 is imposed on E^R_{tau_k,infinity} only, not on E_{0,tau_k}), because P_{-k} uses only edges of E_{tau_k,infinity} (Lemma 4.2) and E_{tau_k,infinity}, E_{0,tau_k} are disjoint (Lemma 2.21); this is the only subtlety in the orientation part of (4.5) for E^{-k,R}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.2, lem:2.21, def:4.1#edge-conventions
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.2 | source/paper.txt#lem:4.3@L2633-L2634 | P_{-k} only uses edges of E_{tau_k,infinity}
EDGE: lem:2.21 | source/paper.txt#lem:4.3@L2634-L2636 | E_{tau_k,infinity} and E_{0,tau_k} are disjoint
EDGE: def:4.1#edge-conventions | source/paper.txt#lem:4.3@L2627-L2632 | edges of P_k singly oriented in E^{k,R}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Only the right-map equality for k<0 requires this subtlety (source: the only subtlety of the second claim). The analogue for P_k at eta_k is not needed (left map for k>0 keeps the orientation of E_{0,eta_k}).

NODE: lem:4.3#map-decomposition
KIND: step
TITLE: Gluing identities (4.5): M^{-k,L}=M^L_{tau_k}, M^{-k,R}=M^R_{tau_k} union m_{0,tau_k}, M^{k,L}=M^L_{eta_k} union m_{0,eta_k}, M^{k,R}=M^R_{eta_k}, with matching tree and orientation parts
STATEMENT_SOURCE: source/paper.txt#eq4.5@L2587-L2621
PROOF_SOURCE: source/paper.txt#lem:4.3@L2624-L2638
CONTRACT_ID: D.lem-4.3-map-decomposition
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); k in Z+
SOURCE_QUANTIFIERS: almost surely; for every k in Z+
SOURCE_CONCLUSION: (M^{-k,L}_{0,infinity},E^{-k,L})=(M^L_{tau_k,infinity},E^L_{tau_k,infinity}); (M^{-k,R},E^{-k,R})=(M^R_{tau_k,infinity} union m_{0,tau_k}, E^R_{tau_k,infinity} union E_{0,tau_k} union E^cross_{tau_k}); (M^{k,L},E^{k,L})=(M^L_{eta_k,infinity} union m_{0,eta_k}, E^L_{eta_k,infinity} union E_{0,eta_k}); (M^{k,R},E^{k,R})=(M^R_{eta_k,infinity},E^R_{eta_k,infinity}); the unions are equalities of planar maps with boundary and half edges M-bar, and of the tree parts T, as explained at L2600-2621
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:4.1, lem:4.2, lem:4.3#shifted-geodesic-maps, lem:4.3#cross-edges, lem:4.3#orientation-on-Pk, def:4.1#remarks, def:shifted-maps, def:time-pair#window-rule
ROUTES: -
ROUTE_FOR: -
EDGE: def:4.1 | source/paper.txt#lem:4.3@L2625-L2626 | definitions of the left/right geodesic maps for the unshifted map
EDGE: lem:4.2 | source/paper.txt#lem:4.3@L2625-L2626 | the geodesic P_{-k} (P_k) is the same in the shifted map, so the left and right sets agree
EDGE: lem:4.3#shifted-geodesic-maps | source/paper.txt#lem:4.3@L2561-L2577 | maps of the shifted objects and E^cross
EDGE: lem:4.3#cross-edges | source/paper.txt#lem:4.3@L2594-L2594 | the term E^cross_{tau_k} in the orientation of M^{-k,R}
EDGE: lem:4.3#orientation-on-Pk | source/paper.txt#lem:4.3@L2626-L2638 | the orientations of edges on P_{-k} agree
EDGE: def:4.1#remarks | source/paper.txt#lem:4.3@L2476-L2480 | remark (2): half edges at x_k go to M^{k,L} if in blue triangles of t_{0,eta_k}
EDGE: def:shifted-maps | source/paper.txt#lem:4.3@L2600-L2621 | sub-maps m_{0,tau_k}, m_{0,eta_k}, shifted maps
EDGE: def:time-pair#window-rule | source/paper.txt#lem:4.3@L2600-L2621 | the unions in (4.5) are taken through the identification of darts of m_{0,tau_k}, m_{tau_k,infinity} (resp. eta_k) with darts of m_{0,infinity} by time pairs (S3-P3)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P3 (identification of sub-maps via darts and time pairs, gluing along boundary identifications) and an unstated point that for the index -k (k in Z+) I_{-k} lies in m_{tau_k,infinity} union the left boundary so the left sets agree. S3-T2: the Figure 21 caption says 'cross pul', the text before Lemma 4.3 says pur; pur is right (at time tau_k the red arc is empty).

NODE: lem:4.3
KIND: lemma
TITLE: Law and decomposition of the geodesic maps of the shifted FUI maps
STATEMENT_SOURCE: source/paper.txt#lem:4.3@L2578-L2599
PROOF_SOURCE: source/paper.txt#lem:4.3@L2624-L2638
CONTRACT_ID: D.lem-4.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294)
SOURCE_QUANTIFIERS: for every k in Z+ (law); almost surely for every k in Z+ (4.5)
SOURCE_CONCLUSION: for each k in Z+: (4.4) the pairs of directed left/right geodesic maps of the tau_k- and eta_k-shifted maps have the law of ((M^L_{0,infinity},E^L),(M^R_{0,infinity},E^R)); almost surely for every k in Z+, the identities (4.5) hold
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.3#law-claim, lem:4.3#map-decomposition
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.3#law-claim | source/paper.txt#lem:4.3@L2624-L2625 | first claim (4.4)
EDGE: lem:4.3#map-decomposition | source/paper.txt#lem:4.3@L2625-L2638 | second claim (4.5)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: (4.4) and (4.5) are printed together; (4.5) is not an inventory display (added as inv:L2590:eq-4.5).

NODE: thm:1.7.2#increment-determined
KIND: step
TITLE: X(k)-X(k-1) is a k-independent function of (M^{k,L},E^{k,L}) for k<=0 and of (M^{k-1,R},E^{k-1,R}) for k>0, given P_k, P_{k-1} read from the map
STATEMENT_SOURCE: source/paper.txt#thm1.7.2-proof@L2648-L2660
PROOF_SOURCE: source/paper.txt#thm1.7.2-proof@L2648-L2660
CONTRACT_ID: D.thm-1.7.2-increment-determined
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294)
SOURCE_QUANTIFIERS: almost surely; k in Z
SOURCE_CONCLUSION: there are measurable functionals F_L, F_R, independent of k, with X(k)-X(k-1)=F_L(M^{k,L},E^{k,L}) for k<=0 and X(k)-X(k-1)=F_R(M^{k-1,R},E^{k-1,R}) for k>0: P_k and P_{k-1} are determined by the relevant geodesic map in a manner not depending on k, and X(k)-X(k-1) is determined by P_k, P_{k-1} in a manner not depending on k
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:4.1#noncrossing-geodesics, def:4.1#Pj-determined-by-map, lem:4.3, cor:3.10, def:IsBusemann
ROUTES: -
ROUTE_FOR: -
EDGE: def:4.1#noncrossing-geodesics | source/paper.txt#thm1.7.2-proof@L2648-L2652 | P_j (j<=k) lie in (M^{k,L},E^{k,L}), P_j (j>=k) lie in (M^{k,R},E^{k,R})
EDGE: lem:4.3 | source/paper.txt#thm1.7.2-proof@L2652-L2656 | (4.4)-(4.5) identify M^{-k,L}, M^{k,R} with the maps of the shifted walks, used for the k-independence
EDGE: cor:3.10 | source/paper.txt#thm1.7.2-proof@L2656-L2658 | X(k)-X(k-1) is determined by P_k and P_{k-1} in a manner independent of k
EDGE: def:IsBusemann | source/paper.txt#thm1.7.2-proof@L2656-L2658 | X is the (measurable, a.s.-Busemann) function whose increments are read off
EDGE: def:4.1#Pj-determined-by-map | source/paper.txt#thm1.7.2-proof@L2652-L2656 | P_k and P_{k-1} are determined by the geodesic map in a manner that does not depend on k
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The bridge 'P_k, P_{k-1} are determined by the geodesic map' is now the separate SOURCE_GAP node def:4.1#Pj-determined-by-map; this node only composes it with Cor 3.10 and Lemma 4.3 and asserts that the resulting functionals F_L, F_R are measurable (SOURCE_GAP: measurability of F_L, F_R is not discussed in the source).

NODE: thm:1.7.2#equal-laws
KIND: step
TITLE: (M^{k,L},E^{k,L}), k<=0, have the same law; (M^{k,R},E^{k,R}), k>=0, have the same law
STATEMENT_SOURCE: source/paper.txt#thm1.7.2-proof@L2660-L2663
PROOF_SOURCE: source/paper.txt#thm1.7.2-proof@L2660-L2663
CONTRACT_ID: D.thm-1.7.2-equal-laws
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294)
SOURCE_QUANTIFIERS: none beyond those of SOURCE_HYPOTHESES (a single deterministic or almost-sure statement)
SOURCE_CONCLUSION: the directed left geodesic maps (M^{k,L}_{0,infinity},E^{k,L}), k in Z<=0, have the same law, and the directed right geodesic maps (M^{k,R}_{0,infinity},E^{k,R}), k in Z>=0, have the same law
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.3
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.3 | source/paper.txt#thm1.7.2-proof@L2660-L2662 | (4.4)-(4.5): (M^{-k,L})=(M^L_{tau_k}) and (M^{k,R})=(M^R_{eta_k}) have the law of the k=0 maps
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:1.7.2#proof
KIND: step
TITLE: Proof of Theorem 1.7(2): stationary increments
STATEMENT_SOURCE: source/paper.txt#thm1.7.2@L464-L491
PROOF_SOURCE: source/paper.txt#thm1.7.2-proof@L2648-L2663
CONTRACT_ID: D.thm-1.7.2-proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
SOURCE_QUANTIFIERS: none beyond those of SOURCE_HYPOTHESES (a single deterministic or almost-sure statement)
SOURCE_CONCLUSION: the increments X(k)-X(k-1), k>=1, have the same distribution, and the increments X(k)-X(k-1), k<=0, have the same distribution
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.7.2#increment-determined, thm:1.7.2#equal-laws
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.2#increment-determined | source/paper.txt#thm1.7.2-proof@L2656-L2660 | the increment is a k-independent function of the relevant map
EDGE: thm:1.7.2#equal-laws | source/paper.txt#thm1.7.2-proof@L2660-L2663 | the relevant maps have the same law across k in each half-line
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node for the proof of the frozen anchor thm:1.7.2 (slice A).

NODE: eq:4.6
KIND: display
TITLE: k_m = max{k>=0 : T_k < tau_m}
STATEMENT_SOURCE: source/paper.txt#eq4.6@L2733-L2742
PROOF_SOURCE: -
CONTRACT_ID: D.eq-4.6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); m in Z+; T_k the simultaneous running minimum times of Definition 3.3; tau_m of (4.3) (tau_m>=1)
SOURCE_QUANTIFIERS: m in Z+
SOURCE_CONCLUSION: k_m := max{k>=0: T_k<tau_m}, so lambda_{T_{k_m}} is the last active edge before time tau_m that is critical (its red endpoint is a boundary cut vertex)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:simultaneousRunningMinTimes, def:3.3#T-k, eq:4.3
ROUTES: -
ROUTE_FOR: -
EDGE: def:simultaneousRunningMinTimes | source/paper.txt#eq4.6@L2733-L2737 | simultaneous running minimum times (the set S)
EDGE: eq:4.3 | source/paper.txt#eq4.6@L2735-L2737 | tau_m the first time L hits -m
EDGE: def:3.3#T-k | source/paper.txt#eq4.6@L2733-L2737 | T_k the k-th element of S (T_0=0), k>=0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The set {k: T_k<tau_m} is finite and contains 0, so the maximum exists. The tau_m-th step is the first at which the red endpoint of the active edge is x_{-m} (eq:4.3#active-edge-times).

NODE: lem:4.5#setup
KIND: definition
TITLE: Finite trajectories A_{l,r}, one-sided trajectories, sigma_{l,m}, event H_l (4.7)-(4.12)
STATEMENT_SOURCE: source/paper.txt#lem:4.5-proof@L2750-L2792
PROOF_SOURCE: -
CONTRACT_ID: D.lem-4.5-setup
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); m in Z+; l,r in Z>=0 with l<m
SOURCE_QUANTIFIERS: m in Z+; l<m
SOURCE_CONCLUSION: A_{l,r} is the set of finite nearest-neighbour trajectories w from (0,0) to (-l,-r) whose final point is a simultaneous running minimum (4.8)-(4.9) (precisely the possible realizations of Z restricted to [0,T_{k_m}] on {Z(T_{k_m})=(-l,-r)}); for a one-sided infinite trajectory q, sigma_{l,m}(q)=inf{j>=1: q^L(j)=-(m-l)} and H_l is the event that q has no simultaneous running minimum time strictly between 0 and sigma_{l,m}(q) (4.12)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:simultaneousRunningMinTimes, eq:4.6
ROUTES: -
ROUTE_FOR: -
EDGE: def:simultaneousRunningMinTimes | source/paper.txt#lem:4.5-proof@L2788-L2792 | simultaneous running minimum time (4.12)
EDGE: eq:4.6 | source/paper.txt#lem:4.5-proof@L2770-L2771 | A_{l,r} are the realizations of Z restricted to [0,T_{k_m}]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Pure definitions; the identification of A_{l,r} with realizations of the prefix is a one-line check inside the next node.

NODE: lem:4.5#factorization
KIND: step
TITLE: Prefix/future factorization (4.14): P[Z|[0,T_{k_m}]=w, Z(T_{k_m})=(-l,-r), Z_m in E] = 4^{-n} P_{(0,0)}[Z in E cap H_l]
STATEMENT_SOURCE: source/paper.txt#lem:4.5-proof@L2794-L2810
PROOF_SOURCE: source/paper.txt#lem:4.5-proof@L2794-L2810
CONTRACT_ID: D.lem-4.5-factorization
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); m in Z+; l<m; w in A_{l,r} with n=len(w); Z_m(j)=Z(T_{k_m}+j)-Z(T_{k_m}) (4.13)
SOURCE_QUANTIFIERS: for all l,r with l<m; for all w in A_{l,r}; for all measurable sets E of one-sided trajectories
SOURCE_CONCLUSION: P[Z|[0,T_{k_m}]=w, Z(T_{k_m})=(-l,-r), Z_m in E] = 4^{-n} P_{(0,0)}[Z in E cap H_l]; the terminal time n of w is the last simultaneous running minimum time before L first reaches -m iff the future q is in H_l; independence of increments is applied at the deterministic time n, not at the non-stopping time T_{k_m}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.5#setup, eq:4.6, def:simultaneousRunningMinTimes, def:walkLaw
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.5#setup | source/paper.txt#lem:4.5-proof@L2799-L2810 | trajectory class A_{l,r} and event H_l
EDGE: eq:4.6 | source/paper.txt#lem:4.5-proof@L2797-L2808 | T_{k_m} the last simultaneous running minimum time before tau_m
EDGE: def:simultaneousRunningMinTimes | source/paper.txt#lem:4.5-proof@L2806-L2809 | terminal time of w a simultaneous running minimum time
EDGE: def:walkLaw | source/paper.txt#lem:4.5-proof@L2809-L2810 | independent increments at the deterministic time n; each w has probability 4^{-n}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Probabilistic decomposition at a non-stopping random time via a sum over deterministic times (the source stresses this). It rests only on independence of increments.

NODE: lem:4.5#conditional-law
KIND: step
TITLE: Conditional law of the prefix given the future (4.15)-(4.17): proportional to 4^{-len(w)} on A_{l,r}
STATEMENT_SOURCE: source/paper.txt#lem:4.5-proof@L2811-L2857
PROOF_SOURCE: source/paper.txt#lem:4.5-proof@L2811-L2857
CONTRACT_ID: D.lem-4.5-conditional-law
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); m in Z+; l<m; r in Z>=0
SOURCE_QUANTIFIERS: a.s. on {Z(T_{k_m})=(-l,-r)}; for all w in A_{l,r}
SOURCE_CONCLUSION: P[Z|[0,T_{k_m}]=w | Z|[T_{k_m},infinity)] = 4^{-len(w)} / sum_{w-tilde in A_{l,r}} 4^{-len(w-tilde)} almost surely on the event Z(T_{k_m})=(-l,-r)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.5#factorization, lem:4.5#setup, lem:2.18#c-finite
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.5#factorization | source/paper.txt#lem:4.5-proof@L2811-L2846 | summing (4.14) over A gives (4.15), (4.16); dividing yields the density w.r.t. E, hence (4.17) by the defining property of conditional probability
EDGE: lem:4.5#setup | source/paper.txt#lem:4.5-proof@L2811-L2833 | the set A_{l,r} and the event H_l
EDGE: lem:2.18#c-finite | source/paper.txt#lem:4.5-proof@L2836-L2853 | the normalizing sum over A_{l,r} of 4^{-len(w)} equals C_{l,r} and lies in (0,infinity), so (4.17) is a probability law
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Defining-property argument for conditional probability on a countable set of prefixes. (4.15)-(4.17) mapped here. Notation: Z_m in (4.13) is the future shifted to start at (0,0), while the conditioning sigma-algebra Z|[T_{k_m},infinity) of the lemma and of (4.18) is the unshifted future Z(T_{k_m}+.) (it contains Z(T_{k_m})); the two generate the same sigma-algebra together with Z(T_{k_m}).

NODE: lem:4.5#mullin-restriction
KIND: step
TITLE: The Mullin bijection restricts to a bijection A_{l,r} <-> Mullin maps with boundary lengths (l,r,0,0); size is len(w); orientation determined by the map
STATEMENT_SOURCE: source/paper.txt#lem:4.5-proof@L2859-L2883
PROOF_SOURCE: source/paper.txt#lem:4.5-proof@L2859-L2883
CONTRACT_ID: D.lem-4.5-mullin-restriction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); l<m; w in A_{l,r}
SOURCE_QUANTIFIERS: for all l,r in Z>=0 with l<m
SOURCE_CONCLUSION: for w in A_{l,r} the encoded Mullin map has lower-left and lower-right boundary lengths l and r and both upper boundary lengths 0; conversely every Mullin map with these four boundary lengths is encoded by a unique trajectory in A_{l,r}, of size len(w); thus the conditional law of (m_{0,T_{k_m}}, E_{0,T_{k_m}}) given the future is the law of a directed Boltzmann Mullin map with parameter (l,r) of Definition 2.17, where the orientation is determined by the map by Definition 2.9
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.7, lem:2.8, def:boltzmannLaw, def:MMap.size, def:orientation, lem:4.5#setup, lem:4.5#conditional-law, lem:2.18#c-finite
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.7 | source/paper.txt#lem:4.5-proof@L2873-L2876 | the Mullin bijection between walks and Mullin maps
EDGE: lem:2.8 | source/paper.txt#lem:4.5-proof@L2870-L2875 | boundary lengths of the Mullin map encoded by w
EDGE: def:boltzmannLaw | source/paper.txt#lem:4.5-proof@L2876-L2881 | Definition 2.17: Boltzmann Mullin map with parameter (l,r), weights 4^{-size}
EDGE: def:MMap.size | source/paper.txt#lem:4.5-proof@L2877-L2879 | size of the Mullin map equals len(w)
EDGE: def:orientation | source/paper.txt#lem:4.5-proof@L2880-L2881 | orientation is determined by the map (Def 2.9)
EDGE: lem:4.5#conditional-law | source/paper.txt#lem:4.5-proof@L2877-L2879 | weights 4^{-len(w)} on the set A_{l,r}
EDGE: lem:4.5#setup | source/paper.txt#lem:4.5-proof@L2859-L2876 | the trajectory class A_{l,r} put in bijection with Mullin maps of boundary lengths (l,r,0,0)
EDGE: lem:2.18#c-finite | source/paper.txt#lem:4.5-proof@L2878-L2879 | the normalization C_{l,r} of Definition 2.17 is finite and positive, so proportionality to 4^{-s(m)} identifies the law
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier change walk <-> Mullin map. S3 Q1: the law obtained is the FREE Boltzmann law (2.18) (all walks of A_{l,r}), not the E1-restricted law; the restricted Lemma 2.18 is NOT used, only the normalization claim lem:2.18#c-finite of Definition 2.17 (the part of Lemma 2.18 that L1594 attributes well-definedness to).

NODE: lem:4.5
KIND: lemma
TITLE: Conditional law of the prefix m_{0,T_{k_m}} given the future is Boltzmann Mullin with parameter (-L(T_{k_m}),-R(T_{k_m}))
STATEMENT_SOURCE: source/paper.txt#lem:4.5@L2744-L2747
PROOF_SOURCE: source/paper.txt#lem:4.5-proof@L2750-L2883
CONTRACT_ID: D.lem-4.5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); m in Z+; T_{k_m} of (4.6); Boltzmann law of Definition 2.17
SOURCE_QUANTIFIERS: for every m in Z+
SOURCE_CONCLUSION: conditioned on Z|[T_{k_m},infinity), the conditional law of (m_{0,T_{k_m}}, E_{0,T_{k_m}}) is the law of a directed Boltzmann Mullin map with parameter (-L(T_{k_m}), -R(T_{k_m}))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:4.6, lem:4.5#conditional-law, lem:4.5#mullin-restriction, def:boltzmannLaw, lem:2.18#c-finite
ROUTES: -
ROUTE_FOR: -
EDGE: eq:4.6 | source/paper.txt#lem:4.5@L2744-L2747 | definition of T_{k_m}
EDGE: lem:4.5#conditional-law | source/paper.txt#lem:4.5-proof@L2850-L2857 | conditional law of the walk prefix given the future
EDGE: lem:4.5#mullin-restriction | source/paper.txt#lem:4.5-proof@L2859-L2883 | translation to directed Boltzmann Mullin maps
EDGE: def:boltzmannLaw | source/paper.txt#lem:4.5@L2745-L2747 | Definition 2.17
EDGE: lem:2.18#c-finite | source/paper.txt#lem:4.5@L2745-L2747 | hypothesis C_{l,r} in (0,infinity) of def:boltzmannLaw for the parameter (-L(T_{k_m}),-R(T_{k_m}))
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: On the event under consideration (l,r)=(-L(T_{k_m}),-R(T_{k_m})); the l<m requirement holds since T_{k_m}<tau_m.

NODE: eq:4.18
KIND: definition
TITLE: sigma-algebra F_m = sigma(Z|[T_{k_m},infinity), SDP_{m_{0,infinity}}(u_0,u_{T_{k_m}}))
STATEMENT_SOURCE: source/paper.txt#eq4.18@L2885-L2888
PROOF_SOURCE: -
CONTRACT_ID: D.eq-4.18
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); m in Z+; u_n (resp. v_n) the red (resp. blue) endpoint of the n-th active edge lambda_n
SOURCE_QUANTIFIERS: m in Z+
SOURCE_CONCLUSION: F_m := sigma(Z|[T_{k_m},infinity), SDP_{m_{0,infinity}}(u_0,u_{T_{k_m}}))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:4.6, def:sdpE, def:fui-mullin-map
ROUTES: -
ROUTE_FOR: -
EDGE: eq:4.6 | source/paper.txt#eq4.18@L2885-L2888 | T_{k_m}
EDGE: def:sdpE | source/paper.txt#eq4.18@L2885-L2888 | directed distance SDP on m_{0,infinity} between u_0 and u_{T_{k_m}}
EDGE: def:fui-mullin-map | source/paper.txt#eq4.18@L2885-L2888 | active edges lambda_n, endpoints u_n, v_n and the map m_{0,infinity}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:4.6#restriction-well-defined
KIND: step
TITLE: Restrictions of the geodesic maps to m_{0,T_{k_m}} are unambiguous
STATEMENT_SOURCE: source/paper.txt#lem:4.6-pre@L2890-L2903
PROOF_SOURCE: source/paper.txt#lem:4.6-pre@L2890-L2903
CONTRACT_ID: D.lem-4.6-restriction-well-defined
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); m in Z+
SOURCE_QUANTIFIERS: for every m in Z+
SOURCE_CONCLUSION: since T_{k_m} is a simultaneous running minimum time, dR t_{0,T_{k_m}} degenerates to a point (Lemma 2.3) and dR m_{0,T_{k_m}} is empty (Lemma 2.8); hence no black edge of m_{0,infinity} has one black half edge in m_{0,T_{k_m}} and the other outside, so the restrictions (M^L_{0,T_{k_m}},E^L_{0,T_{k_m}}), (M^R_{0,T_{k_m}},E^R_{0,T_{k_m}}) of the infinite geodesic maps are well defined
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.3, lem:2.8, def:simultaneousRunningMinTimes, eq:4.6, def:4.1, def:time-pair#window-rule
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.3 | source/paper.txt#lem:4.6-pre@L2900-L2902 | dR t_{0,T} is a single point at a simultaneous running minimum time
EDGE: lem:2.8 | source/paper.txt#lem:4.6-pre@L2900-L2903 | boundary lengths of m_{0,T}: the upper right boundary is empty
EDGE: def:simultaneousRunningMinTimes | source/paper.txt#lem:4.6-pre@L2900-L2901 | T_{k_m} is a simultaneous running minimum time
EDGE: def:4.1 | source/paper.txt#lem:4.6-pre@L2891-L2896 | the infinite geodesic maps being restricted
EDGE: eq:4.6 | source/paper.txt#lem:4.6-pre@L2900-L2901 | T_{k_m} is one of the T_k
EDGE: def:time-pair#window-rule | source/paper.txt#lem:4.6-pre@L2902-L2903 | restriction to m_{0,T} is read on darts through time pairs; no black dart has one half edge inside m_{0,T} and one outside
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Unlabeled paragraph; S3-P3 applies: restriction defined through darts via time pairs.

NODE: lem:4.6#P0-prefix
KIND: step
TITLE: P_0 visits u_{T_{k_m}} exactly once; its initial part is the leftmost geodesic of the finite map and has length SDP(u_0,u_{T_{k_m}}), a function of Z|[0,T_{k_m}] and F_m-measurable data
STATEMENT_SOURCE: source/paper.txt#lem:4.6@L2909-L2914
PROOF_SOURCE: source/paper.txt#lem:4.6@L2909-L2914
CONTRACT_ID: D.lem-4.6-P0-prefix
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); m in Z+
SOURCE_QUANTIFIERS: almost surely; for every m in Z+
SOURCE_CONCLUSION: P_0 visits u_{T_{k_m}} exactly once and P_0(u_0,u_{T_{k_m}}) is the leftmost directed geodesic in (m_{0,T_{k_m}},E_{0,T_{k_m}}) from u_0 to u_{T_{k_m}}; it depends only on Z|[0,T_{k_m}] via the Mullin bijection and has length SDP_{m_{0,infinity}}(u_0,u_{T_{k_m}})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:3.9, prop:2.7, eq:4.6
ROUTES: -
ROUTE_FOR: -
EDGE: cor:3.9 | source/paper.txt#lem:4.6@L2909-L2912 | P_0 visits u_{T} exactly once and its initial part is the leftmost geodesic of the finite map
EDGE: prop:2.7 | source/paper.txt#lem:4.6@L2912-L2914 | the part depends only on the prefix of the walk through the Mullin bijection
EDGE: eq:4.6 | source/paper.txt#lem:4.6@L2909-L2910 | u_{T_{k_m}} with T_{k_m}=T_k a cone time
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3 audit: the length equals the finite-map length because geodesics from u_0 to u_T cannot leave m_{0,T} (Lemma 3.2).

NODE: lem:4.6#identify-finite-maps
KIND: step
TITLE: The restrictions of the infinite geodesic maps to m_{0,T_{k_m}} are the finite directed left/right geodesic maps of Definition 2.15 cut by P_0(u_0,u_{T_{k_m}})
STATEMENT_SOURCE: source/paper.txt#lem:4.6@L2914-L2918
PROOF_SOURCE: source/paper.txt#lem:4.6@L2914-L2918
CONTRACT_ID: D.lem-4.6-identify-finite-maps
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); m in Z+
SOURCE_QUANTIFIERS: almost surely; for every m in Z+
SOURCE_CONCLUSION: (M^L_{0,T_{k_m}},E^L_{0,T_{k_m}}) and (M^R_{0,T_{k_m}},E^R_{0,T_{k_m}}) are the directed left and right geodesic maps of (m_{0,T_{k_m}},E_{0,T_{k_m}}) cut by P_0(u_0,u_{T_{k_m}})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.6#restriction-well-defined, lem:4.6#P0-prefix, def:4.1, def:geodesicCutMaps, lem:3.2, prop:3.5#cut-vertices, def:2.15#left-right-sets, def:time-pair#window-rule
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.6#restriction-well-defined | source/paper.txt#lem:4.6@L2914-L2916 | the restrictions are unambiguous
EDGE: lem:4.6#P0-prefix | source/paper.txt#lem:4.6@L2909-L2914 | the cutting geodesic is P_0(u_0,u_{T_{k_m}})
EDGE: def:4.1 | source/paper.txt#lem:4.6@L2914-L2916 | Definition 4.1 for k=0
EDGE: def:geodesicCutMaps | source/paper.txt#lem:4.6@L2914-L2916 | Definition 2.15: left/right geodesic maps of a finite directed Mullin map
EDGE: lem:3.2 | source/paper.txt#lem:4.6@L2914-L2916 | u_{T_{k_m}} separates the finite part from the rest
EDGE: def:2.15#left-right-sets | source/paper.txt#lem:4.6@L2914-L2916 | left and right sets in the finite map
EDGE: prop:3.5#cut-vertices | source/paper.txt#lem:4.6@L2914-L2916 | premise of Lemma 3.2: lambda_{T_{k_m}} is a critical edge, u_{T_{k_m}} a boundary cut vertex
EDGE: def:time-pair#window-rule | source/paper.txt#lem:4.6@L2914-L2918 | orientations agree: E_{0,infinity} restricted to m_{0,T_{k_m}} equals E_{0,T_{k_m}} through time pairs
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P7: "by comparing Definition 2.15 with Definition 4.1" hides a planar identification (the infinite left set for I_0 restricted to m_{0,T} equals the finite left set because u_T lies on P_0 and dL t and separates; orientations agree as dR is empty).

NODE: lem:4.6#conditional-law-given-Fm
KIND: step
TITLE: Given F_m, the finite prefix has the Boltzmann law with parameter (-L(T_{k_m}),-R(T_{k_m})) conditioned on |P|=s
STATEMENT_SOURCE: source/paper.txt#lem:4.6@L2916-L2919
PROOF_SOURCE: source/paper.txt#lem:4.6@L2916-L2919
CONTRACT_ID: D.lem-4.6-conditional-law-given-Fm
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); m in Z+
SOURCE_QUANTIFIERS: for every m in Z+
SOURCE_CONCLUSION: conditionally on F_m, the directed prefix (m_{0,T_{k_m}}, E_{0,T_{k_m}}) is a directed Boltzmann Mullin map with parameter (l,r)=(-L(T_{k_m}),-R(T_{k_m})) conditioned on the length of its leftmost geodesic from u_0 to u_{T_{k_m}} being SDP(u_0,u_{T_{k_m}})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.5, eq:4.18, lem:4.6#P0-prefix
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.5 | source/paper.txt#lem:4.6@L2918-L2919 | law of the prefix given the future Z restricted to [T_{k_m},infinity)
EDGE: eq:4.18 | source/paper.txt#lem:4.6@L2916-L2919 | F_m generated by the future and the geodesic length
EDGE: lem:4.6#P0-prefix | source/paper.txt#lem:4.6@L2912-L2914 | the geodesic length SDP is a function of the prefix
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Extra conditioning on a function of the prefix (the length of the leftmost geodesic); the source folds this into one sentence.

NODE: lem:4.6
KIND: lemma
TITLE: Conditional independence of the restrictions of the left and right geodesic maps given F_m
STATEMENT_SOURCE: source/paper.txt#lem:4.6@L2905-L2907
PROOF_SOURCE: source/paper.txt#lem:4.6@L2909-L2919
CONTRACT_ID: D.lem-4.6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); m in Z+; F_m of (4.18)
SOURCE_QUANTIFIERS: for every m in Z+
SOURCE_CONCLUSION: (M^L_{0,T_{k_m}},E^L_{0,T_{k_m}}) and (M^R_{0,T_{k_m}},E^R_{0,T_{k_m}}) are conditionally independent given F_m
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.6#restriction-well-defined, lem:4.6#identify-finite-maps, lem:4.6#conditional-law-given-Fm, lem:2.19
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.6#restriction-well-defined | source/paper.txt#lem:4.6-pre@L2900-L2903 | the restrictions are defined
EDGE: lem:4.6#identify-finite-maps | source/paper.txt#lem:4.6@L2914-L2918 | they are the finite left/right geodesic maps cut by P_0(u_0,u_T)
EDGE: lem:4.6#conditional-law-given-Fm | source/paper.txt#lem:4.6@L2916-L2919 | conditional law of the prefix given F_m
EDGE: lem:2.19 | source/paper.txt#lem:4.6@L2918-L2919 | conditional independence of the directed left and right geodesic maps given the geodesic length in a directed Boltzmann Mullin map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:4.7#shift-recursion
KIND: step
TITLE: Shift recursion (4.19)-(4.21): T_{k_{m+1}}=T_{k_m}+T(Z_m), Z_{m+1}=Z_m(.+T(Z_m)); Z|[T_{k_{m+1}},infinity) is measurable w.r.t. Z|[T_{k_m},infinity)
STATEMENT_SOURCE: source/paper.txt#lem:4.7-proof@L2924-L2942
PROOF_SOURCE: source/paper.txt#lem:4.7-proof@L2924-L2942
CONTRACT_ID: D.lem-4.7-shift-recursion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); m in Z+; Z_m(j)=Z(j+T_{k_m}); tau(Z_m)=min{n: L_m(n)=-m-1}; T(Z_m)=max{n<tau(Z_m): simultaneous running minimum time of Z_m}
SOURCE_QUANTIFIERS: for every m in Z+
SOURCE_CONCLUSION: T_{k_{m+1}} = T_{k_m} + T(Z_m) and Z_{m+1}(j) = Z_m(j+T(Z_m)) for all j>=0; hence Z|[T_{k_{m+1}},infinity) is measurable w.r.t. Z|[T_{k_m},infinity)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:simultaneousRunningMinTimes, def:3.3#T-k, eq:4.3, eq:4.6, lem:3.4#shift-invariance
ROUTES: -
ROUTE_FOR: -
EDGE: def:simultaneousRunningMinTimes | source/paper.txt#lem:4.7-proof@L2938-L2940 | cone/simultaneous running minimum times of Z and of Z_m (T_{k_m} is itself such a time)
EDGE: eq:4.3 | source/paper.txt#lem:4.7-proof@L2938-L2940 | tau_{m+1} for Z as tau(Z_m) after the shift
EDGE: eq:4.6 | source/paper.txt#lem:4.7-proof@L2938-L2940 | definition of k_m, k_{m+1}
EDGE: def:3.3#T-k | source/paper.txt#lem:4.7-proof@L2938-L2940 | T(Z_m) is the largest such time before tau(Z_m); T_{k_{m+1}}=T_{k_m}+T(Z_m)
EDGE: lem:3.4#shift-invariance | source/paper.txt#lem:4.7-proof@L2938-L2940 | n > T_{k_m} is a simultaneous running minimum time of Z iff n-T_{k_m} is one of the shifted walk Z_m, hence T_{k_{m+1}} = T_{k_m} + T(Z_m)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3 audit: valid since T_{k_m} is itself a simultaneous running minimum time, so the running minima of the shifted walk are the global minima.

NODE: lem:4.7#sdp-additivity
KIND: step
TITLE: SDP additivity (4.22) and containment of geodesics from u_{T_{k_m}} to u_{T_{k_{m+1}}} in m_{T_{k_m},infinity}
STATEMENT_SOURCE: source/paper.txt#lem:4.7-proof@L2942-L2954
PROOF_SOURCE: source/paper.txt#lem:4.7-proof@L2942-L2954
CONTRACT_ID: D.lem-4.7-sdp-additivity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); m in Z+
SOURCE_QUANTIFIERS: almost surely; for every m in Z+
SOURCE_CONCLUSION: SDP(u_0,u_{T_{k_{m+1}}}) = SDP(u_0,u_{T_{k_m}}) + SDP(u_{T_{k_m}},u_{T_{k_{m+1}}}); every directed geodesic from u_{T_{k_m}} to u_{T_{k_{m+1}}} lies in (m_{T_{k_m},infinity},E_{T_{k_m},infinity}); hence both terms and SDP(u_0,u_{T_{k_{m+1}}}) are F_m-measurable
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.2, prop:3.5#cut-vertices, def:time-pair#window-rule, def:shifted-maps, prop:2.7, def:2.14
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.2 | source/paper.txt#lem:4.7-proof@L2942-L2946 | every directed path from u_0 to u_{T_{k_{m+1}}} passes the cut vertex u_{T_{k_m}}; a geodesic leaving m_{0,T_{k_m}} returns to u_{T_{k_m}}
EDGE: def:shifted-maps | source/paper.txt#lem:4.7-proof@L2948-L2953 | m_{T_{k_m},infinity} determined by Z restricted to [T_{k_m},infinity)
EDGE: prop:2.7 | source/paper.txt#lem:4.7-proof@L2952-L2953 | the shifted map is a function of Z restricted to [T_{k_m},infinity)
EDGE: def:2.14 | source/paper.txt#lem:4.7-proof@L2948-L2951 | directed geodesic: minimal length, hence no repeated vertex
EDGE: prop:3.5#cut-vertices | source/paper.txt#lem:4.7-proof@L2942-L2944 | premise of Lemma 3.2: lambda_{T_{k_m}} is critical, u_{T_{k_m}} a boundary cut vertex
EDGE: def:time-pair#window-rule | source/paper.txt#lem:4.7-proof@L2948-L2953 | geodesics outside m_{0,T_{k_m}} consist of darts of E_{T_{k_m},infinity} (identification through time pairs)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3-P3: containment of geodesics in m_{T,infinity} is an identification via darts (time pairs). SOURCE_GAP: Lemma 3.2 is applied to u'=u_{T_{k_{m+1}}}, which must be a vertex outside m_{0,T_{k_m}}; if L(T_{k_{m+1}})=L(T_{k_m}) then u_{T_{k_{m+1}}}=u_{T_{k_m}} (the running minimum need not decrease) and the identity (4.22) is trivial (second term 0); the case split is not stated in the source.

NODE: lem:4.7#decreasing
KIND: step
TITLE: F_{m+1} is contained in F_m
STATEMENT_SOURCE: source/paper.txt#lem:4.7-proof@L2924-L2954
PROOF_SOURCE: source/paper.txt#lem:4.7-proof@L2924-L2954
CONTRACT_ID: D.lem-4.7-decreasing
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); m in Z+
SOURCE_QUANTIFIERS: for every m in Z+
SOURCE_CONCLUSION: F_{m+1} subset F_m for every m in Z+
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.7#shift-recursion, lem:4.7#sdp-additivity, eq:4.18
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.7#shift-recursion | source/paper.txt#lem:4.7-proof@L2942-L2942 | Z restricted to [T_{k_{m+1}},infinity) is F_m-measurable
EDGE: lem:4.7#sdp-additivity | source/paper.txt#lem:4.7-proof@L2944-L2954 | SDP(u_0,u_{T_{k_{m+1}}}) is F_m-measurable
EDGE: eq:4.18 | source/paper.txt#lem:4.7-proof@L2924-L2925 | generators of F_m and F_{m+1}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:4.7#iid-excursions
KIND: step
TITLE: Reduction to the Hewitt-Savage 0-1 law for the i.i.d. excursions X_j (4.23)
STATEMENT_SOURCE: source/paper.txt#lem:4.7-proof@L2955-L2965
PROOF_SOURCE: source/paper.txt#lem:4.7-proof@L2955-L2965
CONTRACT_ID: D.lem-4.7-iid-excursions
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); X_j=(Z(.+T_{j-1})-Z(T_{j-1}))|[0,T_j-T_{j-1}], j>=1
SOURCE_QUANTIFIERS: for all m>=1
SOURCE_CONCLUSION: the X_j, j>=1, are i.i.d.; all F_m are measurable w.r.t. sigma(X_j, j>=1)=sigma(Z); so by the Hewitt-Savage law it suffices to show every event of cap_m F_m is unchanged by any finite permutation of the X_j, which suffices for a permutation of the first k variables
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.4, prop:3.5#cut-vertices, def:3.3#T-k, ext:hewitt-savage, eq:4.18
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.4 | source/paper.txt#lem:4.7-proof@L2955-L2958 | the excursions X_j between consecutive simultaneous running minimum times are i.i.d. given T_{j-1}<infinity
EDGE: ext:hewitt-savage | source/paper.txt#lem:4.7-proof@L2958-L2961 | Hewitt-Savage 0-1 law applied to the i.i.d. sequence X_j
EDGE: eq:4.18 | source/paper.txt#lem:4.7-proof@L2959-L2961 | F_m measurable w.r.t. sigma(Z)
EDGE: prop:3.5#cut-vertices | source/paper.txt#lem:4.7-proof@L2955-L2958 | T_j<infinity almost surely for all j and T_j->infinity, so the X_j are (unconditionally) i.i.d. and sigma(X_j, j>=1)=sigma(Z)
EDGE: def:3.3#T-k | source/paper.txt#lem:4.7-proof@L2955-L2958 | T_j, T_{j-1} in the definition (4.23) of X_j
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3-P5: Hewitt-Savage is applied to the excursions X_j (countable state space), not to the steps of Z. SOURCE_GAP: S3-P5(b): the events of F_m are events of Omega; Z<->(X_j)_j is a bijection on the full-measure set {T_j<infinity for all j}, and 'unchanged after the permutation' is meant as invariance of the set of sequences; not stated in the source.

NODE: lem:4.7#permutation-invariance-event
KIND: step
TITLE: The event {k_m>=k} = {min_{0<=j<=T_k} L(j) > -m} is invariant under permuting X_1..X_k (4.25)
STATEMENT_SOURCE: source/paper.txt#lem:4.7-proof@L2970-L2977
PROOF_SOURCE: source/paper.txt#lem:4.7-proof@L2970-L2977
CONTRACT_ID: D.lem-4.7-permutation-invariance-event
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); m>=1; k>=1
SOURCE_QUANTIFIERS: for every m,k
SOURCE_CONCLUSION: {k_m>=k} = {min_{0<=j<=T_k} L(j) > -m}, which is unchanged by permuting X_1,...,X_k since T_k and min_{0<=j<=T_k}L(j) are invariant
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:4.6, def:simultaneousRunningMinTimes, lem:4.7#iid-excursions
ROUTES: -
ROUTE_FOR: -
EDGE: eq:4.6 | source/paper.txt#lem:4.7-proof@L2972-L2975 | definition of k_m
EDGE: def:simultaneousRunningMinTimes | source/paper.txt#lem:4.7-proof@L2975-L2977 | T_k and min L on [0,T_k] are sums/minima over the excursions X_1..X_k (each excursion ends at its own running minimum)
EDGE: lem:4.7#iid-excursions | source/paper.txt#lem:4.7-proof@L2975-L2977 | the excursions X_1..X_k and the action of a finite permutation on Z
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3-P5(a): permutation invariance of min_{[0,T_k]}L holds because each excursion ends at a simultaneous running minimum.

NODE: lem:4.7#sdp-sum
KIND: step
TITLE: SDP(u_0,u_{T_{k_{m-prime}}}) = sum_{j<=k_{m-prime}} SDP(u_{T_{j-1}},u_{T_j}) with the j-th term a function of X_j (4.26)
STATEMENT_SOURCE: source/paper.txt#lem:4.7-proof@L2979-L2994
PROOF_SOURCE: source/paper.txt#lem:4.7-proof@L2979-L2994
CONTRACT_ID: D.lem-4.7-sdp-sum
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); m-prime>=1
SOURCE_QUANTIFIERS: almost surely; for every m-prime
SOURCE_CONCLUSION: every directed geodesic from u_0 to u_{T_{k_{m-prime}}} visits each u_{T_j}, 0<=j<=k_{m-prime}, exactly once and its part from u_{T_{j-1}} to u_{T_j} lies in (m_{T_{j-1},T_j},E_{T_{j-1},T_j}); hence SDP(u_0,u_{T_{k_{m-prime}}}) = sum over 1<=j<=k_{m-prime} of SDP(u_{T_{j-1}},u_{T_j}), where the j-th term is determined by X_j via the Mullin bijection
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.2, prop:3.5#cut-vertices, lem:4.7#sdp-additivity, def:time-pair#window-rule, prop:2.7, def:shifted-maps
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.2 | source/paper.txt#lem:4.7-proof@L2979-L2985 | every directed path to u_{T_{k_{m'}}} passes the cut vertices u_{T_j}, 0<=j<=k_{m'}
EDGE: prop:2.7 | source/paper.txt#lem:4.7-proof@L2992-L2994 | each term is a function of the excursion X_j via the Mullin bijection
EDGE: def:shifted-maps | source/paper.txt#lem:4.7-proof@L2983-L2985 | windows m_{T_{j-1},T_j}
EDGE: prop:3.5#cut-vertices | source/paper.txt#lem:4.7-proof@L2979-L2982 | premise of Lemma 3.2 at each T_j: lambda_{T_j} critical
EDGE: lem:4.7#sdp-additivity | source/paper.txt#lem:4.7-proof@L2982-L2985 | the same containment argument as (4.22), iterated over j
EDGE: def:time-pair#window-rule | source/paper.txt#lem:4.7-proof@L2983-L2985 | the part from u_{T_{j-1}} to u_{T_j} lies in E_{T_{j-1},T_j} (darts identified through time pairs)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3-P3: containment via darts and time pairs.

NODE: lem:4.7#permutation-invariance-F
KIND: step
TITLE: Every event of F_{m-prime} cap {k_m>=k} is unchanged by permuting X_1..X_k, for m<=m-prime (4.24)
STATEMENT_SOURCE: source/paper.txt#lem:4.7-proof@L2966-L2998
PROOF_SOURCE: source/paper.txt#lem:4.7-proof@L2966-L2998
CONTRACT_ID: D.lem-4.7-permutation-invariance-F
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); m<=m-prime; k>=1
SOURCE_QUANTIFIERS: for all 1<=m<=m-prime, k>=1
SOURCE_CONCLUSION: on {k_m>=k}, Z|[T_{k_{m-prime}},infinity) and SDP(u_0,u_{T_{k_{m-prime}}}) are unchanged by any permutation of X_1..X_k; hence every event of the trace sigma-algebra F_{m-prime} cap {k_m>=k} is unchanged
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.7#permutation-invariance-event, lem:4.7#sdp-sum, lem:4.7#iid-excursions, eq:4.18, eq:4.6
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.7#permutation-invariance-event | source/paper.txt#lem:4.7-proof@L2972-L2977 | {k_m>=k} unchanged
EDGE: lem:4.7#sdp-sum | source/paper.txt#lem:4.7-proof@L2979-L2996 | SDP term sum unchanged since k_{m'}>=k_m>=k
EDGE: eq:4.18 | source/paper.txt#lem:4.7-proof@L2997-L2998 | definition of F_{m'}
EDGE: eq:4.6 | source/paper.txt#lem:4.7-proof@L2977-L2979 | k_{m'}>=k_m for m'>=m, so Z after T_{k_{m'}} is unchanged
EDGE: lem:4.7#iid-excursions | source/paper.txt#lem:4.7-proof@L2962-L2965 | the permutation of X_1..X_k acts on Z; Z after T_k is unchanged
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3-P5(a): the index k_{m'} itself is unchanged by the permutation on {k_m>=k} (tau_{m'}>T_k because min_{[0,T_k]}L>-m>=-m', and the walk after T_k is untouched); used silently in (4.26) and in 'Z|[T_{k_{m'}},infinity) remains unchanged'.

NODE: lem:4.7#limit-event-cap
KIND: step
TITLE: Passage to cap_{m-prime} F_{m-prime} (4.27) and increasing limit E cap {k_m>=k} up to E
STATEMENT_SOURCE: source/paper.txt#lem:4.7-proof@L2999-L3008
PROOF_SOURCE: source/paper.txt#lem:4.7-proof@L2999-L3008
CONTRACT_ID: D.lem-4.7-limit-event-cap
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); E in cap_{m-prime>=1} F_{m-prime}
SOURCE_QUANTIFIERS: for every E, m, k
SOURCE_CONCLUSION: cap_{m-prime>=m}(F_{m-prime} cap {k_m>=k}) = cap_{m-prime>=1}(F_{m-prime}) cap {k_m>=k} because F is decreasing; hence for E in cap F_{m-prime}, E cap {k_m>=k} is unchanged by the permutation; since k_m increases to infinity a.s. as m tends to infinity, E is the increasing limit of E cap {k_m>=k} and is itself invariant
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.7#permutation-invariance-F, lem:4.7#decreasing, prop:3.5#cut-vertices, eq:4.3
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.7#permutation-invariance-F | source/paper.txt#lem:4.7-proof@L2999-L3003 | invariance for each m'>=m
EDGE: lem:4.7#decreasing | source/paper.txt#lem:4.7-proof@L2999-L3002 | F_{m'} decreasing in m' gives equality of the intersections
EDGE: prop:3.5#cut-vertices | source/paper.txt#lem:4.7-proof@L3006-L3008 | T_k<infinity for every k, so k_m>=k as soon as tau_m>T_k
EDGE: eq:4.3 | source/paper.txt#lem:4.7-proof@L3006-L3008 | tau_m increases to infinity, so k_m increases to infinity almost surely
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3-P5(c): k_m increases to infinity a.s. (T_k<tau_m eventually); limit interchange.

NODE: lem:4.7
KIND: lemma
TITLE: The sigma-algebras F_m are decreasing with trivial intersection
STATEMENT_SOURCE: source/paper.txt#lem:4.7@L2921-L2922
PROOF_SOURCE: source/paper.txt#lem:4.7-proof@L2924-L3008
CONTRACT_ID: D.lem-4.7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); F_m of (4.18)
SOURCE_QUANTIFIERS: m>=1
SOURCE_CONCLUSION: F_m, m>=1, is decreasing, and every event of cap_{m>=1}F_m has probability 0 or 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.7#decreasing, lem:4.7#iid-excursions, lem:4.7#limit-event-cap
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.7#decreasing | source/paper.txt#lem:4.7-proof@L2924-L2954 | first claim
EDGE: lem:4.7#iid-excursions | source/paper.txt#lem:4.7-proof@L2955-L2965 | reduction to Hewitt-Savage
EDGE: lem:4.7#limit-event-cap | source/paper.txt#lem:4.7-proof@L2999-L3008 | every event of the intersection is permutation invariant
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop:4.4#sub-maps
KIND: definition
TITLE: Finite directed submaps (M^L_s,E^L_s), (M^R_s,E^R_s) of the infinite geodesic maps, s in Z+
STATEMENT_SOURCE: source/paper.txt#prop:4.4-proof@L3010-L3047
PROOF_SOURCE: -
CONTRACT_ID: D.prop-4.4-sub-maps
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); s in Z+; P_0 the leftmost infinite geodesic from x_0
SOURCE_QUANTIFIERS: s in Z+
SOURCE_CONCLUSION: (M^L_s,E^L_s): with k the smallest k>=s such that x_{-k} lies on P_0, intersect (M^L_{0,infinity},E^L) with the bounded closed region bounded by the counterclockwise arc from x_0 to x_{-k} on dL t_{0,infinity} and the part of P_0 from x_0 to x_{-k}; (M^R_s,E^R_s): with k the smallest k>=s such that y_k is joined by a green edge to some vertex of P_0, and x the vertex of P_0 closest to x_0 so joined, intersect (M^R_{0,infinity},E^R) with the bounded closed region bounded by the clockwise arc from x_0 to y_k on dR t_{0,infinity}, the green edge xy_k, and P_0 from x_0 to x
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:4.1, prop:3.5#cut-vertices, cor:3.9, def:fui-mullin-map
ROUTES: -
ROUTE_FOR: -
EDGE: def:4.1 | source/paper.txt#prop:4.4-proof@L3012-L3047 | the infinite geodesic maps being intersected with regions
EDGE: def:fui-mullin-map | source/paper.txt#prop:4.4-proof@L3036-L3047 | boundary arcs dL, dR of t_{0,infinity}, green edges of t_{0,infinity}
EDGE: prop:3.5#cut-vertices | source/paper.txt#prop:4.4-proof@L3016-L3019 | infinitely many critical edges lambda_{T_m} with boundary cut vertices u_{T_m}
EDGE: cor:3.9 | source/paper.txt#prop:4.4-proof@L3016-L3019 | P_0 visits every u_{T_m}, so the smallest k>=s with x_{-k} on P_0 exists; the blue endpoint of lambda_{T_m} is joined to u_{T_m} on P_0 by a green edge, so the smallest k>=s with y_k joined to P_0 exists
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Construction (Figure 23). In the source the existence of the green edge from y_k to P_0 is justified by the same remark (infinitely many boundary cut vertices); the bounded region and its intersection with the map are planar-topology notions (AUTO-7: refinement).

NODE: prop:4.4#event-Em
KIND: step
TITLE: Event E_m = {min(-L(T_{k_m}),-R(T_{k_m}))>=s} is F_m-measurable (4.28)
STATEMENT_SOURCE: source/paper.txt#eq4.28@L3048-L3052
PROOF_SOURCE: source/paper.txt#prop:4.4-proof@L3048-L3052
CONTRACT_ID: D.prop-4.4-event-Em
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); s,m in Z+
SOURCE_QUANTIFIERS: m in Z+ (s fixed)
SOURCE_CONCLUSION: E_m(s):={min(-L(T_{k_m}),-R(T_{k_m}))>=s} belongs to F_m, being measurable w.r.t. Z(T_{k_m})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:4.18, eq:4.6
ROUTES: -
ROUTE_FOR: -
EDGE: eq:4.18 | source/paper.txt#prop:4.4-proof@L3052-L3052 | F_m contains sigma(Z(T_{k_m}))
EDGE: eq:4.6 | source/paper.txt#prop:4.4-proof@L3050-L3050 | T_{k_m}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop:4.4#submap-determined
KIND: step
TITLE: On E_m, (M^L_s,E^L_s) and (M^R_s,E^R_s) are directed submaps of the restrictions to m_{0,T_{k_m}} and are determined by them
STATEMENT_SOURCE: source/paper.txt#prop:4.4-proof@L3052-L3064
PROOF_SOURCE: source/paper.txt#prop:4.4-proof@L3052-L3064
CONTRACT_ID: D.prop-4.4-submap-determined
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); s,m in Z+
SOURCE_QUANTIFIERS: on E_m
SOURCE_CONCLUSION: on E_m the smallest k>=s of the construction is at most k_m (because -L(T_{k_m})>=s and -R(T_{k_m})>=s), so (M^L_s,E^L_s) (resp. (M^R_s,E^R_s)) is a directed submap of (M^L_{0,T_{k_m}},E^L_{0,T_{k_m}}) (resp. (M^R_{0,T_{k_m}},E^R_{0,T_{k_m}})) and is determined by it by construction
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.4#sub-maps, prop:4.4#event-Em, lem:4.6#restriction-well-defined, prop:3.5#cut-vertices, cor:3.9
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.4#sub-maps | source/paper.txt#prop:4.4-proof@L3052-L3064 | the submaps of the construction
EDGE: prop:4.4#event-Em | source/paper.txt#prop:4.4-proof@L3052-L3059 | the event E_m
EDGE: lem:4.6#restriction-well-defined | source/paper.txt#prop:4.4-proof@L3055-L3058 | restrictions of the geodesic maps to m_{0,T_{k_m}}
EDGE: prop:3.5#cut-vertices | source/paper.txt#prop:4.4-proof@L3058-L3060 | u_{T_{k_m}}=x_{-l} with l>=s is a boundary cut vertex, so the smallest k is at most k_m
EDGE: cor:3.9 | source/paper.txt#prop:4.4-proof@L3058-L3060 | P_0 visits u_{T_{k_m}}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P6: that the smallest k>=s of the construction is at most k_m on E_m is asserted in one sentence from -L(T_{k_m})>=s, -R(T_{k_m})>=s (needs the cut vertices x_{-k} with T_k<tau_m and the correspondence k_m ledger of Lemma 4.5).

NODE: prop:4.4#cond-indep-on-Em
KIND: step
TITLE: On E_m, (M^L_s,E^L_s) and (M^R_s,E^R_s) are conditionally independent given F_m (4.29)-(4.30)
STATEMENT_SOURCE: source/paper.txt#prop:4.4-proof@L3065-L3077
PROOF_SOURCE: source/paper.txt#prop:4.4-proof@L3065-L3077
CONTRACT_ID: D.prop-4.4-cond-indep-on-Em
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); s,m in Z+; f_L, f_R bounded measurable functionals of directed maps
SOURCE_QUANTIFIERS: for all m, f_L, f_R
SOURCE_CONCLUSION: with X^L=f_L(M^L_s,E^L_s), X^R=f_R(M^R_s,E^R_s): E[X^L X^R | F_m] 1_{E_m} = E[X^L | F_m] E[X^R | F_m] 1_{E_m}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.6, prop:4.4#submap-determined, prop:4.4#event-Em
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.6 | source/paper.txt#prop:4.4-proof@L3065-L3067 | conditional independence of the restrictions given F_m
EDGE: prop:4.4#submap-determined | source/paper.txt#prop:4.4-proof@L3065-L3067 | on E_m the submaps are functions of the restrictions
EDGE: prop:4.4#event-Em | source/paper.txt#prop:4.4-proof@L3066-L3067 | E_m is F_m-measurable so the identity can be multiplied by 1_{E_m}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Conditional independence is preserved under taking measurable functions of each factor and restricting to an F_m-measurable event.

NODE: prop:4.4#limit-m
KIND: step
TITLE: Passage m to infinity: E[X^L X^R]=E[X^L]E[X^R] (4.31)
STATEMENT_SOURCE: source/paper.txt#prop:4.4-proof@L3078-L3085
PROOF_SOURCE: source/paper.txt#prop:4.4-proof@L3078-L3085
CONTRACT_ID: D.prop-4.4-limit-m
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); s in Z+; f_L, f_R bounded measurable
SOURCE_QUANTIFIERS: fixed s, f_L, f_R; limit m to infinity
SOURCE_CONCLUSION: E[X^L X^R] = E[X^L] E[X^R]: by Lemma 4.7 and the backward martingale convergence theorem E[. | F_m] converges to the unconditional expectation, and 1_{E_m} increases to 1 almost surely by the unboundedness of L, R
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.4#cond-indep-on-Em, lem:4.7, ext:backward-martingale, prop:4.4#event-Em, eq:4.6
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.4#cond-indep-on-Em | source/paper.txt#prop:4.4-proof@L3077-L3083 | identity (4.30) at each m
EDGE: lem:4.7 | source/paper.txt#prop:4.4-proof@L3079-L3081 | F_m decreasing with trivial intersection
EDGE: ext:backward-martingale | source/paper.txt#prop:4.4-proof@L3079-L3081 | backward (Levy downward) martingale convergence theorem for conditional expectations
EDGE: prop:4.4#event-Em | source/paper.txt#prop:4.4-proof@L3081-L3083 | 1_{E_m} increases to 1 almost surely
EDGE: eq:4.6 | source/paper.txt#prop:4.4-proof@L3081-L3083 | T_{k_m} tends to infinity so that min(-L,-R)(T_{k_m}) tends to infinity
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P6: Levy-downward convergence needed in Lean; monotonicity of E_m in m and the growth of -L(T_{k_m}), -R(T_{k_m}) are used with one-line justification ("unboundedness of L, R").

NODE: prop:4.4#independence-at-s
KIND: step
TITLE: For each s, (M^L_s,E^L_s) and (M^R_s,E^R_s) are independent
STATEMENT_SOURCE: source/paper.txt#prop:4.4-proof@L3086-L3087
PROOF_SOURCE: source/paper.txt#prop:4.4-proof@L3086-L3087
CONTRACT_ID: D.prop-4.4-independence-at-s
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); s in Z+
SOURCE_QUANTIFIERS: for each s in Z+
SOURCE_CONCLUSION: (M^L_s,E^L_s) and (M^R_s,E^R_s) are independent random directed maps
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.4#limit-m
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.4#limit-m | source/paper.txt#prop:4.4-proof@L3086-L3087 | (4.31) for all bounded measurable f_L, f_R
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prop:4.4#exhaustion-s
KIND: step
TITLE: Exhaustion s to infinity: (M^L_s,E^L_s) and (M^R_s,E^R_s) increase to the full left and right geodesic maps, so independence passes to the limit
STATEMENT_SOURCE: source/paper.txt#prop:4.4-proof@L3088-L3091
PROOF_SOURCE: source/paper.txt#prop:4.4-proof@L3088-L3091
CONTRACT_ID: D.prop-4.4-exhaustion-s
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294)
SOURCE_QUANTIFIERS: s to infinity
SOURCE_CONCLUSION: (M^L_s,E^L_s) increases to (M^L_{0,infinity},E^L_{0,infinity}) and (M^R_s,E^R_s) increases to (M^R_{0,infinity},E^R_{0,infinity}) as s to infinity, hence the limit maps are independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.4#sub-maps, prop:4.4#independence-at-s, prop:3.5#cut-vertices, cor:3.9
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.4#sub-maps | source/paper.txt#prop:4.4-proof@L3088-L3091 | the increasing family of submaps
EDGE: prop:4.4#independence-at-s | source/paper.txt#prop:4.4-proof@L3088-L3091 | independence at each finite s
EDGE: prop:3.5#cut-vertices | source/paper.txt#prop:4.4-proof@L3088-L3091 | infinitely many boundary cut vertices exhaust the infinite maps
EDGE: cor:3.9 | source/paper.txt#prop:4.4-proof@L3088-L3091 | the cut vertices lie on P_0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P6: the claim that the submaps exhaust the infinite maps (planar sub-map exhaustion) is stated in one sentence; limit interchange for independence (independence of increasing limits of pairs) is routine.

NODE: prop:4.4
KIND: proposition
TITLE: The directed left and right geodesic maps (M^L_{0,infinity},E^L) and (M^R_{0,infinity},E^R) are independent
STATEMENT_SOURCE: source/paper.txt#prop:4.4@L2666-L2669
PROOF_SOURCE: source/paper.txt#prop:4.4-proof@L3010-L3091
CONTRACT_ID: D.prop-4.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); Def 4.1 with k=0
SOURCE_QUANTIFIERS: almost surely random objects
SOURCE_CONCLUSION: (M^L_{0,infinity},E^L_{0,infinity}) and (M^R_{0,infinity},E^R_{0,infinity}) are independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.4#independence-at-s, prop:4.4#exhaustion-s, def:4.1
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.4#independence-at-s | source/paper.txt#prop:4.4-proof@L3086-L3087 | independence for each finite s
EDGE: prop:4.4#exhaustion-s | source/paper.txt#prop:4.4-proof@L3088-L3091 | s to infinity
EDGE: def:4.1 | source/paper.txt#prop:4.4@L2668-L2669 | the geodesic maps for k=0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-12: ordinary node (not an anchor). Counterpart of [BG25, Prop 4.7] (attribution only, not an input). The strategy paragraph L2723-2731 is a roadmap, excluded.

NODE: thm:1.7.1#measurability
KIND: step
TITLE: Increments X(j)-X(j-1), j<=k, are (M^{k,L},E^{k,L})-measurable; increments j>=k+1 are (M^{k,R},E^{k,R})-measurable
STATEMENT_SOURCE: source/paper.txt#thm1.7.1-proof@L2675-L2686
PROOF_SOURCE: source/paper.txt#thm1.7.1-proof@L2675-L2686
CONTRACT_ID: D.thm-1.7.1-measurability
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); k in Z; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
SOURCE_QUANTIFIERS: almost surely; for every k in Z
SOURCE_CONCLUSION: for every k in Z the increments X(j)-X(j-1), j<=k, are measurable w.r.t. (M^{k,L},E^{k,L}), and the increments X(j)-X(j-1), j>=k+1, are measurable w.r.t. (M^{k,R},E^{k,R})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:4.1#noncrossing-geodesics, def:4.1#Pj-determined-by-map, cor:3.10, def:IsBusemann
ROUTES: -
ROUTE_FOR: -
EDGE: def:4.1#noncrossing-geodesics | source/paper.txt#thm1.7.1-proof@L2675-L2679 | P_j (j<=k) lie in the left map; P_j (j>=k) lie in the right map
EDGE: cor:3.10 | source/paper.txt#thm1.7.1-proof@L2679-L2680 | X(j)-X(j-1) is determined by P_j and P_{j-1}
EDGE: def:4.1#Pj-determined-by-map | source/paper.txt#thm1.7.1-proof@L2679-L2686 | P_j, P_{j-1} are recoverable from the geodesic map, so functions of them are measurable w.r.t. the map
EDGE: def:IsBusemann | source/paper.txt#thm1.7.1-proof@L2679-L2680 | the Busemann property of the given measurable X, used through Cor 3.10
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3-P3: P_j are read in the map as paths up to darts via time pairs.

NODE: thm:1.7.1#strong-markov-split
KIND: step
TITLE: Strong Markov at tau_k, eta_k, k>=0: (1) prefix indep. of shifted map, (2) same for eta_k, (3) shifted maps have the law of (m_{0,infinity},E_{0,infinity})
STATEMENT_SOURCE: source/paper.txt#thm1.7.1-proof@L2688-L2692
PROOF_SOURCE: source/paper.txt#thm1.7.1-proof@L2688-L2692
CONTRACT_ID: D.thm-1.7.1-strong-markov-split
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); k in Z>=0
SOURCE_QUANTIFIERS: for each k in Z>=0
SOURCE_CONCLUSION: (1) (m_{0,tau_k},E_{0,tau_k}) is independent of (m_{tau_k,infinity},E_{tau_k,infinity}); (2) (m_{0,eta_k},E_{0,eta_k}) is independent of (m_{eta_k,infinity},E_{eta_k,infinity}); (3) (m_{tau_k,infinity},E_{tau_k,infinity}) and (m_{eta_k,infinity},E_{eta_k,infinity}) both have the law of (m_{0,infinity},E_{0,infinity})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:strong-markov-walk, eq:4.3, def:shifted-maps
ROUTES: -
ROUTE_FOR: -
EDGE: ext:strong-markov-walk | source/paper.txt#thm1.7.1-proof@L2688-L2688 | strong Markov property of Z at the stopping times tau_k, eta_k
EDGE: eq:4.3 | source/paper.txt#thm1.7.1-proof@L2688-L2688 | tau_k, eta_k are stopping times
EDGE: def:shifted-maps | source/paper.txt#thm1.7.1-proof@L2688-L2692 | the finite and infinite shifted maps are functions of the walk pieces Z restricted to [0,a] and Z restricted to [a,infinity)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Probabilistic decomposition at a stopping time; k=0 is trivial.

NODE: thm:1.7.1#joint-independence-at-stopping-times
KIND: step
TITLE: For k>=0: (m_{0,tau_k},E_{0,tau_k}), (M^L_{tau_k},E^L_{tau_k}), (M^R_{tau_k},E^R_{tau_k}) are jointly independent; likewise at eta_k
STATEMENT_SOURCE: source/paper.txt#thm1.7.1-proof@L2693-L2700
PROOF_SOURCE: source/paper.txt#thm1.7.1-proof@L2693-L2700
CONTRACT_ID: D.thm-1.7.1-joint-independence-at-stopping-times
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); k in Z>=0
SOURCE_QUANTIFIERS: for each k in Z>=0
SOURCE_CONCLUSION: (M^L_{tau_k,infinity},E^L) is independent of (M^R_{tau_k,infinity},E^R), and (M^L_{eta_k,infinity},E^L) is independent of (M^R_{eta_k,infinity},E^R); together with the independence of the finite prefix, (m_{0,tau_k},E_{0,tau_k}), (M^L_{tau_k,infinity},E^L), (M^R_{tau_k,infinity},E^R) are jointly independent, and (m_{0,eta_k},E_{0,eta_k}), (M^L_{eta_k,infinity},E^L), (M^R_{eta_k,infinity},E^R) are jointly independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:4.4, thm:1.7.1#strong-markov-split, lem:4.3#shifted-geodesic-maps
ROUTES: -
ROUTE_FOR: -
EDGE: prop:4.4 | source/paper.txt#thm1.7.1-proof@L2693-L2695 | independence of the left and right geodesic maps
EDGE: thm:1.7.1#strong-markov-split | source/paper.txt#thm1.7.1-proof@L2693-L2699 | (3) transports Prop 4.4 to the shifted maps; (1),(2) give independence of the finite prefix from the shifted maps and hence joint independence
EDGE: lem:4.3#shifted-geodesic-maps | source/paper.txt#thm1.7.1-proof@L2693-L2699 | the shifted geodesic maps are functions of the shifted map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Standard step: A independent of (B,C) with B independent of C implies A,B,C jointly independent; B,C are measurable functions of the shifted map.

NODE: thm:1.7.1#cut-independence
KIND: step
TITLE: For every k in Z, (M^{k,L},E^{k,L}) and (M^{k,R},E^{k,R}) are independent
STATEMENT_SOURCE: source/paper.txt#thm1.7.1-proof@L2717-L2721
PROOF_SOURCE: source/paper.txt#thm1.7.1-proof@L2717-L2721
CONTRACT_ID: D.thm-1.7.1-cut-independence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); k in Z
SOURCE_QUANTIFIERS: for every k in Z
SOURCE_CONCLUSION: the directed geodesic maps (M^{k,L}_{0,infinity},E^{k,L}) and (M^{k,R}_{0,infinity},E^{k,R}) are independent
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.7.1#joint-independence-at-stopping-times, lem:4.3, prop:4.4
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.1#joint-independence-at-stopping-times | source/paper.txt#thm1.7.1-proof@L2717-L2718 | joint independence of the three pieces at tau_{-k} (k<0) or eta_k (k>0)
EDGE: lem:4.3 | source/paper.txt#thm1.7.1-proof@L2718-L2719 | (4.5): the maps (M^{k,L},M^{k,R}) are functions of two disjoint groups of the three pieces
EDGE: prop:4.4 | source/paper.txt#thm1.7.1-proof@L2693-L2695 | case k=0 is exactly Proposition 4.4
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P3/S3-P1: E^cross_{tau_k} in (4.5) must be a function of the pieces (m_{0,tau_k}, m_{tau_k,infinity}, E_{0,tau_k}, E_{tau_k,infinity}); not stated.

NODE: thm:1.7.1#induction-mutual
KIND: step
TITLE: AUTO-6 induction: from cut independence (sigma(D_j, j<=k) independent of sigma(D_j, j>k) for all k) to mutual independence of (D_j)_{j in Z}, D_j=X(j)-X(j-1)
STATEMENT_SOURCE: source/paper.txt#thm1.7.1-proof@L2675-L2721
PROOF_SOURCE: source/paper.txt#thm1.7.1-proof@L2717-L2721
CONTRACT_ID: D.thm-1.7.1-induction-mutual
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); D_j:=X(j)-X(j-1)
SOURCE_QUANTIFIERS: for all finite sets k_1<...<k_n of integers (n>=1)
SOURCE_CONCLUSION: for every k_1<...<k_n and measurable sets A_1..A_n: P[D_{k_1} in A_1,...,D_{k_n} in A_n] = prod_i P[D_{k_i} in A_i]; proved by induction on n: split at k_1 (D_{k_1} is measurable w.r.t. sigma(D_j, j<=k_1), the rest w.r.t. sigma(D_j, j>k_1), which are independent by the cut at k_1) and apply the induction hypothesis to k_2<...<k_n
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.7.1#measurability, thm:1.7.1#cut-independence
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.1#measurability | source/paper.txt#thm1.7.1-proof@L2675-L2686 | D_j (j<=k) are functions of the left map at k, D_j (j>k) of the right map at k
EDGE: thm:1.7.1#cut-independence | source/paper.txt#thm1.7.1-proof@L2717-L2721 | independence of the left and right maps at every cut k
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-6 / S3-P1 (SOURCE_GAP): the paper proves only the cut independence for each k and says "the conclusion then follows from the last paragraph"; the induction giving mutual independence of the Z-indexed family is unstated and supplied here (three lines).

NODE: thm:1.7.1#proof
KIND: step
TITLE: Proof of Theorem 1.7(1) given Proposition 4.4: independent increments
STATEMENT_SOURCE: source/paper.txt#thm1.7.1@L464-L491
PROOF_SOURCE: source/paper.txt#thm1.7.1-proof@L2675-L2721
CONTRACT_ID: D.thm-1.7.1-proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the one-sided simple random walk Z=(L,R) on Z^2 from (0,0) (Section 4 setting, L2293-2294); X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
SOURCE_QUANTIFIERS: none beyond those of SOURCE_HYPOTHESES (a single deterministic or almost-sure statement)
SOURCE_CONCLUSION: the increments X(k)-X(k-1), k in Z, are independent (AUTO-6: mutually independent family)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.7.1#induction-mutual
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.1#induction-mutual | source/paper.txt#thm1.7.1-proof@L2720-L2721 | the conclusion follows from cut independence plus measurability, upgraded to mutual independence by the induction
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node for the frozen anchor thm:1.7.1 (slice A). Prop 4.4 and Lemmas 4.3, 4.5-4.7 enter through the steps.

NODE: ext:hewitt-savage
KIND: external
TITLE: Hewitt-Savage 0-1 law (cited)
STATEMENT_SOURCE: external:standard#hewitt-savage
PROOF_SOURCE: external:standard#hewitt-savage
CONTRACT_ID: ext.standard.hewitt-savage
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: for an i.i.d. sequence every event invariant under finite permutations has probability 0 or 1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited at L2728, L2960 (Lemma 4.7). First cited in slice D.

NODE: ext:backward-martingale
KIND: external
TITLE: Backward (Levy downward) martingale convergence theorem (cited)
STATEMENT_SOURCE: external:standard#backward-martingale
PROOF_SOURCE: external:standard#backward-martingale
CONTRACT_ID: ext.standard.backward-martingale
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: a decreasing family of sigma-algebras F_m and an integrable random variable X
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E[X | F_m] converges almost surely and in L^1 to E[X | cap_m F_m]; for trivial cap_m F_m the limit is E[X]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: New ext: ID not in the spec table. Invoked at L3079 as "the backward martingale convergence theorem" (S3-P6 records that Mathlib lacks the downward version; Lean status only).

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
DEPS: lem:4.2#P-minus-k, lem:4.2#P-plus-k, cor:3.8, def:3.7, eq:4.3, ext:strong-markov-walk, def:shifted-maps, def:time-pair#window-rule
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.2#P-minus-k | source/paper.txt#lem:4.2@L2557-L2558 | P_{-k} is an infinite directed path of the tau_k-shifted map
EDGE: lem:4.2#P-plus-k | source/paper.txt#lem:4.2@L2558-L2559 | P_k is an infinite directed path of the eta_k-shifted map
EDGE: cor:3.8 | source/paper.txt#lem:4.2@L2559-L2560 | uniqueness of the leftmost infinite directed geodesic
EDGE: ext:strong-markov-walk | source/paper.txt#lem:4.2@L2559-L2560 | Cor 3.8 applies to the shifted walks Z(tau_k+.)-Z(tau_k), Z(eta_k+.)-Z(eta_k), which are copies of Z (the source states this only after the lemma, L2562-2564)
EDGE: def:shifted-maps | source/paper.txt#lem:4.2@L2557-L2560 | the shifted maps m_{tau_k,infinity}, m_{eta_k,infinity}
EDGE: def:time-pair#window-rule | source/paper.txt#lem:4.2@L2557-L2560 | E_{a,infinity} embeds in E_{0,infinity} through time pairs, so sub-map directed paths are directed paths of the full map
EDGE: def:3.7 | source/paper.txt#lem:4.2@L2557-L2560 | leftmost infinite directed geodesic of the infinite directed map (m_{tau_k,infinity},E_{tau_k,infinity}) (resp. eta_k)
EDGE: eq:4.3 | source/paper.txt#lem:4.2@L2557-L2560 | tau_k, eta_k: the stopping times defining the shifted maps; needed for the strong Markov step
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-D/sonnet
REVIEWER: reviewer-global/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: the source says only 'the conclusion follows from the uniqueness of leftmost infinite directed geodesics'. Unstated: (a) uniqueness (and existence) in the SHIFTED map needs Cor 3.8 for the shifted walk at the stopping times tau_k, eta_k, simultaneously a.s. for all k; (b) a geodesic of the full map lying in the sub-map is a geodesic of the sub-map, and leftmost among the sub-map geodesics (S3 Part B, Lemma 4.2: 'P_k is a geodesic of the full map lying in the sub-map; sub-map distances are at least the full distances'); S3-P3: the comparison is an identity of darts via time pairs, not of vertex ids. The argument is not supplied here.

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
DEPS: def:4.1#noncrossing-geodesics, lem:4.2, lem:4.3, cor:3.8, eq:4.3, ext:strong-markov-walk, def:time-pair#window-rule
ROUTES: -
ROUTE_FOR: -
EDGE: def:4.1#noncrossing-geodesics | source/paper.txt#thm1.7.2-proof@L2648-L2651 | the P_j lie in the geodesic map at k
EDGE: lem:4.2 | source/paper.txt#thm1.7.2-proof@L2652-L2656 | P_{-k}, P_k are the leftmost infinite geodesics of the shifted maps, so they are read inside the map in the same way as P_0
EDGE: lem:4.3 | source/paper.txt#thm1.7.2-proof@L2652-L2656 | (4.4)-(4.5): the maps M^{-k,L}, M^{k,R} are the geodesic maps of the shifted maps, which have the law of the k=0 maps
EDGE: cor:3.8 | source/paper.txt#thm1.7.2-proof@L2652-L2656 | uniqueness of the leftmost infinite directed geodesic singles out P_j inside the map
EDGE: ext:strong-markov-walk | source/paper.txt#thm1.7.2-proof@L2652-L2656 | Lemma 4.2 and Cor 3.8 applied to the shifted walks at tau_{len(k)}, eta_k, in particular for P_{k-1}
EDGE: def:time-pair#window-rule | source/paper.txt#thm1.7.2-proof@L2652-L2656 | identification of the paths of the map with paths of m_{0,infinity} through time pairs (S3-P3)
EDGE: eq:4.3 | source/paper.txt#thm1.7.2-proof@L2652-L2656 | tau_k, eta_k: the stopping times at which Lemma 4.2 and Cor 3.8 are applied to the shifted walks
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-D/sonnet
REVIEWER: reviewer-global/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: the source says only 'it follows from Lemma 4.3 that Pk and Pk-1 are determined by (M^{k,L},E^{k,L}) in a manner that does not depend on k' and, in the Thm 1.7(1) proof, that the increments are 'measurable with respect to' the maps. Unstated: that the leftmost infinite geodesic from x_j computed INSIDE the map (M^{k,L},E^{k,L}) (with geodesic distances of that map, a priori larger than in m_{0,infinity}) coincides with P_j, and that for the index k-1 of the right map (resp. -(k+1) of the left map) one needs Lemma 4.2 for the walk shifted at tau_k (resp. eta_{k-1}) together with tau_{k+1}=tau_k+tau_1' (S3-P3, dart identification). Shared by thm:1.7.1#measurability and thm:1.7.2#increment-determined. No argument supplied here.


## Coverage

ITEM: inv:heading:L2274
KIND: heading
SOURCE: source/paper.txt#inv:heading:L2274@L2274-L2274
DISPOSITION: EXCLUDED
REASON: section or subsection heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:figure:17
KIND: display
SOURCE: source/paper.txt#inv:figure:17@L2282-L2282
DISPOSITION: EXCLUDED
REASON: illustration; the surrounding text carries all content used by the proof (figure 17)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2289:BG25
KIND: citation
SOURCE: source/paper.txt#inv:cite:L2289:BG25@L2289-L2289
DISPOSITION: EXCLUDED
REASON: citation for attribution (counterpart of [BG25, Thm 1.7(i),(ii)]); no proof of this slice uses it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:cite:L2290:BG25
KIND: citation
SOURCE: source/paper.txt#inv:cite:L2290:BG25@L2290-L2290
DISPOSITION: EXCLUDED
REASON: citation for attribution (proofs inspired by [BG25, Sections 4, 5]); not invoked as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:heading:L2310
KIND: heading
SOURCE: source/paper.txt#inv:heading:L2310@L2310-L2310
DISPOSITION: EXCLUDED
REASON: section or subsection heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2313
KIND: proof-region
SOURCE: source/paper.txt#inv:proof:L2313@L2313-L2313
DISPOSITION: NODE thm:1.7.3#proof, thm:1.7.3#green-edge-chain, thm:1.7.3#edges-oriented, thm:1.7.3#directed-path-bound, thm:1.7.3#d-count, thm:1.7.3#geometric-tail, sec4#boundary-arcs-directed
REASON: proof of Theorem 1.7(3) split into construction, orientation claim, bound (4.1), counting (4.2), and geometric tail
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.1
KIND: display
SOURCE: source/paper.txt#inv:eq:4.1@L2354-L2354
DISPOSITION: NODE thm:1.7.3#directed-path-bound
REASON: display (4.1) is the conclusion of this step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.2
KIND: display
SOURCE: source/paper.txt#inv:eq:4.2@L2361-L2361
DISPOSITION: NODE thm:1.7.3#d-count
REASON: display (4.2) is the counting condition of this step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2369
KIND: proof-region
SOURCE: source/paper.txt#inv:proof:L2369@L2369-L2369
DISPOSITION: NODE thm:1.7.4#proof, sec4#boundary-arcs-directed
REASON: proof of Theorem 1.7(4): Busemann inequality along the left boundary arc; the arc claim is the shared bridge node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:heading:L2374
KIND: heading
SOURCE: source/paper.txt#inv:heading:L2374@L2374-L2374
DISPOSITION: EXCLUDED
REASON: section or subsection heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:figure:18
KIND: display
SOURCE: source/paper.txt#inv:figure:18@L2380-L2380
DISPOSITION: EXCLUDED
REASON: illustration; the surrounding text carries all content used by the proof (figure 18)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:figure:19
KIND: display
SOURCE: source/paper.txt#inv:figure:19@L2385-L2385
DISPOSITION: EXCLUDED
REASON: illustration; the surrounding text carries all content used by the proof (figure 19)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.3
KIND: display
SOURCE: source/paper.txt#inv:eq:4.3@L2394-L2394
DISPOSITION: NODE eq:4.3, eq:4.3#active-edge-times
REASON: definition of tau_k, eta_k and the Lemma 2.20 reading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:definition:4.1
KIND: definition
SOURCE: source/paper.txt#inv:definition:4.1@L2410-L2410
DISPOSITION: NODE def:4.1, def:4.1#interface-sets, def:4.1#edge-conventions, def:4.1#remarks, def:4.1#noncrossing-geodesics
REASON: ordinary definition node (AUTO-12) with its construction steps, the three remarks, and the non-crossing consequence used by Theorem 1.7(1),(2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:figure:20
KIND: display
SOURCE: source/paper.txt#inv:figure:20@L2498-L2498
DISPOSITION: EXCLUDED
REASON: illustration; the surrounding text carries all content used by the proof (figure 20)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:4.2
KIND: lemma
SOURCE: source/paper.txt#inv:lemma:4.2@L2504-L2504
DISPOSITION: NODE lem:4.2
REASON: statement of Lemma 4.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2509
KIND: proof-region
SOURCE: source/paper.txt#inv:proof:L2509@L2509-L2509
DISPOSITION: NODE lem:4.2#P-minus-k, lem:4.2#P-plus-k, lem:4.2#leftmost-in-submap, lem:4.2
REASON: proof split into the two directed-path claims and the uniqueness conclusion
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:figure:21
KIND: display
SOURCE: source/paper.txt#inv:figure:21@L2554-L2554
DISPOSITION: EXCLUDED
REASON: illustration; the surrounding text carries all content used by the proof (figure 21)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:4.3
KIND: lemma
SOURCE: source/paper.txt#inv:lemma:4.3@L2578-L2578
DISPOSITION: NODE lem:4.3
REASON: statement of Lemma 4.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.4
KIND: display
SOURCE: source/paper.txt#inv:eq:4.4@L2583-L2583
DISPOSITION: NODE lem:4.3#law-claim
REASON: display (4.4) is the law claim
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2624
KIND: proof-region
SOURCE: source/paper.txt#inv:proof:L2624@L2624-L2624
DISPOSITION: NODE lem:4.3#law-claim, lem:4.3#orientation-on-Pk, lem:4.3#map-decomposition
REASON: first claim by strong Markov and Lemma 4.2; second claim by Definition 4.1, Lemma 4.2 and the orientation subtlety
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:heading:L2640
KIND: heading
SOURCE: source/paper.txt#inv:heading:L2640@L2640-L2640
DISPOSITION: EXCLUDED
REASON: section or subsection heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2648
KIND: proof-region
SOURCE: source/paper.txt#inv:proof:L2648@L2648-L2648
DISPOSITION: NODE thm:1.7.2#proof, thm:1.7.2#increment-determined, thm:1.7.2#equal-laws, def:4.1#noncrossing-geodesics, def:4.1#Pj-determined-by-map
REASON: proof of Theorem 1.7(2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proposition:4.4
KIND: proposition
SOURCE: source/paper.txt#inv:proposition:4.4@L2668-L2668
DISPOSITION: NODE prop:4.4
REASON: statement of Proposition 4.4 (ordinary node per AUTO-12)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2675
KIND: proof-region
SOURCE: source/paper.txt#inv:proof:L2675@L2675-L2675
DISPOSITION: NODE thm:1.7.1#proof, thm:1.7.1#measurability, thm:1.7.1#strong-markov-split, thm:1.7.1#joint-independence-at-stopping-times, thm:1.7.1#cut-independence, thm:1.7.1#induction-mutual, def:4.1#noncrossing-geodesics, def:4.1#Pj-determined-by-map
REASON: proof of Theorem 1.7(1) given Prop 4.4; the final mutual-independence induction is the AUTO-6 step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:figure:22
KIND: display
SOURCE: source/paper.txt#inv:figure:22@L2704-L2704
DISPOSITION: EXCLUDED
REASON: illustration; the surrounding text carries all content used by the proof (figure 22)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.6
KIND: display
SOURCE: source/paper.txt#inv:eq:4.6@L2737-L2737
DISPOSITION: NODE eq:4.6
REASON: definition of k_m
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:4.5
KIND: lemma
SOURCE: source/paper.txt#inv:lemma:4.5@L2744-L2744
DISPOSITION: NODE lem:4.5
REASON: statement of Lemma 4.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2750
KIND: proof-region
SOURCE: source/paper.txt#inv:proof:L2750@L2750-L2750
DISPOSITION: NODE lem:4.5#setup, lem:4.5#factorization, lem:4.5#conditional-law, lem:4.5#mullin-restriction
REASON: proof of Lemma 4.5: setup, factorization, conditional law, Mullin translation
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.7
KIND: display
SOURCE: source/paper.txt#inv:eq:4.7@L2755-L2755
DISPOSITION: NODE lem:4.5#setup
REASON: definition of nearest-neighbour trajectories
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.8
KIND: display
SOURCE: source/paper.txt#inv:eq:4.8@L2762-L2762
DISPOSITION: NODE lem:4.5#setup
REASON: boundary condition of A_{l,r}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.9
KIND: display
SOURCE: source/paper.txt#inv:eq:4.9@L2768-L2768
DISPOSITION: NODE lem:4.5#setup
REASON: simultaneous running minimum condition of A_{l,r}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.10
KIND: display
SOURCE: source/paper.txt#inv:eq:4.10@L2776-L2776
DISPOSITION: NODE lem:4.5#setup
REASON: one-sided infinite trajectories
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.12
KIND: display
SOURCE: source/paper.txt#inv:eq:4.12@L2791-L2791
DISPOSITION: NODE lem:4.5#setup
REASON: event H_l
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.13
KIND: display
SOURCE: source/paper.txt#inv:eq:4.13@L2797-L2797
DISPOSITION: NODE lem:4.5#factorization
REASON: shifted walk Z_m used in the factorization
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.15
KIND: display
SOURCE: source/paper.txt#inv:eq:4.15@L2817-L2817
DISPOSITION: NODE lem:4.5#conditional-law
REASON: sum over A of (4.14)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.16
KIND: display
SOURCE: source/paper.txt#inv:eq:4.16@L2830-L2830
DISPOSITION: NODE lem:4.5#conditional-law
REASON: normalizing identity
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.17
KIND: display
SOURCE: source/paper.txt#inv:eq:4.17@L2851-L2851
DISPOSITION: NODE lem:4.5#conditional-law
REASON: conditional law of the prefix
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.18
KIND: display
SOURCE: source/paper.txt#inv:eq:4.18@L2888-L2888
DISPOSITION: NODE eq:4.18
REASON: definition of F_m
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:4.6
KIND: lemma
SOURCE: source/paper.txt#inv:lemma:4.6@L2905-L2905
DISPOSITION: NODE lem:4.6
REASON: statement of Lemma 4.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2909
KIND: proof-region
SOURCE: source/paper.txt#inv:proof:L2909@L2909-L2909
DISPOSITION: NODE lem:4.6#P0-prefix, lem:4.6#identify-finite-maps, lem:4.6#conditional-law-given-Fm, lem:4.6
REASON: proof of Lemma 4.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:lemma:4.7
KIND: lemma
SOURCE: source/paper.txt#inv:lemma:4.7@L2921-L2921
DISPOSITION: NODE lem:4.7
REASON: statement of Lemma 4.7
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L2924
KIND: proof-region
SOURCE: source/paper.txt#inv:proof:L2924@L2924-L2924
DISPOSITION: NODE lem:4.7, lem:4.7#shift-recursion, lem:4.7#sdp-additivity, lem:4.7#decreasing, lem:4.7#iid-excursions, lem:4.7#permutation-invariance-event, lem:4.7#sdp-sum, lem:4.7#permutation-invariance-F, lem:4.7#limit-event-cap
REASON: proof of Lemma 4.7: monotonicity and Hewitt-Savage tail triviality
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.19
KIND: display
SOURCE: source/paper.txt#inv:eq:4.19@L2928-L2928
DISPOSITION: NODE lem:4.7#shift-recursion
REASON: rewriting of the shifted walks
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.21
KIND: display
SOURCE: source/paper.txt#inv:eq:4.21@L2940-L2940
DISPOSITION: NODE lem:4.7#shift-recursion
REASON: shift recursion
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.22
KIND: display
SOURCE: source/paper.txt#inv:eq:4.22@L2946-L2946
DISPOSITION: NODE lem:4.7#sdp-additivity
REASON: SDP additivity at the cut vertex
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.23
KIND: display
SOURCE: source/paper.txt#inv:eq:4.23@L2957-L2957
DISPOSITION: NODE lem:4.7#iid-excursions
REASON: the i.i.d. excursions
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.24
KIND: display
SOURCE: source/paper.txt#inv:eq:4.24@L2970-L2970
DISPOSITION: NODE lem:4.7#permutation-invariance-F
REASON: trace sigma-algebra on {k_m>=k}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.25
KIND: display
SOURCE: source/paper.txt#inv:eq:4.25@L2974-L2974
DISPOSITION: NODE lem:4.7#permutation-invariance-event
REASON: description of {k_m>=k}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.26
KIND: display
SOURCE: source/paper.txt#inv:eq:4.26@L2989-L2989
DISPOSITION: NODE lem:4.7#sdp-sum
REASON: sum decomposition of SDP
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.27
KIND: display
SOURCE: source/paper.txt#inv:eq:4.27@L3002-L3002
DISPOSITION: NODE lem:4.7#limit-event-cap
REASON: identity of intersections
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:proof:L3010
KIND: proof-region
SOURCE: source/paper.txt#inv:proof:L3010@L3010-L3010
DISPOSITION: NODE prop:4.4, prop:4.4#sub-maps, prop:4.4#event-Em, prop:4.4#submap-determined, prop:4.4#cond-indep-on-Em, prop:4.4#limit-m, prop:4.4#independence-at-s, prop:4.4#exhaustion-s
REASON: proof of Proposition 4.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:figure:23
KIND: display
SOURCE: source/paper.txt#inv:figure:23@L3023-L3023
DISPOSITION: EXCLUDED
REASON: illustration; the surrounding text carries all content used by the proof (figure 23)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.28
KIND: display
SOURCE: source/paper.txt#inv:eq:4.28@L3050-L3050
DISPOSITION: NODE prop:4.4#event-Em
REASON: event E_m
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.29
KIND: display
SOURCE: source/paper.txt#inv:eq:4.29@L3071-L3071
DISPOSITION: NODE prop:4.4#cond-indep-on-Em
REASON: functionals X^L, X^R
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.30
KIND: display
SOURCE: source/paper.txt#inv:eq:4.30@L3077-L3077
DISPOSITION: NODE prop:4.4#cond-indep-on-Em
REASON: conditional independence identity on E_m
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:eq:4.31
KIND: display
SOURCE: source/paper.txt#inv:eq:4.31@L3085-L3085
DISPOSITION: NODE prop:4.4#limit-m
REASON: limit identity
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2288:section-intro
KIND: proof-region
SOURCE: source/paper.txt#inv:L2288:section-intro@L2288-L2291
DISPOSITION: EXCLUDED
REASON: announcement of the section structure and attribution to [BG25]; no mathematical claim
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2293:section-setup
KIND: proof-region
SOURCE: source/paper.txt#inv:L2293:section-setup@L2293-L2308
DISPOSITION: NODE sec4#fuist-vs-fui-mullin-map
REASON: unlabeled recap of the setting: coupling through Z, x_k, y_k, red/blue triangles, FUIST map = FUI Mullin map minus half edges (carrier change)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2396:eq-4.3-reading
KIND: proof-region
SOURCE: source/paper.txt#inv:L2396:eq-4.3-reading@L2396-L2400
DISPOSITION: NODE eq:4.3#active-edge-times
REASON: consequence of Lemma 2.20 for tau_k, eta_k
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2466:def41-remarks
KIND: proof-region
SOURCE: source/paper.txt#inv:L2466:def41-remarks@L2466-L2491
DISPOSITION: NODE def:4.1#remarks
REASON: Remarks (1)-(3) after Definition 4.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2493:lemma42-intro
KIND: proof-region
SOURCE: source/paper.txt#inv:L2493:lemma42-intro@L2493-L2495
DISPOSITION: EXCLUDED
REASON: announcement of Lemma 4.2; no separate claim
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2561:shifted-geodesic-maps
KIND: proof-region
SOURCE: source/paper.txt#inv:L2561:shifted-geodesic-maps@L2561-L2577
DISPOSITION: NODE lem:4.3#shifted-geodesic-maps, lem:4.3#cross-edges
REASON: unlabeled paragraph defining the shifted geodesic maps and E^cross
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2590:eq-4.5
KIND: display
SOURCE: source/paper.txt#inv:L2590:eq-4.5@L2590-L2598
DISPOSITION: NODE lem:4.3#map-decomposition
REASON: display (4.5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2600:union-interpretation
KIND: proof-region
SOURCE: source/paper.txt#inv:L2600:union-interpretation@L2600-L2621
DISPOSITION: NODE lem:4.3#map-decomposition
REASON: interpretation of the unions in (4.5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2723:prop44-strategy
KIND: proof-region
SOURCE: source/paper.txt#inv:L2723:prop44-strategy@L2723-L2731
DISPOSITION: EXCLUDED
REASON: roadmap of the proof of Prop 4.4 and attribution to [BG25, Prop 4.7]; the argument is carried by Lemmas 4.5-4.7 and the proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2784:eq-4.11
KIND: display
SOURCE: source/paper.txt#inv:L2784:eq-4.11@L2784-L2786
DISPOSITION: NODE lem:4.5#setup
REASON: definition of sigma_{l,m}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2802:eq-4.14
KIND: display
SOURCE: source/paper.txt#inv:L2802:eq-4.14@L2802-L2804
DISPOSITION: NODE lem:4.5#factorization
REASON: display (4.14)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2933:eq-4.20
KIND: display
SOURCE: source/paper.txt#inv:L2933:eq-4.20@L2933-L2936
DISPOSITION: NODE lem:4.7#shift-recursion
REASON: definitions of tau(Z_m), T(Z_m)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2885:active-edge-notation
KIND: proof-region
SOURCE: source/paper.txt#inv:L2885:active-edge-notation@L2885-L2888
DISPOSITION: NODE eq:4.18
REASON: notation u_n, v_n and definition (4.18) of F_m
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2900:restriction-no-ambiguity
KIND: proof-region
SOURCE: source/paper.txt#inv:L2900:restriction-no-ambiguity@L2890-L2903
DISPOSITION: NODE lem:4.6#restriction-well-defined
REASON: unlabeled paragraph: restrictions to m_{0,T_{k_m}} are unambiguous
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

ITEM: inv:L2859:mullin-translation
KIND: proof-region
SOURCE: source/paper.txt#inv:L2859:mullin-translation@L2859-L2883
DISPOSITION: NODE lem:4.5#mullin-restriction
REASON: translation of the walk statement through the Mullin bijection
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-D/sonnet
REVIEWER: reviewer-D/sonnet

## Report

**Source ranges read.** `source/paper.txt` L2274-L3093 (Section 4) in full; L455-L495 (statement of Theorem 1.7) with footnote 3; `graph/EXTRACTOR_BRIEF.md`, `graph/EXTRACTION_SPEC.md`, `graph/INVENTORY.md` (slice D rows), `graph/anchor-table.md`, `review/source-audit/S3.md` (the §4 findings S3-P1..P7), `ERRATA.md` (AUTO-6, AUTO-7, AUTO-12), and `graph/packets/slice-A.md` / `slice-B.md` (node IDs and block format). The TeX was not re-read; no formula in this slice needed disambiguation beyond the transcript.

**Counts.** 65 nodes (63 ordinary, 2 external): the four assembly proofs `thm:1.7.1#proof`, `thm:1.7.2#proof`, `thm:1.7.3#proof`, `thm:1.7.4#proof`; Def 4.1 with four child steps; Lemmas 4.2, 4.3, 4.5, 4.6, 4.7 and Prop 4.4 with their steps; `eq:4.3`, `eq:4.6`, `eq:4.18`; the shared bridges `sec4#fuist-vs-fui-mullin-map` and `sec4#boundary-arcs-directed`. 198 `EDGE:` lines (one per DEPS entry); no ROUTES and no `KIND: route` nodes. Slice D owns no frozen anchor (none in `graph/anchor-table.md` has slice D), so all `FROZEN_*` fields are `-`. Coverage: 72 `ITEM:` records (57 inventory items of slice D plus 15 added unlabeled items/displays: `inv:L2288`, `L2293`, `L2396`, `L2466`, `L2493`, `L2561`, `L2590:eq-4.5`, `L2600`, `L2723`, `L2784:eq-4.11`, `L2802:eq-4.14`, `L2933:eq-4.20`, `L2885`, `L2900`, `L2859`); 56 mapped to nodes, 16 EXCLUDED (7 figures, 4 headings, 2 attribution citations, the section intro, the Lemma 4.2 intro line, the Prop 4.4 roadmap paragraph).

**Cross-slice edges (targets not owned by D).** Slice A: `prop:2.7`, `lem:2.3`, `lem:2.8`, `def:orientation`, `def:FutureVertex`, `def:xVertex`, `def:IsBusemann`, `def:sdpE`, `def:walkLaw`, `def:MMap.size`. Slice B: `def:fui-mullin-map`, `def:fui-mullin-triangulation#properties`, `def:shifted-maps`, `def:time-pair#window-rule`, `lem:2.11`, `lem:2.12`, `lem:2.19`, `lem:2.20`, `lem:2.21`, `def:2.14`, `def:2.15#left-right-sets`, `def:geodesicCutMaps`, `def:boltzmannLaw`. Slice C (spec canonical forms): `lem:3.2`, `def:simultaneousRunningMinTimes`, `lem:3.4`, `prop:3.5`, `def:3.7`, `cor:3.8`, `cor:3.9`, `cor:3.10`, `lem:3.11`; external `ext:strong-markov-walk`. Slice A's `thm:1.7.1..4` DEPS on my four `#proof` nodes, all present.

**Alternate routes.** None (no AUTO-5/AUTO-9-type re-route in Section 4).

**SOURCE_GAP nodes.** `sec4#boundary-arcs-directed` (left arc asserted; right arc via a Lemma 2.12 limit); `lem:4.3#cross-edges` (E^cross claim justified only by Figure 21); `lem:4.3#map-decomposition` (S3-P3 dart identification); `lem:4.6#identify-finite-maps` (S3-P7); `prop:4.4#submap-determined`, `prop:4.4#limit-m`, `prop:4.4#exhaustion-s` (S3-P6); `thm:1.7.1#cut-independence` (E^cross must be a function of the independent pieces); `thm:1.7.1#induction-mutual` (S3-P1 / AUTO-6: the induction from cut independence to mutual independence); `thm:1.7.2#increment-determined` (S3-P3). S3-P3 is also noted in the Lemma 4.2 steps, `lem:4.6#restriction-well-defined`, `lem:4.7#sdp-additivity`, `lem:4.7#sdp-sum`, `thm:1.7.1#measurability`, `def:4.1#noncrossing-geodesics`.

**New `ext:` IDs.** `ext:hewitt-savage` (in the spec table; first cited by slice D at L2728/L2960, so owned here) and `ext:backward-martingale` (NEW, `external:standard#backward-martingale`, invoked at L3079; not in the spec table). `ext:strong-markov-walk` is cited (in `lem:4.3#law-claim`, `lem:4.3#shifted-geodesic-maps`, `thm:1.7.1#strong-markov-split`) but not defined here: assumed owned by slice C (Lemma 3.4). No `ext:che17-degree-tail` (Che17 is not cited in slice D).

**Uncertainties.**
1. Ownership of `ext:strong-markov-walk` (assumed slice C); if C does not cite it, D must own it.
2. I cite `def:simultaneousRunningMinTimes` as instructed; the anchor table also has `def:simultaneousRunningMinTimes` (slice C). The orchestrator should confirm both denote the same node.
3. `def:time-pair#infinite` is mentioned in notes but not an edge (S3-P3 dart identification is carried via `def:shifted-maps` and `def:time-pair#window-rule`); a reviewer may want an explicit edge.
4. Def 4.1 granularity: `def:4.1`, `#interface-sets`, `#edge-conventions`, `#remarks`, `#noncrossing-geodesics`; the last is a source claim (non-crossing from uniqueness) used by Thm 1.7(1),(2), parked under Def 4.1.
5. `thm:1.7.1#cut-independence` treats k=0 as Prop 4.4 and k<0, k>0 via the jointly independent triples at tau_{-k}, eta_k; the source says this in one sentence.
6. `thm:1.7.3#geometric-tail` uses strong Markov of R at visit times and the geometric large deviation as elementary (no external node). The proof is for every k>=0; the anchor concerns X(1)-X(0).
7. Source typo: "dL t_{0,eta_k} containing only red edges" (L2532) is read as dR t_{0,eta_k}; not separately mapped.

**Confirmations.** No Lean evidence was sought (no `DirectedUST/Internal/`, `Infrastructure/`, `review/plans/`, `tools/ref/`, proof bodies or `STATUS.md` read); no anchor ABI was edited or inferred (slice D owns none); the only file written in the project is `graph/packets/slice-D.md` (the generator script lived in the scratchpad).
