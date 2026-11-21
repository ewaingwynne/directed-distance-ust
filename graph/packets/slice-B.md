# Slice B packet: source/paper.txt L1216-L1961 (§§2.4-2.7) and slice-B definition anchors

## Nodes

NODE: lem:2.11
KIND: lemma
TITLE: No clockwise directed simple cycle
STATEMENT_SOURCE: source/paper.txt#lem:2.11@L1223-L1225
PROOF_SOURCE: source/paper.txt#lem:2.11#proof@L1231-L1247
CONTRACT_ID: B.lem.2.11
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m is a finite Mullin map m=(M,T,C1,C2,v,e) with its Definition 2.9 orientation
SOURCE_QUANTIFIERS: for all finite Mullin maps m; for all directed simple cycles P in (m, E_m)
SOURCE_CONCLUSION: P is not clockwise (the unbounded component of C minus P is not to the left of P; equivalently P is counterclockwise)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:orientation, def:MMap.IsMullin, lem:2.11#first-crossing
ROUTES: -
ROUTE_FOR: -
EDGE: def:orientation | source/paper.txt#lem:2.11#proof@L1233-L1236 | Def 2.9: each edge of M minus T is singly oriented from first to second crossing of the contour exploration
EDGE: def:MMap.IsMullin | source/paper.txt#lem:2.11#proof@L1231-L1237 | Mullin map data: ST T, contour exploration eta keeping T to its left, starting at a corner of the external face
EDGE: lem:2.11#first-crossing | source/paper.txt#lem:2.11#proof@L1238-L1247 | proof body: first crossing of eta with the cycle is from unbounded to bounded component, forcing counterclockwise
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Restriction to simple cycles is the paper's own (L1227-1230). Read with S2-Q7: simple cycle = distinct vertices and edges, 2-cycles allowed.

NODE: lem:2.11#first-crossing
KIND: step
TITLE: First crossing of the contour exploration with a cycle is right-to-left
STATEMENT_SOURCE: source/paper.txt#lem:2.11#proof@L1231-L1247
PROOF_SOURCE: source/paper.txt#lem:2.11#proof@L1231-L1247
CONTRACT_ID: B.lem.2.11.first-crossing
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m finite Mullin map; P directed simple cycle in (m,E_m); eta contour exploration
SOURCE_QUANTIFIERS: for P as above
SOURCE_CONCLUSION: the first crossing of eta with P occurs at a dart of M minus T, from the right to the left of that dart, and from the unbounded to a bounded component of C minus P, so the unbounded component is on the right of P
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:orientation, def:MMap.IsMullin
ROUTES: -
ROUTE_FOR: -
EDGE: def:orientation | source/paper.txt#lem:2.11#proof@L1233-L1237 | orientation of e in M minus T goes from first to second crossing; eta keeps T to its left so the first crossing is right-to-left
EDGE: def:MMap.IsMullin | source/paper.txt#lem:2.11#proof@L1238-L1241 | T spanning tree so the cycle contains an edge of M minus T; eta starts at a corner of the external face
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Planar-topology bridge (Jordan type). S2 Lemma 2.11 re-derivation notes implicit points (the cycle contains a non-tree edge; the first crossing of the cycle happens at a non-tree dart); true numerically n<=9; no S2 P-item.

NODE: lem:2.12
KIND: lemma
TITLE: Orientation characterized by (1)-(4); ccw boundary arc is a directed path
STATEMENT_SOURCE: source/paper.txt#lem:2.12@L1249-L1256
PROOF_SOURCE: source/paper.txt#lem:2.12#proof@L1257-L1283
CONTRACT_ID: B.lem.2.12
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m is any finite Mullin map (M,T,C1,C2,v,e); E_m its Definition 2.9 orientation
SOURCE_QUANTIFIERS: for all finite Mullin maps m
SOURCE_CONCLUSION: (a) E_m is the unique orientation of m with: (1) every edge of T minus dM(C1,C2) doubly oriented; (2) every edge of dM(C1,C2) singly oriented clockwise along dm; (3) every edge of M minus T singly oriented; (4) no clockwise directed simple cycle. (b) the counterclockwise arc of dm from apex x1 to apex x2, half edges excluded, is a directed path in (m,E_m)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.11, def:orientation, lem:2.12#uniqueness, lem:2.12#ccw-arc-directed
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.11 | source/paper.txt#lem:2.12#proof@L1257-L1259 | E_m satisfies requirement (4) by Lemma 2.11 (existence half of (a))
EDGE: def:orientation | source/paper.txt#lem:2.12#proof@L1257-L1259 | E_m satisfies (1)-(3) by construction in Def 2.9
EDGE: lem:2.12#uniqueness | source/paper.txt#lem:2.12#proof@L1260-L1272 | uniqueness half of (a)
EDGE: lem:2.12#ccw-arc-directed | source/paper.txt#lem:2.12#proof@L1273-L1283 | second claim (b)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: For C1=C2 the ccw arc is ambiguous; read per S2-Q5 (AUTO-7): every dart of the reversed boundary tour, half edges excluded, is oriented.

NODE: lem:2.12#uniqueness
KIND: step
TITLE: Uniqueness of the orientation satisfying (1)-(4)
STATEMENT_SOURCE: source/paper.txt#lem:2.12#proof@L1260-L1272
PROOF_SOURCE: source/paper.txt#lem:2.12#proof@L1260-L1272
CONTRACT_ID: B.lem.2.12.uniqueness
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: E any orientation of m satisfying (1)-(4)
SOURCE_QUANTIFIERS: for every edge e of M minus T
SOURCE_CONCLUSION: E and E_m agree on e: the tree branch B_e and e form a simple loop I_e; B_e is a directed path in clockwise order of I_e in both orientations; (4) forces e to go counterclockwise around I_e
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:orientation, def:MMap.IsMullin
ROUTES: -
ROUTE_FOR: -
EDGE: def:orientation | source/paper.txt#lem:2.12#proof@L1262-L1270 | edges of B_e carry the same orientation in E_m and E by (1),(2); ba edges clockwise along dm
EDGE: def:MMap.IsMullin | source/paper.txt#lem:2.12#proof@L1261-L1264 | unique branch B_e of T joining the endpoints of e
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2 notes unproved sub-claims (ba edges of B_e agree with the clockwise sense of I_e; infinite curve in external face reaching the left side of e); true numerically (unique orientation for walks n<=9). No P-item.

NODE: lem:2.12#ccw-arc-directed
KIND: step
TITLE: Counterclockwise boundary arc from x1 to x2 is directed
STATEMENT_SOURCE: source/paper.txt#lem:2.12#proof@L1273-L1283
PROOF_SOURCE: source/paper.txt#lem:2.12#proof@L1273-L1283
CONTRACT_ID: B.lem.2.12.ccw-arc
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m finite Mullin map; e an edge on the counterclockwise arc of dm from x1 to x2
SOURCE_QUANTIFIERS: for every edge e on that arc
SOURCE_CONCLUSION: e is at least singly oriented by the counterclockwise order of dm (cut edge of M oriented away from x1 toward x2 if in dM(C1,C2); doubly oriented if in T minus dM(C1,C2); oriented by ccw order of I_e if in M minus T)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:orientation, lem:2.12#uniqueness
ROUTES: -
ROUTE_FOR: -
EDGE: def:orientation | source/paper.txt#lem:2.12#proof@L1273-L1278 | case analysis on membership of e in dM(C1,C2), T, M minus T per Def 2.9
EDGE: lem:2.12#uniqueness | source/paper.txt#lem:2.12#proof@L1277-L1281 | edges of M minus T are oriented by ccw order of I_e (shown in the uniqueness argument)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2 notes: for e in dM(C1,C2) cut-edge argument is correct but stated tersely.

NODE: def:boundary-sets
KIND: definition
TITLE: Boundary vertex sets V(m) and Vbar(m) of a finite Mullin map
STATEMENT_SOURCE: source/paper.txt#def:boundary-sets@L1293-L1303
PROOF_SOURCE: -
CONTRACT_ID: B.def.boundary-sets
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m=(M,T,C1,C2,v,e) finite Mullin map with apexes x1 (of C1), x2 (of C2)
SOURCE_QUANTIFIERS: for all finite Mullin maps m
SOURCE_CONCLUSION: V(m) = {x1} union {vertices incident to an edge of dL m or a half edge of dR m}; Vbar(m) = {x2} union {vertices incident to an edge of d-bar-L m or a half edge of d-bar-R m} (the underlined/upper sets); in the triangulation: v in V(m) iff v on dL t or v the red vertex of a purple triangle incident to dR t, similarly for Vbar(m) with blue triangles
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:MMap.IsMullin, def:mullinMap
ROUTES: -
ROUTE_FOR: -
EDGE: def:MMap.IsMullin | source/paper.txt#def:boundary-sets@L1293-L1296 | boundary arcs dL m, d-bar-L m, dR m, d-bar-R m defined above Def 2.6 from v, e and the apexes
EDGE: def:mullinMap | source/paper.txt#def:boundary-sets@L1297-L1303 | correspondence of the four map arcs with the four triangulation arcs under Def 2.4
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2: V(m) union Vbar(m) can be a proper subset of the vertices on dm. The note identifying with triangulation arcs is a remark, folded here. Which of the two sets is "lower/upper" is read off the TeX (underline vs overline).

NODE: def:time-pair
KIND: definition
TITLE: Time pair (a,b) of a dart of a directed Mullin map
STATEMENT_SOURCE: source/paper.txt#def:time-pair@L1304-L1337
PROOF_SOURCE: -
CONTRACT_ID: B.def.time-pair
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m_n finite directed Mullin map of size n with Mullin triangulation t_n and encoding walk Z:{0..n}->Z^2 via the Mullin bijection
SOURCE_QUANTIFIERS: for all n; for every directed edge e in E_{m_n}
SOURCE_CONCLUSION: e is associated with (a,b), 0<=a<b<=n: red e gets (b-1,b) where the red or yellow triangle on its right is the one added at step b; black e gets (a,b) where a<b are the steps adding the triangles incident to the blue edge crossed by e; e points from u_a to u_b (red endpoints of lambda_a, lambda_b) and belongs to E_{m_b}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:MullinTriangulation.ofWalk, prop:2.7, def:orientation, def:time-pair#well-defined
ROUTES: -
ROUTE_FOR: -
EDGE: def:MullinTriangulation.ofWalk | source/paper.txt#def:time-pair@L1304-L1337 | Mullin procedure steps, triangles added at step a,b, active edges lambda_a, lambda_b
EDGE: prop:2.7 | source/paper.txt#def:time-pair@L1304-L1308 | t_n and Z attached to m_n via the Mullin bijection
EDGE: def:orientation | source/paper.txt#def:time-pair@L1304-L1306 | darts of E_{m_n}
EDGE: def:time-pair#well-defined | source/paper.txt#def:time-pair@L1316-L1337 | existence/uniqueness of the pair and the direction/nesting claims
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: In the transcript the definition is mis-numbered "Definition 2.1" (S1-T2); cite as time pair L1305-1349. A doubly oriented red edge has two darts with distinct pairs (S2).

NODE: def:time-pair#well-defined
KIND: step
TITLE: Time pairs are well defined with e from u_a to u_b and e in E_{m_b}
STATEMENT_SOURCE: source/paper.txt#def:time-pair@L1316-L1337
PROOF_SOURCE: source/paper.txt#def:time-pair@L1316-L1337
CONTRACT_ID: B.def.time-pair.well-defined
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: e a dart of E_{m_n}
SOURCE_QUANTIFIERS: for all darts
SOURCE_CONCLUSION: the pair (a,b) is unique with 0<=a<b<=n; Z(b)-Z(b-1) in {(1,0),(-1,0)} for red, =(0,-1) for black; e points from u_a to u_b; e belongs to E_{m_b}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:MullinTriangulation.ofWalk, def:orientation, prop:2.7
ROUTES: -
ROUTE_FOR: -
EDGE: def:MullinTriangulation.ofWalk | source/paper.txt#def:time-pair@L1316-L1337 | structure of the Mullin procedure (consumed edges, stack matching of N and S steps)
EDGE: def:orientation | source/paper.txt#def:time-pair@L1316-L1337 | darts of E_{m_b} as restriction of E_{m_n}
EDGE: prop:2.7 | source/paper.txt#def:time-pair@L1304-L1308 | identification of m_b with the map of t_b
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P6 (time pairs; identification of darts of m_b with darts of m_n via time pairs is the definition, "In any case ..." asserted L1316-1337 without proof). Verified numerically in S1/S2.

NODE: lem:2.13
KIND: lemma
TITLE: Time pairs along a directed simple path from V(m_n) to Vbar(m_n) are ordered
STATEMENT_SOURCE: source/paper.txt#lem:2.13@L1350-L1356
PROOF_SOURCE: source/paper.txt#lem:2.13#proof@L1358-L1437
CONTRACT_ID: B.lem.2.13
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (m_n,E_{m_n}) arbitrary finite directed Mullin map of size n; P directed simple path from a vertex of V(m_n) to a vertex of Vbar(m_n), length k in Z+; e_(a_j,b_j) the j-th directed edge of P with time pair (a_j,b_j)
SOURCE_QUANTIFIERS: for all n; for all such P
SOURCE_CONCLUSION: (2.14): 0<=a1<b1<=a2<b2<=...<=ak<bk<=n
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:time-pair, def:boundary-sets, lem:2.13#induction
ROUTES: -
ROUTE_FOR: -
EDGE: def:time-pair | source/paper.txt#lem:2.13@L1350-L1353 | time pairs (a_j,b_j) of the edges of P
EDGE: def:boundary-sets | source/paper.txt#lem:2.13@L1350-L1352 | endpoint hypotheses P from V(m_n) to Vbar(m_n)
EDGE: lem:2.13#induction | source/paper.txt#lem:2.13#proof@L1358-L1375 | proof by induction on j
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Both endpoint hypotheses needed (S2: smallest counterexamples n=4 EWEW without hypotheses). S2-Q7: directed simple path = darts of E_m with pairwise distinct vertices, k>=1.

NODE: lem:2.13#induction
KIND: step
TITLE: Induction on j for b_j <= a_{j+1}
STATEMENT_SOURCE: source/paper.txt#lem:2.13#proof@L1358-L1375
PROOF_SOURCE: source/paper.txt#lem:2.13#proof@L1358-L1375
CONTRACT_ID: B.lem.2.13.induction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: P as in Lemma 2.13; induction hypothesis (2.15): 0<=a1<b1<=...<=a_j<b_j
SOURCE_QUANTIFIERS: for 1<=j<=k-1
SOURCE_CONCLUSION: b_j <= a_{j+1} (first and last inequalities and a_j<b_j are clear from definition of time pair)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.13#new-vertex-case, lem:2.13#exclude-inside, lem:2.13#exclude-crossing
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.13#new-vertex-case | source/paper.txt#lem:2.13#proof@L1376-L1382 | case Z(b_j)-Z(b_j-1)=(1,0)
EDGE: lem:2.13#exclude-inside | source/paper.txt#lem:2.13#proof@L1395-L1423 | case a_{j+1}<b_{j+1}<=b_j excluded
EDGE: lem:2.13#exclude-crossing | source/paper.txt#lem:2.13#proof@L1424-L1437 | case a_{j+1}<b_j<b_{j+1} excluded
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Induction hypothesis (2.15) is an input of the sub-steps (not a graph edge). Setup of I: lem:2.13#point-set-I feeds the two exclusion steps.

NODE: lem:2.13#point-set-I
KIND: step
TITLE: Construction of the point set I in the closed bounded region of dt_{b_j}
STATEMENT_SOURCE: source/paper.txt#lem:2.13#proof@L1361-L1393
PROOF_SOURCE: source/paper.txt#lem:2.13#proof@L1361-L1393
CONTRACT_ID: B.lem.2.13.point-set-I
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: P as in Lemma 2.13; induction hypothesis (2.15); t_i, m_i, u_i sub-triangulations/maps
SOURCE_QUANTIFIERS: for fixed j
SOURCE_CONCLUSION: I := P(u_{a1},u_{bj}) union dL t_{bj} union d-bar-L t_{bj} (2.16) if u_{a1} incident to an edge of dL t_n; or I := ... union e_start union dR t_n union lambda_0 (2.17) if u_{a1} incident to a half edge e_start of dR m_n; P(u_{a1},u_{bj}) is a directed path in (m_{bj},E_{m_bj}) and I lies in the unique bounded closed region with boundary dt_{bj}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:boundary-sets, def:time-pair, def:MullinTriangulation.ofWalk
ROUTES: -
ROUTE_FOR: -
EDGE: def:boundary-sets | source/paper.txt#lem:2.13#proof@L1383-L1393 | position of the starting point u_{a1} in V(m_n)
EDGE: def:time-pair | source/paper.txt#lem:2.13#proof@L1366-L1371 | u_{b_j}=u_{a_{j+1}} and E_{m_{b_j}} membership of edges with b_i<=b_j
EDGE: def:MullinTriangulation.ofWalk | source/paper.txt#lem:2.13#proof@L1361-L1366 | triangulations t_i obtained by running i steps
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P2 (I is a union of a path, boundary arcs and possibly a half edge, not a simple loop; the "bounded closed region" claims need a Jordan-type lemma for non-simple I).

NODE: lem:2.13#new-vertex-case
KIND: step
TITLE: Case Z(b_j)-Z(b_j-1)=(1,0) gives b_j<=a_{j+1}
STATEMENT_SOURCE: source/paper.txt#lem:2.13#proof@L1376-L1382
PROOF_SOURCE: source/paper.txt#lem:2.13#proof@L1376-L1382
CONTRACT_ID: B.lem.2.13.new-vertex-case
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: P as in Lemma 2.13; Z(b_j)-Z(b_j-1)=(1,0)
SOURCE_QUANTIFIERS: for fixed j
SOURCE_CONCLUSION: u_{b_j} is a new vertex added in step b_j of the Mullin procedure, so every edge at u_{b_j}=u_{a_{j+1}} has a_{j+1}>=b_j
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:time-pair, def:MullinTriangulation.ofWalk
ROUTES: -
ROUTE_FOR: -
EDGE: def:time-pair | source/paper.txt#lem:2.13#proof@L1376-L1382 | case analysis on the increment at b_j; u_{b_j}=u_{a_{j+1}}
EDGE: def:MullinTriangulation.ofWalk | source/paper.txt#lem:2.13#proof@L1378-L1382 | step (1,0) adds a new red vertex
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Easy case; recorded because it is one of the three cases of the induction.

NODE: lem:2.13#exclude-inside
KIND: step
TITLE: Exclusion of a_{j+1}<b_{j+1}<=b_j via a clockwise cycle
STATEMENT_SOURCE: source/paper.txt#lem:2.13#proof@L1395-L1423
PROOF_SOURCE: source/paper.txt#lem:2.13#proof@L1395-L1423
CONTRACT_ID: B.lem.2.13.exclude-inside
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: P as in Lemma 2.13; I from lem:2.13#point-set-I; Z(b_j)-Z(b_j-1) in {(-1,0),(0,-1)}; assumption a_{j+1}<b_{j+1}<=b_j
SOURCE_QUANTIFIERS: for fixed j
SOURCE_CONCLUSION: the assumption is impossible: the remaining part of P must hit I first at some u_{b_i} on dL t_{bj} union d-bar-L t_{bj}, giving a clockwise directed simple cycle P_C in (m_{bj},E_{m_bj})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.13#point-set-I, def:orientation, lem:2.11, def:time-pair
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.13#point-set-I | source/paper.txt#lem:2.13#proof@L1395-L1407 | I separates u_{b_{j+1}} (bounded component) from the endpoint set on dt_n (unbounded component)
EDGE: def:orientation | source/paper.txt#lem:2.13#proof@L1413-L1421 | boundary arc edges are only singly oriented toward u_{b_j}
EDGE: lem:2.11 | source/paper.txt#lem:2.13#proof@L1421-L1423 | P_C contradicts the absence of clockwise directed simple cycles
EDGE: def:time-pair | source/paper.txt#lem:2.13#proof@L1409-L1417 | e_(a_{j+1},b_{j+1}) belongs to E_{m_bj} as b_{j+1}<=b_j
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P2 (Jordan-curve argument on non-simple I; first-hitting-point argument; clockwise-ness of P_C relies on Lemma 2.8/S1 facts).

NODE: lem:2.13#exclude-crossing
KIND: step
TITLE: Exclusion of a_{j+1}<b_j<b_{j+1} via crossing of non-crossing edges
STATEMENT_SOURCE: source/paper.txt#lem:2.13#proof@L1424-L1437
PROOF_SOURCE: source/paper.txt#lem:2.13#proof@L1424-L1437
CONTRACT_ID: B.lem.2.13.exclude-crossing
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: P as in Lemma 2.13; I from lem:2.13#point-set-I; assumption a_{j+1}<b_j<b_{j+1}
SOURCE_QUANTIFIERS: for fixed j
SOURCE_CONCLUSION: the assumption is impossible: the black dart e_(a_{j+1},b_{j+1}) would cross I in its interior, contradicting that red, yellow, black, green edges and purple edges on dR t_n do not cross in the interior
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.13#point-set-I, def:time-pair, def:MullinTriangulation.ofWalk
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.13#point-set-I | source/paper.txt#lem:2.13#proof@L1424-L1436 | I contained in the bounded closed region of dt_{bj}; triangle of step b_{j+1} lies outside t_{bj}
EDGE: def:time-pair | source/paper.txt#lem:2.13#proof@L1424-L1428 | black dart with time pair (a_{j+1},b_{j+1}), half edges e1,e2 in the triangles of steps a_{j+1}, b_{j+1}
EDGE: def:MullinTriangulation.ofWalk | source/paper.txt#lem:2.13#proof@L1434-L1437 | planarity of the Mullin procedure (edges do not cross)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P2 (same Jordan-type issue as exclude-inside).

NODE: def:2.14
KIND: definition
TITLE: Directed geodesic
STATEMENT_SOURCE: source/paper.txt#def:2.14@L1450-L1457
PROOF_SOURCE: -
CONTRACT_ID: B.def.2.14
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (M,E) a directed map; x,x' vertices (not nec. distinct)
SOURCE_QUANTIFIERS: for all x,x'
SOURCE_CONCLUSION: a directed geodesic from x to x' is a directed path from x to x' of minimal length among all directed paths from x to x' (a single point if x=x')
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: First half of Definition 2.14; the leftmost geodesic is the frozen anchor def:leftmostGeodesic. L1465-1468: a geodesic never visits a point twice (minimality), not a node.

NODE: def:leftmostGeodesic
KIND: definition
TITLE: Leftmost directed geodesic (Def 2.14, literal boundary-arc reading)
STATEMENT_SOURCE: source/paper.txt#def:leftmostGeodesic@L1450-L1470
PROOF_SOURCE: -
CONTRACT_ID: paper.leftmostGeodesic`
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (M,E) directed map with boundary; x,x' on dM; the union of all directed geodesics from x to x' is nonempty and not a single vertex
SOURCE_QUANTIFIERS: for all directed maps with boundary and boundary vertices x,x'
SOURCE_CONCLUSION: the leftmost directed geodesic from x to x' is the clockwise boundary arc from x to x' of the directed planar map formed by the union of all directed geodesics
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Geodesic/LeftmostGeodesic.lean
FROZEN_DECL: DirectedUST.leftmostGeodesic
FROZEN_ANCHOR_ID: def.leftmostGeodesic.v1
FROZEN_ABI_SHA256: d8477858937c29e5cef17fb4ac67ea1c9a36b636e9c4341521e9304860fa1277
DEPS: def:2.14, def:orientation, def:2.14#boundary-arc-directed
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.14 | source/paper.txt#def:leftmostGeodesic@L1450-L1456 | geodesics whose union is taken
EDGE: def:orientation | source/paper.txt#def:leftmostGeodesic@L1458-L1470 | applied to the directed Mullin map (m,E_m) of Def 2.9
EDGE: def:2.14#boundary-arc-directed | source/paper.txt#def:leftmostGeodesic@L1457-L1464 | union of geodesics is a planar map with boundary whose clockwise arc is a directed path (needed for the definition to produce a geodesic)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen literal form (AUTO-12). The Lean anchor is the Mullin-map instance (x1 to x2). SOURCE_GAP lives in the child step def:2.14#boundary-arc-directed.

NODE: def:2.14#boundary-arc-directed
KIND: step
TITLE: The clockwise boundary arc of the union of geodesics is a directed simple path
STATEMENT_SOURCE: source/paper.txt#def:leftmostGeodesic@L1457-L1464
PROOF_SOURCE: source/paper.txt#def:leftmostGeodesic@L1457-L1464
CONTRACT_ID: B.def.2.14.arc-directed
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (M,E) directed planar map with boundary; x,x' on dM; U = union of all directed geodesics from x to x', nonempty and not a single vertex
SOURCE_QUANTIFIERS: for all such data
SOURCE_CONCLUSION: U is a directed planar map with boundary and its clockwise boundary arc from x to x' is a directed (simple) path of minimal length, i.e. a directed geodesic
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.14, def:orientation
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.14 | source/paper.txt#def:leftmostGeodesic@L1457-L1464 | geodesics are simple paths sharing endpoints; U is their union
EDGE: def:orientation | source/paper.txt#def:leftmostGeodesic@L1458-L1464 | applied to directed Mullin maps
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P1 (the paper does not prove that the clockwise boundary arc of U is a directed path; true numerically for n<=9 and equal to the greedy leftmost path).

NODE: def:geodesicCutMaps
KIND: definition
TITLE: Left and right geodesic maps cut by a directed geodesic (Def 2.15)
STATEMENT_SOURCE: source/paper.txt#def:geodesicCutMaps@L1470-L1530
PROOF_SOURCE: -
CONTRACT_ID: paper.geodesicCutMaps`
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m=(M,T,C1,C2,v,e) finite Mullin map; P a directed geodesic in (m,E_m) from x1 to x2; (frozen: P the leftmost geodesic)
SOURCE_QUANTIFIERS: for all such m and P
SOURCE_CONCLUSION: M^L=(M^L,T^L,P) and M^R=(M^R,T^R,P) planar maps with boundary, marked edge sets T^L,T^R and marked boundary path P; E^L, E^R orientations; vertices/edges/half edges of M^L (resp. M^R) are those of M in the left (resp. right) set; T^L=T restricted, T^R = P union T restricted; E^L restriction of E_m, E^R restriction with every edge of P singly oriented along P; corners, v, e forgotten; degenerate x1=x2: M^L point, M^R=M
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Geodesic/GeodesicCutMaps.lean
FROZEN_DECL: DirectedUST.geodesicCutMaps
FROZEN_ANCHOR_ID: def.geodesicCutMaps.v1
FROZEN_ABI_SHA256: 6c3e77241212f1c4f86ffda98b837fdd555d51f92dba2cc6da3593f98e8ed517
DEPS: def:2.14, def:leftmostGeodesic, def:orientation, def:MMap.IsMullin, def:2.15#left-right-sets
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.14 | source/paper.txt#def:geodesicCutMaps@L1470-L1475 | P is a directed geodesic from x1 to x2
EDGE: def:leftmostGeodesic | source/paper.txt#def:geodesicCutMaps@L1470-L1475 | the frozen Lean anchor cuts along the leftmost geodesic
EDGE: def:orientation | source/paper.txt#def:geodesicCutMaps@L1470-L1473 | E_m restricted to the left/right pieces
EDGE: def:MMap.IsMullin | source/paper.txt#def:geodesicCutMaps@L1470-L1473 | Mullin map data m, apexes x1, x2, boundary arc dM(C1,C2)
EDGE: def:2.15#left-right-sets | source/paper.txt#def:geodesicCutMaps@L1495-L1530 | left and right sets and the restricted structures
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Remark L1523-1536 (T information visible in M^L but not M^R) is a motivation, folded here. Frozen anchor specializes to the leftmost geodesic.

NODE: def:2.15#left-right-sets
KIND: step
TITLE: Left set and right set of I = dM(C1,C2) union P
STATEMENT_SOURCE: source/paper.txt#def:geodesicCutMaps@L1495-L1522
PROOF_SOURCE: source/paper.txt#def:geodesicCutMaps@L1495-L1522
CONTRACT_ID: B.def.2.15.left-right-sets
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m finite Mullin map; P directed geodesic from x1 to x2; I = dM(C1,C2) union P in C
SOURCE_QUANTIFIERS: for all such m, P
SOURCE_CONCLUSION: left set = P union closure of the union of bounded components of C minus I; right set = P union the unbounded component of C minus I; vertices/edges/half edges of M^L, M^R are the intersections with these sets (those on P lie in both)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.14, def:orientation
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.14 | source/paper.txt#def:geodesicCutMaps@L1495-L1500 | P is a (simple) geodesic path
EDGE: def:orientation | source/paper.txt#def:geodesicCutMaps@L1495-L1500 | dM(C1,C2) is a directed path from x1 to x2
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Construction (planar faces of I, I not a simple loop; S2-Q2 / Def 2.15 audit: edges of ba minus P lie only in the left set). No P-item; well defined for every directed simple path, verified numerically.

NODE: lem:2.16
KIND: lemma
TITLE: T^L and T^R are spanning trees of the cut maps
STATEMENT_SOURCE: source/paper.txt#lem:2.16@L1537-L1547
PROOF_SOURCE: source/paper.txt#lem:2.16#proof@L1549-L1568
CONTRACT_ID: B.lem.2.16
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m=(M,T,C1,C2,v,e) Mullin map with orientation E_m; x1,x2 apexes of C1,C2; P arbitrary directed geodesic in (m,E_m) from x1 to x2 (x1=x2 allowed); M^L=(M^L,T^L,P), M^R=(M^R,T^R,P) the left and right geodesic maps cut by P
SOURCE_QUANTIFIERS: for all Mullin maps m and all directed geodesics P from x1 to x2
SOURCE_CONCLUSION: T^L is a spanning tree of M^L and T^R is a spanning tree of M^R
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:geodesicCutMaps, def:orientation, lem:2.16#reduction, lem:2.16#TL-connected
ROUTES: -
ROUTE_FOR: -
EDGE: def:geodesicCutMaps | source/paper.txt#lem:2.16@L1537-L1545 | the maps M^L, M^R and sets T^L, T^R
EDGE: def:orientation | source/paper.txt#lem:2.16@L1539-L1542 | dM(C1,C2) is a directed path so a directed geodesic exists
EDGE: lem:2.16#reduction | source/paper.txt#lem:2.16#proof@L1549-L1553 | T^R spanning tree follows from T^L spanning tree
EDGE: lem:2.16#TL-connected | source/paper.txt#lem:2.16#proof@L1553-L1568 | connectedness of T^L
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Holds for every directed simple path P (S2), not only geodesics.

NODE: lem:2.16#reduction
KIND: step
TITLE: T^R is a spanning tree once T^L is
STATEMENT_SOURCE: source/paper.txt#lem:2.16#proof@L1549-L1553
PROOF_SOURCE: source/paper.txt#lem:2.16#proof@L1549-L1553
CONTRACT_ID: B.lem.2.16.reduction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: T spanning tree of m; T^R contains all edges of P; T^L spanning tree of M^L
SOURCE_QUANTIFIERS: for P as in Lemma 2.16
SOURCE_CONCLUSION: T^R is a spanning tree of M^R
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:geodesicCutMaps
ROUTES: -
ROUTE_FOR: -
EDGE: def:geodesicCutMaps | source/paper.txt#lem:2.16#proof@L1549-L1553 | T^R = P union T restricted to M^R; T^L = T restricted to the left set
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P3 (T^R is deduced without the counting argument |T^R| = V_R - 1 plus connectivity; the paper says "it follows" in one sentence).

NODE: lem:2.16#TL-connected
KIND: step
TITLE: T^L is connected: no tree branch leaves the left set
STATEMENT_SOURCE: source/paper.txt#lem:2.16#proof@L1553-L1568
PROOF_SOURCE: source/paper.txt#lem:2.16#proof@L1553-L1568
CONTRACT_ID: B.lem.2.16.TL-connected
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: P directed geodesic from x1 to x2; T^L = T restricted to M^L: same vertex set as M^L, no cycle, no half edge
SOURCE_QUANTIFIERS: for P as in Lemma 2.16
SOURCE_CONCLUSION: T^L is connected: otherwise a segment S of the T-branch from x2 to some u would leave M^L, hit P at x,x', consist of doubly oriented edges, and with P[x,x'] form a clockwise directed simple cycle, contradicting Lemma 2.11
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.11, def:orientation, def:geodesicCutMaps
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.11 | source/paper.txt#lem:2.16#proof@L1562-L1568 | the cycle formed by P[x,x'] and S is a clockwise directed simple cycle
EDGE: def:orientation | source/paper.txt#lem:2.16#proof@L1560-L1562 | edges of T off dM(C1,C2) are doubly oriented
EDGE: def:geodesicCutMaps | source/paper.txt#lem:2.16#proof@L1553-L1560 | M^R minus P, T^L, branch of T from x2
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P3 (the cycle P[x,x'] union S is asserted clockwise without proof; also needs S intersect P = {x,x'}, x != x').

NODE: def:boltzC
KIND: definition
TITLE: Normalizing constant C_{l,r} of the Boltzmann Mullin law (Def 2.17)
STATEMENT_SOURCE: source/paper.txt#def:boltzC@L1579-L1600
PROOF_SOURCE: -
CONTRACT_ID: paper.boltzC`
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: l,r in Z>=0
SOURCE_QUANTIFIERS: for all l,r
SOURCE_CONCLUSION: C_{l,r} = sum over Mullin maps m (all sizes n, marks included) of 4^{-n} 1{#dL m = l, #dR m = r, #d-bar-L m = #d-bar-R m = 0}, assumed in (0,infinity)
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Boltzmann/BoltzC.lean
FROZEN_DECL: DirectedUST.boltzC
FROZEN_ANCHOR_ID: def.boltzC.v1
FROZEN_ABI_SHA256: 7de55f2564d6a3b8bb91ec9dbb4e73aa70af171444b377965e1cfe9e3b601b6d
DEPS: def:MMap.IsMullin, def:MMap.size
ROUTES: -
ROUTE_FOR: -
EDGE: def:MMap.IsMullin | source/paper.txt#def:boltzC@L1579-L1585 | sum over Mullin maps with boundary-arc counts
EDGE: def:MMap.size | source/paper.txt#def:boltzC@L1579-L1585 | weight 4^{-n} with n = size of m
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen as the sum of weights over encoding walks; never through tau (E1). Finiteness and positivity are NOT part of the definition: they are proved in lem:2.18#c-finite / lem:2.18 (S2-P5).

NODE: def:boltzmannLaw
KIND: definition
TITLE: Boltzmann Mullin map with parameter (l,r) and its orientation (Def 2.17)
STATEMENT_SOURCE: source/paper.txt#def:boltzmannLaw@L1579-L1600
PROOF_SOURCE: -
CONTRACT_ID: paper.boltzmannLaw`
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: l,r in Z>=0; C_{l,r} in (0,infinity)
SOURCE_QUANTIFIERS: for all l,r
SOURCE_CONCLUSION: P[m(l,r)=m] = 4^{-n} C_{l,r}^{-1} 1{#dL m = l, #dR m = r, #d-bar-L m = #d-bar-R m = 0} for each Mullin map m=(M,T,C1,C2,v,e) of size n (equivalently v = x2 and e empty); the directed Boltzmann Mullin map is (m(l,r),E(l,r)) with E(l,r) the Def 2.9 orientation
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Boltzmann/BoltzmannLaw.lean
FROZEN_DECL: DirectedUST.boltzmannLaw
FROZEN_ANCHOR_ID: def.boltzmannLaw.v1
FROZEN_ABI_SHA256: dc525533f192968bd60c5f43095d5d285e795a848f6d5a97c11196f780a7b994
DEPS: def:boltzC, def:MMap.IsMullin, def:MMap.size, def:orientation
ROUTES: -
ROUTE_FOR: -
EDGE: def:boltzC | source/paper.txt#def:boltzmannLaw@L1579-L1585 | normalizing constant C_{l,r}
EDGE: def:MMap.IsMullin | source/paper.txt#def:boltzmannLaw@L1579-L1585 | support is a set of Mullin maps
EDGE: def:MMap.size | source/paper.txt#def:boltzmannLaw@L1579-L1585 | 4^{-n} with n = size
EDGE: def:orientation | source/paper.txt#def:boltzmannLaw@L1586-L1590 | induced orientation E(l,r) as in Def 2.9
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-T1: "v = x_2" read as v-bar = x^2. l=r=0 and size 0 (a point) allowed (L1593-1594). L1600-1601 remark about criticality of 1/4 is not needed.

NODE: def:2.18.tau-E
KIND: definition
TITLE: The stopping time tau and the event E_{l,r}
STATEMENT_SOURCE: source/paper.txt#def:2.18.tau-E@L1603-L1622
PROOF_SOURCE: -
CONTRACT_ID: B.def.2.18.tau-E
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: l,r in Z>=0; Z=(L,R):Z>=0->Z^2 one-sided infinite simple random walk started at (0,0) (2.19)
SOURCE_QUANTIFIERS: for all l,r
SOURCE_CONCLUSION: tau := smallest n in Z+ with L(n) = min_{0<=j<=n-1} L(j) - 1 and R(n) = min_{0<=j<=n} R(j) (infinity if none) (2.20); E_{l,r} := {tau<infinity, L(tau-1)=-l, R(tau)=-r} (2.21)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:walkLaw, def:Step
ROUTES: -
ROUTE_FOR: -
EDGE: def:walkLaw | source/paper.txt#def:2.18.tau-E@L1603-L1608 | Z is the one-sided simple random walk on Z^2 with law walkLaw
EDGE: def:Step | source/paper.txt#def:2.18.tau-E@L1603-L1608 | increments of Z
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Finiteness of tau a.s. is Prop 3.5 (not needed here, L1611-1613).

NODE: lem:2.18
KIND: lemma
TITLE: Normalizing constants and the free law at l=0 (corrected Lemma 2.18, E1)
STATEMENT_SOURCE: source/paper.txt#lem:2.18@L1603-L1622
PROOF_SOURCE: source/paper.txt#lem:2.18#proof@L1623-L1640
CONTRACT_ID: paper.lemma_2_18`
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: l,r in Z>=0; Z one-sided simple random walk from (0,0); tau, E_{l,r} as printed (printed statement: conditional law of the Mullin map of Z|[0,tau-1] given E_{l,r} is Boltzmann(l,r); C_{l,r}=4P[E_{l,r}])
SOURCE_QUANTIFIERS: for all l,r in Z>=0
SOURCE_CONCLUSION: FROZEN corrected form: (i) 0<C_{l,r}<infinity for all l,r (well-definedness of Def 2.17, L1594); (ii) for l=0 and all r: P[E_{0,r}]>0, C_{0,r}=4P[E_{0,r}] and the conditional law of Z|[0,tau-1] given E_{0,r} is the Boltzmann law. The printed claim is false for l>=1 (E1) and is not a node
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Anchors/Lemma_2_18.lean
FROZEN_DECL: DirectedUST.lemma_2_18
FROZEN_ANCHOR_ID: thm.lemma_2_18.v1
FROZEN_ABI_SHA256: 89de9f71ab5409f97194964255d2ef1735bc85655011ed4854b33edb0449ffc0
DEPS: def:2.18.tau-E, def:boltzC, def:boltzmannLaw, lem:2.18#c-finite, lem:2.18#E-positive, lem:2.18#conditioning-identity
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.18.tau-E | source/paper.txt#lem:2.18@L1603-L1622 | tau and E_{l,r}
EDGE: def:boltzC | source/paper.txt#lem:2.18@L1603-L1640 | C_{l,r} in conclusions (i),(ii)
EDGE: def:boltzmannLaw | source/paper.txt#lem:2.18@L1603-L1622 | Boltzmann law in the conclusion (ii)
EDGE: lem:2.18#c-finite | source/paper.txt#lem:2.18@L1594-L1596 | finiteness and positivity of C_{l,r}
EDGE: lem:2.18#E-positive | source/paper.txt#lem:2.18#proof@L1623-L1624 | positive probability of E_{l,r}
EDGE: lem:2.18#conditioning-identity | source/paper.txt#lem:2.18#proof@L1624-L1640 | identification of the conditional law and C=4P[E] (l=0)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: E1 root. Inventory item inv:lemma:2.18 maps to this node and lem:2.18.restricted.

NODE: lem:2.18.restricted
KIND: lemma
TITLE: Lemma 2.18 restricted form: conditional law on first-passage walks (E1 repair)
STATEMENT_SOURCE: source/paper.txt#lem:2.18@L1603-L1622
PROOF_SOURCE: source/paper.txt#lem:2.18#proof@L1623-L1640
CONTRACT_ID: paper.lemma_2_18_restricted`
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: l,r in Z>=0; Z one-sided simple random walk from (0,0); tau, E_{l,r} as printed
SOURCE_QUANTIFIERS: for all l,r in Z>=0
SOURCE_CONCLUSION: P[E_{l,r}]>0; the conditional law of Z|[0,tau-1] given E_{l,r} is the Boltzmann(l,r) weight restricted to first-passage walks (no earlier simultaneous running minimum); 4P[E_{l,r}] equals the total mass of the restricted weights
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Anchors/Lemma_2_18_Restricted.lean
FROZEN_DECL: DirectedUST.lemma_2_18_restricted
FROZEN_ANCHOR_ID: thm.lemma_2_18_restricted.v1
FROZEN_ABI_SHA256: 7496d3000f6bbb94afc080b85113bf4b916a1f1dbc6d702342ee8936562c5d58
DEPS: def:2.18.tau-E, def:boltzmannLaw, lem:2.18#E-positive, lem:2.18#conditioning-identity
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.18.tau-E | source/paper.txt#lem:2.18@L1603-L1622 | tau and E_{l,r}
EDGE: def:boltzmannLaw | source/paper.txt#lem:2.18@L1603-L1622 | weights 4^{-n} of Def 2.17 that are restricted
EDGE: lem:2.18#E-positive | source/paper.txt#lem:2.18#proof@L1623-L1624 | positive probability of E_{l,r}
EDGE: lem:2.18#conditioning-identity | source/paper.txt#lem:2.18#proof@L1624-L1640 | the conditioning computation, correct as restricted statement
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: E1 repair (S2-F1 option (a)): not printed in the source; it is the true content of the printed argument. Source proof supports it: on E_{l,r} each Z|[0,n] with tau=n+1 has weight 4^{-n}.

NODE: lem:2.18#E-positive
KIND: step
TITLE: E_{l,r} has positive probability
STATEMENT_SOURCE: source/paper.txt#lem:2.18#proof@L1623-L1624
PROOF_SOURCE: source/paper.txt#lem:2.18#proof@L1623-L1624
CONTRACT_ID: B.lem.2.18.E-positive
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: l,r in Z>=0
SOURCE_QUANTIFIERS: for all l,r
SOURCE_CONCLUSION: P[E_{l,r}]>0 (exhibit a finite path realizing tau<infinity, L(tau-1)=-l, R(tau)=-r)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.18.tau-E, def:walkLaw
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.18.tau-E | source/paper.txt#lem:2.18#proof@L1623-L1624 | event E_{l,r}
EDGE: def:walkLaw | source/paper.txt#lem:2.18#proof@L1623-L1624 | every length-n path has probability 4^{-n}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Asserted "Clearly"; a witness walk choice (witness step).

NODE: lem:2.18#conditioning-identity
KIND: step
TITLE: Conditioning on E_{l,r}: walk weights 4^{-n} and comparison with Def 2.17
STATEMENT_SOURCE: source/paper.txt#lem:2.18#proof@L1624-L1640
PROOF_SOURCE: source/paper.txt#lem:2.18#proof@L1624-L1640
CONTRACT_ID: B.lem.2.18.conditioning
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: tau, E_{l,r}; m the Mullin map of Z|[0,tau-1]
SOURCE_QUANTIFIERS: for all l,r
SOURCE_CONCLUSION: on E_{l,r}: L(tau-1)=min L=-l, R(tau-1)=min R=-r (2.23); Z(tau)-Z(tau-1)=(-1,0); by Lemma 2.8 #dL m=l, #dR m=r, #d-bar-L m=#d-bar-R m=0 (2.24); size n iff tau=n+1; each Z|[0,n] has probability 4^{-n}; by Prop 2.7 the conditional law is the Def 2.17 weight (valid for l=0; for l>=1 only on walks with no earlier simultaneous running minimum)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.8, prop:2.7, def:walkLaw, def:2.18.tau-E, def:boltzmannLaw, def:MMap.encodingWalk
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.8 | source/paper.txt#lem:2.18#proof@L1628-L1632 | boundary-arc counts (2.24) from the running minima (2.23)
EDGE: prop:2.7 | source/paper.txt#lem:2.18#proof@L1634-L1640 | Mullin bijection: walks Z restricted to [0,n] correspond to Mullin maps of size n
EDGE: def:walkLaw | source/paper.txt#lem:2.18#proof@L1634-L1640 | each length-n path has probability 4^{-n}
EDGE: def:2.18.tau-E | source/paper.txt#lem:2.18#proof@L1624-L1634 | definition of tau, E_{l,r}
EDGE: def:boltzmannLaw | source/paper.txt#lem:2.18#proof@L1634-L1640 | comparison with Def 2.17 weights
EDGE: def:MMap.encodingWalk | source/paper.txt#lem:2.18#proof@L1634-L1640 | walk Z restricted to [0,n] as the encoding walk of the map
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: E1: the identification "tau=n+1 iff Z|[0,n] has these properties" (L1636) is false for l>=1 (S2-F1, S2 Lemma 2.18 audit; no earlier simultaneous running minimum is also needed). Eq (2.23),(2.24) mapped here. Not a SOURCE_GAP: a printed error, repaired in the two frozen roots.

NODE: lem:2.18#c-finite
KIND: step
TITLE: C_{l,r} is positive and finite
STATEMENT_SOURCE: source/paper.txt#lem:2.18@L1594-L1596
PROOF_SOURCE: source/paper.txt#lem:2.18#proof@L1623-L1640
CONTRACT_ID: B.lem.2.18.c-finite
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: l,r in Z>=0
SOURCE_QUANTIFIERS: for all l,r
SOURCE_CONCLUSION: 0<C_{l,r}<infinity: by Lemma 2.8 and Prop 2.7 the support is the walks of length n with L(n)=min L=-l, R(n)=min R=-r, so C_{l,r} = sum_n 4^{-n} #{such walks} (finite by ballot bounds, positive via a path of length l+r)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.8, prop:2.7, def:MMap.encodingWalk, def:MMap.size, def:boltzC
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.8 | source/paper.txt#lem:2.18@L1594-L1596 | support of (2.18) in terms of running minima
EDGE: prop:2.7 | source/paper.txt#lem:2.18@L1594-L1596 | bijection between maps of size n and walks of length n
EDGE: def:MMap.encodingWalk | source/paper.txt#lem:2.18@L1594-L1596 | maps as encoding walks
EDGE: def:MMap.size | source/paper.txt#lem:2.18@L1594-L1596 | size n = number of steps
EDGE: def:boltzC | source/paper.txt#lem:2.18@L1594-L1596 | the series defining C_{l,r}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P5 (the source says Def 2.17 is well defined "follows from Lemma 2.18" (L1594), but its proof only gives C=4P[E] which is false for l>=1 (E1); finiteness is never proved. Repair: ballot-number product formula, see S2-P5).

NODE: def:2.19.sets
KIND: definition
TITLE: The sets M_{l,r,s}, M^L_{l,s}, M^R_{s,r} in the proof of Lemma 2.19
STATEMENT_SOURCE: source/paper.txt#def:2.19.sets@L1682-L1704
PROOF_SOURCE: -
CONTRACT_ID: B.def.2.19.sets
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: l,r in Z>=0, s a positive integer with s<=l
SOURCE_QUANTIFIERS: for fixed l,r,s
SOURCE_CONCLUSION: M_{l,r,s}: Mullin maps (M,T,C1,C2,x2,empty) with #dL=l, #dR=r, SDP_m(x1,x2)=s. M^L_{l,s}: Mullin maps with #dL=l, no half edges, SDP=s, and the counterclockwise boundary arc from x1 to x2 is the unique directed geodesic. M^R_{s,r}: Mullin maps with #dL=s, #dR=r, SDP=s and the clockwise boundary arc is a directed geodesic
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:MMap.IsMullin, def:orientation, def:sdpE
ROUTES: -
ROUTE_FOR: -
EDGE: def:MMap.IsMullin | source/paper.txt#def:2.19.sets@L1682-L1704 | sets of Mullin maps defined by boundary counts and marks
EDGE: def:orientation | source/paper.txt#def:2.19.sets@L1693-L1704 | orientations E_{m^L}, E_{m^R} and directed geodesics
EDGE: def:sdpE | source/paper.txt#def:2.19.sets@L1682-L1704 | SDP_m(x1,x2) = length of a shortest directed path
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-T4: x_2 vs x^2 notation. Corresponds to S_W, S_L, S_R in S2.

NODE: lem:2.19#trivial-case
KIND: step
TITLE: The case |P|=0
STATEMENT_SOURCE: source/paper.txt#lem:2.19#proof@L1674-L1681
PROOF_SOURCE: source/paper.txt#lem:2.19#proof@L1674-L1681
CONTRACT_ID: B.lem.2.19.trivial-case
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m(l,r) Boltzmann with |P|=0, i.e. x1=x2 and P a single point
SOURCE_QUANTIFIERS: for all l,r
SOURCE_CONCLUSION: Def 2.15 degenerates: M^L and T^L a point, E^L empty, M^R=M, T^R=T, E^R=E(l,r); the conclusion is clear
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:geodesicCutMaps, def:leftmostGeodesic
ROUTES: -
ROUTE_FOR: -
EDGE: def:geodesicCutMaps | source/paper.txt#lem:2.19#proof@L1674-L1681 | degenerate case of Def 2.15
EDGE: def:leftmostGeodesic | source/paper.txt#lem:2.19#proof@L1674-L1681 | P is the leftmost geodesic, a single point
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-Q4: |P|=0 iff l=0.

NODE: lem:2.19#nontrivial-setup
KIND: step
TITLE: Reduction to 1<=s<=l and conditioning on |P|=s
STATEMENT_SOURCE: source/paper.txt#lem:2.19#proof@L1681-L1704
PROOF_SOURCE: source/paper.txt#lem:2.19#proof@L1681-L1704
CONTRACT_ID: B.lem.2.19.setup
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: |P|>0
SOURCE_QUANTIFIERS: for l>=s>=1, r>=0
SOURCE_CONCLUSION: x1 != x2, dM(C1,C2) is a directed path of length l (so s<=l); the event |P|=s equals the class M_{l,r,s}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:orientation, def:2.19.sets
ROUTES: -
ROUTE_FOR: -
EDGE: def:orientation | source/paper.txt#lem:2.19@L1643-L1650 | dM(C1,C2) is a directed path of length l so the leftmost geodesic exists and s<=l
EDGE: def:2.19.sets | source/paper.txt#lem:2.19#proof@L1681-L1704 | M_{l,r,s} and the target product set
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Fix "positive integers l>=s" (L1681): s<=l is implicit (not stated why).

NODE: lem:2.19#Phi-well-defined
KIND: step
TITLE: Construction of Phi: cut maps m^L, m^R are Mullin maps
STATEMENT_SOURCE: source/paper.txt#lem:2.19#proof@L1706-L1722
PROOF_SOURCE: source/paper.txt#lem:2.19#proof@L1706-L1722
CONTRACT_ID: B.lem.2.19.Phi-well-defined
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m in M_{l,r,s}, s>=1; P the leftmost directed geodesic of length s
SOURCE_QUANTIFIERS: for all m in M_{l,r,s}
SOURCE_CONCLUSION: m^L=(M^L,T^L,C^{1,L},C^{2,L},x2,empty) and m^R=(M^R,T^R,C^{1,R},C^{2,R},x2,empty) are Mullin maps (corners C^{1,L},C^{2,L} incident to dM(C1,C2), C^{1,R},C^{2,R} incident to P)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:leftmostGeodesic, def:geodesicCutMaps, lem:2.16, def:MMap.IsMullin, prop:2.7
ROUTES: -
ROUTE_FOR: -
EDGE: def:leftmostGeodesic | source/paper.txt#lem:2.19#proof@L1706-L1710 | P leftmost geodesic of length s
EDGE: def:geodesicCutMaps | source/paper.txt#lem:2.19#proof@L1710-L1716 | Def 2.15 gives (M^L,E^L), (M^R,E^R)
EDGE: lem:2.16 | source/paper.txt#lem:2.19#proof@L1718-L1722 | T^L, T^R are spanning trees, hence m^L, m^R are Mullin maps
EDGE: def:MMap.IsMullin | source/paper.txt#lem:2.19#proof@L1718-L1722 | target carrier of intrinsic Mullin maps (AUTO-1)
EDGE: prop:2.7 | source/paper.txt#lem:2.19#proof@L1718-L1722 | AUTO-1: the cut maps are recognized as Mullin maps, i.e. images of f2 on their encoding walks
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-1: Lean states Lemma 2.19 on the encoding walks f3(m^L), f3(m^R); Mullin-map-ness is a conclusion of Phi, not an assumption (S2 Def 2.15 plan).

NODE: lem:2.19#Phi-orientation-left
KIND: step
TITLE: E^L equals the Def 2.9 orientation of m^L
STATEMENT_SOURCE: source/paper.txt#lem:2.19#proof@L1723-L1731
PROOF_SOURCE: source/paper.txt#lem:2.19#proof@L1723-L1731
CONTRACT_ID: B.lem.2.19.Phi-orientation-left
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m, m^L as above
SOURCE_QUANTIFIERS: for all m in M_{l,r,s}
SOURCE_CONCLUSION: E^L = E_{m^L}: E^L satisfies (1)-(3) of Lemma 2.12 for m^L (dM(C1,C2) clockwise arc in both m and m^L, restriction of E_m) and (4) by Lemma 2.11
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.12, lem:2.11, def:orientation, lem:2.19#Phi-well-defined
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.12 | source/paper.txt#lem:2.19#proof@L1728-L1731 | uniqueness of the orientation satisfying (1)-(4)
EDGE: lem:2.11 | source/paper.txt#lem:2.19#proof@L1727-L1729 | (4): no clockwise directed simple cycle
EDGE: def:orientation | source/paper.txt#lem:2.19#proof@L1723-L1727 | E^L is the restriction of E_m
EDGE: lem:2.19#Phi-well-defined | source/paper.txt#lem:2.19#proof@L1723-L1724 | m^L is a Mullin map
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:2.19#Phi-orientation-right
KIND: step
TITLE: E^R equals the Def 2.9 orientation of m^R
STATEMENT_SOURCE: source/paper.txt#lem:2.19#proof@L1732-L1743
PROOF_SOURCE: source/paper.txt#lem:2.19#proof@L1732-L1743
CONTRACT_ID: B.lem.2.19.Phi-orientation-right
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m, m^R as above
SOURCE_QUANTIFIERS: for all m in M_{l,r,s}
SOURCE_CONCLUSION: E^R = E_{m^R}: edges of T^R minus P are off dM(C1,C2) hence doubly oriented; P is oriented along the clockwise order; M^R minus T^R edges singly oriented; E^R subset E_m so no clockwise directed simple cycle (Lemma 2.11); apply Lemma 2.12
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.12, lem:2.11, def:orientation, lem:2.19#Phi-well-defined
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.12 | source/paper.txt#lem:2.19#proof@L1740-L1743 | uniqueness of the orientation satisfying (1)-(4)
EDGE: lem:2.11 | source/paper.txt#lem:2.19#proof@L1739-L1741 | (4): no clockwise directed simple cycle in (m^R,E^R) because E^R subset E_m
EDGE: def:orientation | source/paper.txt#lem:2.19#proof@L1732-L1738 | restriction of E_m; P directed path in E_m
EDGE: lem:2.19#Phi-well-defined | source/paper.txt#lem:2.19#proof@L1732-L1733 | m^R is a Mullin map
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:2.19#Phi-image-in-product
KIND: step
TITLE: Phi(m) lies in M^L_{l,s} x M^R_{s,r}
STATEMENT_SOURCE: source/paper.txt#lem:2.19#proof@L1744-L1747
PROOF_SOURCE: source/paper.txt#lem:2.19#proof@L1744-L1747
CONTRACT_ID: B.lem.2.19.Phi-image
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m in M_{l,r,s}, (m^L,m^R)=Phi(m)
SOURCE_QUANTIFIERS: for all m in M_{l,r,s}
SOURCE_CONCLUSION: #dL m^L=l, no half edges in m^L, SDP=s, ccw arc of m^L is the unique directed geodesic; #dL m^R=s, #dR m^R=r, SDP=s, cw arc of m^R is a directed geodesic
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.19.sets, lem:2.19#Phi-orientation-left, lem:2.19#Phi-orientation-right, def:leftmostGeodesic
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.19.sets | source/paper.txt#lem:2.19#proof@L1744-L1747 | membership conditions
EDGE: lem:2.19#Phi-orientation-left | source/paper.txt#lem:2.19#proof@L1744-L1747 | orientations are E_{m^L}, E_{m^R}
EDGE: lem:2.19#Phi-orientation-right | source/paper.txt#lem:2.19#proof@L1744-L1747 | orientations are E_{m^L}, E_{m^R}
EDGE: def:leftmostGeodesic | source/paper.txt#lem:2.19#proof@L1744-L1747 | P is a geodesic of m^R and the unique geodesic of m^L (other geodesics lie to its right)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2 Lemma 2.19 audit ("By comparing the definitions": uniqueness of the geodesic in m^L uses leftmostness; geodesicity of P in m^R uses E^R subset E_m union P; not argued in the paper).

NODE: lem:2.19#gluing
KIND: step
TITLE: Construction of Phi^{-1}: gluing m^L and m^R along the length-s arcs
STATEMENT_SOURCE: source/paper.txt#lem:2.19#proof@L1757-L1774
PROOF_SOURCE: source/paper.txt#lem:2.19#proof@L1757-L1774
CONTRACT_ID: B.lem.2.19.gluing
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m^L in M^L_{l,s}, m^R in M^R_{s,r}, s>=1
SOURCE_QUANTIFIERS: for all pairs
SOURCE_CONCLUSION: gluing M^L and M^R along the two length-s arcs gives a planar map M with boundary and half edges; P is a path x1 to x2; T:=T^L union (T^R minus P) is a spanning tree; with corners C^1, C^2 at the ends of dM(C1,C2), m=(M,T,C^1,C^2,x2,empty) is a Mullin map
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.19.sets, def:MMap.IsMullin, prop:2.7
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.19.sets | source/paper.txt#lem:2.19#proof@L1757-L1766 | the two factors, boundary arcs of length s, mL has no half edges
EDGE: def:MMap.IsMullin | source/paper.txt#lem:2.19#proof@L1766-L1774 | glued object is a Mullin map (Def 2.5)
EDGE: prop:2.7 | source/paper.txt#lem:2.19#proof@L1766-L1774 | AUTO-1: glued map recognized as an f2-image
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P4 (gluing needs the arcs simple, i.e. the Def 2.5 repair S1-P2/AUTO-3, and that the glued object satisfies the full Def 2.5).

NODE: lem:2.19#inverse-orientation
KIND: step
TITLE: Orientation of the glued map is E^L union E^R
STATEMENT_SOURCE: source/paper.txt#lem:2.19#proof@L1775-L1795
PROOF_SOURCE: source/paper.txt#lem:2.19#proof@L1775-L1795
CONTRACT_ID: B.lem.2.19.inverse-orientation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m glued from (m^L,m^R); E_{m^L}, E_{m^R}
SOURCE_QUANTIFIERS: for all pairs
SOURCE_CONCLUSION: E_m = E_{m^L} union E_{m^R}: the restriction of E_m to M^L equals E_{m^L} (verbatim as Left); P is a directed path of E_m by Lemma 2.12; the restriction to M^R with P singly oriented equals E_{m^R} (verbatim as Right)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.12, lem:2.19#Phi-orientation-left, lem:2.19#Phi-orientation-right, lem:2.19#gluing
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.12 | source/paper.txt#lem:2.19#proof@L1783-L1788 | P (ccw arc of m^L) is a directed path in E^L and hence in E_m
EDGE: lem:2.19#Phi-orientation-left | source/paper.txt#lem:2.19#proof@L1780-L1782 | verbatim argument for the left part
EDGE: lem:2.19#Phi-orientation-right | source/paper.txt#lem:2.19#proof@L1789-L1795 | verbatim argument for the right part
EDGE: lem:2.19#gluing | source/paper.txt#lem:2.19#proof@L1775-L1779 | the glued map m
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:2.19#inverse-membership
KIND: step
TITLE: The glued map lies in M_{l,r,s} with leftmost geodesic P
STATEMENT_SOURCE: source/paper.txt#lem:2.19#proof@L1795-L1800
PROOF_SOURCE: source/paper.txt#lem:2.19#proof@L1795-L1800
CONTRACT_ID: B.lem.2.19.inverse-membership
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m glued from (m^L,m^R); E_m=E_{m^L} union E_{m^R}
SOURCE_QUANTIFIERS: for all pairs
SOURCE_CONCLUSION: m in M_{l,r,s}: #dL m=l, #dR m=r, SDP_m(x1,x2)=s and P is the leftmost directed geodesic
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.19#inverse-orientation, def:2.19.sets, def:leftmostGeodesic, def:sdpE
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.19#inverse-orientation | source/paper.txt#lem:2.19#proof@L1795-L1800 | orientation of the glued map
EDGE: def:2.19.sets | source/paper.txt#lem:2.19#proof@L1795-L1800 | defining conditions of M_{l,r,s}
EDGE: def:leftmostGeodesic | source/paper.txt#lem:2.19#proof@L1795-L1800 | P is leftmost in m
EDGE: def:sdpE | source/paper.txt#lem:2.19#proof@L1795-L1800 | SDP_m(x1,x2)=s: no shorter directed path in the glued map
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P4 (the paper only says "By comparing the definitions"; omits SDP_m=s (a shorter path could cross P back and forth) and leftmostness of P; true exhaustively for sizes<=11).

NODE: lem:2.19#bijection
KIND: step
TITLE: Phi: M_{l,r,s} -> M^L_{l,s} x M^R_{s,r} is a bijection with inverse the gluing
STATEMENT_SOURCE: source/paper.txt#lem:2.19#proof@L1800-L1801
PROOF_SOURCE: source/paper.txt#lem:2.19#proof@L1800-L1801
CONTRACT_ID: B.lem.2.19.bijection
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Phi and Phi^{-1} as constructed
SOURCE_QUANTIFIERS: for l>=s>=1, r>=0
SOURCE_CONCLUSION: Phi and Phi^{-1} are mutually inverse bijections
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.19#Phi-well-defined, lem:2.19#Phi-image-in-product, lem:2.19#gluing, lem:2.19#inverse-membership
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.19#Phi-well-defined | source/paper.txt#lem:2.19#proof@L1800-L1801 | Phi well defined
EDGE: lem:2.19#Phi-image-in-product | source/paper.txt#lem:2.19#proof@L1800-L1801 | Phi lands in the product set
EDGE: lem:2.19#gluing | source/paper.txt#lem:2.19#proof@L1800-L1801 | Phi^{-1} well defined
EDGE: lem:2.19#inverse-membership | source/paper.txt#lem:2.19#proof@L1800-L1801 | Phi^{-1} lands in M_{l,r,s}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: "it is clear that the mappings are inverses" (L1800). Carrier change: finite maps with leftmost geodesic <-> pairs of cut maps.

NODE: lem:2.19#size-identity
KIND: step
TITLE: Size identity s(m)=s(m^L)+s(m^R)-s
STATEMENT_SOURCE: source/paper.txt#lem:2.19#proof@L1801-L1806
PROOF_SOURCE: source/paper.txt#lem:2.19#proof@L1801-L1806
CONTRACT_ID: B.lem.2.19.size-identity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (m^L,m^R)=Phi(m)
SOURCE_QUANTIFIERS: for m in M_{l,r,s}
SOURCE_CONCLUSION: size(m)=size(m^L)+size(m^R)-s: the s edges of P occur in both, all other edges and half edges in exactly one
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.19#bijection, def:MMap.size
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.19#bijection | source/paper.txt#lem:2.19#proof@L1801-L1806 | edges of m split into left and right pieces under Phi
EDGE: def:MMap.size | source/paper.txt#lem:2.19#proof@L1801-L1803 | size of a Mullin map (edges plus half edges)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:2.19#product-formula
KIND: step
TITLE: Product formula (2.25) and conditional independence
STATEMENT_SOURCE: source/paper.txt#lem:2.19#proof@L1806-L1815
PROOF_SOURCE: source/paper.txt#lem:2.19#proof@L1806-L1815
CONTRACT_ID: B.lem.2.19.product-formula
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m(l,r) Boltzmann; m in M_{l,r,s}; (m^L,m^R)=Phi(m)
SOURCE_QUANTIFIERS: for l>=s>=1, r>=0 and all m
SOURCE_CONCLUSION: P[m(l,r)=m given |P|=s] = 4^{-s(m)}/(C_{l,r} P[|P|=s]) = 4^s/(C_{l,r} P[|P|=s]) 4^{-s(m^L)} 4^{-s(m^R)} (2.25), a product of a function of m^L and a function of m^R on the product set; m^L determines E^L=E_{m^L} and m^R determines E^R=E_{m^R}; hence (M^L,E^L), (M^R,E^R) are conditionally independent given |P|
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:boltzmannLaw, lem:2.18, lem:2.19#size-identity, lem:2.19#bijection, lem:2.19#Phi-orientation-left, lem:2.19#Phi-orientation-right
ROUTES: -
ROUTE_FOR: -
EDGE: def:boltzmannLaw | source/paper.txt#lem:2.19#proof@L1806-L1809 | weights 4^{-n}/C_{l,r}
EDGE: lem:2.18 | source/paper.txt#lem:2.19#proof@L1806-L1809 | C_{l,r} in (0,infinity) so the law and the conditioning are well defined
EDGE: lem:2.19#size-identity | source/paper.txt#lem:2.19#proof@L1806-L1809 | 4^{-s(m)} factorizes
EDGE: lem:2.19#bijection | source/paper.txt#lem:2.19#proof@L1809-L1815 | the conditional support is the product set
EDGE: lem:2.19#Phi-orientation-left | source/paper.txt#lem:2.19#proof@L1812-L1815 | M^L determines E^L
EDGE: lem:2.19#Phi-orientation-right | source/paper.txt#lem:2.19#proof@L1812-L1815 | M^R determines E^R
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Eq (2.25) mapped here. Positivity of P[|P|=s] is implicit for s in the support; "conditionally independent" for s outside the support is vacuous.

NODE: lem:2.19
KIND: lemma
TITLE: Conditional independence of the directed left and right geodesic maps given |P|
STATEMENT_SOURCE: source/paper.txt#lem:2.19@L1643-L1672
PROOF_SOURCE: source/paper.txt#lem:2.19#proof@L1674-L1815
CONTRACT_ID: paper.lemma_2_19`
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: l,r in Z>=0; m(l,r)=(M,T,C1,C2,x2,empty) Boltzmann Mullin map with orientation E(l,r); x1,x2 apexes; P the leftmost directed geodesic from x1 to x2 (exists since dM(C1,C2) is a directed path; x1=x2 allowed); (M^L,E^L),(M^R,E^R) the directed left and right geodesic maps cut by P (Def 2.15)
SOURCE_QUANTIFIERS: for all l,r in Z>=0
SOURCE_CONCLUSION: M^L determines E^L and M^R determines E^R; (M^L,E^L) and (M^R,E^R) are conditionally independent given |P| (Lean: on encoding walks, E^L,E^R the restrictions)
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Anchors/Lemma_2_19.lean
FROZEN_DECL: DirectedUST.lemma_2_19
FROZEN_ANCHOR_ID: thm.lemma_2_19.v1
FROZEN_ABI_SHA256: 0be44b19095b5ed9734c9b3c8594f79ed10fc653f3c2424a3f75bffe7fec1483
DEPS: def:boltzmannLaw, def:leftmostGeodesic, def:geodesicCutMaps, lem:2.19#trivial-case, lem:2.19#nontrivial-setup, lem:2.19#Phi-orientation-left, lem:2.19#Phi-orientation-right, lem:2.19#product-formula
ROUTES: -
ROUTE_FOR: -
EDGE: def:boltzmannLaw | source/paper.txt#lem:2.19@L1643-L1646 | the law of m(l,r) and E(l,r)
EDGE: def:leftmostGeodesic | source/paper.txt#lem:2.19@L1646-L1655 | P leftmost directed geodesic
EDGE: def:geodesicCutMaps | source/paper.txt#lem:2.19@L1655-L1658 | directed left and right geodesic maps cut by P
EDGE: lem:2.19#trivial-case | source/paper.txt#lem:2.19#proof@L1674-L1681 | case  P =0
EDGE: lem:2.19#nontrivial-setup | source/paper.txt#lem:2.19#proof@L1681-L1704 | case 1<=s<=l
EDGE: lem:2.19#Phi-orientation-left | source/paper.txt#lem:2.19@L1658-L1662 | M^L determines E^L
EDGE: lem:2.19#Phi-orientation-right | source/paper.txt#lem:2.19@L1658-L1662 | M^R determines E^R
EDGE: lem:2.19#product-formula | source/paper.txt#lem:2.19#proof@L1806-L1815 | conditional independence
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Analog of [BG25, Lemma 3.15] (attribution only). The a-priori need of the restricted law is E1: independence holds for the free law (2.18) as defined, not for the tau-conditioned law for l>=1 (S2-F1).

NODE: eq:2.27#almost-sure
KIND: step
TITLE: a.s. liminf/limsup of the coordinate walks
STATEMENT_SOURCE: source/paper.txt#eq:2.27@L1833-L1836
PROOF_SOURCE: source/paper.txt#eq:2.27@L1833-L1836
CONTRACT_ID: B.eq.2.27.almost-sure
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z=(L,R) one-sided simple random walk on Z^2 (2.26)
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: liminf L = liminf R = -infinity and limsup L = limsup R = +infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: asserted "since almost surely (2.27)" without proof or citation (S2: everything below is deterministic given liminf L = liminf R = -infinity). Standard (recurrence/oscillation of simple random walk); no ext: node proposed because the source cites none.

NODE: eq:2.27
KIND: display
TITLE: (2.27) oscillation of the walk
STATEMENT_SOURCE: source/paper.txt#eq:2.27@L1833-L1836
PROOF_SOURCE: -
CONTRACT_ID: B.eq.2.27
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z one-sided simple random walk
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: (2.27)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:2.27#almost-sure
ROUTES: -
ROUTE_FOR: -
EDGE: eq:2.27#almost-sure | source/paper.txt#eq:2.27@L1833-L1836 | the displayed a.s. facts
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: def:fui-mullin-triangulation
KIND: definition
TITLE: FUI Mullin triangulation t_{0,infinity}, active edges lambda_n and endpoints u_n, v_n
STATEMENT_SOURCE: source/paper.txt#def:fui-mullin-triangulation@L1817-L1861
PROOF_SOURCE: -
CONTRACT_ID: B.def.fui-mullin-triangulation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z:Z>=0->Z^2 walk with increments in {(1,0),(0,1),(-1,0),(0,-1)} (2.26); t_n Mullin triangulation of size n with no self loops (Def 2.1)
SOURCE_QUANTIFIERS: for all such Z
SOURCE_CONCLUSION: t_{0,infinity} = increasing union of (t_n)_{n>=0} with external face the intersection of the external faces, colors remembered, yellow edges recolored red, purple edges blue; lambda_n = n-th active green edge of t_{0,n}, u_n (resp. v_n) its red (resp. blue) endpoint; (lambda_n)_n enumerate all green edges
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:MullinTriangulation.ofWalk
ROUTES: -
ROUTE_FOR: -
EDGE: def:MullinTriangulation.ofWalk | source/paper.txt#def:fui-mullin-triangulation@L1817-L1832 | finite triangulations t_n by the Mullin procedure with common starting edge lambda_0; active edge lambda_n as in Def 2.1
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: This node also covers the §2.7 objects lambda_n, u_n, v_n (cited elsewhere as "above Lemma 2.20"). Eq (2.26) mapped here.

NODE: def:fui-mullin-triangulation#properties
KIND: step
TITLE: Properties (1)-(3) of t_{0,infinity}
STATEMENT_SOURCE: source/paper.txt#def:fui-mullin-triangulation@L1836-L1861
PROOF_SOURCE: source/paper.txt#def:fui-mullin-triangulation@L1836-L1861
CONTRACT_ID: B.def.fui-mullin-triangulation.properties
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z with (2.27) almost surely
SOURCE_QUANTIFIERS: almost surely (deterministically given liminf L = liminf R = -infinity)
SOURCE_CONCLUSION: (1) all vertices red or blue, edge colors determined by endpoint colors; (2) dt_{0,infinity} is infinite: lambda_0 plus a red and a blue infinite path, the union of (dL t_n) and (dR t_n); (3) red (blue) edges form a tree spanning all red (blue) vertices; each triangle has two green edges, is red or blue; boundary edges recolored from yellow to red/purple to blue
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:fui-mullin-triangulation, lem:2.3, eq:2.27
ROUTES: -
ROUTE_FOR: -
EDGE: def:fui-mullin-triangulation | source/paper.txt#def:fui-mullin-triangulation@L1836-L1861 | the objects t_{0,infinity}, lambda_n
EDGE: lem:2.3 | source/paper.txt#def:fui-mullin-triangulation@L1836-L1838 | "thanks to Lemma 2.3 and the descriptions above": properties of finite triangulations pass to the union
EDGE: eq:2.27 | source/paper.txt#def:fui-mullin-triangulation@L1836-L1838 | (2.27) gives infinitely many boundary vertices on both sides and local finiteness
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier change finite -> infinite; the passage to the increasing union is asserted ("thanks to"); S2 verified well-definedness deterministically. Not tagged SOURCE_GAP (S2: no P-item).

NODE: lem:2.20
KIND: lemma
TITLE: Times when x_{-k} (resp. y_k) is the red (resp. blue) endpoint of lambda_n
STATEMENT_SOURCE: source/paper.txt#lem:2.20@L1862-L1871
PROOF_SOURCE: source/paper.txt#lem:2.20#proof@L1873-L1877
CONTRACT_ID: B.lem.2.20
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z one-sided simple random walk (2.26); t_{0,infinity}, lambda_n, x_{-k}, y_k as in Def 1.4 and §2.7
SOURCE_QUANTIFIERS: almost surely, for all k>=0
SOURCE_CONCLUSION: the times n at which x_{-k} is the red endpoint of lambda_n are exactly those with L(n)=min_{0<=j<=n} L(j)=-k (2.28); the times at which y_k is the blue endpoint of lambda_n are exactly those with R(n)=min_{0<=j<=n} R(j)=-k (2.29)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:fui-mullin-triangulation#properties, def:xVertex, lem:2.20#boundary-count
ROUTES: -
ROUTE_FOR: -
EDGE: def:fui-mullin-triangulation#properties | source/paper.txt#lem:2.20#proof@L1873-L1876 | dL t_{0,infinity} is the increasing union of dL t_n
EDGE: def:xVertex | source/paper.txt#lem:2.20@L1862-L1871 | x_{-k} and y_k as the (k+1)-th vertices of dL t_{0,infinity}, dR t_{0,infinity} from x_0, y_0
EDGE: lem:2.20#boundary-count | source/paper.txt#lem:2.20#proof@L1873-L1877 | proof: boundary lengths determine the walk condition
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2-T2: "x_k" in the printed proof is x_{-k}; the printed proof gives only the forward direction, the converse is Lemma 2.3. Eqs (2.28),(2.29) mapped here.

NODE: lem:2.20#boundary-count
KIND: step
TITLE: Boundary lengths at time n: dL t_n has k edges and the complementary arc is empty
STATEMENT_SOURCE: source/paper.txt#lem:2.20#proof@L1873-L1877
PROOF_SOURCE: source/paper.txt#lem:2.20#proof@L1873-L1877
CONTRACT_ID: B.lem.2.20.boundary-count
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z; k>=0
SOURCE_QUANTIFIERS: for every n with x_{-k} the red endpoint of lambda_n
SOURCE_CONCLUSION: dL t_n has exactly k edges and the other boundary arc d-bar-L t_n degenerates to a single point (similarly for R); by Lemma 2.3 this is equivalent to L(n)=min L=-k
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.3, def:fui-mullin-triangulation#properties
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.3 | source/paper.txt#lem:2.20#proof@L1876-L1877 | equivalence of boundary-arc configuration with running-minimum condition
EDGE: def:fui-mullin-triangulation#properties | source/paper.txt#lem:2.20#proof@L1873-L1876 | increasing union of boundary arcs
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The converse direction (running minimum implies x_{-k} is the red endpoint) is the content of Lemma 2.3 (S2).

NODE: def:fui-mullin-map
KIND: definition
TITLE: FUI Mullin map m_{0,infinity} and its orientation E_{0,infinity}
STATEMENT_SOURCE: source/paper.txt#def:fui-mullin-map@L1879-L1923
PROOF_SOURCE: -
CONTRACT_ID: B.def.fui-mullin-map
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z one-sided simple random walk (2.26); t_{0,infinity} with properties (1)-(3)
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: m_{0,infinity}=(M_{0,infinity},T_{0,infinity},C_{0,infinity}): black half edges from the red vertex of each blue triangle to the midpoint of its blue edge, paired into black edges; vertices = red vertices; edges = red edges and black edges and half edges; T_{0,infinity} = red edges, an infinite connected spanning tree; C_{0,infinity} the corner of the external face containing lambda_0 (C^2, v at infinity, e empty). Deleting half edges gives the FUIST map (Def 1.4); x_k (k>=1) is the vertex of the k-th half edge away from lambda_0. The orientation E_{0,infinity} (directed FUI Mullin map) is obtained from the contour exploration eta_{0,infinity} as in Def 2.9 with dM(C1,C2) replaced by dL t_{0,infinity}; boundary splits into the left arc dL t_{0,infinity} (x_k, k<=0) and the right arc (x_k, k>=0) with infinitely many half edges
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:fui-mullin-triangulation, def:fui-mullin-triangulation#properties, def:mullinMap, def:orientation, def:FutureVertex
ROUTES: -
ROUTE_FOR: -
EDGE: def:fui-mullin-triangulation | source/paper.txt#def:fui-mullin-map@L1879-L1893 | red and blue triangles of t_{0,infinity}
EDGE: def:fui-mullin-triangulation#properties | source/paper.txt#def:fui-mullin-map@L1886-L1893 | T_{0,infinity} is the red tree; infinite boundary
EDGE: def:mullinMap | source/paper.txt#def:fui-mullin-map@L1879-L1886 | Def 2.4 generalized to t_{0,infinity}
EDGE: def:orientation | source/paper.txt#def:fui-mullin-map@L1902-L1910 | orientation E_{0,infinity} defined as in Def 2.9
EDGE: def:FutureVertex | source/paper.txt#def:fui-mullin-map@L1894-L1901 | relation to the FUIST map and the vertices x_k (R1: FUIST map = FUI Mullin map with half edges deleted)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: R1: the identification of the FUIST map with the FUI Mullin map minus half edges is definitional in the walk-built reading, so no separate node. Combines the inventory units "FUI Mullin map", "FUIST relation", "directed FUI Mullin map", "boundary arcs".

NODE: def:shifted-maps
KIND: definition
TITLE: Finite and infinite shifted maps t_{a,b}, m_{a,b}, E_{a,b}, m_{a,infinity}
STATEMENT_SOURCE: source/paper.txt#def:shifted-maps@L1911-L1923
PROOF_SOURCE: -
CONTRACT_ID: B.def.shifted-maps
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z:Z>=0->Z^2 one-sided simple random walk; 0<=a<=b<infinity
SOURCE_QUANTIFIERS: for all a<=b
SOURCE_CONCLUSION: t_{a,b} and m_{a,b}=(M_{a,b},T_{a,b},C^1_{a,b},C^2_{a,b},v_{a,b},e_{a,b}) the finite Mullin triangulation and map encoded by Z|[a,b] via Prop 2.7; E_{a,b} the Def 2.9 orientation; for 0<=a<infinity, t_{a,infinity}, m_{a,infinity}, E_{a,infinity} defined as for t_{0,infinity}, since Z|[a,infinity) has the same law as Z; all coupled through the same Z
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:mullinMap, def:MMap.encodingWalk, prop:2.7, def:orientation, def:fui-mullin-map
ROUTES: -
ROUTE_FOR: -
EDGE: def:mullinMap | source/paper.txt#def:shifted-maps@L1914-L1917 | finite map of the walk piece Z restricted to [a,b]
EDGE: def:MMap.encodingWalk | source/paper.txt#def:shifted-maps@L1914-L1917 | Z restricted to [a,b] as the encoding walk (translated to start at (0,0))
EDGE: prop:2.7 | source/paper.txt#def:shifted-maps@L1914-L1917 | the Mullin bijection of Prop 2.7 applied to Z restricted to [a,b]
EDGE: def:orientation | source/paper.txt#def:shifted-maps@L1917-L1919 | E_{a,b}
EDGE: def:fui-mullin-map | source/paper.txt#def:shifted-maps@L1919-L1923 | m_{a,infinity}, E_{a,infinity} defined as for m_{0,infinity}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Shift invariance of the law of Z|[a,infinity) is elementary (i.i.d. increments); not a node. Canonical ID for the shifted maps m_{a,b} (spec §6).

NODE: def:fui-mullin-map#increasing-union
KIND: step
TITLE: m_{0,infinity} is the increasing union of m_{0,n}; E_{0,infinity} of E_{0,n}
STATEMENT_SOURCE: source/paper.txt#def:shifted-maps@L1930-L1932
PROOF_SOURCE: source/paper.txt#def:shifted-maps@L1930-L1932
CONTRACT_ID: B.def.fui-mullin-map.increasing-union
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z one-sided simple random walk
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: m_{0,infinity}=union_n m_{0,n} and E_{0,infinity}=union_n E_{0,n} (finite maps embed with matching corner/half-edge data)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:fui-mullin-map, def:shifted-maps, def:fui-mullin-triangulation
ROUTES: -
ROUTE_FOR: -
EDGE: def:fui-mullin-map | source/paper.txt#def:shifted-maps@L1930-L1932 | the infinite map and orientation
EDGE: def:shifted-maps | source/paper.txt#def:shifted-maps@L1930-L1932 | the finite maps m_{0,n}, E_{0,n}
EDGE: def:fui-mullin-triangulation | source/paper.txt#def:shifted-maps@L1930-L1932 | t_{0,infinity} = union t_n
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P6 (finite <-> infinite carrier change asserted without proof; identification of darts of m_{0,n} with darts of m_{0,infinity}, orientation compatibility where dM(C1,C2) is replaced by dL t).

NODE: def:fui-mullin-map#topological-lemmas
KIND: step
TITLE: Lemmas 2.11, 2.12, 2.13 hold for the infinite directed Mullin map
STATEMENT_SOURCE: source/paper.txt#def:shifted-maps@L1932-L1937
PROOF_SOURCE: source/paper.txt#def:shifted-maps@L1932-L1937
CONTRACT_ID: B.def.fui-mullin-map.topological-lemmas
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (m_{0,infinity},E_{0,infinity}) the directed FUI Mullin map
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: the topological lemmas of Section 2.4 hold in the same way for (m_{0,infinity},E_{0,infinity})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.11, lem:2.12, lem:2.13, def:fui-mullin-map#increasing-union
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.11 | source/paper.txt#def:shifted-maps@L1932-L1937 | no clockwise directed simple cycle, passed to the increasing union
EDGE: lem:2.12 | source/paper.txt#def:shifted-maps@L1932-L1937 | orientation characterization and directed boundary arc
EDGE: lem:2.13 | source/paper.txt#def:shifted-maps@L1932-L1937 | time-pair ordering along paths between boundary sets
EDGE: def:fui-mullin-map#increasing-union | source/paper.txt#def:shifted-maps@L1930-L1937 | finite maps m_{0,n} exhaust the infinite map
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P6 / S3: "We do not expand these topological results in detail here for the sake of brevity" (L1936-1937). Uses elsewhere: Lemma 2.11 at L2547 and Lemma 2.12 at L2347 and Lemma 2.13 at L2254 (slices C/D).

NODE: def:fui-mullin-map#V-exhaustion
KIND: step
TITLE: V(m_{0,n}) increases to {x_k}_{k in Z}
STATEMENT_SOURCE: source/paper.txt#def:shifted-maps@L1937-L1939
PROOF_SOURCE: source/paper.txt#def:shifted-maps@L1937-L1939
CONTRACT_ID: B.def.fui-mullin-map.V-exhaustion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z one-sided simple random walk
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: the sets V(m_{0,n}), n in Z+, increase to {x_k : k in Z}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:boundary-sets, def:fui-mullin-map#increasing-union, def:xVertex, eq:2.27
ROUTES: -
ROUTE_FOR: -
EDGE: def:boundary-sets | source/paper.txt#def:shifted-maps@L1937-L1939 | V(m) of the finite maps m_{0,n}
EDGE: def:fui-mullin-map#increasing-union | source/paper.txt#def:shifted-maps@L1937-L1939 | m_{0,n} exhaust m_{0,infinity}
EDGE: def:xVertex | source/paper.txt#def:shifted-maps@L1937-L1939 | the vertices x_k, k in Z
EDGE: eq:2.27 | source/paper.txt#def:shifted-maps@L1937-L1939 | limits (2.27): boundary arcs and half edges exhaust
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: asserted as a "remark" without proof (L1937-1939); consumed in slices C/D (e.g. L2241, L3895, L4293).

NODE: def:time-pair#infinite
KIND: definition
TITLE: Time pair of a dart of E_{0,infinity}
STATEMENT_SOURCE: source/paper.txt#def:time-pair#infinite@L1939-L1948
PROOF_SOURCE: -
CONTRACT_ID: B.def.time-pair.infinite
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: e a directed edge of E_{0,infinity}; n in Z+ with e a dart of (m_{0,n},E_{0,n})
SOURCE_QUANTIFIERS: for all darts e of E_{0,infinity}
SOURCE_CONCLUSION: the time pair (a,b), 0<=a<b, of e is that of e as a dart of (m_{0,n},E_{0,n}); independent of n; denoted e_(a,b)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:time-pair, def:fui-mullin-map#increasing-union, def:shifted-maps
ROUTES: -
ROUTE_FOR: -
EDGE: def:time-pair | source/paper.txt#def:time-pair#infinite@L1939-L1944 | time pair in the finite map m_{0,n}
EDGE: def:fui-mullin-map#increasing-union | source/paper.txt#def:time-pair#infinite@L1939-L1944 | every dart of E_{0,infinity} lies in some E_{0,n}
EDGE: def:shifted-maps | source/paper.txt#def:time-pair#infinite@L1941-L1944 | all maps coupled through Z so the pair does not depend on n
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: "Clearly this definition does not depend on n" (consistency of time pairs under extension) is unproved but immediate from the time-pair definition (S2-P6).

NODE: def:time-pair#window-rule
KIND: step
TITLE: Window rule: e_(a,b) in E_{c,d} iff c<=a<b<=d
STATEMENT_SOURCE: source/paper.txt#def:time-pair#infinite@L1945-L1952
PROOF_SOURCE: source/paper.txt#def:time-pair#infinite@L1945-L1952
CONTRACT_ID: B.def.time-pair.window-rule
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: e_(a,b) a directed edge of E_{0,infinity} with time pair (a,b); 0<=c<=d
SOURCE_QUANTIFIERS: for all integers 0<=c<=d
SOURCE_CONCLUSION: AUTO-4 reading: e_(a,b) in E_{c,d} iff c<=a<b<=d for red edges and c<a<b<=d for black edges; e_(a,b) in E_{c,infinity} iff c<=a (red) resp. c<a (black)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:time-pair#infinite, def:shifted-maps
ROUTES: -
ROUTE_FOR: -
EDGE: def:time-pair#infinite | source/paper.txt#def:time-pair#infinite@L1945-L1952 | time pair of darts of E_{0,infinity}
EDGE: def:shifted-maps | source/paper.txt#def:time-pair#infinite@L1945-L1952 | the maps m_{c,d}, m_{c,infinity} and their orientations E_{c,d}, E_{c,infinity}
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Printed rule "c<=a" for all edges is off by one for black edges with a=c (S2-F2, AUTO-4, spec): read as corrected. The printed text states it as a fact (it is the identification of darts of m_{c,d} inside m_{0,infinity}); no proof (S2-P6).

NODE: lem:2.21
KIND: lemma
TITLE: E_{0,a} and E_{a,infinity} are disjoint
STATEMENT_SOURCE: source/paper.txt#lem:2.21@L1953-L1955
PROOF_SOURCE: source/paper.txt#lem:2.21@L1948-L1955
CONTRACT_ID: B.lem.2.21
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z one-sided simple random walk; E_{0,a}, E_{a,infinity} the oriented-edge sets of m_{0,a}, m_{a,infinity} inside E_{0,infinity}
SOURCE_QUANTIFIERS: almost surely, for every a in Z+
SOURCE_CONCLUSION: E_{0,a} and E_{a,infinity} are disjoint
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:time-pair#window-rule
ROUTES: -
ROUTE_FOR: -
EDGE: def:time-pair#window-rule | source/paper.txt#lem:2.21@L1948-L1955 | edges of E_{0,a} have b<=a while those of E_{a,infinity} have b>a (red: b-1>=a; black: a'>a)
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2: true for every walk, not only almost surely. Proof is the one-line "in particular" following the window rule; with the printed uncorrected rule black darts with a'=a are counted in both, hence AUTO-4.

## Coverage

ITEM: inv:heading:L1216
KIND: heading
SOURCE: source/paper.txt#heading@L1216-L1216
DISPOSITION: EXCLUDED
REASON: section heading
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:heading:L1439
KIND: heading
SOURCE: source/paper.txt#heading@L1439-L1439
DISPOSITION: EXCLUDED
REASON: section heading
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:heading:L1568
KIND: heading
SOURCE: source/paper.txt#heading@L1568-L1568
DISPOSITION: EXCLUDED
REASON: section heading
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:heading:L1817
KIND: heading
SOURCE: source/paper.txt#heading@L1817-L1817
DISPOSITION: EXCLUDED
REASON: section heading
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:lemma:2.11
KIND: lemma
SOURCE: source/paper.txt#lem:2.11@L1223-L1226
DISPOSITION: NODE lem:2.11
REASON: statement node
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:proof:L1231
KIND: proof-region
SOURCE: source/paper.txt#lem:2.11#proof@L1231-L1247
DISPOSITION: NODE lem:2.11#first-crossing
REASON: proof is one topological step (first crossing)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:remark:L1227:simple-cycles
KIND: proof-region
SOURCE: source/paper.txt#lem:2.11@L1227-L1230
DISPOSITION: EXCLUDED
REASON: remark on restricting to simple cycles; recorded in the NOTE of lem:2.11
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:lemma:2.12
KIND: lemma
SOURCE: source/paper.txt#lem:2.12@L1249-L1256
DISPOSITION: NODE lem:2.12
REASON: statement node
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:proof:L1257
KIND: proof-region
SOURCE: source/paper.txt#lem:2.12#proof@L1257-L1283
DISPOSITION: NODE lem:2.12#uniqueness, lem:2.12#ccw-arc-directed
REASON: two claims, two steps
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:L1293:boundary-sets
KIND: definition
SOURCE: source/paper.txt#def:boundary-sets@L1293-L1303
DISPOSITION: NODE def:boundary-sets
REASON: unlabeled definition of V(m), Vbar(m)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:L1304:time-pair
KIND: definition
SOURCE: source/paper.txt#def:time-pair@L1304-L1337
DISPOSITION: NODE def:time-pair, def:time-pair#well-defined
REASON: unlabeled definition of time pairs (transcript mis-numbers it Definition 2.1)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:figure:12
KIND: figure
SOURCE: source/paper.txt#figure12@L1339-L1339
DISPOSITION: EXCLUDED
REASON: illustration of the proof of Lemma 2.13; the proof text carries all content (the proof refers to it only for orientation)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:lemma:2.13
KIND: lemma
SOURCE: source/paper.txt#lem:2.13@L1350-L1356
DISPOSITION: NODE lem:2.13
REASON: statement node
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:eq:2.14
KIND: display
SOURCE: source/paper.txt#eq:2.14@L1355-L1355
DISPOSITION: NODE lem:2.13
REASON: conclusion display of Lemma 2.13
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:proof:L1358
KIND: proof-region
SOURCE: source/paper.txt#lem:2.13#proof@L1358-L1437
DISPOSITION: NODE lem:2.13#induction, lem:2.13#point-set-I, lem:2.13#new-vertex-case, lem:2.13#exclude-inside, lem:2.13#exclude-crossing
REASON: induction with three cases and the point-set construction
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:eq:2.15
KIND: display
SOURCE: source/paper.txt#eq:2.15@L1374-L1374
DISPOSITION: NODE lem:2.13#induction
REASON: induction hypothesis
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:eq:2.16
KIND: display
SOURCE: source/paper.txt#eq:2.16@L1385-L1385
DISPOSITION: NODE lem:2.13#point-set-I
REASON: point set I, case 1
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:eq:2.17
KIND: display
SOURCE: source/paper.txt#eq:2.17@L1389-L1389
DISPOSITION: NODE lem:2.13#point-set-I
REASON: point set I, case 2
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:definition:2.14
KIND: definition
SOURCE: source/paper.txt#def:2.14@L1450-L1470
DISPOSITION: NODE def:2.14, def:leftmostGeodesic, def:2.14#boundary-arc-directed
REASON: geodesic, leftmost geodesic (anchor), and the unproved directedness of the boundary arc
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:remark:L1467:geodesic-simple
KIND: proof-region
SOURCE: source/paper.txt#def:2.14@L1467-L1469
DISPOSITION: EXCLUDED
REASON: remark: a geodesic does not revisit a point (minimality); below step threshold
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:definition:2.15
KIND: definition
SOURCE: source/paper.txt#def:geodesicCutMaps@L1470-L1530
DISPOSITION: NODE def:geodesicCutMaps, def:2.15#left-right-sets
REASON: definition anchor and the left/right set construction
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:figure:13
KIND: figure
SOURCE: source/paper.txt#figure13@L1483-L1483
DISPOSITION: EXCLUDED
REASON: illustration of Def 2.15; the definition text is complete
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:remark:L1523:T-information
KIND: proof-region
SOURCE: source/paper.txt#def:geodesicCutMaps@L1523-L1535
DISPOSITION: EXCLUDED
REASON: motivating remark (T visible in M^L, not in M^R); realized by the definition of T^R; folded into def:geodesicCutMaps
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:lemma:2.16
KIND: lemma
SOURCE: source/paper.txt#lem:2.16@L1537-L1547
DISPOSITION: NODE lem:2.16
REASON: statement node
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:proof:L1549
KIND: proof-region
SOURCE: source/paper.txt#lem:2.16#proof@L1549-L1568
DISPOSITION: NODE lem:2.16#reduction, lem:2.16#TL-connected
REASON: reduction to T^L plus connectivity argument
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:definition:2.17
KIND: definition
SOURCE: source/paper.txt#def:boltzmannLaw@L1579-L1600
DISPOSITION: NODE def:boltzC, def:boltzmannLaw
REASON: two definition anchors (constant, law)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:eq:2.18
KIND: display
SOURCE: source/paper.txt#eq:2.18@L1584-L1584
DISPOSITION: NODE def:boltzmannLaw
REASON: defining display of the law
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:remark:L1593:well-defined
KIND: proof-region
SOURCE: source/paper.txt#lem:2.18@L1593-L1599
DISPOSITION: NODE lem:2.18#c-finite
REASON: claim that Def 2.17 is well defined follows from Lemma 2.18 (finiteness of C); SOURCE_GAP step
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:remark:L1600:critical
KIND: proof-region
SOURCE: source/paper.txt#def:boltzmannLaw@L1599-L1601
DISPOSITION: EXCLUDED
REASON: "Although not needed here": criticality of 1/4
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:lemma:2.18
KIND: lemma
SOURCE: source/paper.txt#lem:2.18@L1603-L1622
DISPOSITION: NODE lem:2.18, lem:2.18.restricted, def:2.18.tau-E
REASON: E1: printed claim is not a node; mapped to the corrected root lem:2.18 and lem:2.18.restricted
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:eq:2.19
KIND: display
SOURCE: source/paper.txt#eq:2.19@L1605-L1605
DISPOSITION: NODE def:2.18.tau-E
REASON: definition of the walk, tau or the event E_{l,r}
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:eq:2.20
KIND: display
SOURCE: source/paper.txt#eq:2.20@L1609-L1609
DISPOSITION: NODE def:2.18.tau-E
REASON: definition of the walk, tau or the event E_{l,r}
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:eq:2.21
KIND: display
SOURCE: source/paper.txt#eq:2.21@L1616-L1616
DISPOSITION: NODE def:2.18.tau-E
REASON: definition of the walk, tau or the event E_{l,r}
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:eq:2.22
KIND: display
SOURCE: source/paper.txt#eq:2.22@L1621-L1621
DISPOSITION: NODE lem:2.18
REASON: C=4P[E]; true for l=0 (E1), the restricted form for l>=1 is lem:2.18.restricted
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:proof:L1623
KIND: proof-region
SOURCE: source/paper.txt#lem:2.18#proof@L1623-L1640
DISPOSITION: NODE lem:2.18#E-positive, lem:2.18#conditioning-identity, lem:2.18#c-finite
REASON: positivity, conditioning identity (E1)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:eq:2.23
KIND: display
SOURCE: source/paper.txt#eq:2.23@L1626-L1626
DISPOSITION: NODE lem:2.18#conditioning-identity
REASON: running minima on E_{l,r}
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:eq:2.24
KIND: display
SOURCE: source/paper.txt#eq:2.24@L1631-L1631
DISPOSITION: NODE lem:2.18#conditioning-identity
REASON: boundary arc counts via Lemma 2.8
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:cite:L1639:BG25
KIND: citation
SOURCE: source/paper.txt#cite-BG25@L1639-L1639
DISPOSITION: EXCLUDED
REASON: attribution: analogy of Lemma 2.19 to [BG25, Lemma 3.15]; the proof is carried out in full here
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:lemma:2.19
KIND: lemma
SOURCE: source/paper.txt#lem:2.19@L1643-L1672
DISPOSITION: NODE lem:2.19, def:2.19.sets
REASON: root and its set definitions
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:figure:14
KIND: figure
SOURCE: source/paper.txt#figure14@L1649-L1649
DISPOSITION: EXCLUDED
REASON: illustration of the bijection Phi; text carries all content
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:proof:L1674
KIND: proof-region
SOURCE: source/paper.txt#lem:2.19#proof@L1674-L1815
DISPOSITION: NODE lem:2.19#trivial-case, lem:2.19#nontrivial-setup, lem:2.19#Phi-well-defined, lem:2.19#Phi-orientation-left, lem:2.19#Phi-orientation-right, lem:2.19#Phi-image-in-product, lem:2.19#gluing, lem:2.19#inverse-orientation, lem:2.19#inverse-membership, lem:2.19#bijection, lem:2.19#size-identity, lem:2.19#product-formula
REASON: Phi, its inverse, orientations, size identity, product formula
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:eq:2.25
KIND: display
SOURCE: source/paper.txt#eq:2.25@L1809-L1809
DISPOSITION: NODE lem:2.19#product-formula
REASON: displayed product formula
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:eq:2.26
KIND: display
SOURCE: source/paper.txt#eq:2.26@L1825-L1825
DISPOSITION: NODE def:fui-mullin-triangulation
REASON: walk increments
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:eq:2.27
KIND: display
SOURCE: source/paper.txt#eq:2.27@L1834-L1834
DISPOSITION: NODE eq:2.27, eq:2.27#almost-sure
REASON: oscillation of the walk; asserted without proof
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:L1828:fui-triangulation
KIND: definition
SOURCE: source/paper.txt#def:fui-mullin-triangulation@L1827-L1835
DISPOSITION: NODE def:fui-mullin-triangulation
REASON: unlabeled definition of t_{0,infinity}
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:L1840:properties
KIND: proof-region
SOURCE: source/paper.txt#def:fui-mullin-triangulation@L1836-L1855
DISPOSITION: NODE def:fui-mullin-triangulation#properties
REASON: unlabeled properties (1)-(3) of t_{0,infinity}
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:L1856:active-edges
KIND: definition
SOURCE: source/paper.txt#def:fui-mullin-triangulation@L1856-L1861
DISPOSITION: NODE def:fui-mullin-triangulation
REASON: active edges lambda_n, u_n, v_n
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:lemma:2.20
KIND: lemma
SOURCE: source/paper.txt#lem:2.20@L1862-L1871
DISPOSITION: NODE lem:2.20
REASON: statement node
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:eq:2.28
KIND: display
SOURCE: source/paper.txt#eq:2.28@L1865-L1865
DISPOSITION: NODE lem:2.20
REASON: left condition
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:eq:2.29
KIND: display
SOURCE: source/paper.txt#eq:2.29@L1870-L1870
DISPOSITION: NODE lem:2.20
REASON: right condition
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:proof:L1873
KIND: proof-region
SOURCE: source/paper.txt#lem:2.20#proof@L1873-L1877
DISPOSITION: NODE lem:2.20#boundary-count
REASON: proof step
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:L1879:fui-mullin-map
KIND: definition
SOURCE: source/paper.txt#def:fui-mullin-map@L1879-L1893
DISPOSITION: NODE def:fui-mullin-map
REASON: unlabeled definition of m_{0,infinity}
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:L1894:fuist-relation
KIND: claim
SOURCE: source/paper.txt#def:fui-mullin-map@L1894-L1901
DISPOSITION: NODE def:fui-mullin-map
REASON: relation to FUIST map and enumeration of x_k; definitional under R1
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:L1902:directed-fui
KIND: definition
SOURCE: source/paper.txt#def:fui-mullin-map@L1902-L1910
DISPOSITION: NODE def:fui-mullin-map
REASON: orientation E_{0,infinity}
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:L1911:shifted-maps
KIND: definition
SOURCE: source/paper.txt#def:shifted-maps@L1911-L1923
DISPOSITION: NODE def:shifted-maps
REASON: m_{a,b}, m_{a,infinity}
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:L1924:boundary-arcs
KIND: definition
SOURCE: source/paper.txt#def:fui-mullin-map@L1924-L1929
DISPOSITION: NODE def:fui-mullin-map
REASON: left and right boundary arcs of m_{0,infinity}
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:L1930:increasing-union
KIND: claim
SOURCE: source/paper.txt#def:shifted-maps@L1930-L1932
DISPOSITION: NODE def:fui-mullin-map#increasing-union
REASON: asserted bridge, SOURCE_GAP
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:L1932:topological-lemmas
KIND: claim
SOURCE: source/paper.txt#def:shifted-maps@L1932-L1937
DISPOSITION: NODE def:fui-mullin-map#topological-lemmas
REASON: asserted bridge, SOURCE_GAP
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:L1937:V-exhaustion
KIND: claim
SOURCE: source/paper.txt#def:shifted-maps@L1937-L1939
DISPOSITION: NODE def:fui-mullin-map#V-exhaustion
REASON: asserted bridge, SOURCE_GAP
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:L1939:time-pair-infinite
KIND: definition
SOURCE: source/paper.txt#def:time-pair#infinite@L1939-L1948
DISPOSITION: NODE def:time-pair#infinite
REASON: time pairs for E_{0,infinity}
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:L1947:window-rule
KIND: claim
SOURCE: source/paper.txt#def:time-pair#infinite@L1945-L1952
DISPOSITION: NODE def:time-pair#window-rule
REASON: window rule (AUTO-4)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:lemma:2.21
KIND: lemma
SOURCE: source/paper.txt#lem:2.21@L1953-L1955
DISPOSITION: NODE lem:2.21
REASON: statement node
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

ITEM: inv:figure:15
KIND: figure
SOURCE: source/paper.txt#figure15@L1959-L1959
DISPOSITION: EXCLUDED
REASON: illustration for Definition 3.1 (slice C); no content in slice B
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -

## Report

- Source ranges read: source/paper.txt L792-L1215 (context for Defs 2.1-2.9, Lemma 2.8), L1216-L1961 in full (slice B), selected later lines by grep only (uses of Lemmas 2.11-2.13, 2.20, 2.21 in §§3-7); ERRATA.md, graph/EXTRACTION_SPEC.md, graph/INVENTORY.md, graph/anchor-table.md, review/source-audit/S2.md (and S1/S3 by grep); statement-only text of the 7 frozen anchor files owned by slice B (lem:2.18, lem:2.18.restricted, lem:2.19, def:leftmostGeodesic, def:geodesicCutMaps, def:boltzmannLaw, def:boltzC). Formulas were taken from the transcript, which was legible for this range; the TeX was not opened.
- Nodes: 58 (7 frozen anchors, 3 of them theorem roots; 51 ordinary, including lemmas, definitions, displays and about 30 step nodes). Edges: 183 (one EDGE line per DEPS entry; no ROUTES, no route nodes; every node uses ROUTES: -). No cycles (checked).
- Coverage: 63 ITEM records: 50 mapped to nodes, 13 EXCLUDED (4 headings, figures 12, 13, 14, 15, citation [BG25, Lemma 3.15] (attribution), and the remarks at L1227 (simple-cycle restriction), L1467 (geodesic simple), L1523 (T information in M^L vs M^R), L1600 (criticality of 1/4)). Every slice-B inventory ID is covered. 20 extra items added with IDs of the form inv:Lnnn:slug or inv:remark:Lnnn:slug.
- Cross-slice edges (to IDs owned by others): prop:2.7, lem:2.3, lem:2.8, def:orientation, def:MMap.IsMullin, def:MMap.encodingWalk, def:MMap.size, def:mullinMap, def:MullinTriangulation.ofWalk, def:sdpE, def:walkLaw, def:Step, def:xVertex, def:FutureVertex (all slice A). Nodes of slice B that other slices should cite: def:boundary-sets, def:time-pair, def:time-pair#infinite, def:time-pair#window-rule, def:shifted-maps, def:fui-mullin-triangulation (also carries lambda_n, u_n, v_n and (2.26)), def:fui-mullin-triangulation#properties, def:fui-mullin-map (m_{0,infinity} and its orientation E_{0,infinity}), def:fui-mullin-map#V-exhaustion, def:fui-mullin-map#topological-lemmas, def:fui-mullin-map#increasing-union, eq:2.27, lem:2.11, lem:2.12, lem:2.13, lem:2.16, lem:2.20, lem:2.21, def:2.14. Nodes not reachable from slice B roots (lem:2.13, lem:2.20, lem:2.21, the §2.7 objects, time pairs) feed roots only through slices C and D (uses at L2241-2260, L2347, L2396, L2514-2547, L2634, L3895, L4293-4326); the orchestrator must confirm those edges.
- Alternate routes: none in slice B (no source alternative; AUTO-5 and AUTO-9 are slices C and G).
- SOURCE_GAP nodes: def:time-pair#well-defined (S2-P6), lem:2.13#point-set-I, lem:2.13#exclude-inside, lem:2.13#exclude-crossing (S2-P2), def:2.14#boundary-arc-directed (S2-P1), lem:2.16#reduction, lem:2.16#TL-connected (S2-P3), lem:2.18#c-finite (S2-P5, E1), lem:2.19#Phi-image-in-product, lem:2.19#gluing, lem:2.19#inverse-membership (S2-P4 and S2 Lemma 2.19 audit), eq:2.27#almost-sure (no S-ID; unproved a.s. oscillation of the walk), def:fui-mullin-map#increasing-union, def:fui-mullin-map#topological-lemmas, def:fui-mullin-map#V-exhaustion (S2-P6), and the window rule def:time-pair#window-rule (S2-P6, AUTO-4/S2-F2 corrected reading).
- New ext: IDs: none. Slice B cites no external result by proof; [BG25, Lemma 3.15] is attribution only and excluded. The proof of eq:2.27 would use a standard fact (recurrence/oscillation of the simple random walk); I did not create an ext: node because the source cites none.
- Uncertainty list: (1) lem:2.18 and lem:2.18.restricted share one printed statement; I recorded the frozen corrected hypotheses/conclusion in lem:2.18 and the E1 repair in lem:2.18.restricted, and gave neither the printed false claim a node (per E1). (2) lem:2.18#c-finite is a SOURCE_GAP step that lem:2.18 and lem:2.19 consume; the source says Def 2.17 is well defined "by Lemma 2.18", so def:boltzC/def:boltzmannLaw carry no edge to it (to avoid a cycle since lem:2.18 mentions boltzC); the orchestrator should check that this consumer-side modeling matches the skill rule on source-characterized definitions. (3) def:geodesicCutMaps models Def 2.15 for an arbitrary geodesic, but the frozen Lean anchor cuts along the leftmost geodesic; I added a dep on def:leftmostGeodesic and noted it. lem:2.16 (stated for any geodesic) depends on this node. (4) The definitions of directed FUI Mullin map, boundary arcs, FUIST relation (x_k enumeration) and orientation E_{0,infinity} were merged into one node def:fui-mullin-map (R1: FUIST identification is definitional); inventory items for them all map to it. (5) The §2.7 claims from L1930-1939 are modeled as SOURCE_GAP steps (finite-to-infinite carrier change); whether the orchestrator wants the "topological lemmas hold for the infinite map" step split per lemma is open. (6) Lemma 2.19 sets (S_W, S_L, S_R) are a definition node def:2.19.sets; the Lean statement works on encoding walks (AUTO-1), noted in lem:2.19#Phi-well-defined. (7) Lemma 2.19 DEPS include lem:2.18 for C_{l,r} finite, a reading of L1594 plus (2.25), not an explicit citation in the proof. (8) KIND for the frozen theorem anchors is lemma (source kind) rather than theorem. (9) Slice-B anchors' SOURCE_* fields for lem:2.18 mention the printed conditions as hypotheses and the frozen corrected conclusion; reviewers should check against the anchor files.
- Confirmation: no Lean evidence was sought (only the statement text of the 7 owned anchor files was read, plus the anchor table for identity fields; no proof bodies, Internal/Infrastructure/plans, STATUS.md, axioms or build output). No anchor ABI was edited or inferred; FROZEN_* fields and CONTRACT_ID/VERSION for the 7 anchors were copied programmatically from graph/anchor-table.md. The only file written is graph/packets/slice-B.md (a generator script was kept in the session scratchpad). No commit, no Lean run, no subagents.
