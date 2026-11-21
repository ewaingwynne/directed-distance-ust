# Slice C packet: source/paper.txt L1962-L2273 (Section 3) and slice-C definition anchors

## Nodes

NODE: ext:dw15-cone
KIND: external
TITLE: Random walk in a cone: survival probability lower bound [DW15, Thm 1 and Example 2]
STATEMENT_SOURCE: external:DW15#thm1
PROOF_SOURCE: -
CONTRACT_ID: C.ext.dw15-cone
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: random walk with i.i.d. increments in a cone K (here the simple random walk on Z^2 in K=R_+^2), started at a point x in K^+ with V(x)>0 (harmonic function of [DW15, Thm 1])
SOURCE_QUANTIFIERS: for the walk, the cone, and x in K^+
SOURCE_CONCLUSION: P_x[walk stays in K up to time n] >= c(x)/n for n large (spec content: P[min L = min R = 0 up to n] >= c/n)
CONSTANT_SCOPE: c depends only on the walk, the cone and the starting point x
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Canonical ID from EXTRACTION_SPEC section 5; first cited in slice C (L2063, L2102-2103). Statement transcribed from the paper's use (footnote 4), not from [DW15].

NODE: ext:strong-markov-walk
KIND: external
TITLE: Strong Markov property of the simple random walk
STATEMENT_SOURCE: external:standard#strong-markov
PROOF_SOURCE: -
CONTRACT_ID: C.ext.strong-markov-walk
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: random walk Z with i.i.d. increments; tau a stopping time of its natural filtration with {tau<inf}
SOURCE_QUANTIFIERS: for every stopping time tau
SOURCE_CONCLUSION: conditionally on {tau<inf}, Z(tau+.)-Z(tau) is independent of F_tau and has the law of Z
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Canonical ID from EXTRACTION_SPEC section 5; first cited in slice C (Lemma 3.4, 'direct consequence of ... the strong Markov property of Z').

NODE: def:3.1
KIND: definition
TITLE: Critical edge of t_{0,inf} and boundary cut vertex of m_{0,inf}
STATEMENT_SOURCE: source/paper.txt#def:3.1@L1992-L1995
PROOF_SOURCE: -
CONTRACT_ID: C.def.3.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; lambda_n the n-th active edge of t_{0,inf} with red endpoint u_n and blue endpoint v_n (above Lemma 2.20); dL t_{0,inf} the infinite red boundary path, dR t_{0,inf} the infinite blue boundary path
SOURCE_QUANTIFIERS: for each n>=0
SOURCE_CONCLUSION: lambda_n is a critical edge of t_{0,inf} iff u_n in dL t_{0,inf} and v_n in dR t_{0,inf}; when lambda_n is critical, u_n is a boundary cut vertex of m_{0,inf}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:fui-mullin-triangulation, def:fui-mullin-triangulation#properties, def:fui-mullin-map
ROUTES: -
ROUTE_FOR: -
EDGE: def:fui-mullin-triangulation | source/paper.txt#def:3.1@L1992-L1993 | the active edge lambda_n of t_{0,inf} and its endpoints u_n, v_n
EDGE: def:fui-mullin-triangulation#properties | source/paper.txt#def:3.1@L1990-L1992 | the infinite red path dL t_{0,inf} and infinite blue path dR t_{0,inf} forming the boundary of t_{0,inf}
EDGE: def:fui-mullin-map | source/paper.txt#def:3.1@L1994-L1995 | vertices of m_{0,inf} are the red vertices of t_{0,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Inventory 'L1996 intrinsic definition' remark (proof omitted) is not used by any consumer and is EXCLUDED.

NODE: lem:3.2#edge-structure
KIND: step
TITLE: Edge structure of t_{0,inf} and m_{0,n}: colors do not cross; black edges cross exactly one blue edge; edge set of m_{0,n}
STATEMENT_SOURCE: source/paper.txt#lem:3.2#proof@L2008-L2013
PROOF_SOURCE: source/paper.txt#lem:3.2#proof@L2008-L2013
CONTRACT_ID: C.lem.3.2.edge-structure
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; n>=0
SOURCE_QUANTIFIERS: a.s., for all n>=0
SOURCE_CONCLUSION: red, blue and green edges of t_{0,inf} do not cross each other; each black edge of m_{0,inf} crosses exactly one blue edge of t_{0,inf} and no red or green edge; edge set of m_{0,n} = all red edges of t_{0,n} + all black edges of m_{0,inf} crossing a blue edge of t_{0,n} minus dt_{0,n} + some half edges
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:fui-mullin-map, def:fui-mullin-triangulation#properties, def:fui-mullin-map#increasing-union, def:mullinMap
ROUTES: -
ROUTE_FOR: -
EDGE: def:fui-mullin-map | source/paper.txt#lem:3.2#proof@L2008-L2010 | definition of black edges/half edges of m_{0,inf} from blue triangles
EDGE: def:fui-mullin-triangulation#properties | source/paper.txt#lem:3.2#proof@L2008-L2009 | planar embedding of t_{0,inf}: red, blue, green edges form non-crossing families
EDGE: def:fui-mullin-map#increasing-union | source/paper.txt#lem:3.2#proof@L2010-L2013 | m_{0,n} sits inside m_{0,inf}; its edges are identified by the crossing rule
EDGE: def:mullinMap | source/paper.txt#lem:3.2#proof@L2010-L2013 | Def 2.4: black edges of the finite map m_{0,n} built from blue triangles of t_{0,n}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source states these as 'recall' facts without proof (they follow from Defs 2.4 and 2.1 and the FUI construction). S3-T3: black edges crossing blue edges of dR t_{0,n} subset dt_{0,inf} are half edges and are not edges of m_{0,inf}; 'path' means undirected path, no half edges.

NODE: lem:3.2#boundary-decomposition
KIND: step
TITLE: For critical lambda_n (n>=1), dt_{0,n} is lambda_0, dL t_{0,n} in dL t_{0,inf}, lambda_n, dR t_{0,n} in dR t_{0,inf}
STATEMENT_SOURCE: source/paper.txt#lem:3.2#proof@L2014-L2017
PROOF_SOURCE: source/paper.txt#lem:3.2#proof@L2014-L2017
CONTRACT_ID: C.lem.3.2.boundary-decomposition
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; n in Z+; lambda_n critical (Def 3.1)
SOURCE_QUANTIFIERS: a.s., for all n in Z+ with lambda_n critical
SOURCE_CONCLUSION: dt_{0,n} consists of four parts: the green starting edge lambda_0 (part of dt_{0,inf}), dL t_{0,n} contained in dL t_{0,inf}, the green active edge lambda_n, and dR t_{0,n} contained in dR t_{0,inf}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.1, def:fui-mullin-triangulation#properties
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.1 | source/paper.txt#lem:3.2#proof@L2014-L2015 | criticality: u_n in dL t_{0,inf}, v_n in dR t_{0,inf}
EDGE: def:fui-mullin-triangulation#properties | source/paper.txt#lem:3.2#proof@L2015-L2017 | dL t_{0,n}, dR t_{0,n} are initial segments of the boundary paths of t_{0,inf} (increasing union)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Case n=0 of Lemma 3.2 is trivial (m_{0,0} has the single vertex u_0=x_0) and is not a node. S3: dt_{0,n} is a closed Jordan curve.

NODE: lem:3.2#exit-through-u_n
KIND: step
TITLE: Planar separation: every path from m_{0,n} to the outside must exit at u_n
STATEMENT_SOURCE: source/paper.txt#lem:3.2#proof@L2017-L2021
PROOF_SOURCE: source/paper.txt#lem:3.2#proof@L2017-L2021
CONTRACT_ID: C.lem.3.2.exit-through-u_n
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; n in Z+; lambda_n critical; u a vertex of m_{0,n}; u' a vertex of m_{0,inf} not in m_{0,n}
SOURCE_QUANTIFIERS: a.s., for all such n, u, u'
SOURCE_CONCLUSION: u lies in the closure of the bounded component of C minus dt_{0,n} and u' in the unbounded one; every path (no half edges) from u to u' must leave m_{0,n} and cannot cross dt_{0,inf} or the interior of a green edge, so it passes through u_n
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.2#edge-structure, lem:3.2#boundary-decomposition, def:fui-mullin-map#increasing-union
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.2#edge-structure | source/paper.txt#lem:3.2#proof@L2017-L2021 | paths in m_{0,inf} cross dt_{0,n} only through red edges at the vertex u_n; black edges cross only blue edges
EDGE: lem:3.2#boundary-decomposition | source/paper.txt#lem:3.2#proof@L2017-L2021 | dt_{0,n} is the closed curve whose crossings are excluded except at u_n
EDGE: def:fui-mullin-map#increasing-union | source/paper.txt#lem:3.2#proof@L2017-L2018 | m_{0,n} is embedded in m_{0,inf}: vertices of m_{0,n} lie in the closed bounded component of C minus dt_{0,n}, vertices of m_{0,inf} outside m_{0,n} in the unbounded one
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Planar-topology step (Jordan curve), asserted in two sentences; S3 verified it numerically (328 cut times) and found it TRUE, no P-item.

NODE: lem:3.2
KIND: lemma
TITLE: Boundary cut vertices separate m_{0,n} from the rest of m_{0,inf}
STATEMENT_SOURCE: source/paper.txt#lem:3.2@L2005-L2007
PROOF_SOURCE: source/paper.txt#lem:3.2#proof@L2008-L2021
CONTRACT_ID: C.lem.3.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; paths in m_{0,inf} use no half edges
SOURCE_QUANTIFIERS: a.s.: for all n>=0 with lambda_n a critical edge of t_{0,inf}; for every vertex u of m_{0,n} and every vertex u' of m_{0,inf} not in m_{0,n}
SOURCE_CONCLUSION: every path in m_{0,inf} from u to u' goes through u_n
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.1, lem:3.2#exit-through-u_n, def:fui-mullin-map
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.1 | source/paper.txt#lem:3.2@L2005-L2006 | critical edge hypothesis
EDGE: lem:3.2#exit-through-u_n | source/paper.txt#lem:3.2#proof@L2021-L2021 | the conclusion for n>=1
EDGE: def:fui-mullin-map | source/paper.txt#lem:3.2@L2005-L2007 | the map m_{0,inf}, m_{0,n} and their vertex sets
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used in Thm 1.5, Cors 3.8-3.10, Lemma 3.11 and later slices (Lemma 4.2/4.5, Prop 4.4, Thm 6.x).

NODE: eq:3.1
KIND: display
TITLE: Critical edge criterion (3.1): lambda_n critical iff L(n)=min L and R(n)=min R
STATEMENT_SOURCE: source/paper.txt#eq:3.1@L2024-L2030
PROOF_SOURCE: -
CONTRACT_ID: C.eq.3.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; n>=1
SOURCE_QUANTIFIERS: a.s., for all n>=1
SOURCE_CONCLUSION: lambda_n is a critical edge of t_{0,inf} iff L(n)=min_{0<=j<=n} L(j) and R(n)=min_{0<=j<=n} R(j)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.1, lem:2.20
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.1 | source/paper.txt#eq:3.1@L2024-L2026 | criticality of lambda_n
EDGE: lem:2.20 | source/paper.txt#eq:3.1@L2024-L2026 | (2.28),(2.29): u_n=x_{-k} iff L(n)=min L=-k; v_n=y_k iff R(n)=min R=-k; the boundary vertices of t_{0,inf} are the x_{-k} resp. y_k
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: 'It follows from Lemma 2.20' (L2024). One-line derivation, kept as a display node so that Def 3.3 and slice D/E/F can cite eq:3.1. Does not use Def 3.3 (defined afterwards).

NODE: def:simultaneousRunningMinTimes
KIND: definition
TITLE: Set S of simultaneous running minimum times of Z
STATEMENT_SOURCE: source/paper.txt#def:3.3@L2031-L2036
PROOF_SOURCE: -
CONTRACT_ID: paper.simultaneousRunningMinTimes
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z=(L,R) a walk on Z^2 (one-sided, Section 3 setting)
SOURCE_QUANTIFIERS: for n in Z+ (n>=1)
SOURCE_CONCLUSION: n is a simultaneous running minimum time of Z iff L(n)=min_{0<=j<=n} L(j) and R(n)=min_{0<=j<=n} R(j) (3.2); S is the set of such n
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Walk/SimultaneousRunningMinTimes.lean
FROZEN_DECL: DirectedUST.simultaneousRunningMinTimes
FROZEN_ANCHOR_ID: def.simultaneousRunningMinTimes.v1
FROZEN_ABI_SHA256: a6a29c02054c20fb4574257dd5ab0e4a04b5b46299c0218111d22d545cf190a1
DEPS: def:Step
ROUTES: -
ROUTE_FOR: -
EDGE: def:Step | source/paper.txt#def:3.3@L2031-L2034 | Z is the walk with increments in Step; coordinates L, R
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Definition anchor. Display (3.2) mapped here. Z+ = positive integers, so 0 is not in S (S3-Q1); T_0:=0 is a convention (node def:3.3#T-k). The statement of the definition is L2031-L2036 (condition (3.2) and the sentence defining S and #S); the anchor table lists L2036-L2050, which also covers Lemma 3.4, and is not a source locator for this node.

NODE: def:3.3#T-k
KIND: definition
TITLE: The k-th simultaneous running minimum time T_k (T_0=0, T_k=infinity for k>#S)
STATEMENT_SOURCE: source/paper.txt#def:3.3@L2035-L2038
PROOF_SOURCE: -
CONTRACT_ID: C.def.3.3.T-k
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: S as in Definition 3.3
SOURCE_QUANTIFIERS: for k>=0
SOURCE_CONCLUSION: T_0=0; for 1<=k<=#S, T_k is the k-th smallest element of S; for k>#S, T_k=infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:simultaneousRunningMinTimes
ROUTES: -
ROUTE_FOR: -
EDGE: def:simultaneousRunningMinTimes | source/paper.txt#def:3.3@L2035-L2038 | the set S and its cardinality #S
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Ordinary definition node (the anchor def:simultaneousRunningMinTimes carries only S).

NODE: lem:3.4#stopping-time
KIND: step
TITLE: T_k is a stopping time for Z
STATEMENT_SOURCE: source/paper.txt#lem:3.4@L2039-L2041
PROOF_SOURCE: source/paper.txt#lem:3.4@L2039-L2041
CONTRACT_ID: C.lem.3.4.stopping-time
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z as in Section 3; k>=0
SOURCE_QUANTIFIERS: for all k>=0
SOURCE_CONCLUSION: for every n, the event {T_k=n} is determined by Z|[0,n] (so T_k is a stopping time of the natural filtration of Z)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.3#T-k
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.3#T-k | source/paper.txt#lem:3.4@L2039-L2041 | T_k is the k-th element of S; membership of n in S depends only on Z on [0,n]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Part 1 of Lemma 3.4, 'direct consequence of Definition 3.3'.

NODE: lem:3.4#strong-markov-excursions
KIND: step
TITLE: Strong Markov decomposition at T_k: T_{k+1}-T_k has the law of T_1 and the excursions are conditionally i.i.d.
STATEMENT_SOURCE: source/paper.txt#lem:3.4@L2041-L2047
PROOF_SOURCE: source/paper.txt#lem:3.4@L2039-L2041
CONTRACT_ID: C.lem.3.4.strong-markov-excursions
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z as in Section 3; k in Z+; conditioning on {T_k<inf}
SOURCE_QUANTIFIERS: for all k in Z+
SOURCE_CONCLUSION: given {T_k<inf}, T_{k+1}-T_k has the law of T_1 and the excursions Z(.+T_{j-1})-Z(T_{j-1}) restricted to [0,T_j-T_{j-1}], j=1..k, are conditionally i.i.d. (3.3)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.4#stopping-time, lem:3.4#shift-invariance, ext:strong-markov-walk, def:Step, def:walkLaw, def:3.3#T-k
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.4#stopping-time | source/paper.txt#lem:3.4@L2039-L2040 | T_j are stopping times, so the strong Markov property applies
EDGE: ext:strong-markov-walk | source/paper.txt#lem:3.4@L2039-L2040 | 'direct consequence of ... the strong Markov property of Z'
EDGE: def:Step | source/paper.txt#lem:3.4@L2041-L2047 | Z has i.i.d. steps
EDGE: def:walkLaw | source/paper.txt#lem:3.4@L2041-L2047 | Z has the law of the one-sided simple random walk
EDGE: def:3.3#T-k | source/paper.txt#lem:3.4@L2041-L2047 | excursion lengths T_j-T_{j-1}
EDGE: lem:3.4#shift-invariance | source/paper.txt#lem:3.4@L2041-L2047 | T_{k+1}-T_k is the first simultaneous running minimum time of the shifted walk Z(.+T_k)-Z(T_k), so it is a function of the shifted walk alone and has the law of T_1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Probabilistic decomposition (iterated strong Markov plus the observation that T_{k+1}-T_k is the first simultaneous running minimum time of the shifted walk Z(.+T_k)-Z(T_k), which is a function of the shifted walk alone; also uses that simultaneous running minimum times of Z after T_k are those of the shifted walk because both coordinates have reached a running minimum at T_k). Not expanded in the source.

NODE: lem:3.4
KIND: lemma
TITLE: Stopping times T_k and i.i.d. excursions between simultaneous running minimum times
STATEMENT_SOURCE: source/paper.txt#lem:3.4@L2041-L2047
PROOF_SOURCE: source/paper.txt#lem:3.4@L2041-L2047
CONTRACT_ID: C.lem.3.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z as in Section 3
SOURCE_QUANTIFIERS: for all k>=0 (resp. k in Z+ for the conditional statements)
SOURCE_CONCLUSION: T_k is a stopping time for Z; conditioning on {T_k<inf}, T_{k+1}-T_k has the law of T_1 and the excursions (3.3) are conditionally i.i.d.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.4#stopping-time, lem:3.4#strong-markov-excursions
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.4#stopping-time | source/paper.txt#lem:3.4@L2041-L2042 | first assertion
EDGE: lem:3.4#strong-markov-excursions | source/paper.txt#lem:3.4@L2042-L2047 | second assertion and (3.3)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display (3.3) mapped here. Used in Prop 3.5 and Lemma 4.7 (slice D).

NODE: prop:3.5#reversal
KIND: step
TITLE: P[n in S] = P[min L = min R = 0 on [0,n]] by time reversal and symmetry (3.4)
STATEMENT_SOURCE: source/paper.txt#prop:3.5#proof@L2057-L2062
PROOF_SOURCE: source/paper.txt#prop:3.5#proof@L2057-L2062
CONTRACT_ID: C.prop.3.5.reversal
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z the one-sided simple random walk started at the origin; n in Z+
SOURCE_QUANTIFIERS: for all n in Z+
SOURCE_CONCLUSION: P[n in S] = P[L(n)=min_{0<=j<=n} L(j), R(n)=min_{0<=j<=n} R(j)] = P[min_{0<=j<=n} L(j) = min_{0<=j<=n} R(j) = 0]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:simultaneousRunningMinTimes, def:walkLaw, def:Step
ROUTES: -
ROUTE_FOR: -
EDGE: def:simultaneousRunningMinTimes | source/paper.txt#prop:3.5#proof@L2058-L2060 | n in S is the event L(n)=min L, R(n)=min R
EDGE: def:walkLaw | source/paper.txt#prop:3.5#proof@L2058-L2060 | reversibility and symmetry of Z: (Z(n-j)-Z(n))_{0<=j<=n} has the law of Z on [0,n]
EDGE: def:Step | source/paper.txt#prop:3.5#proof@L2058-L2060 | increments are i.i.d. symmetric on the four unit vectors
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display (3.4) mapped here. Carrier change: event on Z|[0,n] reversed to a cone-survival event. Common to both routes.

NODE: prop:3.5#expectation-diverges
KIND: step
TITLE: If P[n in S] >= c/(n+a) for all n>=1 then E[#S]=infinity (3.5)
STATEMENT_SOURCE: source/paper.txt#prop:3.5#proof@L2064-L2069
PROOF_SOURCE: source/paper.txt#prop:3.5#proof@L2064-L2069
CONTRACT_ID: C.prop.3.5.expectation-diverges
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: c>0, a>=0 constants; hypothesis P[n in S] >= c/(n+a) for all n in Z+ (discharged by the routes)
SOURCE_QUANTIFIERS: for all such constants
SOURCE_CONCLUSION: E[#S] = sum_{n>=1} P[n in S] >= sum_{n>=1} c/(n+a) = infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:simultaneousRunningMinTimes
ROUTES: -
ROUTE_FOR: -
EDGE: def:simultaneousRunningMinTimes | source/paper.txt#prop:3.5#proof@L2064-L2069 | #S=sum_n 1[n in S]; Tonelli and divergence of the harmonic series
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display (3.5) mapped here. The hypothesis is a local premise of this conditional step and is discharged in prop:3.5#route-dw15 (a=0) and prop:3.5#route-ballot (a=2).

NODE: prop:3.5#renewal
KIND: step
TITLE: Geometric count: E[#S]=infinity forces P[T_1=inf]=0, hence all T_k finite and #S=infinity
STATEMENT_SOURCE: source/paper.txt#prop:3.5#proof@L2070-L2075
PROOF_SOURCE: source/paper.txt#prop:3.5#proof@L2070-L2075
CONTRACT_ID: C.prop.3.5.renewal
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z as in Section 3; hypothesis E[#S]=infinity (discharged by the routes)
SOURCE_QUANTIFIERS: a.s. / in expectation
SOURCE_CONCLUSION: if P[T_1=inf]>0 then #S is geometric with success probability P[T_1=inf] and has finite expectation; so E[#S]=infinity implies P[T_1=inf]=0, and by Lemma 3.4 all T_k are finite a.s., i.e. #S=infinity a.s.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.4, def:3.3#T-k
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.4 | source/paper.txt#prop:3.5#proof@L2070-L2075 | i.i.d. renewal structure: #S counts finite T_k, number of successes before the first failure is geometric
EDGE: def:3.3#T-k | source/paper.txt#prop:3.5#proof@L2070-L2075 | T_k finite iff #S>=k
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Unlabeled substantive claim (inventory inv:L2070:geometric-count). Carrier/probabilistic decomposition step.

NODE: prop:3.5#dw15-bound
KIND: step
TITLE: Cone-survival lower bound P[min L = min R = 0 on [0,n]] >= c/n via [DW15] (footnote 4)
STATEMENT_SOURCE: source/paper.txt#prop:3.5#proof@L2063-L2064
PROOF_SOURCE: source/paper.txt#prop:3.5#fn4@L2100-L2104
CONTRACT_ID: C.prop.3.5.dw15-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z the one-sided simple random walk; K=R_+^2; n in Z+
SOURCE_QUANTIFIERS: exists c>0 for all n in Z+
SOURCE_CONCLUSION: P[min_{0<=j<=n} L(j) = min_{0<=j<=n} R(j) = 0] >= c/n; footnote: with probability 1/16 the first steps are (1,0),(0,1), after which the walk Z(j)-Z(2), j>=2, is a walk in K started at x=(1,1) in K^+ with V(x)>0, to which [DW15, Thm 1 and Example 2] applies
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:dw15-cone, def:walkLaw, def:Step
ROUTES: -
ROUTE_FOR: -
EDGE: ext:dw15-cone | source/paper.txt#prop:3.5#fn4@L2100-L2104 | cited for the cone survival probability from x=(1,1) in K^+ (V(x)>0 by the statement of [DW15, Thm 1])
EDGE: def:walkLaw | source/paper.txt#prop:3.5#fn4@L2100-L2102 | probability 1/16 for the first two steps; Markov property of the walk at time 2
EDGE: def:Step | source/paper.txt#prop:3.5#fn4@L2100-L2102 | steps (1,0) and (0,1)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-T1 (DW15's asymptotic holds for n>=n_0; 'for every n' needs c decreased for the finitely many n<n_0 using positivity; DW15's hypotheses for the periodic lattice walk are not checked in the paper). Read as corrected. Inventory items cite L2063, L2102, L2103 and the footnote map here.

NODE: prop:3.5#horizontal-decoupling
KIND: step
TITLE: AUTO-5: given the horizontal-step times, L and R are independent simple walks; P[n in S]=E[p(K)p(n-K)]
STATEMENT_SOURCE: ERRATA.md#AUTO-5@L53-L55
PROOF_SOURCE: review/source-audit/S3.md#prop-3.5-rederived@L84-L84
CONTRACT_ID: C.prop.3.5.horizontal-decoupling
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z the one-sided simple random walk; n in Z+; p(k)=P[simple random walk of k steps stays >= 0]
SOURCE_QUANTIFIERS: for all n in Z+
SOURCE_CONCLUSION: conditionally on the set H of times of horizontal steps, with K=#H ~ Bin(n,1/2), L and R are independent simple random walks of K and n-K steps; the minimum over [0,n] of L equals that over its K steps; hence P[n in S] = E[p(K) p(n-K)]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:3.5#reversal, def:Step, def:walkLaw
ROUTES: -
ROUTE_FOR: -
EDGE: prop:3.5#reversal | source/paper.txt#prop:3.5#proof@L2058-L2062 | start from P[min L = min R = 0 on [0,n]]
EDGE: def:Step | source/paper.txt#prop:3.5#proof@L2058-L2062 | each step is horizontal or vertical with probability 1/2 independently, direction +-1 independent
EDGE: def:walkLaw | source/paper.txt#prop:3.5#proof@L2058-L2062 | law of the walk
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Not in the source: adopted re-route AUTO-5 (ballot-bound proof replacing [DW15]); statement of Prop 3.5 unchanged.

NODE: prop:3.5#ballot-bound
KIND: step
TITLE: Central-binomial inequality: p(k) >= 1/sqrt(2(k+1))
STATEMENT_SOURCE: ERRATA.md#AUTO-5@L53-L55
PROOF_SOURCE: review/source-audit/S3.md#prop-3.5-rederived@L84-L84
CONTRACT_ID: C.prop.3.5.ballot-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k>=0; p(k)=P[simple random walk of k steps stays >= 0] (closed form from prop:3.5#ballot-formula)
SOURCE_QUANTIFIERS: for all k>=0
SOURCE_CONCLUSION: p(k) >= 1/sqrt(2(k+1))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:3.5#ballot-formula
ROUTES: -
ROUTE_FOR: -
EDGE: prop:3.5#ballot-formula | ERRATA.md#AUTO-5@L53-L55 | closed form of p(k) used in the inequality
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Not in the source: AUTO-5. Elementary inequality on central binomial coefficients (S3 checked k<=10^4). With p(2j-1)=p(2j)=C(2j,j)4^{-j} it reduces to C(2n,n)4^{-n} >= 1/sqrt(4n) for n>=1 (k=2n-1 and k=2n: 2(k+1)=4n resp. 4n+2) and p(0)=1; note the printed S3 line 'p(2j)=p(2j+1)' is mis-indexed. No external input.

NODE: prop:3.5#amgm-bound
KIND: step
TITLE: P[n in S] >= 1/(n+2) for all n, deterministically in K (AM-GM)
STATEMENT_SOURCE: ERRATA.md#AUTO-5@L53-L55
PROOF_SOURCE: review/source-audit/S3.md#prop-3.5-rederived@L84-L84
CONTRACT_ID: C.prop.3.5.amgm-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n>=0; K in {0..n}
SOURCE_QUANTIFIERS: for all n>=0 and all K
SOURCE_CONCLUSION: p(K)p(n-K) >= (1/2)((K+1)(n-K+1))^{-1/2} >= 1/(n+2); hence P[n in S] >= 1/(n+2)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:3.5#horizontal-decoupling, prop:3.5#ballot-bound
ROUTES: -
ROUTE_FOR: -
EDGE: prop:3.5#horizontal-decoupling | source/paper.txt#prop:3.5#proof@L2064-L2066 | P[n in S]=E[p(K)p(n-K)]
EDGE: prop:3.5#ballot-bound | source/paper.txt#prop:3.5#proof@L2064-L2066 | lower bound on each factor p(K), p(n-K)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Not in the source: AUTO-5. Nontrivial estimate (AM-GM on (K+1)(n-K+1) <= ((n+2)/2)^2).

NODE: prop:3.5#route-dw15
KIND: route
TITLE: Route 1 (source): P[n in S] >= c/n by [DW15] then divergence and renewal
STATEMENT_SOURCE: source/paper.txt#prop:3.5#proof@L2057-L2075
PROOF_SOURCE: source/paper.txt#prop:3.5#proof@L2057-L2075
CONTRACT_ID: C.prop.3.5.route-dw15
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z the one-sided simple random walk
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: almost surely #S=infinity (via P[n in S] >= c/n)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:3.5#reversal, prop:3.5#dw15-bound, prop:3.5#expectation-diverges, prop:3.5#renewal
ROUTES: -
ROUTE_FOR: prop:3.5
EDGE: prop:3.5#reversal | source/paper.txt#prop:3.5#proof@L2058-L2062 | (3.4)
EDGE: prop:3.5#dw15-bound | source/paper.txt#prop:3.5#proof@L2063-L2064 | c/n lower bound on the last term of (3.4)
EDGE: prop:3.5#expectation-diverges | source/paper.txt#prop:3.5#proof@L2064-L2069 | (3.5) with a=0
EDGE: prop:3.5#renewal | source/paper.txt#prop:3.5#proof@L2070-L2075 | E[#S]=infinity implies #S=infinity a.s.
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Route as printed.

NODE: prop:3.5#route-ballot
KIND: route
TITLE: Route 2 (AUTO-5): P[n in S] >= 1/(n+2) by the ballot bound, then divergence and renewal
STATEMENT_SOURCE: ERRATA.md#AUTO-5@L53-L55
PROOF_SOURCE: review/source-audit/S3.md#prop-3.5-rederived@L84-L84
CONTRACT_ID: C.prop.3.5.route-ballot
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z the one-sided simple random walk
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: almost surely #S=infinity (via P[n in S] >= 1/(n+2))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:3.5#amgm-bound, prop:3.5#expectation-diverges, prop:3.5#renewal
ROUTES: -
ROUTE_FOR: prop:3.5
EDGE: prop:3.5#amgm-bound | source/paper.txt#prop:3.5#proof@L2064-L2066 | replaces the [DW15] lower bound
EDGE: prop:3.5#expectation-diverges | source/paper.txt#prop:3.5#proof@L2064-L2069 | (3.5) with a=2
EDGE: prop:3.5#renewal | source/paper.txt#prop:3.5#proof@L2070-L2075 | same renewal argument as in the source
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Adopted re-route AUTO-5; avoids ext:dw15-cone entirely. Alternative to prop:3.5#route-dw15.

NODE: prop:3.5
KIND: proposition
TITLE: Almost surely there are infinitely many simultaneous running minimum times
STATEMENT_SOURCE: source/paper.txt#prop:3.5@L2053-L2056
PROOF_SOURCE: source/paper.txt#prop:3.5#proof@L2057-L2075
CONTRACT_ID: paper.prop_3_5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z=(L,R) the one-sided infinite simple random walk on Z^2 started at the origin
SOURCE_QUANTIFIERS: almost surely
SOURCE_CONCLUSION: #S=infinity and all T_k, k>=0, are finite (in particular infinitely many boundary cut vertices in m_{0,inf}; the cut-vertex consequence is node prop:3.5#cut-vertices)
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Anchors/Prop_3_5.lean
FROZEN_DECL: DirectedUST.prop_3_5
FROZEN_ANCHOR_ID: thm.prop_3_5.v1
FROZEN_ABI_SHA256: cb78ddbfa7178ea064f6546bc00a85f444fa4bdacb94d2c86c773970b6408935
DEPS: def:simultaneousRunningMinTimes, def:walkLaw
ROUTES: prop:3.5#route-dw15, prop:3.5#route-ballot
ROUTE_FOR: -
EDGE: def:simultaneousRunningMinTimes | source/paper.txt#prop:3.5@L2053-L2055 | the set S
EDGE: def:walkLaw | source/paper.txt#prop:3.5@L2053-L2055 | the one-sided simple random walk law
EDGE: prop:3.5#route-dw15 | source/paper.txt#prop:3.5#proof@L2057-L2075 | source route via [DW15, Thm 1 and Example 2]
EDGE: prop:3.5#route-ballot | ERRATA.md#AUTO-5@L53-L55 | AUTO-5 route via the ballot bound
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Root. Frozen statement is only the first claim (#S infinite); the 'in particular' cut-vertex claim is a separate node (prop:3.5#cut-vertices) that consumers cite. Two routes: the printed [DW15] route and the AUTO-5 ballot-bound route (one suffices).

NODE: prop:3.5#cut-vertices
KIND: step
TITLE: The vertices u_{T_m}, m>=0, are boundary cut vertices of m_{0,inf}; infinitely many
STATEMENT_SOURCE: source/paper.txt#prop:3.5@L2054-L2055
PROOF_SOURCE: source/paper.txt#prop:3.5#proof@L2074-L2075
CONTRACT_ID: C.prop.3.5.cut-vertices
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; T_m as in Definition 3.3
SOURCE_QUANTIFIERS: a.s., for all m>=0
SOURCE_CONCLUSION: u_{T_m} is a boundary cut vertex of m_{0,inf} (lambda_{T_m} critical), and these are infinitely many; T_m strictly increasing so T_m -> infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:3.5, eq:3.1, def:3.1, def:3.3#T-k, lem:2.20
ROUTES: -
ROUTE_FOR: -
EDGE: prop:3.5 | source/paper.txt#prop:3.5#proof@L2074-L2075 | all T_k finite a.s.
EDGE: eq:3.1 | source/paper.txt#prop:3.5#proof@L2074-L2075 | n in S iff lambda_n critical (Def 3.1 + Def 3.3 + (3.1))
EDGE: def:3.1 | source/paper.txt#prop:3.5#proof@L2074-L2075 | boundary cut vertex u_n for critical lambda_n
EDGE: def:3.3#T-k | source/paper.txt#prop:3.5#proof@L2074-L2075 | T_m is the m-th element of S
EDGE: lem:2.20 | source/paper.txt#prop:3.5#proof@L2074-L2075 | 'the second claim then follows from Lemma 2.20'
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: 'In particular' sentence of the statement and the last line of the proof. Cited in the proofs of Thm 1.5, Cors 3.8-3.10, Lemma 3.11 and in slices D, E, F ('Lemma 2.20, Definition 3.1 and Proposition 3.5 imply ...').

NODE: sec3#m1-witness
KIND: step
TITLE: Choice of m_1(k): x_k (finitely many k) are vertices of m_{0,T_m} for m large
STATEMENT_SOURCE: source/paper.txt#thm:1.5#proof@L2097-L2099
PROOF_SOURCE: source/paper.txt#thm:1.5#proof@L2097-L2099
CONTRACT_ID: C.sec3.m1-witness
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; times T_m as in Definition 3.3
SOURCE_QUANTIFIERS: a.s., for every k in Z
SOURCE_CONCLUSION: there is m_1(k) in Z+ such that x_0 and x_k are both vertices of t_{0,T_m} and of m_{0,T_m} for all m>=m_1(k); for two indices m_2(k,k')=m_1(k) v m_1(k') works for x_0, x_k and x_{k'}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:3.5#cut-vertices, def:fui-mullin-map#increasing-union, def:fui-mullin-map#V-exhaustion, def:xVertex
ROUTES: -
ROUTE_FOR: -
EDGE: prop:3.5#cut-vertices | source/paper.txt#thm:1.5#proof@L2096-L2097 | T_m finite and T_m -> infinity
EDGE: def:fui-mullin-map#increasing-union | source/paper.txt#thm:1.5#proof@L2096-L2098 | t_{0,inf} is the union of t_{0,n}, so each vertex lies in some t_{0,n}
EDGE: def:fui-mullin-map#V-exhaustion | source/paper.txt#thm:1.5#proof@L2096-L2099 | x_k lies in m_{0,n} iff x_k in V(m_{0,n}); V(m_{0,n}) increase to {x_k}
EDGE: def:xVertex | source/paper.txt#thm:1.5#proof@L2096-L2099 | the vertices x_k, k in Z
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Witness/parameter choice shared by the proof of Thm 1.5 (L2096-2099, L2117-2119), Cors 3.8 and 3.10, and Lemma 3.11 (L2250-2253). Monotonicity in m comes from the T_m being increasing.

NODE: sec3#branch-through-cut
KIND: step
TITLE: Infinite tree branch from x_k to infinity is a directed path through u_{T_m}; finite directed path from x_k to u_{T_m}
STATEMENT_SOURCE: source/paper.txt#thm:1.5#proof@L2098-L2110
PROOF_SOURCE: source/paper.txt#thm:1.5#proof@L2098-L2110
CONTRACT_ID: C.sec3.branch-through-cut
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; k in Z; m>=m_1(k)
SOURCE_QUANTIFIERS: a.s., for all k in Z, m>=m_1(k)
SOURCE_CONCLUSION: for x in {x_0,x_k}: the infinite branch in T_{0,inf} from x to infinity is an infinite directed path in (m_{0,inf},E_{0,inf}) and goes through u_{T_m}; hence there are finite directed paths from x_0 and from x_k to u_{T_m}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.2, prop:3.5#cut-vertices, sec3#m1-witness, def:FutureVertex, def:fui-mullin-map
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.2 | source/paper.txt#thm:1.5#proof@L2098-L2108 | the infinite branch starts at a vertex of the finite map m_{0,T_m} and ends outside it, so it passes through the cut vertex u_{T_m}
EDGE: sec3#m1-witness | source/paper.txt#thm:1.5#proof@L2097-L2099 | x_0 and x_k vertices of m_{0,T_m} for m>=m_1(k)
EDGE: def:FutureVertex | source/paper.txt#thm:1.5#proof@L2099-L2108 | orientation of the FUIST map: tree branches are directed paths (the left branch is singly oriented along its direction, other tree edges doubly oriented)
EDGE: def:fui-mullin-map | source/paper.txt#thm:1.5#proof@L2099-L2108 | T_{0,inf} is an infinite connected spanning tree; infinite branches
EDGE: prop:3.5#cut-vertices | source/paper.txt#thm:1.5#proof@L2095-L2099 | lambda_{T_m} is critical (u_{T_m} boundary cut vertex), the premise of Lemma 3.2 at n=T_m
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Shared by Thm 1.5 (x_0 and x_k), Cor 3.8 (L2166-2175) and Lemma 3.11. Implicit: the infinite branch from x_k is infinite so leaves the finite map; S3-P2(a),(c) record the implicit reachability steps.

NODE: thm:1.5#reduction
KIND: step
TITLE: Reduction from M_{0,inf} to m_{0,inf}: deleting half edges does not change the orientation; uniqueness from X(0)=0
STATEMENT_SOURCE: source/paper.txt#thm:1.5#proof@L2087-L2093
PROOF_SOURCE: source/paper.txt#thm:1.5#proof@L2087-L2093
CONTRACT_ID: C.thm.1.5.reduction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; Theorem 1.5 statement for the FUIST map (M_{0,inf},lambda_0,T_{0,inf},E_{0,inf})
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: deleting all half edges in m_{0,inf} gives M_{0,inf}, with the same orientation E_{0,inf}; it suffices to prove Theorem 1.5 with m_{0,inf} in place of M_{0,inf} (paths use no half edges)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:fui-mullin-map, def:FutureVertex
ROUTES: -
ROUTE_FOR: -
EDGE: def:fui-mullin-map | source/paper.txt#thm:1.5#proof@L2087-L2090 | directed FUI Mullin map and its orientation
EDGE: def:FutureVertex | source/paper.txt#thm:1.5#proof@L2087-L2090 | FUIST map = FUI Mullin map with half edges deleted (R1)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier change m_{0,inf} <-> M_{0,inf}. Under R1 this identification is definitional (walk-built FUIST map).

NODE: thm:1.5#define-X
KIND: step
TITLE: Definition of X(k) by (3.6) via the cut vertex u_{T_{m_1(k)}}
STATEMENT_SOURCE: source/paper.txt#thm:1.5#proof@L2110-L2112
PROOF_SOURCE: source/paper.txt#thm:1.5#proof@L2110-L2113
CONTRACT_ID: C.thm.1.5.define-X
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; k in Z; m_1(k) as in sec3#m1-witness
SOURCE_QUANTIFIERS: a.s., for every k in Z
SOURCE_CONCLUSION: X(k) = SDP_{m_{0,inf}}(x_k, u_{T_{m_1(k)}}) - SDP_{m_{0,inf}}(x_0, u_{T_{m_1(k)}}) (3.6) is well defined (both SDP are finite), with X(0)=0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec3#branch-through-cut, sec3#m1-witness, def:sdpE
ROUTES: -
ROUTE_FOR: -
EDGE: sec3#branch-through-cut | source/paper.txt#thm:1.5#proof@L2108-L2110 | finite directed paths from x_0 and x_k to u_{T_{m_1(k)}}, so the shortest directed paths are finite
EDGE: sec3#m1-witness | source/paper.txt#thm:1.5#proof@L2110-L2112 | the index m_1(k) in (3.6)
EDGE: def:sdpE | source/paper.txt#thm:1.5#proof@L2110-L2112 | SDP: length of a shortest directed path (Def 1.3)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display (3.6) mapped here. S3 notes the choice of m_1(k) is not canonical and independence of the choice follows from the relation (3.7)-(3.8) plus uniqueness (S3-D note: fix a rule such as the first cone time beyond max(tau_{abs k},eta_{abs k})).

NODE: thm:1.5#splitting
KIND: step
TITLE: Relation (1.5): splitting directed paths at the cut vertex gives (3.7), (3.8) and the subtraction
STATEMENT_SOURCE: source/paper.txt#thm:1.5#proof@L2114-L2134
PROOF_SOURCE: source/paper.txt#thm:1.5#proof@L2114-L2134
CONTRACT_ID: C.thm.1.5.splitting
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; k,k' in Z; (w_j)_{j in Z+} distinct vertices of m_{0,inf} each reachable from x_k and x_{k'} by a directed path (as in Theorem 1.5)
SOURCE_QUANTIFIERS: a.s. for all k,k' and all admissible sequences simultaneously
SOURCE_CONCLUSION: with m_2=m_1(k) v m_1(k'): there is J (depending on k,k',(w_j)) with w_j not a vertex of m_{0,T_{m_2}} for j>=J; for j>=J every directed path from x_0 and x_k (resp. x_{k'}) to w_j passes through u_{T_{m_1(k)}} (resp. u_{T_{m_1(k')}}); hence SDP(x_k,w_j)=SDP(x_k,u_T)+SDP(u_T,w_j)=X(k)+SDP(x_0,w_j) (3.7) and likewise for k' (3.8); subtracting gives X(k')-X(k)=SDP(x_{k'},w_j)-SDP(x_k,w_j) for j>=J
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.2, prop:3.5#cut-vertices, thm:1.5#define-X, sec3#m1-witness, def:sdpE
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.2 | source/paper.txt#thm:1.5#proof@L2119-L2122 | every directed path to w_j beyond m_{0,T_{m_2}} passes through the cut vertex
EDGE: thm:1.5#define-X | source/paper.txt#thm:1.5#proof@L2124-L2132 | X(k), X(k') as defined by (3.6) are inserted into (3.7), (3.8)
EDGE: sec3#m1-witness | source/paper.txt#thm:1.5#proof@L2116-L2118 | m_2(k,k')=m_1(k) v m_1(k') and finiteness of m_{0,T_{m_2}}
EDGE: def:sdpE | source/paper.txt#thm:1.5#proof@L2124-L2132 | additivity SDP(x,w)=SDP(x,u)+SDP(u,w) when every directed path from x to w passes u
EDGE: prop:3.5#cut-vertices | source/paper.txt#thm:1.5#proof@L2119-L2122 | lambda_{T_{m_1(k)}} and lambda_{T_{m_1(k')}} are critical, the premise of Lemma 3.2 at these n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P2 (b),(c): w_j for j>=J lies outside m_{0,T_{m_1(k)}} (J depends on k,k',(w_j)); w_j is reachable from u_T because every directed path x_k to w_j passes u_T by Lemma 3.2; additivity of SDP at the cut vertex. Displays (3.7),(3.8) mapped here. 'One a.s. event for all sequences' (S3 verified: the argument is deterministic after the event of Prop 3.5).

NODE: thm:1.5#uniqueness
KIND: step
TITLE: Uniqueness of X from X(0)=0 and the relation (1.5)
STATEMENT_SOURCE: source/paper.txt#thm:1.5#proof@L2091-L2093
PROOF_SOURCE: source/paper.txt#thm:1.5#proof@L2091-L2093
CONTRACT_ID: C.thm.1.5.uniqueness
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; two functions X, X' : Z->Z both with value 0 at 0 and satisfying (1.5)
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: X=X': for every k, take an admissible sequence for (0,k) (exists by footnote 3); then X(k)-X(0) and X'(k)-X'(0) both equal SDP(x_k,w_j)-SDP(x_0,w_j) for large j
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.5#admissible-sequence, def:IsBusemann
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.5#admissible-sequence | source/paper.txt#thm:1.5#proof@L2091-L2093 | existence of an admissible sequence (non-vacuity of the (w_j) quantifier) so that (1.5) determines X(k)-X(0)
EDGE: def:IsBusemann | source/paper.txt#thm:1.5#proof@L2091-L2093 | the defining property (1.5) of X
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: 'Uniqueness is clear as we have fixed X(0)=0.' Needs the non-vacuity of admissible sequences (S3-P2(a)), supplied by slice A's thm:1.5#admissible-sequence (footnote 3), as requested by slice A's packet.

NODE: thm:1.5#measurable-version
KIND: step
TITLE: Measurable version omega -> X(omega) of the Busemann function (AUTO-8)
STATEMENT_SOURCE: ERRATA.md#AUTO-8@L63-L67
PROOF_SOURCE: source/paper.txt#thm:1.5#proof@L2110-L2134
CONTRACT_ID: C.thm.1.5.measurable-version
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: there is a measurable X : (N -> Step) -> Z -> Z such that for a.e. omega, X(omega) satisfies the Busemann property of Theorem 1.5; X(omega)(k) is given by (3.6) with a fixed rule for m_1(k) (e.g. the first m with x_0, x_k vertices of m_{0,T_m}), extended by 0 off the a.s. event
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.5#define-X, thm:1.5#splitting, sec3#m1-witness, lem:3.4#stopping-time, def:3.3#T-k, def:fui-mullin-map, def:sdpE, def:walkLaw
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.5#define-X | source/paper.txt#thm:1.5#proof@L2110-L2113 | X is an explicit function of the walk through (3.6)
EDGE: def:walkLaw | source/paper.txt#thm:1.5#proof@L2086-L2087 | measure space of walks
EDGE: sec3#m1-witness | source/paper.txt#thm:1.5#proof@L2097-L2099 | a fixed rule for m_1(k): first index m with x_0, x_k in m_{0,T_m}
EDGE: thm:1.5#splitting | source/paper.txt#thm:1.5#proof@L2114-L2134 | the explicit X satisfies (1.5) for every admissible sequence on the a.s. event
EDGE: lem:3.4#stopping-time | source/paper.txt#thm:1.5#proof@L2094-L2095 | T_m is a stopping time, hence a measurable function of the walk
EDGE: def:3.3#T-k | source/paper.txt#thm:1.5#proof@L2094-L2095 | the times T_m
EDGE: def:fui-mullin-map | source/paper.txt#thm:1.5#proof@L2110-L2113 | m_{0,T_m} depends measurably on the finite walk Z/[0,T_m]
EDGE: def:sdpE | source/paper.txt#thm:1.5#proof@L2110-L2113 | SDP in the finite-type data entering (3.6)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: AUTO-8 (not in the printed proof): the frozen anchor additionally asserts existence of a measurable version, which the paper does not discuss; the measurability obligation (T_m, finite maps, SDP, joint measurability in (omega,k)) is exposed here. By splitting the property holds for any admissible rule for m_1, so choice-independence is not needed for existence; uniqueness is used only to identify the version with the paper's X.

NODE: thm:1.5#proof
KIND: step
TITLE: Proof of Theorem 1.5: existence and uniqueness of the Busemann function from Prop 3.5 and Lemma 3.2
STATEMENT_SOURCE: source/paper.txt#thm:1.5#proof@L2086-L2134
PROOF_SOURCE: source/paper.txt#thm:1.5#proof@L2086-L2134
CONTRACT_ID: C.thm.1.5.proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: almost surely there is a unique X : Z->Z with X(0)=0 satisfying (1.5), given by (3.6); (AUTO-8) with a measurable version
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:3.5, lem:3.2, thm:1.5#reduction, thm:1.5#define-X, thm:1.5#splitting, thm:1.5#uniqueness, thm:1.5#measurable-version, thm:1.5#admissible-sequence
ROUTES: -
ROUTE_FOR: -
EDGE: prop:3.5 | source/paper.txt#thm:1.5#proof@L2095-L2096 | all T_m finite a.s.
EDGE: lem:3.2 | source/paper.txt#thm:1.5#proof@L2104-L2123 | cut-vertex separation, used in (3.6) and (3.7)-(3.8)
EDGE: thm:1.5#reduction | source/paper.txt#thm:1.5#proof@L2087-L2093 | replace M_{0,inf} by m_{0,inf}
EDGE: thm:1.5#define-X | source/paper.txt#thm:1.5#proof@L2104-L2113 | existence: definition (3.6)
EDGE: thm:1.5#splitting | source/paper.txt#thm:1.5#proof@L2114-L2134 | existence: verification of (1.5)
EDGE: thm:1.5#uniqueness | source/paper.txt#thm:1.5#proof@L2091-L2093 | uniqueness
EDGE: thm:1.5#measurable-version | source/paper.txt#thm:1.5#proof@L2110-L2113 | measurable version (AUTO-8)
EDGE: thm:1.5#admissible-sequence | source/paper.txt#thm:1.5#proof@L2114-L2116 | non-vacuity of the sequences (w_j), 'the existence of such a sequence has already been proved' (footnote 3)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node owned by slice C; the root thm:1.5 (slice A) depends on it. Includes the a.s. quantifier closure.

NODE: def:3.7
KIND: definition
TITLE: Infinite directed geodesic and leftmost infinite directed geodesic
STATEMENT_SOURCE: source/paper.txt#def:3.7@L2142-L2153
PROOF_SOURCE: -
CONTRACT_ID: C.def.3.7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (M,E) an infinite directed map; x a vertex of M; for the leftmost version M an infinite planar map with boundary and the set of infinite directed geodesics from x nonempty
SOURCE_QUANTIFIERS: for every infinite directed map and vertex
SOURCE_CONCLUSION: an infinite directed geodesic from x to infinity is an infinite directed path started from x each of whose finite segments is a directed geodesic; the leftmost one is the unique directed infinite boundary arc of the union of all of them, started at x and having the union on its right
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.14, def:planar-map-boundary
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.14 | source/paper.txt#def:3.7@L2142-L2147 | directed geodesic for finite segments
EDGE: def:planar-map-boundary | source/paper.txt#def:3.7@L2147-L2153 | planar map with boundary
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-12: ordinary node, not a frozen anchor. The only printed citation of Def 2.14 near Section 3.2 is in the proof of Cor 3.8 (L2178), for the FINITE leftmost geodesics P_{k,m}, and is correct; S3-T5's remark concerns a TeX \Cref label, not a typo in the printed text.

NODE: def:3.7#leftmost-well-defined
KIND: step
TITLE: The union of infinite geodesics is a directed planar map with boundary; the leftmost infinite geodesic is its boundary arc and is unique
STATEMENT_SOURCE: source/paper.txt#def:3.7@L2147-L2153
PROOF_SOURCE: source/paper.txt#def:3.7@L2147-L2153
CONTRACT_ID: C.def.3.7.leftmost-well-defined
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (M,E) an infinite directed planar map with boundary; x a vertex of M; the set of infinite directed geodesics from x to infinity is nonempty
SOURCE_QUANTIFIERS: for all such (M,E,x)
SOURCE_CONCLUSION: the union of all infinite directed geodesics from x to infinity forms a directed planar map with boundary and has a unique directed infinite boundary arc started at x with the union on its right
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:3.7, def:2.14#leftmost-general
ROUTES: -
ROUTE_FOR: -
EDGE: def:3.7 | source/paper.txt#def:3.7@L2147-L2153 | the object being asserted well defined
EDGE: def:2.14#leftmost-general | source/paper.txt#def:3.7@L2147-L2153 | infinite analogue of the general finite statement (the union of geodesics is a directed planar map with boundary and its boundary arc from x is the leftmost geodesic); not the Mullin x1->x2 instance
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-Q5 / S2-P1 (the planar-map-with-boundary and uniqueness claims are asserted for the infinite case without argument). Recommended reading (S3-Q5): P_k := union_m P_{k,m} (stable by Cor 3.8); Def 3.7's 'boundary arc' becomes a lemma.

NODE: cor:3.8#geodesics-nested
KIND: step
TITLE: Leftmost finite geodesics P_{k,m'} pass through u_{T_m} and restrict to P_{k,m}
STATEMENT_SOURCE: source/paper.txt#cor:3.8#proof@L2176-L2180
PROOF_SOURCE: source/paper.txt#cor:3.8#proof@L2176-L2180
CONTRACT_ID: C.cor.3.8.geodesics-nested
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; k in Z; m'>=m>=m_1(k); P_{k,m} the leftmost directed geodesic in (m_{0,inf},E_{0,inf}) from x_k to u_{T_m} (Def 2.14)
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: for all m'>=m>=m_1(k), P_{k,m'} goes through u_{T_m} and its part from x_k to u_{T_m} equals P_{k,m}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: sec3#branch-through-cut, prop:3.5#cut-vertices, sec3#m1-witness, lem:3.2, def:2.14#leftmost-general, def:2.14, def:fui-mullin-map
ROUTES: -
ROUTE_FOR: -
EDGE: sec3#branch-through-cut | source/paper.txt#cor:3.8#proof@L2172-L2176 | existence of finite directed paths from x_k to u_{T_m}, so P_{k,m} is defined
EDGE: lem:3.2 | source/paper.txt#cor:3.8#proof@L2178-L2179 | every path from x_k to u_{T_{m'}} passes through u_{T_m}
EDGE: def:2.14 | source/paper.txt#cor:3.8#proof@L2176-L2181 | directed geodesic
EDGE: prop:3.5#cut-vertices | source/paper.txt#cor:3.8#proof@L2162-L2164 | lambda_{T_m} critical, the premise of Lemma 3.2; u_{T_m} is a boundary cut vertex, hence lies on dm_{0,inf}
EDGE: sec3#m1-witness | source/paper.txt#cor:3.8#proof@L2164-L2167 | the range m>=m_1(k)
EDGE: def:2.14#leftmost-general | source/paper.txt#cor:3.8#proof@L2176-L2181 | P_{k,m} is the leftmost directed geodesic from the boundary vertex x_k (not an apex) to u_{T_m} (Def 2.14, general form) and is unique
EDGE: def:fui-mullin-map | source/paper.txt#cor:3.8#proof@L2176-L2178 | (m_{0,inf},E_{0,inf}) is an infinite directed planar map with boundary and x_k, a vertex of a half edge (or x_{-j} on the left boundary arc), lies on its boundary: the premises of the general Definition 2.14 (the source does not state them)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P4 (restriction of the leftmost geodesic to the part before a cut vertex is the leftmost geodesic of that part: stated as 'from the uniqueness of leftmost directed geodesics' without proof; follows from geodesics being concatenations at the cut vertex). Scope: the leftmost geodesic from the boundary vertex x_k to the boundary vertex u_{T_m} of the infinite map m_{0,inf} is outside the instance (x1 -> x2 of a finite Mullin map) of the anchor def:leftmostGeodesic and of def:2.14#boundary-arc-directed (S2-P1); it is modelled by def:2.14#leftmost-general, whose planar-map-with-boundary claim and directedness of the arc are unargued in the source. The source also does not state that x_k and u_{T_m} lie on dm_{0,inf}.

NODE: cor:3.8#infinite-geodesic
KIND: step
TITLE: The limit path P_k=union_m P_{k,m} is an infinite directed geodesic from x_k to infinity
STATEMENT_SOURCE: source/paper.txt#cor:3.8#proof@L2181-L2184
PROOF_SOURCE: source/paper.txt#cor:3.8#proof@L2181-L2184
CONTRACT_ID: C.cor.3.8.infinite-geodesic
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; k in Z
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: defining the infinite path to coincide with P_{k,m} until the first hit of u_{T_m} for every m>=m_1(k) gives an infinite directed path all of whose finite segments are directed geodesics (Def 3.7)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:3.8#geodesics-nested, def:3.7
ROUTES: -
ROUTE_FOR: -
EDGE: cor:3.8#geodesics-nested | source/paper.txt#cor:3.8#proof@L2181-L2184 | consistency of the P_{k,m}
EDGE: def:3.7 | source/paper.txt#cor:3.8#proof@L2181-L2184 | infinite directed geodesic: all finite segments geodesics
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Limit/infinite-union construction (spec section 6): consistency gives a well-defined infinite path; each finite segment lies in some P_{k,m} hence is a geodesic.

NODE: cor:3.8
KIND: corollary
TITLE: Infinite directed geodesics from every x_k; unique leftmost P_k
STATEMENT_SOURCE: source/paper.txt#cor:3.8@L2157-L2161
PROOF_SOURCE: source/paper.txt#cor:3.8#proof@L2162-L2184
CONTRACT_ID: C.cor.3.8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7
SOURCE_QUANTIFIERS: a.s.: for each k in Z
SOURCE_CONCLUSION: there is an infinite directed geodesic in (m_{0,inf},E_{0,inf}) from x_k to infinity; in particular a unique leftmost infinite directed geodesic P_k from x_k to infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:3.8#infinite-geodesic, def:3.7#leftmost-well-defined, prop:3.5, sec3#m1-witness, def:fui-mullin-map
ROUTES: -
ROUTE_FOR: -
EDGE: cor:3.8#infinite-geodesic | source/paper.txt#cor:3.8#proof@L2181-L2184 | existence
EDGE: def:3.7#leftmost-well-defined | source/paper.txt#cor:3.8@L2158-L2161 | 'in particular' uniqueness of the leftmost infinite geodesic (the set of infinite geodesics is nonempty by the existence part)
EDGE: prop:3.5 | source/paper.txt#cor:3.8#proof@L2162-L2164 | T_m all finite
EDGE: sec3#m1-witness | source/paper.txt#cor:3.8#proof@L2164-L2167 | m_1(k) with x_k a vertex of m_{0,T_{m_1(k)}}
EDGE: def:fui-mullin-map | source/paper.txt#cor:3.8@L2157-L2161 | m_{0,inf} is an infinite directed planar map with boundary, the premise of the uniqueness claim of Def 3.7
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Figure 16 (L2169-2171) is an illustration for Cor 3.10, EXCLUDED. Used by Thms 1.7, 6.x via P_k.

NODE: cor:3.9#visits-once
KIND: step
TITLE: P_k visits u_{T_m} exactly once
STATEMENT_SOURCE: source/paper.txt#cor:3.9#proof@L2194-L2195
PROOF_SOURCE: source/paper.txt#cor:3.9#proof@L2194-L2195
CONTRACT_ID: C.cor.3.9.visits-once
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; k in Z, m in Z>=0 with x_k a vertex of m_{0,T_m}
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: the infinite directed geodesic P_k visits u_{T_m} exactly once
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.2, prop:3.5#cut-vertices, cor:3.8, def:3.7, def:2.14
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.2 | source/paper.txt#cor:3.9#proof@L2194-L2195 | P_k starts in the finite map m_{0,T_m} and is infinite, so it passes through u_{T_m}
EDGE: cor:3.8 | source/paper.txt#cor:3.9#proof@L2194-L2195 | P_k is an infinite directed geodesic
EDGE: prop:3.5#cut-vertices | source/paper.txt#cor:3.9#proof@L2194-L2195 | lambda_{T_m} critical, the premise of Lemma 3.2
EDGE: def:3.7 | source/paper.txt#cor:3.9#proof@L2194-L2195 | every finite segment of P_k is a directed geodesic
EDGE: def:2.14 | source/paper.txt#cor:3.9#proof@L2194-L2195 | a second visit would give a segment of positive length from u_{T_m} to u_{T_m}, contradicting minimality (remark L1465-L1468)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Geodesics visit no point twice (minimality; remark at L1465-1468 of slice B).

NODE: cor:3.9#containment
KIND: step
TITLE: P_k(x_k,u_{T_m}) lies in (m_{0,T_m},E_{0,T_m}) and P_k(u_{T_m},inf) lies in (m_{T_m,inf},E_{T_m,inf})
STATEMENT_SOURCE: source/paper.txt#cor:3.9#proof@L2195-L2203
PROOF_SOURCE: source/paper.txt#cor:3.9#proof@L2195-L2203
CONTRACT_ID: C.cor.3.9.containment
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; k in Z, m in Z>=0 with x_k a vertex of m_{0,T_m}
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: P_k cannot visit a vertex of m_{0,inf} outside m_{0,T_m} before u_{T_m}, so P_k(x_k,u_{T_m}) is contained in (m_{0,T_m},E_{0,T_m}); P_k(u_{T_m},inf) cannot visit m_{0,T_m} except at u_{T_m}, so it is contained in (m_{T_m,inf},E_{T_m,inf})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:3.9#visits-once, lem:3.2, prop:3.5#cut-vertices, def:shifted-maps, def:time-pair#window-rule
ROUTES: -
ROUTE_FOR: -
EDGE: cor:3.9#visits-once | source/paper.txt#cor:3.9#proof@L2198-L2199 | second visit of u_{T_m} excluded
EDGE: lem:3.2 | source/paper.txt#cor:3.9#proof@L2195-L2199 | every re-entry/exit goes through u_{T_m}
EDGE: def:shifted-maps | source/paper.txt#cor:3.9#proof@L2196-L2201 | the maps m_{0,T_m}, m_{T_m,inf} and orientations E_{0,T_m}, E_{T_m,inf}
EDGE: def:time-pair#window-rule | source/paper.txt#cor:3.9#proof@L2196-L2201 | darts of P_k belong to E_{0,T_m} resp. E_{T_m,inf} (dart identification via time pairs)
EDGE: prop:3.5#cut-vertices | source/paper.txt#cor:3.9#proof@L2195-L2199 | lambda_{T_m} critical, the premise of Lemma 3.2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P3 (sub-map identification: m_{T_m,inf} embeds into m_{0,inf} only as darts via time pairs; at cut times T_j the identification is a vertex injection since the red arc is empty; the paper asserts the containment without this).

NODE: cor:3.9#leftmost-identification
KIND: step
TITLE: Uniqueness of leftmost geodesics identifies the two parts of P_k with the leftmost geodesic/infinite geodesic of the sub-maps
STATEMENT_SOURCE: source/paper.txt#cor:3.9@L2189-L2193
PROOF_SOURCE: source/paper.txt#cor:3.9#proof@L2201-L2202
CONTRACT_ID: C.cor.3.9.leftmost-identification
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; k in Z, m in Z>=0 with x_k a vertex of m_{0,T_m}
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: P_k(x_k,u_{T_m}) is the leftmost directed geodesic in (m_{0,T_m},E_{0,T_m}) from x_k to u_{T_m}; P_k(u_{T_m},inf) is the leftmost infinite directed geodesic in (m_{T_m,inf},E_{T_m,inf}) from u_{T_m}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:3.9#containment, def:2.14#leftmost-general, def:3.7#leftmost-well-defined, cor:3.8#geodesics-nested, def:fui-mullin-map#V-exhaustion
ROUTES: -
ROUTE_FOR: -
EDGE: cor:3.9#containment | source/paper.txt#cor:3.9#proof@L2201-L2202 | both parts lie in the sub-maps
EDGE: def:3.7#leftmost-well-defined | source/paper.txt#cor:3.9#proof@L2201-L2202 | uniqueness of the leftmost infinite directed geodesic in the shifted map
EDGE: cor:3.8#geodesics-nested | source/paper.txt#cor:3.9#proof@L2201-L2202 | P_k(x_k,u_T) equals P_{k,m} as defined in Cor 3.8
EDGE: def:2.14#leftmost-general | source/paper.txt#cor:3.9#proof@L2201-L2202 | uniqueness of the leftmost directed geodesic in the finite map from x_k (not an apex) to u_{T_m}
EDGE: def:fui-mullin-map#V-exhaustion | source/paper.txt#cor:3.9#proof@L2201-L2202 | x_k a vertex of m_{0,T_m} lies in V(m_{0,T_m}) (Lemma 3.11 proof, L2234-L2237), a subset of the boundary: the premise x, x' on dM of the general Definition 2.14, not stated at this application
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3-P4 (the leftmost property of the whole restricts to the part: stated 'from the uniqueness'), and S3-P3 (E_{0,inf} restricted to vertices of m_{T,inf} equals E_{T,inf} at cut times: no crossing black darts, red arc empty). The source does not state that x_k and u_{T_m} lie on the boundary of the finite map m_{0,T_m}, which Definition 2.14 requires.

NODE: cor:3.9
KIND: corollary
TITLE: P_k visits u_{T_m} once; its parts are the leftmost geodesics of the sub-maps
STATEMENT_SOURCE: source/paper.txt#cor:3.9@L2185-L2193
PROOF_SOURCE: source/paper.txt#cor:3.9#proof@L2194-L2203
CONTRACT_ID: C.cor.3.9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; k in Z and m in Z>=0 with x_k a vertex of m_{0,T_m}
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: P_k visits u_{T_m} exactly once; P_k(x_k,u_{T_m}) is the leftmost directed geodesic in (m_{0,T_m},E_{0,T_m}) from x_k to u_{T_m}; P_k(u_{T_m},inf) is the leftmost infinite directed geodesic in (m_{T_m,inf},E_{T_m,inf}) from u_{T_m}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:3.8, cor:3.9#visits-once, cor:3.9#containment, cor:3.9#leftmost-identification
ROUTES: -
ROUTE_FOR: -
EDGE: cor:3.8 | source/paper.txt#cor:3.9@L2185-L2186 | P_k as in Cor 3.8
EDGE: cor:3.9#visits-once | source/paper.txt#cor:3.9@L2186-L2187 | first claim
EDGE: cor:3.9#containment | source/paper.txt#cor:3.9@L2188-L2193 | parts contained in the sub-maps
EDGE: cor:3.9#leftmost-identification | source/paper.txt#cor:3.9@L2189-L2193 | second claim
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used in Cor 3.10 and in slices D (Lemma 4.6), E (Lemma 5.x) and F (Thm 6.4).

NODE: cor:3.10#coalescence
KIND: step
TITLE: P_k and P_{k'} share the tail from u_{T_{m_2(k,k')}}
STATEMENT_SOURCE: source/paper.txt#cor:3.10#proof@L2209-L2220
PROOF_SOURCE: source/paper.txt#cor:3.10#proof@L2209-L2220
CONTRACT_ID: C.cor.3.10.coalescence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; k,k' in Z; m_2(k,k')=m_1(k) v m_1(k')
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: P_k and P_{k'} both visit u_{T_{m_2}} exactly once and P_k(u_{T_{m_2}},inf)=P_{k'}(u_{T_{m_2}},inf); hence they meet and agree thereafter
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:3.9, sec3#m1-witness
ROUTES: -
ROUTE_FOR: -
EDGE: cor:3.9 | source/paper.txt#cor:3.10#proof@L2213-L2220 | both geodesics visit u_{T_{m_2}} once and their tails are the leftmost infinite geodesic of (m_{T_{m_2},inf},E_{T_{m_2},inf}), a unique object
EDGE: sec3#m1-witness | source/paper.txt#cor:3.10#proof@L2209-L2213 | m_2(k,k')=m_1(k) v m_1(k') with x_k, x_{k'} vertices of m_{0,T_{m_2}}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3-T5: coalescence is at the first common vertex, not necessarily at u_{T_{m_2}}.

NODE: cor:3.10#busemann-length-difference
KIND: step
TITLE: X(k)-X(k') equals the difference of the lengths of the parts of P_k and P_{k'} before coalescence
STATEMENT_SOURCE: source/paper.txt#cor:3.10#proof@L2221-L2226
PROOF_SOURCE: source/paper.txt#cor:3.10#proof@L2221-L2226
CONTRACT_ID: C.cor.3.10.busemann-length-difference
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; k,k' in Z; X the Busemann function of Theorem 1.5
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: taking (w_j) as the vertices of the common tail P_k(u_{T_{m_2}},inf)=P_{k'}(u_{T_{m_2}},inf) in the definition (1.5) of X, X(k)-X(k') is the difference of lengths of the parts of P_k, P_{k'} before they coalesce
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:3.10#coalescence, thm:1.5, def:IsBusemann, cor:3.9, cor:3.8
ROUTES: -
ROUTE_FOR: -
EDGE: cor:3.10#coalescence | source/paper.txt#cor:3.10#proof@L2221-L2224 | the common tail supplies the sequence (w_j)
EDGE: thm:1.5 | source/paper.txt#cor:3.10#proof@L2221-L2224 | the Busemann function X and property (1.5)
EDGE: def:IsBusemann | source/paper.txt#cor:3.10#proof@L2221-L2224 | (1.5) with the sequence (w_j) of distinct vertices reachable from x_k and x_{k'}
EDGE: cor:3.9 | source/paper.txt#cor:3.10#proof@L2221-L2226 | each of P_k, P_{k'} visits u_{T_{m_2}} once and shares the tail
EDGE: cor:3.8 | source/paper.txt#cor:3.10#proof@L2221-L2226 | P_k, P_{k'} are infinite directed geodesics: segments are geodesics (lengths are SDP distances to w_j) and the tail vertices are distinct
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3-T5: the length statement is first-meeting version (after meeting the paths agree), the paper's proof measures up to u_{T_{m_2}}; follows since the tails agree.

NODE: cor:3.10
KIND: corollary
TITLE: Coalescence of the infinite geodesics P_k and the Busemann increments as length differences
STATEMENT_SOURCE: source/paper.txt#cor:3.10@L2204-L2208
PROOF_SOURCE: source/paper.txt#cor:3.10#proof@L2209-L2226
CONTRACT_ID: C.cor.3.10
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7
SOURCE_QUANTIFIERS: a.s.: for all k,k' in Z
SOURCE_CONCLUSION: the infinite directed geodesics P_k and P_{k'} coalesce (meet and agree thereafter); X(k)-X(k') equals the difference of lengths of the parts of P_k and P_{k'} before they coalesce
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: cor:3.10#coalescence, cor:3.10#busemann-length-difference
ROUTES: -
ROUTE_FOR: -
EDGE: cor:3.10#coalescence | source/paper.txt#cor:3.10@L2204-L2206 | first claim
EDGE: cor:3.10#busemann-length-difference | source/paper.txt#cor:3.10@L2206-L2208 | second claim
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Figure 16 caption (L2169-2171) refers to this corollary; excluded as an illustration.

NODE: lem:3.11#vertex-membership
KIND: step
TITLE: x_k lies in m_{0,n} iff x_k belongs to V(m_{0,n})
STATEMENT_SOURCE: source/paper.txt#lem:3.11#proof@L2241-L2244
PROOF_SOURCE: source/paper.txt#lem:3.11#proof@L2241-L2244
CONTRACT_ID: C.lem.3.11.vertex-membership
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; k in Z; n in Z>=0
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: the sets V(m_{0,j}), j in Z+, increase to {x_k}_{k in Z}; hence x_k lies in m_{0,n} iff x_k in V(m_{0,n})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:boundary-sets, def:fui-mullin-map#V-exhaustion
ROUTES: -
ROUTE_FOR: -
EDGE: def:boundary-sets | source/paper.txt#lem:3.11#proof@L2241-L2243 | V(m): boundary vertex set of a finite Mullin map
EDGE: def:fui-mullin-map#V-exhaustion | source/paper.txt#lem:3.11#proof@L2243-L2244 | V(m_{0,j}) increase to {x_k}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: the 'hence' of the source (x_k lies in m_{0,n} iff x_k in V(m_{0,n})) is not a consequence of 'V(m_{0,j}) increase to {x_k}' alone: only 'if' is immediate; 'only if' needs that a vertex of m_{0,n} that is a boundary vertex of m_{0,inf} already lies in V(m_{0,n}). S3 (Lemma 3.11 paragraph) verifies the instances needed (x_{-j} on the left arc, x_k, k>0, via a half edge). Recalled from 'below Lemma 2.12'; the exhaustion is the slice-B SOURCE_GAP node.

NODE: lem:3.11#apply-2.13
KIND: application
TITLE: Apply Lemma 2.13 to the part of P_k from x_k to u_{T_m}: time-pair chain (3.9)
STATEMENT_SOURCE: source/paper.txt#lem:3.11#proof@L2244-L2257
PROOF_SOURCE: source/paper.txt#lem:3.11#proof@L2244-L2257
CONTRACT_ID: C.lem.3.11.apply-2.13
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; k in Z; m>=m_1(k) with x_k in V(m_{0,T_m}) and x_k != u_{T_m}; e_(a_j,b_j) the j-th directed edge of P_k with time pair (a_j,b_j)
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: P_k passes through u_{T_m}=u_{b_{j(m)}} for some j(m) in Z+ (with u_{a_1}=x_k); Lemma 2.13 applied to the part of P_k from u_{a_1}=x_k in V(m_{0,T_m}) to u_{b_{j(m)}} in V-bar(m_{0,T_m}) gives 0<=a_1<b_1<=a_2<b_2<=...<=a_{j(m)}<b_{j(m)} (3.9)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.13, lem:3.2, prop:3.5#cut-vertices, cor:3.8, cor:3.9#containment, def:time-pair#infinite, def:fui-mullin-triangulation, def:shifted-maps, lem:3.11#m1-witness, def:boundary-sets
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.13 | source/paper.txt#lem:3.11#proof@L2254-L2257 | time pairs along a directed simple path from V to V-bar are ordered
EDGE: lem:3.2 | source/paper.txt#lem:3.11#proof@L2252-L2254 | P_k goes through u_{T_m}
EDGE: cor:3.8 | source/paper.txt#lem:3.11#proof@L2247-L2249 | the leftmost infinite geodesic P_k and its darts; a geodesic is a simple path (hypothesis of Lemma 2.13)
EDGE: def:time-pair#infinite | source/paper.txt#lem:3.11#proof@L2247-L2250 | time pairs of the darts of E_{0,inf}; head of the dart with pair (a,b) is u_b
EDGE: def:fui-mullin-triangulation | source/paper.txt#lem:3.11#proof@L2244-L2246 | u_j is the red endpoint of the j-th active edge lambda_j
EDGE: def:boundary-sets | source/paper.txt#lem:3.11#proof@L2254-L2256 | V(m_{0,T_m}) and V-bar(m_{0,T_m}) as the endpoint hypotheses of Lemma 2.13
EDGE: prop:3.5#cut-vertices | source/paper.txt#lem:3.11#proof@L2252-L2254 | lambda_{T_m} critical, the premise of Lemma 3.2
EDGE: cor:3.9#containment | source/paper.txt#lem:3.11#proof@L2254-L2256 | the part of P_k from x_k to u_{T_m} is a directed path in (m_{0,T_m},E_{0,T_m}), the finite directed map to which Lemma 2.13 is applied
EDGE: def:shifted-maps | source/paper.txt#lem:3.11#proof@L2254-L2256 | the finite directed Mullin map (m_{0,T_m},E_{0,T_m})
EDGE: lem:3.11#m1-witness | source/paper.txt#lem:3.11#proof@L2250-L2253 | m_1(k) with x_k in V(m_{0,T_m}) and x_k != u_{T_m} for m>=m_1(k)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S3 audit item for Lemma 3.11 (the hypotheses of Lemma 2.13, x_k in V(m_{0,T_m}) and u_{T_m} in V-bar(m_{0,T_m}), are not verified in the text: the latter holds since the upper boundary arcs are empty at a cut time, v-bar=x^2; and the darts of P_k before u_{T_m} lie in (m_{0,T_m},E_{0,T_m}) with the same time pairs). Display (3.9) mapped here. Application of a theorem whose premises must be discharged (spec section 6).

NODE: lem:3.11#chain-limit
KIND: step
TITLE: Passing m -> infinity: the time-pair chain (3.10) for all j
STATEMENT_SOURCE: source/paper.txt#lem:3.11#proof@L2258-L2262
PROOF_SOURCE: source/paper.txt#lem:3.11#proof@L2258-L2262
CONTRACT_ID: C.lem.3.11.chain-limit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; k in Z
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: since j(m)->infinity as m->infinity, 0<=a_1<b_1<=a_2<b_2<=...<=a_j<b_j<=... for all j (3.10)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.11#apply-2.13, prop:3.5#cut-vertices, lem:3.11#m1-witness, cor:3.9#visits-once
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.11#apply-2.13 | source/paper.txt#lem:3.11#proof@L2258-L2262 | (3.9) for every large m; consistent as the darts are those of the same P_k
EDGE: prop:3.5#cut-vertices | source/paper.txt#lem:3.11#proof@L2258-L2259 | T_m -> infinity so m can be taken arbitrarily large
EDGE: lem:3.11#m1-witness | source/paper.txt#lem:3.11#proof@L2259-L2260 | the u_{T_m} take infinitely many distinct values
EDGE: cor:3.9#visits-once | source/paper.txt#lem:3.11#proof@L2259-L2260 | P_k visits each u_{T_m} exactly once, so distinct u_{T_m} sit at unboundedly large positions j(m)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: 'since j(m) -> infinity as m -> infinity' is asserted: j(m) is the position of u_{T_m} on P_k, unbounded because infinitely many distinct vertices u_{T_m} lie on a path that visits each of them once. Limit passage; display (3.10) mapped here.

NODE: lem:3.11#first-exit
KIND: step
TITLE: First dart of P_k outside E_{0,n}: first T-1 darts in E_{0,n}, the T-th not, all later darts in E_{n,inf}
STATEMENT_SOURCE: source/paper.txt#lem:3.11#proof@L2263-L2273
PROOF_SOURCE: source/paper.txt#lem:3.11#proof@L2263-L2273
CONTRACT_ID: C.lem.3.11.first-exit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; k in Z; n in Z>=0 with x_k a vertex of m_{0,n}; a_j, b_j the time pairs of the successive darts of P_k
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: T=smallest T in Z+ with b_T>n; darts j<=T-1 (a_j,b_j<=n) belong to E_{0,n}; dart T (b_T>n) does not; darts j>=T+1 (a_j>=b_T>n) belong to E_{n,inf}; thus the part of P_k after its T-th directed edge is an infinite directed path in (m_{n,inf},E_{n,inf})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.11#chain-limit, def:time-pair#window-rule, def:shifted-maps
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.11#chain-limit | source/paper.txt#lem:3.11#proof@L2263-L2273 | (3.10): b_j strictly increasing integers, so the smallest T with b_T>n exists
EDGE: def:time-pair#window-rule | source/paper.txt#lem:3.11#proof@L2263-L2273 | membership of darts e_(a,b) in E_{0,n} and E_{n,inf} (AUTO-4: black darts need a>n)
EDGE: def:shifted-maps | source/paper.txt#lem:3.11#proof@L2263-L2273 | (m_{n,inf},E_{n,inf}) and (m_{0,n},E_{0,n})
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S3-T4: 'a_j,b_j >= n' for j>=T+1 should read a_j>n (strict), true since a_{T+1}>=b_T>n; this strictness is exactly what the AUTO-4 black-dart rule needs. The remark at L2236-2240 (a doubly oriented red edge on dm_{n,inf} is singly oriented in E_{n,inf}) explains why 'directed path in E_{n,inf}' is stronger than 'edges lie in m_{n,inf}'; mapped here.

NODE: lem:3.11
KIND: lemma
TITLE: After its first dart outside E_{0,n}, P_k is an infinite directed path in (m_{n,inf},E_{n,inf})
STATEMENT_SOURCE: source/paper.txt#lem:3.11@L2227-L2240
PROOF_SOURCE: source/paper.txt#lem:3.11#proof@L2241-L2273
CONTRACT_ID: C.lem.3.11
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: all maps coupled through the same one-sided infinite simple random walk Z=(L,R) on Z^2 (Section 3 setting), via the Mullin bijection; t_{0,inf}, m_{0,inf}=(M_{0,inf},T_{0,inf},C_{0,inf}) as in Section 2.7; k in Z; n a non-negative integer with x_k a vertex of m_{0,n}; T=T(k,n) in Z+ the first time the T-th directed edge of P_k does not belong to E_{0,n}
SOURCE_QUANTIFIERS: a.s., for every k in Z, then n
SOURCE_CONCLUSION: the part of P_k after its T-th directed edge is an infinite directed path in (m_{n,inf},E_{n,inf})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:3.11#apply-2.13, lem:3.11#first-exit, cor:3.8
ROUTES: -
ROUTE_FOR: -
EDGE: lem:3.11#apply-2.13 | source/paper.txt#lem:3.11#proof@L2244-L2257 | time-pair chain
EDGE: lem:3.11#first-exit | source/paper.txt#lem:3.11#proof@L2263-L2273 | the conclusion
EDGE: cor:3.8 | source/paper.txt#lem:3.11@L2227-L2229 | P_k exists and goes to infinity
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Used in Lemma 4.2/Prop 4.4 (slice D) and Section 6. The hypothesis 'x_k is a vertex of m_{0,n}' is a premise of the statement; the printed proof uses it only through the identification of T (the first dart outside E_{0,n}) and never needs vertex-membership (that step feeds lem:3.11#m1-witness).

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-C/sonnet
REVIEWER: reviewer-global/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Expansion of the printed 'direct consequence of Definition 3.3'. Not a SOURCE_GAP (the source claims it is direct); exposed because it is a reused deterministic walk lemma used by Lemma 3.4 (and again in Lemma 4.5/4.7 of slice D).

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-C/sonnet
REVIEWER: reviewer-global/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: AUTO-5 / S3 (review/source-audit/S3.md L84): the closed form p(k) = C(k,floor(k/2)) 2^{-k} is stated in the source audit without proof and is not in the paper. Reflection principle / ballot theorem for simple random walk on Z; the formula is not in Mathlib in this form. Leaf step with no in-graph prerequisite (the author may prefer to cite it as an ext: leaf).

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-C/sonnet
REVIEWER: reviewer-global/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: the source says 'since T_m -> infinity there exists m_1(k) such that ... x_k != u_{T_m}'. T_m -> infinity alone does not give it: consecutive cut times may have the same running minimum, so u_{T_m} = x_{-L(T_m)} may repeat; one needs L(T_m) -> -infinity (recurrence of L, S3-P2(d)) and that x_k coincides with at most one x_{-j}. Differs from the witness of Theorem 1.5 (sec3#m1-witness), which only needs x_k a vertex of m_{0,T_m}.


## Coverage

ITEM: inv:heading:L1962
KIND: heading
SOURCE: source/paper.txt#sec3@L1962-L1962
DISPOSITION: EXCLUDED
REASON: heading; the section introduction (L1962-1975) only announces results and fixes the setting, which is recorded in SOURCE_HYPOTHESES of every node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1968:section-setup
KIND: proof-region
SOURCE: source/paper.txt#sec3@L1968-L1975
DISPOSITION: EXCLUDED
REASON: standing setting of Section 3 (all maps coupled through the same one-sided walk Z; t_{0,inf} and m_{0,inf} determine each other): recorded as the local hypothesis package in each consuming node (no standing assumptions)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:heading:L1976
KIND: heading
SOURCE: source/paper.txt#sec3.1@L1976-L1976
DISPOSITION: EXCLUDED
REASON: heading; Section 3.1 introduction (L1977-1991) only motivates and cites the counterpart [BG25, Sections 4.1, 4.2]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L1981:BG25
KIND: citation
SOURCE: source/paper.txt#sec3.1@L1981-L1981
DISPOSITION: EXCLUDED
REASON: citation used only for attribution/context (analogous result [BG25, Thm 1.4]); nothing in the proof of this paper invokes it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:definition:3.1
KIND: definition
SOURCE: source/paper.txt#def:3.1@L1992-L1995
DISPOSITION: NODE def:3.1
REASON: Def 3.1 mapped to its definition node
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L1996:intrinsic-cut-vertex-remark
KIND: proof-region
SOURCE: source/paper.txt#def:3.1#remark@L1996-L2002
DISPOSITION: EXCLUDED
REASON: remark: more intrinsic definition of boundary cut vertices, 'proof omitted for brevity'; never used (consumers cite Def 3.1 and (3.1))
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:3.2
KIND: lemma
SOURCE: source/paper.txt#lem:3.2@L2005-L2007
DISPOSITION: NODE lem:3.2
REASON: statement node; proof split into lem:3.2#edge-structure, #boundary-decomposition, #exit-through-u_n
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L2008
KIND: proof-region
SOURCE: source/paper.txt#lem:3.2#proof@L2008-L2021
DISPOSITION: NODE lem:3.2#edge-structure, lem:3.2#boundary-decomposition, lem:3.2#exit-through-u_n
REASON: edge structure of m_{0,n}, boundary decomposition at a critical edge, planar separation at u_n
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2022:coalescence-remark
KIND: proof-region
SOURCE: source/paper.txt#sec3.1#remark@L2022-L2026
DISPOSITION: EXCLUDED
REASON: motivational remark ('forced to coalesce at boundary cut vertices'); the claim is proved as Cors 3.8-3.10
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.1
KIND: display
SOURCE: source/paper.txt#eq:3.1@L2024-L2030
DISPOSITION: NODE eq:3.1
REASON: critical edge iff running-minimum condition, via Lemma 2.20
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:definition:3.3
KIND: definition
SOURCE: source/paper.txt#def:3.3@L2031-L2038
DISPOSITION: NODE def:simultaneousRunningMinTimes, def:3.3#T-k
REASON: anchor for S; ordinary node for T_k
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.2
KIND: display
SOURCE: source/paper.txt#def:3.3@L2032-L2034
DISPOSITION: NODE def:simultaneousRunningMinTimes
REASON: (3.2) is the defining condition of S
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:3.4
KIND: lemma
SOURCE: source/paper.txt#lem:3.4@L2041-L2047
DISPOSITION: NODE lem:3.4, lem:3.4#stopping-time, lem:3.4#strong-markov-excursions, lem:3.4#shift-invariance
REASON: stopping time and strong-Markov excursion decomposition
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.3
KIND: display
SOURCE: source/paper.txt#lem:3.4@L2044-L2046
DISPOSITION: NODE lem:3.4
REASON: (3.3) is part of the conclusion of Lemma 3.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proposition:3.5
KIND: proposition
SOURCE: source/paper.txt#prop:3.5@L2053-L2056
DISPOSITION: NODE prop:3.5, prop:3.5#cut-vertices
REASON: root anchor and its 'in particular' consequence
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L2057
KIND: proof-region
SOURCE: source/paper.txt#prop:3.5#proof@L2057-L2075
DISPOSITION: NODE prop:3.5#reversal, prop:3.5#dw15-bound, prop:3.5#expectation-diverges, prop:3.5#renewal, prop:3.5#route-dw15, prop:3.5#cut-vertices
REASON: source route; AUTO-5 route nodes (prop:3.5#horizontal-decoupling, #ballot-bound, #amgm-bound, #route-ballot) are added beside it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.4
KIND: display
SOURCE: source/paper.txt#prop:3.5#proof@L2060-L2062
DISPOSITION: NODE prop:3.5#reversal
REASON: (3.4) time reversal
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L2063:DW15
KIND: citation
SOURCE: source/paper.txt#prop:3.5#proof@L2063-L2064
DISPOSITION: NODE ext:dw15-cone, prop:3.5#dw15-bound
REASON: cited result is an external leaf used for the c/n bound
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.5
KIND: display
SOURCE: source/paper.txt#prop:3.5#proof@L2066-L2069
DISPOSITION: NODE prop:3.5#expectation-diverges
REASON: (3.5) divergence of E[#S]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2070:geometric-count
KIND: proof-region
SOURCE: source/paper.txt#prop:3.5#proof@L2070-L2075
DISPOSITION: NODE prop:3.5#renewal
REASON: unlabeled substantive claim: #S geometric when P[T_1=inf]>0, so finite expectation; hence T_1<inf a.s. and all T_k<inf by Lemma 3.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2100:footnote-4
KIND: proof-region
SOURCE: source/paper.txt#prop:3.5#fn4@L2100-L2104
DISPOSITION: NODE prop:3.5#dw15-bound
REASON: footnote 4: reduction to a cone walk from (1,1) via the first two steps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:remark:3.6
KIND: claim
SOURCE: source/paper.txt#rem:3.6@L2076-L2084
DISPOSITION: EXCLUDED
REASON: Remark 3.6 (continuum heuristics; EXTRACTION_SPEC section 7); feeds no root
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L2079:Shi85
KIND: citation
SOURCE: source/paper.txt#rem:3.6@L2079-L2080
DISPOSITION: EXCLUDED
REASON: inside excluded Remark 3.6; attribution/context only
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L2087
KIND: proof-region
SOURCE: source/paper.txt#thm:1.5#proof@L2086-L2134
DISPOSITION: NODE thm:1.5#proof, thm:1.5#reduction, thm:1.5#define-X, thm:1.5#splitting, thm:1.5#uniqueness, thm:1.5#measurable-version, sec3#m1-witness, sec3#branch-through-cut
REASON: assembly node plus the construction (3.6), splitting (3.7)-(3.8), uniqueness, measurability (AUTO-8)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2090:reduction-to-m
KIND: proof-region
SOURCE: source/paper.txt#thm:1.5#proof@L2087-L2090
DISPOSITION: NODE thm:1.5#reduction
REASON: unlabeled substantive claim: replacing M_{0,inf} by m_{0,inf}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:L2091:uniqueness
KIND: proof-region
SOURCE: source/paper.txt#thm:1.5#proof@L2091-L2093
DISPOSITION: NODE thm:1.5#uniqueness
REASON: unlabeled substantive claim: uniqueness from X(0)=0
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L2102:DW15
KIND: citation
SOURCE: source/paper.txt#prop:3.5#fn4@L2102-L2102
DISPOSITION: NODE ext:dw15-cone, prop:3.5#dw15-bound
REASON: footnote 4 citation (inside the proof of Prop 3.5, page footer of the Thm 1.5 proof)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:cite:L2103:DW15
KIND: citation
SOURCE: source/paper.txt#prop:3.5#fn4@L2103-L2103
DISPOSITION: NODE ext:dw15-cone, prop:3.5#dw15-bound
REASON: footnote 4 citation: V(x) positive for x in K^+
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.6
KIND: display
SOURCE: source/paper.txt#thm:1.5#proof@L2112-L2113
DISPOSITION: NODE thm:1.5#define-X
REASON: (3.6) definition of X(k)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.7
KIND: display
SOURCE: source/paper.txt#thm:1.5#proof@L2124-L2128
DISPOSITION: NODE thm:1.5#splitting
REASON: (3.7) splitting at the cut vertex
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.8
KIND: display
SOURCE: source/paper.txt#thm:1.5#proof@L2132-L2132
DISPOSITION: NODE thm:1.5#splitting
REASON: (3.8) the same for k'
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:heading:L2136
KIND: heading
SOURCE: source/paper.txt#sec3.2@L2136-L2140
DISPOSITION: EXCLUDED
REASON: heading and one-sentence section introduction
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:definition:3.7
KIND: definition
SOURCE: source/paper.txt#def:3.7@L2142-L2153
DISPOSITION: NODE def:3.7, def:3.7#leftmost-well-defined
REASON: Def 3.7 (AUTO-12 ordinary node) and the well-definedness of the leftmost infinite geodesic (SOURCE_GAP)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:corollary:3.8
KIND: corollary
SOURCE: source/paper.txt#cor:3.8@L2157-L2161
DISPOSITION: NODE cor:3.8
REASON: statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L2162
KIND: proof-region
SOURCE: source/paper.txt#cor:3.8#proof@L2162-L2184
DISPOSITION: NODE cor:3.8#geodesics-nested, cor:3.8#infinite-geodesic, sec3#branch-through-cut, sec3#m1-witness
REASON: construction of P_k as the limit of leftmost finite geodesics
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:figure:16
KIND: display
SOURCE: source/paper.txt#fig:16@L2169-L2171
DISPOSITION: EXCLUDED
REASON: illustration for Cor 3.10; its content is in the text of the proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:corollary:3.9
KIND: corollary
SOURCE: source/paper.txt#cor:3.9@L2185-L2193
DISPOSITION: NODE cor:3.9
REASON: statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L2194
KIND: proof-region
SOURCE: source/paper.txt#cor:3.9#proof@L2194-L2203
DISPOSITION: NODE cor:3.9#visits-once, cor:3.9#containment, cor:3.9#leftmost-identification
REASON: three steps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:corollary:3.10
KIND: corollary
SOURCE: source/paper.txt#cor:3.10@L2204-L2208
DISPOSITION: NODE cor:3.10
REASON: statement
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L2209
KIND: proof-region
SOURCE: source/paper.txt#cor:3.10#proof@L2209-L2226
DISPOSITION: NODE cor:3.10#coalescence, cor:3.10#busemann-length-difference
REASON: coalescence and the length identity
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:lemma:3.11
KIND: lemma
SOURCE: source/paper.txt#lem:3.11@L2227-L2240
DISPOSITION: NODE lem:3.11
REASON: statement and the note on singly vs doubly oriented red edges (L2236-2240)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:proof:L2241
KIND: proof-region
SOURCE: source/paper.txt#lem:3.11#proof@L2241-L2273
DISPOSITION: NODE lem:3.11#vertex-membership, lem:3.11#m1-witness, lem:3.11#apply-2.13, lem:3.11#chain-limit, lem:3.11#first-exit
REASON: V(m) membership; witness m_1(k); application of Lemma 2.13; limit; first exit time
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.9
KIND: display
SOURCE: source/paper.txt#lem:3.11#proof@L2257-L2257
DISPOSITION: NODE lem:3.11#apply-2.13
REASON: (3.9) time-pair chain up to j(m)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet

ITEM: inv:eq:3.10
KIND: display
SOURCE: source/paper.txt#lem:3.11#proof@L2261-L2261
DISPOSITION: NODE lem:3.11#chain-limit
REASON: (3.10) infinite chain
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-C/sonnet
REVIEWER: reviewer-C/sonnet
