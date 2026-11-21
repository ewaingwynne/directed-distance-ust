# Extraction packet: slice A (source/paper.txt:L88-L1215, Sections 1 and 2.1-2.3)

EXTRACTOR: extractor-A/sonnet

## Nodes

NODE: ext:mullin-bijection
KIND: external
TITLE: Mullin bijection (cited)
STATEMENT_SOURCE: external:Mul67#bijection
PROOF_SOURCE: external:Mul67#proof
CONTRACT_ID: ext.Mul67.bijection
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the Mullin construction is a bijection between walks of 2n steps with increments (2.1), started and stopped at (0,0) and staying in the closed first quadrant, and ST maps with n edges (statement of Theorem 2.2)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited as [Mul67, Ber07, She16] (Theorem 2.2 header, L860; L297, L758, L856). The generalised walks of Sections 2.1-2.2 are treated in the paper itself (Definitions 2.1, 2.4, 2.6, Proposition 2.7), not cited. R1: only the walk-to-map direction (injectivity) is formalized; surjectivity onto abstract ST maps is a coverage gap, not a Lean deliverable.

NODE: ext:local-limit
KIND: external
TITLE: Benjamini-Schramm local limit of UST maps (cited)
STATEMENT_SOURCE: external:She16#local-limit
PROOF_SOURCE: external:She16#proof
CONTRACT_ID: ext.She16.local-limit
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: The Benjamini-Schramm local limit of finite UST maps exists and equals the UIST map encoded by the bi-infinite Mullin procedure
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited as [She16, Che17] (L260, L335, L305-306). R1: not formalized; Lean models the UIST/FUIST map by the walk-built FUI Mullin map instead.

NODE: ext:whitt-fclt
KIND: external
TITLE: Heavy-tailed functional CLT (cited)
STATEMENT_SOURCE: external:Whi02#thm4.5.1-4.5.3
PROOF_SOURCE: external:Whi02#proof
CONTRACT_ID: ext.Whi02.thm4.5.1-4.5.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: increments i.i.d. and independent of the index; P[xi >= x] regularly varying of index -alpha with alpha in (1,2) and the opposite tail of smaller order (spectrally positive case), mean zero (centering for alpha > 1)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the rescaled partial-sum processes converge in law in the J1 Skorokhod topology on D[0,inf) to a strictly alpha-stable Levy process with only upward jumps
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cited as [Whi02, Theorems 4.5.1-4.5.3] (L527). The hypotheses are discharged at thm:1.6#positive-half (i.i.d. from 1.7.1 and 1.7.2, upper tail and mean zero from 1.8, lower tail from 1.7.3) and at thm:1.6#negative-half (reversed increments: tails from (1.9) and 1.7.4).

NODE: def:Step
KIND: definition
TITLE: Walk increments (2.2)
STATEMENT_SOURCE: source/paper.txt#eq2.2@L792-L795
PROOF_SOURCE: -
CONTRACT_ID: paper.Step
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: Step = {(1,0),(0,1),(-1,0),(0,-1)} (four increments of the Mullin walk, eq (1.2), (2.1), (2.2))
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Walk/Step.lean
FROZEN_DECL: DirectedUST.Step
FROZEN_ANCHOR_ID: def.Step.v1
FROZEN_ABI_SHA256: 039b70ade4c5a75b052187ad8aecf3117704ca29531138404cb640fb5cabc1c4
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Source items eq 1.2, 2.1, 2.2. Anchor source item range per anchor-table L792-830.

NODE: def:1.1
KIND: definition
TITLE: ST map, dual ST map (Definition 1.1)
STATEMENT_SOURCE: source/paper.txt#def1.1@L149-L182
PROOF_SOURCE: -
CONTRACT_ID: S1.def-1.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: M connected graph embedded in the sphere (self-loops and multiple edges allowed); T a spanning tree of M (connected, acyclic, same vertex set); root edge e a directed edge
SOURCE_QUANTIFIERS: root directed edge e of M; dual map M*, dual root edge e* crossing e from right to left
SOURCE_CONCLUSION: (M,e,T) is an ST map with root vertex r (terminal vertex of e); the dual ST map (M*,e*,T*) has T* = dual edges whose primal edge is not in T; r* = face on the left of e
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Includes planar-map conventions L90-91, L149-157 (directed edges, dual map). Not itself a Lean anchor: R1 builds UST maps from walks (def:ustWalkLaw).

NODE: def:1.2
KIND: definition
TITLE: Orientation of an ST map by contour exploration (Definition 1.2, directed planar map)
STATEMENT_SOURCE: source/paper.txt#def1.2@L185-L229
PROOF_SOURCE: -
CONTRACT_ID: S1.def-1.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ST map (M,e,T); face f to the left of e, corner of f at the terminal vertex r; contour exploration winds counterclockwise around T, crossing every edge not in T exactly twice
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E = (every tree edge doubly oriented) union (every non-tree edge singly oriented from its first to its second contour crossing); (M,e,T,E) directed ST map
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:1.1
ROUTES: -
ROUTE_FOR: -
EDGE: def:1.1 | source/paper.txt#def1.2@L198-L209 | contour exploration and orientation are defined on an ST map of Definition 1.1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Covers directed planar maps, doubly/singly oriented edges, corner, contour exploration (L185-209) and (1.1). Source audit S1-Q3/S1-Q4: left/right root conventions differ between Def 1.2 and 1.4 (harmless); crossing point = crossing near the endpoint, formalizer takes the dart crossed first by the contour. R1: the Lean orientation is def:orientation of the walk-built map.

NODE: def:1.3
KIND: definition
TITLE: Directed path, directed cycle (Definition 1.3)
STATEMENT_SOURCE: source/paper.txt#def1.3@L239-L253
PROOF_SOURCE: -
CONTRACT_ID: S1.def-1.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: directed planar map (M,E)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: directed path P: [1,|P|] cap Z -> E, |P| in Z>=0 cup {infinity}, initial vertex of P(k) = terminal vertex of P(k-1); length 0 path = a vertex; directed cycle = finite directed path starting and ending at the same vertex
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Path part of Definition 1.3 (L239-244) and directed cycle (L251-253).

NODE: def:sdpE
KIND: definition
TITLE: Shortest directed path length SDP (Definition 1.3)
STATEMENT_SOURCE: source/paper.txt#def1.3-sdp@L245-L249
PROOF_SOURCE: -
CONTRACT_ID: paper.sdpE
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: directed planar map (M,E); vertices x, x'
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: SDP(x,x') = length of the shortest directed path from x to x', and infinity if there is none
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Probability/SdpE.lean
FROZEN_DECL: DirectedUST.sdpE
FROZEN_ANCHOR_ID: def.sdpE.v1
FROZEN_ABI_SHA256: e2903e7f632cb38fc6c1956cb17ab5c717275b3d83b06e3846d2e76d7d23a6e2
DEPS: def:1.3
ROUTES: -
ROUTE_FOR: -
EDGE: def:1.3 | source/paper.txt#def1.3-sdp@L245-L249 | SDP is the minimum length over directed paths of Definition 1.3
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Lean value in ENNReal-style extended nonneg reals (infinity for unreachable).

NODE: def:planar-map-boundary
KIND: definition
TITLE: Planar map with boundary, triangulation, size, cw/ccw convention
STATEMENT_SOURCE: source/paper.txt#planar-map-boundary@L775-L789
PROOF_SOURCE: -
CONTRACT_ID: S1.def-planar-map-boundary
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: planar map M; distinguished (external, unbounded) face
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: boundary = boundary of the external face; perimeter = degree of the external face; triangle = face of degree 3; triangulation = connected planar map with boundary all of whose non-external faces are triangles; size s = number of non-external triangles; traversing a simple loop counterclockwise (resp. clockwise) = the unbounded component stays to the right (resp. left) (L892-894)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Includes the loop orientation convention at L892-894 and L1219-1221. S1-Q1: t_0 is a single edge whose external face has degree 2 (2-gon) for Def 2.1 to make sense.

NODE: def:half-edge-map
KIND: definition
TITLE: Planar map with boundary and half edges; corners; spanning tree on it
STATEMENT_SOURCE: source/paper.txt#half-edge-map@L970-L983
PROOF_SOURCE: -
CONTRACT_ID: S1.def-half-edge-map
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: planar map M with boundary; any number of half edges attached at apexes of corners of the external face, pairwise disjoint except at the apex
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: corner of the external face = prime end with apex a vertex (apex is never the free end of a half edge); an ST on M-hat is a connected acyclic subgraph on the same vertex set not containing half edges
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:planar-map-boundary
ROUTES: -
ROUTE_FOR: -
EDGE: def:planar-map-boundary | source/paper.txt#half-edge-map@L970-L976 | half edges are added to the corners of the external face of a planar map with boundary
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: L198-201 define corners and apex; L970-983 the half-edge generalization.

NODE: def:MullinTriangulation.ofWalk
KIND: definition
TITLE: Mullin procedure f1 (Definition 2.1)
STATEMENT_SOURCE: source/paper.txt#def2.1@L792-L855
PROOF_SOURCE: -
CONTRACT_ID: paper.MullinTriangulation.ofWalk
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n >= 0; Z: {0..n} -> Z^2 with increments in Step (2.2)
SOURCE_QUANTIFIERS: Z (only the increments matter)
SOURCE_CONCLUSION: triangulations (t_j)_{0<=j<=n} with no self loops: t_0 = green edge with red u_0 and blue v_0, active edge lambda_0; step E=(1,0): new red vertex u_j, red edge u_j u_{j-1}, green lambda_j = u_j v_{j-1}; N=(0,1): new blue vertex v_j, blue edge v_j v_{j-1}, green lambda_j = v_j u_{j-1}; W=(-1,0): preceding edge of lambda_{j-1} (sharing u_{j-1}; at j=1 it is lambda_0) is red (x,u_{j-1}) => green x v_{j-1} (u_j = x), else new red u_j with yellow edge u_j u_{j-1} and green lambda_j = u_j v_{j-1}; S=(0,-1): following edge (sharing v_{j-1}; lambda_0 at j=1) blue (y,v_{j-1}) => green y u_{j-1}, else new blue v_j with purple edge and green lambda_j = v_j u_{j-1}; t_j has size j and is a Mullin triangulation
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Triangulation/MullinTriangulation_ofWalk.lean
FROZEN_DECL: DirectedUST.MullinTriangulation.ofWalk
FROZEN_ANCHOR_ID: def.MullinTriangulation.ofWalk.v1
FROZEN_ABI_SHA256: 40e4ae34663ba23d293f0289aba50d32debaa458439611bc7dad7ca2b4ccbdf8
DEPS: def:Step, def:planar-map-boundary
ROUTES: -
ROUTE_FOR: -
EDGE: def:Step | source/paper.txt#def2.1@L792-L795 | the steps of Z are the four increments of (2.2)
EDGE: def:planar-map-boundary | source/paper.txt#def2.1@L797-L804 | t_j are triangulations with boundary of the stated size
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor = f1 (list of increments xs). Properties (1)-(3), no self loops, and Lemma 2.3 are separate nodes. The maps depend only on increments (L853-855).

NODE: claim:mullin-no-loops
KIND: claim
TITLE: Mullin triangulations have no self loops
STATEMENT_SOURCE: source/paper.txt#def2.1-noloops@L797-L799
PROOF_SOURCE: source/paper.txt#def2.1-noloops@L797-L799
CONTRACT_ID: S1.claim-mullin-no-loops
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z walk with increments in Step
SOURCE_QUANTIFIERS: n >= 0, all j <= n
SOURCE_CONCLUSION: t_j has no self loops (multiple edges allowed)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:MullinTriangulation.ofWalk
ROUTES: -
ROUTE_FOR: -
EDGE: def:MullinTriangulation.ofWalk | source/paper.txt#def2.1-noloops@L797-L799 | property asserted for the output of the procedure by induction on the cases (1)-(2)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-Q1 (asserted inside Definition 2.1 without proof; AUTO-1 OQ4: loop-freeness is a lemma, not an anchor; check that case (2)(i) x != v-type endpoints).

NODE: claim:mullin-prop-1
KIND: claim
TITLE: Mullin triangulation property (1): vertex and edge colours
STATEMENT_SOURCE: source/paper.txt#mullin-properties@L894-L898
PROOF_SOURCE: source/paper.txt#mullin-properties@L894-L898
CONTRACT_ID: S1.claim-mullin-prop-1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t finite Mullin triangulation
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: all vertices red or blue; an edge with two red endpoints is red or yellow; two blue endpoints blue or purple; one red and one blue endpoint green
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:MullinTriangulation.ofWalk
ROUTES: -
ROUTE_FOR: -
EDGE: def:MullinTriangulation.ofWalk | source/paper.txt#mullin-properties@L894-L898 | colours are read off the construction cases of Definition 2.1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 (Properties (1)-(3) stated without proof; routine induction on j, verified numerically in S1).

NODE: claim:mullin-prop-2
KIND: claim
TITLE: Mullin triangulation property (2): six boundary arcs in clockwise order
STATEMENT_SOURCE: source/paper.txt#mullin-properties@L899-L915
PROOF_SOURCE: source/paper.txt#mullin-properties@L899-L915
CONTRACT_ID: S1.claim-mullin-prop-2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t finite Mullin triangulation
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: boundary of t splits into six consecutive monochromatic arcs (possibly single vertices): lambda_0, then from u_0 clockwise a yellow arc, a red arc, the active edge, a blue arc, a purple arc, back to lambda_0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:MullinTriangulation.ofWalk, claim:mullin-prop-1
ROUTES: -
ROUTE_FOR: -
EDGE: def:MullinTriangulation.ofWalk | source/paper.txt#mullin-properties@L899-L904 | each step of Definition 2.1 preserves the arc structure
EDGE: claim:mullin-prop-1 | source/paper.txt#mullin-properties@L899-L904 | arc colours use the colour classes of property (1)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 (asserted without proof; induction on j; in case W(ii) the red arc is empty, in S(ii) the blue arc is empty).

NODE: claim:mullin-prop-3
KIND: claim
TITLE: Mullin triangulation property (3): red/yellow and blue/purple spanning trees
STATEMENT_SOURCE: source/paper.txt#mullin-properties@L916-L917
PROOF_SOURCE: source/paper.txt#mullin-properties@L916-L917
CONTRACT_ID: S1.claim-mullin-prop-3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t finite Mullin triangulation
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: red and yellow edges form a tree spanning all red vertices; blue and purple edges form a tree spanning all blue vertices
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:MullinTriangulation.ofWalk, claim:mullin-prop-2
ROUTES: -
ROUTE_FOR: -
EDGE: def:MullinTriangulation.ofWalk | source/paper.txt#mullin-properties@L916-L917 | trees are built step by step in Definition 2.1
EDGE: claim:mullin-prop-2 | source/paper.txt#mullin-properties@L916-L917 | the new red (blue) vertex attaches along an arc edge
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 (asserted without proof). The remark L919-920 that (1)-(3) characterize Mullin triangulations is not used and excluded.

NODE: def:mullin-terminology
KIND: definition
TITLE: Red/blue/yellow/purple triangles and boundary arc notation
STATEMENT_SOURCE: source/paper.txt#mullin-terminology@L921-L940
PROOF_SOURCE: -
CONTRACT_ID: S1.def-mullin-terminology
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t finite Mullin triangulation
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: each triangle has exactly two green edges and is named by its third edge colour; lambda_0 = starting edge; yellow arc = lower-left boundary, red arc = upper-left, purple arc = lower-right, blue arc = upper-right; #D = number of edges of the arc D
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: claim:mullin-prop-2
ROUTES: -
ROUTE_FOR: -
EDGE: claim:mullin-prop-2 | source/paper.txt#mullin-terminology@L921-L940 | names refer to the six arcs of property (2)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Notation: lower-left = yellow, upper-left = red, lower-right = purple, upper-right = blue (macro dictionary of S1).

NODE: lem:2.3
KIND: lemma
TITLE: Boundary lengths of t_n (Lemma 2.3)
STATEMENT_SOURCE: source/paper.txt#lem2.3@L943-L954
PROOF_SOURCE: source/paper.txt#lem2.3-proof@L956-L956
CONTRACT_ID: S1.lem-2.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z=(L,R): {0..n}->Z^2 with increments in Step, Z(0)=(0,0); t_n the Mullin triangulation of Z
SOURCE_QUANTIFIERS: n >= 0; Z
SOURCE_CONCLUSION: #lower-left = -min_{0<=j<=n} L(j); #lower-right = -min R; #upper-left = L(n) - min L; #upper-right = R(n) - min R
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:MullinTriangulation.ofWalk, claim:mullin-prop-2, def:mullin-terminology
ROUTES: -
ROUTE_FOR: -
EDGE: def:MullinTriangulation.ofWalk | source/paper.txt#lem2.3-proof@L956-L956 | induction over the steps of the Mullin procedure
EDGE: claim:mullin-prop-2 | source/paper.txt#lem2.3-proof@L956-L956 | arc lengths change by the step rule on the six-arc structure
EDGE: def:mullin-terminology | source/paper.txt#lem2.3@L940-L942 | statement uses the arc notation #D
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Proof is the single sentence "follows from the definition ... and an induction" (L956). Includes eq (2.8), (2.9). Checked numerically in S1.

NODE: thm:2.2#construction
KIND: step
TITLE: Theorem 2.2 (1),(2),(4): the black edges, map M and tree T from t_2n
STATEMENT_SOURCE: source/paper.txt#thm2.2@L875-L885
PROOF_SOURCE: source/paper.txt#thm2.2@L875-L885
CONTRACT_ID: S1.thm-2.2-construction
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z quadrant excursion of length 2n; t_2n its Mullin triangulation
SOURCE_QUANTIFIERS: n >= 0
SOURCE_CONCLUSION: every blue edge of t_2n lies in two triangles each with exactly one red vertex; joining those red vertices by a black edge crossing only that blue edge gives M with vertices = red vertices, edges = red edges and black edges; T = the red edges is a spanning tree of M with n edges
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:MullinTriangulation.ofWalk, lem:2.3, claim:mullin-prop-1, claim:mullin-prop-3
ROUTES: -
ROUTE_FOR: -
EDGE: def:MullinTriangulation.ofWalk | source/paper.txt#thm2.2@L866-L868 | t_2n is the Mullin triangulation of Z
EDGE: claim:mullin-prop-1 | source/paper.txt#thm2.2@L875-L878 | colour of triangles and the unique red vertex of each blue triangle
EDGE: claim:mullin-prop-3 | source/paper.txt#thm2.2@L885-L886 | red edges form a spanning tree of the red vertices
EDGE: lem:2.3 | source/paper.txt#thm2.2@L875-L878 | for a quadrant excursion min L = min R = 0 and L(2n) = R(2n) = 0, so all four boundary arcs are empty and every blue edge lies in two triangles
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier change t_2n -> ST map. SOURCE_GAP: S1 (unproved bridge; counts n edges verified numerically). R1: only the walk -> ST map direction.

NODE: thm:2.2#boundary
KIND: step
TITLE: Theorem 2.2 (3): boundary of t_2n is {u,v}
STATEMENT_SOURCE: source/paper.txt#thm2.2@L881-L882
PROOF_SOURCE: source/paper.txt#thm2.2@L881-L882
CONTRACT_ID: S1.thm-2.2-boundary
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z quadrant excursion of length 2n (starts and ends at (0,0), stays in [0,infty)^2)
SOURCE_QUANTIFIERS: n >= 0
SOURCE_CONCLUSION: the boundary of t_2n contains only one red vertex u and one blue vertex v; v lies in the interior of a face f of M
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.3, claim:mullin-prop-2, thm:2.2#construction
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.3 | source/paper.txt#thm2.2@L881-L882 | min L = min R = 0 and L(2n) = R(2n) = 0 make all four boundary arcs empty
EDGE: claim:mullin-prop-2 | source/paper.txt#thm2.2@L881-L882 | only lambda_0 and lambda_2n remain on the boundary
EDGE: thm:2.2#construction | source/paper.txt#thm2.2@L881-L883 | the face f is a face of the map M of the construction
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Implicit step (not spelled out in the source).

NODE: thm:2.2#root-edge
KIND: step
TITLE: Theorem 2.2 (3): root dart (local erratum AUTO-2)
STATEMENT_SOURCE: source/paper.txt#thm2.2@L882-L884
PROOF_SOURCE: source/paper.txt#thm2.2@L882-L884
CONTRACT_ID: S1.thm-2.2-root-edge
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as thm:2.2#boundary
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the root directed edge e of M is the dart at the corner C^1 = C^2 of f at u that contains lambda_0 (printed: unique directed edge incident to f with f on its left and terminal vertex u)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:2.2#boundary, thm:2.2#construction
ROUTES: -
ROUTE_FOR: -
EDGE: thm:2.2#boundary | source/paper.txt#thm2.2@L882-L884 | u, v and f come from the boundary description
EDGE: thm:2.2#construction | source/paper.txt#thm2.2@L882-L884 | darts of M
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-P1 (AUTO-2): the printed root dart is not unique when u is a cut vertex; read as the dart of the corner containing lambda_0. No anchor depends on the root.

NODE: thm:2.2
KIND: theorem
TITLE: Mullin bijection (Theorem 2.2)
STATEMENT_SOURCE: source/paper.txt#thm2.2@L860-L890
PROOF_SOURCE: external:Mul67#proof
CONTRACT_ID: S1.thm-2.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n >= 0; Z: {0..2n} -> Z^2 with increments in Step, Z(0)=Z(2n)=(0,0), Z in [0,infty)^2
SOURCE_QUANTIFIERS: n; Z
SOURCE_CONCLUSION: the Mullin procedure plus the construction (1)-(4) turns Z into an ST map (M,e,T) with n edges; the composition is a bijection between such walks and ST maps with n edges
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:2.2#construction, thm:2.2#boundary, thm:2.2#root-edge, ext:mullin-bijection
ROUTES: -
ROUTE_FOR: -
EDGE: thm:2.2#construction | source/paper.txt#thm2.2@L886-L888 | the ST map (M,e,T) of the statement
EDGE: thm:2.2#boundary | source/paper.txt#thm2.2@L881-L884 | root data
EDGE: thm:2.2#root-edge | source/paper.txt#thm2.2@L882-L884 | root edge of the ST map
EDGE: ext:mullin-bijection | source/paper.txt#thm2.2@L860-L861 | bijectivity is cited from [Mul67, Ber07, She16]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Statement cites the literature for the bijection; no proof in the paper. R1: surjectivity onto abstract ST maps not formalized. Eq (2.7).

NODE: def:ustWalkLaw
KIND: definition
TITLE: Law of the UST map walk (Definitions 1.1-1.2, R1)
STATEMENT_SOURCE: source/paper.txt#ust-map@L184-L184
PROOF_SOURCE: -
CONTRACT_ID: paper.ustWalkLaw
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z+
SOURCE_QUANTIFIERS: n
SOURCE_CONCLUSION: uniform law on quadrant excursions Z of length 2n (the UST map with n edges is the Mullin construction of Z)
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Probability/UstWalkLaw.lean
FROZEN_DECL: DirectedUST.ustWalkLaw
FROZEN_ANCHOR_ID: def.ustWalkLaw.v1
FROZEN_ABI_SHA256: 8258a46ec76df476b25800da1c9010884ce8eaf0459b55e93f0f5f7212f658bd
DEPS: def:Step, thm:2.2, def:1.2
ROUTES: -
ROUTE_FOR: -
EDGE: def:Step | source/paper.txt#ust-map@L299-L303 | the walk has increments (1.2), started and stopped at the origin, in the closed first quadrant
EDGE: thm:2.2 | source/paper.txt#ust-map@L295-L303 | the UST map with n edges is encoded by (and, R1, built from) the walk through the Mullin bijection of Theorem 2.2
EDGE: def:1.2 | source/paper.txt#ust-map@L234-L236 | the directed UST map carries the orientation of Definition 1.2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: R1: UST map identified through the walk. Source items: L184 (UST map), L234-237 (directed UST map).

NODE: def:walkLaw
KIND: definition
TITLE: Law of the one-sided infinite simple random walk (Section 2.7)
STATEMENT_SOURCE: source/paper.txt#walk-law@L1817-L1830
PROOF_SOURCE: -
CONTRACT_ID: paper.walkLaw
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: law on increment sequences N -> Step: i.i.d. uniform on the four steps (one-sided simple random walk on Z^2 from (0,0))
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Probability/WalkLaw.lean
FROZEN_DECL: DirectedUST.walkLaw
FROZEN_ANCHOR_ID: def.walkLaw.v1
FROZEN_ABI_SHA256: c5f7bb664233dd98c59b4c23fe98ee5fc3fd457fcb30a14929e7306fc1ce0a10
DEPS: def:Step
ROUTES: -
ROUTE_FOR: -
EDGE: def:Step | source/paper.txt#walk-law@L1821-L1824 | increments in (2.26)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Anchor-table range L1817-1840 lies in slice B; the walk is introduced at (2.26) L1821-1824 and L1910-1912. Frozen docstring points to eq (2.19) which is Lemma 2.18 context in slice B.

NODE: def:uniformWalk
KIND: definition
TITLE: Law of the uniform walk, hence uniform Mullin map (via Prop 2.7)
STATEMENT_SOURCE: source/paper.txt#uniform-mullin-map@L1047-L1057
PROOF_SOURCE: -
CONTRACT_ID: paper.uniformWalk
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n >= 0
SOURCE_QUANTIFIERS: n
SOURCE_CONCLUSION: uniform law on walks of n steps with increments in Step starting at (0,0); the uniform Mullin map of size n is the image of this law under f2 f1 (Proposition 2.7)
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Probability/UniformWalk.lean
FROZEN_DECL: DirectedUST.uniformWalk
FROZEN_ANCHOR_ID: def.uniformWalk.v1
FROZEN_ABI_SHA256: cce9b16f0c75cf315752816e6f3107b8f15c338a70f0af0901049862cec40959
DEPS: def:Step
ROUTES: -
ROUTE_FOR: -
EDGE: def:Step | source/paper.txt#uniform-mullin-map@L1056-L1057 | walks of n steps
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Uses the bijection of prop:2.7 only at the consumer lem:2.10 (not here). Source items L1047 and L1200-1202 (uniform / directed uniform Mullin map).

NODE: def:mullinMap
KIND: definition
TITLE: Mullin map f2 (Definition 2.4)
STATEMENT_SOURCE: source/paper.txt#def2.4@L985-L1008
PROOF_SOURCE: -
CONTRACT_ID: paper.mullinMap
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t finite Mullin triangulation (here: of an increment list xs)
SOURCE_QUANTIFIERS: t
SOURCE_CONCLUSION: each blue/purple triangle gets a black half edge from its red vertex to the midpoint of its blue/purple edge; half edges sharing a midpoint pair into a black edge; M has vertices = red vertices, edges = red and yellow (recoloured red) edges, black edges and black half edges; T = red edges; C^1, C^2 = corners of the external face containing the starting and active edge; v = common vertex of lower-left and upper-left arcs; e = half edge of the last blue triangle clockwise from the active edge, or empty; the 6-tuple (M,T,C^1,C^2,v,e) is a Mullin map
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/MullinMap/MullinMap.lean
FROZEN_DECL: DirectedUST.mullinMap
FROZEN_ANCHOR_ID: def.mullinMap.v1
FROZEN_ABI_SHA256: 13cc58c70ca0465e50e7b7b661fa6f019f0c62bf7509f03b8adae1ea8ae54c12
DEPS: def:MullinTriangulation.ofWalk, def:half-edge-map, def:mullin-terminology
ROUTES: -
ROUTE_FOR: -
EDGE: def:MullinTriangulation.ofWalk | source/paper.txt#def2.4@L985-L986 | f2 is applied to the Mullin triangulation of the walk
EDGE: def:half-edge-map | source/paper.txt#def2.4@L989-L997 | M is a planar map with boundary and half edges
EDGE: def:mullin-terminology | source/paper.txt#def2.4@L997-L1006 | the arcs lower-left/upper-left/lower-right/upper-right are used to place v and e
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Lean value is the point map for the empty walk. Source audit: S1-Q2.

NODE: claim:mullin-map-wellposed
KIND: claim
TITLE: Definition 2.4 is well posed: T is an ST, arcs form a branch, corners and marks
STATEMENT_SOURCE: source/paper.txt#def2.4-wellposed@L985-L1006
PROOF_SOURCE: source/paper.txt#def2.4-wellposed@L985-L1006
CONTRACT_ID: S1.claim-mullin-map-wellposed
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: t finite Mullin triangulation
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: a blue/purple triangle has a unique red vertex and a unique blue or purple edge; T is an ST on M; the lower-left and upper-left arcs together form a branch of T on the boundary; C^1, C^2 are the corners of the external face containing the starting edge and the active edge; the upper-right and lower-right arcs correspond to the black half edges on the boundary and e is well defined
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:mullinMap, claim:mullin-prop-1, claim:mullin-prop-2, claim:mullin-prop-3, claim:mullin-no-loops
ROUTES: -
ROUTE_FOR: -
EDGE: def:mullinMap | source/paper.txt#def2.4-wellposed@L997-L1006 | the data of Definition 2.4
EDGE: claim:mullin-prop-1 | source/paper.txt#def2.4-wellposed@L985-L988 | triangle colour classes
EDGE: claim:mullin-prop-2 | source/paper.txt#def2.4-wellposed@L998-L1006 | the six arcs
EDGE: claim:mullin-prop-3 | source/paper.txt#def2.4-wellposed@L997-L998 | red and yellow edges form a tree
EDGE: claim:mullin-no-loops | source/paper.txt#def2.4-wellposed@L985-L988 | no self loops: each blue or purple triangle has a unique red vertex and a unique blue or purple edge, so the black half edges are well defined
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 (Def 2.4 facts (i)-(v) asserted without proof: "Then T is an ST on M", branch claim, correspondence of half edges with arcs).

NODE: def:MullinVertex
KIND: definition
TITLE: Vertices of the Mullin map (red vertices of t_n)
STATEMENT_SOURCE: source/paper.txt#def2.4-vertices@L989-L990
PROOF_SOURCE: -
CONTRACT_ID: paper.MullinVertex
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: xs list of steps
SOURCE_QUANTIFIERS: xs
SOURCE_CONCLUSION: vertices of the Mullin map m_n encoded by xs are exactly the red vertices of t_n (vertex 0 = u_0 is red)
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/MullinMap/MullinVertex.lean
FROZEN_DECL: DirectedUST.MullinVertex
FROZEN_ANCHOR_ID: def.MullinVertex.v1
FROZEN_ABI_SHA256: bdb502dac59a382a0a9861def3fa894e8362f31344529a6b9e4a356bc808f352
DEPS: def:MullinTriangulation.ofWalk
ROUTES: -
ROUTE_FOR: -
EDGE: def:MullinTriangulation.ofWalk | source/paper.txt#def2.4-vertices@L989-L990 | red vertices of t_n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Anchor-table range L239-260 (vertices of the directed UST map); the defining text is L989-990 (vertex set of M = red vertices of t). Colour of vertices from def:MullinTriangulation.ofWalk.

NODE: def:MMap.IsMullin
KIND: definition
TITLE: Intrinsic Mullin map (Definition 2.5)
STATEMENT_SOURCE: source/paper.txt#def2.5@L1014-L1028
PROOF_SOURCE: -
CONTRACT_ID: paper.MMap.IsMullin
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: m = (M,T,C^1,C^2,v,e) with (1) M planar map with boundary and half edges; (2) T an ST on M; (3) C^1, C^2 corners of the external face with apexes x_1, x_2 and the clockwise arc of the boundary from x_1 to x_2 containing no half edge, all of whose edges lie in T (AUTO-3: and the arc is a simple path); (4) v a vertex on that arc; (5) e empty or a half edge (empty if M has no half edges)
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/MullinMap/MMap_IsMullin.lean
FROZEN_DECL: DirectedUST.MMap.IsMullin
FROZEN_ANCHOR_ID: def.MMap.IsMullin.v1
FROZEN_ABI_SHA256: 2f58273dae388121b468ae7294ea1071e68f94cecd230b2fbb96a0dcb8f3c3bf
DEPS: def:half-edge-map
ROUTES: -
ROUTE_FOR: -
EDGE: def:half-edge-map | source/paper.txt#def2.5@L1014-L1018 | M, T of Definition 2.5(1),(2) live on planar maps with boundary and half edges
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-3 / S1-P2 (E3): the arc is read as a simple path; without it Def 2.5 admits non-images of f2. Point map for the empty case in Lean.

NODE: def:MMap.size
KIND: definition
TITLE: Size of a Mullin map (Definition 2.5)
STATEMENT_SOURCE: source/paper.txt#def2.5-size@L1030-L1031
PROOF_SOURCE: -
CONTRACT_ID: paper.MMap.size
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Mullin map m
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: s(m) = 2 (number of edges of M) + number of half edges of M - number of edges of the arc
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/MullinMap/MMap_size.lean
FROZEN_DECL: DirectedUST.MMap.size
FROZEN_ANCHOR_ID: def.MMap.size.v1
FROZEN_ABI_SHA256: eb9d5895557324090172cc051ee61ea2cb4e38737fbfdb5596be5372e96ebc9e
DEPS: def:MMap.IsMullin
ROUTES: -
ROUTE_FOR: -
EDGE: def:MMap.IsMullin | source/paper.txt#def2.5-size@L1030-L1031 | the arc is the clockwise arc of Definition 2.5(3)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: def:MMap.Iso
KIND: definition
TITLE: Isomorphism of Mullin maps (Prop 2.7)
STATEMENT_SOURCE: source/paper.txt#mmap-iso@L1112-L1118
PROOF_SOURCE: -
CONTRACT_ID: paper.MMap.Iso
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Mullin maps m, m'
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: m and m' are isomorphic: a planar-map isomorphism (planar maps considered modulo orientation-preserving homeomorphisms) preserving T, C^1, C^2, v, e
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/MullinMap/MMap_Iso.lean
FROZEN_DECL: DirectedUST.MMap.Iso
FROZEN_ANCHOR_ID: def.MMap.Iso.v1
FROZEN_ABI_SHA256: 2c0546a6705de7e9e4a7116cc9f15689186fce59fa951bbf68669f0747f02808
DEPS: def:MMap.IsMullin
ROUTES: -
ROUTE_FOR: -
EDGE: def:MMap.IsMullin | source/paper.txt#mmap-iso@L1112-L1118 | iso respects the six-tuple structure
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Implicit in the source: maps are taken modulo homeomorphism (L90-91, L149); Prop 2.7 treats Mullin maps as isomorphism classes.

NODE: def:contour-exploration
KIND: definition
TITLE: Contour exploration of a Mullin map
STATEMENT_SOURCE: source/paper.txt#contour@L1062-L1067
PROOF_SOURCE: -
CONTRACT_ID: S1.def-contour-exploration
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Mullin map m of size n
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: eta_n winds counterclockwise around T keeping T on its left, starting at the corner C^1 and ending at the corner C^2; for an ST map it is the contour exploration of Definition 1.2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:MMap.IsMullin
ROUTES: -
ROUTE_FOR: -
EDGE: def:MMap.IsMullin | source/paper.txt#contour@L1062-L1067 | defined on the six-tuple of Definition 2.5
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1: when C^1 = C^2 the contour is a full cycle; Lean builds the contour as a path on corners.

NODE: claim:contour-visit-counts
KIND: claim
TITLE: Contour exploration visit counts
STATEMENT_SOURCE: source/paper.txt#contour@L1067-L1070
PROOF_SOURCE: source/paper.txt#contour@L1067-L1070
CONTRACT_ID: S1.claim-contour-visit-counts
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Mullin map m of size n
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: eta_n visits each edge of T minus the arc twice, each arc edge once, crosses each edge of M minus T twice, each half edge once; in total visits or crosses n edges/half edges
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:contour-exploration, def:MMap.size, def:MMap.IsMullin
ROUTES: -
ROUTE_FOR: -
EDGE: def:contour-exploration | source/paper.txt#contour@L1067-L1070 | counts refer to the contour
EDGE: def:MMap.size | source/paper.txt#contour@L1069-L1070 | total equals the size formula 2E + H - arc edges
EDGE: def:MMap.IsMullin | source/paper.txt#contour@L1067-L1070 | requires the arc to be a simple path
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-P2 (stated without proof; fails if the arc of Def 2.5(3) is not a simple path).

NODE: def:mullin-map-boundaries
KIND: definition
TITLE: Boundary pieces of a Mullin map
STATEMENT_SOURCE: source/paper.txt#mullin-map-boundaries@L1074-L1081
PROOF_SOURCE: -
CONTRACT_ID: S1.def-mullin-map-boundaries
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Mullin map m = (M,T,C^1,C^2,v,e)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: lower-left (resp. upper-left) = edges of the arc from x_1 to x_2 before (resp. after) v when traversing it from x_1 to x_2; lower-right = half edges visited after e (not including e) when started from C^2 and going around the boundary clockwise; upper-right = half edges visited before e (including e) in the same traversal; when e is empty all half edges are after e (all lower-right, upper-right empty); #D = number of edges or half edges of D; for m = f2(t) these correspond to the lower-left, upper-left, lower-right, upper-right arcs (yellow, red, purple, blue) of t
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:MMap.IsMullin, def:half-edge-map
ROUTES: -
ROUTE_FOR: -
EDGE: def:MMap.IsMullin | source/paper.txt#mullin-map-boundaries@L1074-L1080 | defined on Mullin maps
EDGE: def:half-edge-map | source/paper.txt#mullin-map-boundaries@L1076-L1078 | half edges of M
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Macro reading from source/arxiv-2609.22514v1/prelim.tex L213: \plr (underlined, lower-right) = after e not including e; \pur (overlined, upper-right) = before e including e. The extractor's text had the two swapped. The correspondence with the arcs of t (L1080-1081) is the step lem:2.8#boundary-correspondence. def:MMap.encodingWalk rules (3),(4) are already correct (upper-right gives (0,1), lower-right gives (0,-1)).

NODE: def:MMap.encodingWalk
KIND: definition
TITLE: Encoding walk f3 (Definition 2.6)
STATEMENT_SOURCE: source/paper.txt#def2.6@L1083-L1103
PROOF_SOURCE: -
CONTRACT_ID: paper.MMap.encodingWalk
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n >= 1; Mullin map m_n of size n
SOURCE_QUANTIFIERS: n; m_n
SOURCE_CONCLUSION: Z: {0..n} -> Z^2 from (0,0) with the j-th increment determined by the j-th visit/crossing X_j of the contour: (1,0) if first visit of an edge of T minus the arc or visit of an upper-left edge; (-1,0) if second visit or visit of a lower-left edge; (0,1) if first crossing of an edge of M minus T or crossing of a half edge of the upper-right piece; (0,-1) if second crossing of an edge of M minus T or crossing of a half edge of the lower-right piece
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/MullinMap/MMap_encodingWalk.lean
FROZEN_DECL: DirectedUST.MMap.encodingWalk
FROZEN_ANCHOR_ID: def.MMap.encodingWalk.v1
FROZEN_ABI_SHA256: 476ebecdfd9feadd15bbecd6f528df83f61f19e0c217b4adf3f541780b826b06
DEPS: def:contour-exploration, claim:contour-visit-counts, def:mullin-map-boundaries
ROUTES: -
ROUTE_FOR: -
EDGE: def:contour-exploration | source/paper.txt#def2.6@L1089-L1091 | X_1..X_n enumerate the visits/crossings of the contour
EDGE: claim:contour-visit-counts | source/paper.txt#def2.6@L1089-L1090 | the contour visits or crosses exactly n times
EDGE: def:mullin-map-boundaries | source/paper.txt#def2.6@L1093-L1103 | rules (1)-(4) distinguish arc and half edges by the boundary pieces
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Eq (2.10). Rule text read from TeX per S1: rules (1),(2) use the upper-left (red) and lower-left (yellow) pieces; rules (3),(4) the upper-right (blue) and lower-right (purple) pieces. Examples L1105-1110 excluded.

NODE: prop:2.7#image-is-mullin
KIND: step
TITLE: f2 f1 of a walk is an intrinsic Mullin map of the same size
STATEMENT_SOURCE: source/paper.txt#prop2.7@L1112-L1118
PROOF_SOURCE: source/paper.txt#prop2.7-proof@L1120-L1121
CONTRACT_ID: S1.prop-2.7-image-is-mullin
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: xs walk of n steps
SOURCE_QUANTIFIERS: xs
SOURCE_CONCLUSION: f2(f1(xs)) satisfies Definition 2.5 (including that the arc is a simple path) and has size n
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:mullinMap, claim:mullin-map-wellposed, def:MMap.IsMullin, def:MMap.size, claim:contour-visit-counts
ROUTES: -
ROUTE_FOR: -
EDGE: def:mullinMap | source/paper.txt#prop2.7-proof@L1120-L1121 | the map f2 f1(xs)
EDGE: claim:mullin-map-wellposed | source/paper.txt#prop2.7-proof@L1120-L1121 | T is an ST, arc is a branch of T
EDGE: def:MMap.IsMullin | source/paper.txt#prop2.7-proof@L1120-L1121 | conditions (1)-(5) of Definition 2.5 verified for the image
EDGE: def:MMap.size | source/paper.txt#prop2.7-proof@L1120-L1121 | size formula equals n
EDGE: claim:contour-visit-counts | source/paper.txt#prop2.7-proof@L1120-L1121 | size = number of contour moves
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-P2 (proof of Prop 2.7 is one line "follows from the definitions"; first claim of the Lean conjunct 1; AUTO-1).

NODE: prop:2.7#f3f2f1
KIND: step
TITLE: f3 f2 f1 = identity on walks
STATEMENT_SOURCE: source/paper.txt#prop2.7@L1112-L1118
PROOF_SOURCE: source/paper.txt#prop2.7-proof@L1120-L1121
CONTRACT_ID: S1.prop-2.7-f3f2f1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: xs walk of n steps
SOURCE_QUANTIFIERS: xs
SOURCE_CONCLUSION: encodingWalk(mullinMap xs) = xs; in particular f1, f2 are injective
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.7#image-is-mullin, def:MMap.encodingWalk, def:MullinTriangulation.ofWalk
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.7#image-is-mullin | source/paper.txt#prop2.7-proof@L1120-L1121 | f3 is applied to an intrinsic Mullin map
EDGE: def:MMap.encodingWalk | source/paper.txt#prop2.7-proof@L1120-L1121 | f3
EDGE: def:MullinTriangulation.ofWalk | source/paper.txt#prop2.7-proof@L1120-L1121 | induction on the Mullin procedure: the contour of m_j extends that of m_{j-1} and the last move reads off the last step
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-P2 (genuine induction hidden in "follows from the definitions"; this is the R1 core, verified for n <= 8).

NODE: prop:2.7#surjectivity
KIND: step
TITLE: f2 f1 f3 = identity up to isomorphism on intrinsic Mullin maps
STATEMENT_SOURCE: source/paper.txt#prop2.7@L1112-L1118
PROOF_SOURCE: source/paper.txt#prop2.7-proof@L1120-L1121
CONTRACT_ID: S1.prop-2.7-surjectivity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: intrinsic Mullin map m of size n
SOURCE_QUANTIFIERS: m
SOURCE_CONCLUSION: m is isomorphic to mullinMap(encodingWalk m) and the encoding walk has length s(m)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:MMap.encodingWalk, claim:contour-visit-counts, prop:2.7#f3f2f1, def:MMap.Iso
ROUTES: -
ROUTE_FOR: -
EDGE: def:MMap.encodingWalk | source/paper.txt#prop2.7-proof@L1120-L1121 | the walk f3(m)
EDGE: claim:contour-visit-counts | source/paper.txt#prop2.7-proof@L1120-L1121 | length of f3(m) equals the size
EDGE: prop:2.7#f3f2f1 | source/paper.txt#prop2.7-proof@L1120-L1121 | comparison of f2 f1 f3(m) with m through the injectivity direction
EDGE: def:MMap.Iso | source/paper.txt#prop2.7-proof@L1120-L1121 | the identity holds up to isomorphism
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-P2 (surjectivity of f2 f1 onto Definition 2.5 maps needs the simple-arc repair AUTO-3 and a reconstruction argument; AUTO-1 formalizes it in full).

NODE: prop:2.7#iso-invariance
KIND: step
TITLE: Encoding walk is invariant under isomorphism
STATEMENT_SOURCE: source/paper.txt#prop2.7@L1112-L1118
PROOF_SOURCE: source/paper.txt#prop2.7@L1112-L1118
CONTRACT_ID: S1.prop-2.7-iso-invariance
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: intrinsic Mullin maps m, m'
SOURCE_QUANTIFIERS: m, m'
SOURCE_CONCLUSION: m isomorphic to m' implies encodingWalk m = encodingWalk m'
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:MMap.encodingWalk, def:MMap.Iso
ROUTES: -
ROUTE_FOR: -
EDGE: def:MMap.encodingWalk | source/paper.txt#prop2.7@L1112-L1118 | f3 well defined on isomorphism classes
EDGE: def:MMap.Iso | source/paper.txt#prop2.7@L1112-L1118 | isomorphism preserves contour exploration and corners
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Implicit in "f3 is a mapping from the set of Mullin maps"; third conjunct of the Lean statement.

NODE: prop:2.7#bijections
KIND: step
TITLE: f1, f2, f3 are bijections
STATEMENT_SOURCE: source/paper.txt#prop2.7@L1116-L1118
PROOF_SOURCE: source/paper.txt#prop2.7-proof@L1120-L1121
CONTRACT_ID: S1.prop-2.7-bijections
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n >= 1
SOURCE_QUANTIFIERS: n
SOURCE_CONCLUSION: f3 f2 f1, f2 f1 f3, f1 f3 f2 are identities, so f1, f2, f3 are bijections between walks, Mullin triangulations and (isomorphism classes of) Mullin maps of size n
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:2.7#f3f2f1, prop:2.7#surjectivity
ROUTES: -
ROUTE_FOR: -
EDGE: prop:2.7#f3f2f1 | source/paper.txt#prop2.7-proof@L1120-L1121 | one of the three identities
EDGE: prop:2.7#surjectivity | source/paper.txt#prop2.7-proof@L1120-L1121 | the other two identities (f1 surjective onto Mullin triangulations by the definition of Mullin triangulation)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly of the three identities.

NODE: prop:2.7
KIND: proposition
TITLE: f1, f2, f3 are bijections (Proposition 2.7)
STATEMENT_SOURCE: source/paper.txt#prop2.7@L1112-L1118
PROOF_SOURCE: source/paper.txt#prop2.7-proof@L1120-L1121
CONTRACT_ID: paper.prop_2_7
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z+; f1 = Definition 2.1 from walks of n steps from (0,0) with increments (2.1) to Mullin triangulations of size n; f2 = Definition 2.4 from Mullin triangulations of size n to Mullin maps of size n; f3 = Definition 2.6 from Mullin maps of size n to such walks; Mullin maps are the intrinsic maps of Definition 2.5 read with the simple-arc repair (AUTO-3: the clockwise arc of the external boundary from C^1 to C^2 is a simple path) and are taken up to isomorphism (R1, AUTO-1)
SOURCE_QUANTIFIERS: n
SOURCE_CONCLUSION: f1, f2, f3 are bijections between walks of n steps, Mullin triangulations of size n and isomorphism classes of intrinsic Mullin maps of size n; in full (AUTO-1): (a) for every walk xs, f2 f1(xs) is an intrinsic Mullin map of size n and f3 f2 f1(xs) = xs; (b) every intrinsic Mullin map m has an encoding walk of length s(m) and is isomorphic to f2 f1 f3(m); (c) f3 is invariant under isomorphism of intrinsic Mullin maps
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Anchors/Prop_2_7.lean
FROZEN_DECL: DirectedUST.prop_2_7
FROZEN_ANCHOR_ID: thm.prop_2_7.v1
FROZEN_ABI_SHA256: 2f50efb1fcb79fb6960ffb72fa633f741d4dc5ad6ab65191ed09087ec4460c7f
DEPS: def:mullinMap, def:MMap.IsMullin, def:MMap.size, def:MMap.Iso, def:MMap.encodingWalk, prop:2.7#image-is-mullin, prop:2.7#f3f2f1, prop:2.7#surjectivity, prop:2.7#iso-invariance, prop:2.7#bijections
ROUTES: -
ROUTE_FOR: -
EDGE: def:mullinMap | source/paper.txt#prop2.7@L1112-L1115 | f2 f1
EDGE: def:MMap.IsMullin | source/paper.txt#prop2.7@L1115-L1117 | target of f2
EDGE: def:MMap.size | source/paper.txt#prop2.7@L1112-L1118 | size n
EDGE: def:MMap.Iso | source/paper.txt#prop2.7@L1115-L1118 | bijection onto isomorphism classes
EDGE: def:MMap.encodingWalk | source/paper.txt#prop2.7@L1115-L1118 | f3
EDGE: prop:2.7#image-is-mullin | source/paper.txt#prop2.7-proof@L1120-L1121 | first conjunct
EDGE: prop:2.7#f3f2f1 | source/paper.txt#prop2.7-proof@L1120-L1121 | f3 f2 f1 = id
EDGE: prop:2.7#surjectivity | source/paper.txt#prop2.7-proof@L1120-L1121 | second conjunct
EDGE: prop:2.7#iso-invariance | source/paper.txt#prop2.7@L1112-L1118 | third conjunct
EDGE: prop:2.7#bijections | source/paper.txt#prop2.7-proof@L1120-L1121 | conclusion that all three maps are bijections
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-1: formalized in full for intrinsic Mullin maps with the simple-arc repair (AUTO-3). The statement-sources fields reflect the frozen anchor (R1: iso classes of intrinsic Mullin maps, not abstract ST maps).

NODE: lem:2.8#boundary-correspondence
KIND: step
TITLE: Boundary pieces of m correspond to those of t under f2
STATEMENT_SOURCE: source/paper.txt#def2.5-bdry@L1079-L1081
PROOF_SOURCE: source/paper.txt#def2.5-bdry@L1079-L1081
CONTRACT_ID: S1.lem-2.8-boundary-correspondence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Mullin triangulation t with f2(t) = m
SOURCE_QUANTIFIERS: t
SOURCE_CONCLUSION: edges/half edges of the four boundary pieces of m are in correspondence with the edges of the four arcs of t, so # agree
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:mullinMap, def:mullin-map-boundaries, def:mullin-terminology, claim:mullin-map-wellposed
ROUTES: -
ROUTE_FOR: -
EDGE: def:mullinMap | source/paper.txt#def2.5-bdry@L1079-L1081 | Definition 2.4 places v and e
EDGE: def:mullin-map-boundaries | source/paper.txt#def2.5-bdry@L1079-L1081 | pieces of m
EDGE: def:mullin-terminology | source/paper.txt#def2.5-bdry@L1079-L1081 | arcs of t
EDGE: claim:mullin-map-wellposed | source/paper.txt#def2.5-bdry@L1079-L1081 | correspondence of half edges with blue/purple arcs
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1 (stated as "remark by Definition 2.4"; used to transport Lemma 2.3 to Lemma 2.8).

NODE: lem:2.8
KIND: lemma
TITLE: Boundary lengths of the Mullin map (Lemma 2.8)
STATEMENT_SOURCE: source/paper.txt#lem2.8@L1123-L1146
PROOF_SOURCE: source/paper.txt#lem2.8@L1123-L1146
CONTRACT_ID: S1.lem-2.8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z=(L,R): {0..n}->Z^2 with increments in Step, Z(0)=(0,0); m_n the associated Mullin map
SOURCE_QUANTIFIERS: n; Z
SOURCE_CONCLUSION: #lower-left = -min L; #lower-right = -min R; #upper-left = L(n) - min L; #upper-right = R(n) - min R
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.3, lem:2.8#boundary-correspondence, def:mullinMap
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.3 | source/paper.txt#lem2.8@L1123-L1124 | described as a direct corollary of Lemma 2.3
EDGE: lem:2.8#boundary-correspondence | source/paper.txt#lem2.8@L1123-L1124 | transport from t_n to m_n by Definition 2.4
EDGE: def:mullinMap | source/paper.txt#lem2.8@L1137-L1139 | m_n is the Mullin map of the walk
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Eq (2.11), (2.12). No separate proof paragraph (introduced as "direct corollary").

NODE: claim:st-map-mullin-map
KIND: claim
TITLE: An ST map is a Mullin map of size 2n; Definitions 1.2 and 2.9 agree
STATEMENT_SOURCE: source/paper.txt#st-as-mullin@L1048-L1054
PROOF_SOURCE: source/paper.txt#st-as-mullin@L1048-L1054
CONTRACT_ID: S1.claim-st-map-mullin-map
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: ST map (M,e,T) with n edges
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: viewed as M with the external face = the face of the root vertex of T*, C^1 = C^2 = corner at the terminal vertex of e, v = terminal vertex of e, e empty, the ST map is a Mullin map of size 2n and the orientation of Definition 2.9 equals that of Definition 1.2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:MMap.IsMullin, def:MMap.size, def:1.2, def:orientation
ROUTES: -
ROUTE_FOR: -
EDGE: def:MMap.IsMullin | source/paper.txt#st-as-mullin@L1048-L1054 | the resulting six-tuple satisfies Definition 2.5 (no half edges, C^1 = C^2, v = terminal vertex of e, e empty)
EDGE: def:1.2 | source/paper.txt#st-as-mullin@L1190-L1192 | orientation of Definition 1.2
EDGE: def:orientation | source/paper.txt#st-as-mullin@L1190-L1192 | orientation of Definition 2.9
EDGE: def:MMap.size | source/paper.txt#st-as-mullin@L1048-L1048 | the size is 2n (2 edges per edge of M, no half edges, degenerate arc)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S1-Q3/S1-Q4 (asserted twice without proof; left/right conventions differ). Under R1 the connection to abstract ST maps is a coverage gap; the node documents the bridge used by Thm 6.2.

NODE: def:orientation
KIND: definition
TITLE: Orientation of a Mullin map (Definition 2.9)
STATEMENT_SOURCE: source/paper.txt#def2.9@L1157-L1186
PROOF_SOURCE: -
CONTRACT_ID: paper.orientation
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Mullin map m = (M,T,C^1,C^2,v,e)
SOURCE_QUANTIFIERS: m
SOURCE_CONCLUSION: E_m = E_circ union E_partial union E_b: every edge of T outside the arc doubly oriented; every arc edge singly oriented clockwise along the boundary; every edge of M outside T singly oriented from its first crossing point to its second crossing point of the contour; half edges are unoriented and cannot be used by directed paths
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/MullinMap/Orientation.lean
FROZEN_DECL: DirectedUST.orientation
FROZEN_ANCHOR_ID: def.orientation.v1
FROZEN_ABI_SHA256: 44d666bb0af8a25040778df134d4b297bef8524e5412789fe946a4b3cc66f4ac
DEPS: def:contour-exploration, def:MMap.IsMullin, def:mullinMap, def:half-edge-map
ROUTES: -
ROUTE_FOR: -
EDGE: def:contour-exploration | source/paper.txt#def2.9@L1167-L1169 | first/second crossing of the contour
EDGE: def:MMap.IsMullin | source/paper.txt#def2.9@L1157-L1160 | defined for Mullin maps; uses the arc
EDGE: def:mullinMap | source/paper.txt#def2.9@L1157-L1160 | Lean orientation is that of the map built from the walk
EDGE: def:half-edge-map | source/paper.txt#def2.9@L1185-L1186 | half edges are not oriented
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Eq (2.13). S1-Q4: "first crossing" = dart whose crossing comes first in the contour. The orientation never reads v or e (used at lem:2.10).

NODE: lem:2.10#orientation-unmarked
KIND: step
TITLE: E_m depends only on (M,T,C^1,C^2)
STATEMENT_SOURCE: source/paper.txt#lem2.10@L1208-L1210
PROOF_SOURCE: source/paper.txt#lem2.10-proof@L1212-L1212
CONTRACT_ID: S1.lem-2.10-orientation-unmarked
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: uniform Mullin map of size n
SOURCE_QUANTIFIERS: n
SOURCE_CONCLUSION: E_m is a function of (M,T,C^1,C^2); in particular independent of (v,e)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:orientation
ROUTES: -
ROUTE_FOR: -
EDGE: def:orientation | source/paper.txt#lem2.10-proof@L1212-L1212 | Definition 2.9 never reads v or e (and the contour only uses C^1 and T)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Lean: first conjunct (isomorphism of unmarked data maps oriented darts to oriented darts).

NODE: lem:2.10#marking-count
KIND: step
TITLE: Given unmarked data, (v,e) is uniform on arc-vertices x (empty + half edges)
STATEMENT_SOURCE: source/paper.txt#lem2.10@L1206-L1208
PROOF_SOURCE: source/paper.txt#lem2.10-proof@L1212-L1212
CONTRACT_ID: S1.lem-2.10-marking-count
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: uniform Mullin map of size n
SOURCE_QUANTIFIERS: n; (M,T,C^1,C^2)
SOURCE_CONCLUSION: all choices of (v,e) with v an arc vertex and e empty or a half edge give a Mullin map of the same size, so the number of Mullin maps with given unmarked data is (arc edges + 1)(half edges + 1) and the conditional law is uniform and product
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:MMap.IsMullin, def:MMap.size, prop:2.7
ROUTES: -
ROUTE_FOR: -
EDGE: def:MMap.IsMullin | source/paper.txt#lem2.10-proof@L1212-L1212 | Definition 2.5(4),(5): all such marks are admissible
EDGE: def:MMap.size | source/paper.txt#lem2.10-proof@L1212-L1212 | size does not depend on the marks
EDGE: prop:2.7 | source/paper.txt#lem2.10@L1204-L1206 | uniform Mullin map of size n = image of the uniform walk under the bijection
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: (no S1 ID) the proof of Lemma 2.10 is the single sentence "Follows directly from Definitions 2.5 and 2.9" (L1212); the count of Mullin maps with given unmarked data, (arc edges + 1)(half edges + 1), and the passage from this count to conditional uniformity under the bijection of Proposition 2.7 are not written in the source. Lean: second conjunct (pairs of indices uniform). S1 re-marking check.

NODE: lem:2.10
KIND: lemma
TITLE: Conditional uniformity of marks in a uniform Mullin map (Lemma 2.10)
STATEMENT_SOURCE: source/paper.txt#lem2.10@L1204-L1210
PROOF_SOURCE: source/paper.txt#lem2.10-proof@L1212-L1212
CONTRACT_ID: paper.lemma_2_10
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z+; m_n = (M,T,C^1,C^2,v,e) a uniform Mullin map of size n (R1/AUTO-1: the Mullin map f2 f1 of a uniform walk of n steps; by Proposition 2.7 uniform over isomorphism classes of intrinsic Mullin maps of size n); conditioning is on the isomorphism class of the unmarked data (M,T,C^1,C^2)
SOURCE_QUANTIFIERS: n; m_n
SOURCE_CONCLUSION: given (M,T,C^1,C^2), v is uniform on the vertices of the arc, e uniform on {empty} union half edges, and E_{m_n} depends only on (M,T,C^1,C^2) and is independent of (v,e) given it
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Anchors/Lemma_2_10.lean
FROZEN_DECL: DirectedUST.lemma_2_10
FROZEN_ANCHOR_ID: thm.lemma_2_10.v1
FROZEN_ABI_SHA256: bd09ef07ff714d310fcdc6f55b94ad4c819a13e3bc2164e89a4782cd95e7a18f
DEPS: def:uniformWalk, def:mullinMap, def:orientation, prop:2.7, lem:2.10#orientation-unmarked, lem:2.10#marking-count
ROUTES: -
ROUTE_FOR: -
EDGE: def:uniformWalk | source/paper.txt#lem2.10@L1204-L1206 | uniform Mullin map = image of uniform walk
EDGE: def:mullinMap | source/paper.txt#lem2.10@L1204-L1206 | f2 f1
EDGE: def:orientation | source/paper.txt#lem2.10@L1208-L1210 | orientation E_m
EDGE: prop:2.7 | source/paper.txt#lem2.10@L1204-L1206 | bijection walks <-> Mullin maps
EDGE: lem:2.10#orientation-unmarked | source/paper.txt#lem2.10-proof@L1212-L1212 | orientation claim
EDGE: lem:2.10#marking-count | source/paper.txt#lem2.10-proof@L1212-L1212 | uniformity claim
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Proof paragraph L1212: "Follows directly from Definitions 2.5 and 2.9". The source states uniformity of v and of e separately; the Lean anchor proves the stronger joint statement (the pair of indices is uniform on the product), which is a modelling choice approved with the anchor and is not a source hypothesis.

NODE: def:uist-map
KIND: definition
TITLE: Directed UIST map (local limit, Section 1.2)
STATEMENT_SOURCE: source/paper.txt#uist@L335-L364
PROOF_SOURCE: -
CONTRACT_ID: S1.def-uist-map
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: UST map with n edges; uniformly chosen marked directed edge
SOURCE_QUANTIFIERS: n -> infinity
SOURCE_CONCLUSION: the UIST map (M_{-inf,inf}, T_{-inf,inf}, e0) = Benjamini-Schramm local limit; contour exploration bi-infinite through the corner at time 0; orientation assigned as in Definition 1.2; encoded by the bi-infinite simple random walk
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:local-limit, def:1.2
ROUTES: -
ROUTE_FOR: -
EDGE: ext:local-limit | source/paper.txt#uist@L335-L342 | existence and identification of the local limit are cited from [She16, Che17]
EDGE: def:1.2 | source/paper.txt#uist@L353-L358 | orientation assigned verbatim as in Definition 1.2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: R1: replaced in Lean by the walk-built FUI Mullin map; the local-limit identification is not formalized (coverage gap).

NODE: def:xk-yk-ek
KIND: definition
TITLE: The vertices x_0, y_0, x_{-k}, y_k and the segment lambda_0
STATEMENT_SOURCE: source/paper.txt#xk-yk-ek@L365-L377
PROOF_SOURCE: -
CONTRACT_ID: S1.def-xk-yk-ek
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: UIST map; x_0 = terminal vertex of e_0; y_0 = dual vertex of the face of M_{-inf,inf} incident to and on the right of e_0; branches d_L t_{0,inf} (of T, from x_0) and d_R t_{0,inf} (of T*, from y_0) to infinity
SOURCE_QUANTIFIERS: k in Z+
SOURCE_CONCLUSION: x_{-(k-1)} = k-th vertex on the left branch from x_0; y_{k-1} = k-th vertex on the right branch from y_0; lambda_0 = the segment joining x_0 and y_0 inside the dual face of y_0 (not an edge of M_{-inf,inf} or its dual, but an edge of the infinite Mullin triangulation)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:uist-map
ROUTES: -
ROUTE_FOR: -
EDGE: def:uist-map | source/paper.txt#xk-yk-ek@L365-L370 | x_0, y_0 and the branches live in the UIST map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1: indexing consistent with Lemma 2.20 (x_{-k} = (k+1)-th vertex). The edges e_k and the vertices x_k for k >= 1 (L414-L419) are defined from M_{0,inf} of Definition 1.4 and are in def:xVertex; keeping them here made this node and def:FutureVertex mutually dependent. Consumers that use x_k for k >= 1 must cite def:xVertex.

NODE: def:FutureVertex
KIND: definition
TITLE: FUIST map and directed FUIST map (Definition 1.4, R1)
STATEMENT_SOURCE: source/paper.txt#def1.4@L378-L412
PROOF_SOURCE: -
CONTRACT_ID: paper.FutureVertex
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: UIST map; branches and lambda_0 as in Section 1.2
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the FUIST map (M_{0,inf}, lambda_0, T_{0,inf}) = part of the UIST map weakly to the left of d_L t_{0,inf} union lambda_0 union d_R t_{0,inf} (edges crossing d_R t are excluded; edges of d_L t included); orientation inherited from E_{-inf,inf} except that edges of the left branch are singly oriented x_{-(k-1)} -> x_{-k}; R1: it is the FUI Mullin map of the one-sided simple random walk with half edges deleted (Section 2.7)
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Future/FutureVertex.lean
FROZEN_DECL: DirectedUST.FutureVertex
FROZEN_ANCHOR_ID: def.FutureVertex.v1
FROZEN_ABI_SHA256: 260a56d317fe2c79700a40ea7982c3a2087f84bc918294da76689210c6f53751
DEPS: def:uist-map, def:xk-yk-ek, def:1.2, def:fui-mullin-map
ROUTES: -
ROUTE_FOR: -
EDGE: def:uist-map | source/paper.txt#def1.4@L378-L380 | FUIST map is a submap of the UIST map
EDGE: def:xk-yk-ek | source/paper.txt#def1.4@L378-L380 | x_0, y_0 and branches
EDGE: def:1.2 | source/paper.txt#def1.4@L400-L405 | orientation inherited from Definition 1.2
EDGE: def:fui-mullin-map | source/paper.txt#def1.4@L407-L409 | R1: the FUIST map is the part explored by the Mullin procedure after time 0, i.e. the walk-built FUI Mullin map of Section 2.7 with half edges deleted (slice B, L1879-L1905)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cross-slice edge to slice B (def:fui-mullin-map). Lean anchor: a vertex of the FUI Mullin map. L407-412 remark (singly oriented branch crucial for Thm 1.6) is commentary and is excluded.

NODE: def:xVertex
KIND: definition
TITLE: The vertices x_k as elements of the FUI Mullin map
STATEMENT_SOURCE: source/paper.txt#xk-yk-ek@L378-L419
PROOF_SOURCE: -
CONTRACT_ID: paper.xVertex
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: one-sided walk Z; k in Z
SOURCE_QUANTIFIERS: k
SOURCE_CONCLUSION: x_0 = terminal vertex of e_0; x_{-(k-1)} = k-th vertex on the left boundary branch from x_0 (k in Z+); for k in Z+, e_k = k-th edge on the right branch from y_0 (endpoints y_{k-1}, y_k) and x_k = the unique endpoint inside M_{0,inf} of the edge of M_{-inf,inf} that crosses e_k, which is the vertex of the k-th half edge of the FUI Mullin map enumerated in the order away from lambda_0 (L1895-L1905); the x_k with non-positive subscript are distinct, those with positive subscript need not be, and may coincide with some x_{-l}, l >= 0
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Future/XVertex.lean
FROZEN_DECL: DirectedUST.xVertex
FROZEN_ANCHOR_ID: def.xVertex.v1
FROZEN_ABI_SHA256: e7085654622f8caeae19a6967d6b5bfd6aa076a5f77e23f1efb0c7647d4e8379
DEPS: def:xk-yk-ek, def:FutureVertex, def:fui-mullin-map
ROUTES: -
ROUTE_FOR: -
EDGE: def:xk-yk-ek | source/paper.txt#xk-yk-ek@L414-L419 | y_{k-1} and the right branch define e_k; x_0 and the left branch give x_{-k}
EDGE: def:FutureVertex | source/paper.txt#xk-yk-ek@L414-L417 | x_k is the endpoint of the crossing edge that lies in M_{0,inf}
EDGE: def:fui-mullin-map | source/paper.txt#xk-yk-ek@L414-L419 | R1 reading of x_k, k >= 1, as the vertex of the k-th half edge of the FUI Mullin map (identification at L1895-L1905, slice B)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cross-slice edge to slice B (def:fui-mullin-map). S1: the clockwise-from-C^2 half-edge order is the reverse of "away from lambda_0".

NODE: def:IsBusemann
KIND: definition
TITLE: Busemann predicate of Theorem 1.5
STATEMENT_SOURCE: source/paper.txt#thm1.5@L436-L443
PROOF_SOURCE: -
CONTRACT_ID: paper.IsBusemann
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X: Z -> Z; random FUIST map and its orientation
SOURCE_QUANTIFIERS: X; omega
SOURCE_CONCLUSION: X(0) = 0, and for all k,k' in Z and every sequence (w_j), j in Z+, of distinct vertices of M_{0,inf} such that each of x_k, x_{k'} is joined to each w_j by a directed path, there is J with X(k') - X(k) = SDP(x_{k'},w_j) - SDP(x_k,w_j) for all j >= J
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Future/IsBusemann.lean
FROZEN_DECL: DirectedUST.IsBusemann
FROZEN_ANCHOR_ID: def.IsBusemann.v1
FROZEN_ABI_SHA256: 108c0f7da47c9284b1c021f9b9120e3c45d3b4de8ee80b5118eded50e0b93b8a
DEPS: def:xVertex, def:FutureVertex, def:sdpE, def:1.3, def:Step
ROUTES: -
ROUTE_FOR: -
EDGE: def:xVertex | source/paper.txt#thm1.5@L437-L440 | x_k, x_k'
EDGE: def:FutureVertex | source/paper.txt#thm1.5@L438-L440 | w_j are vertices of M_{0,inf}
EDGE: def:sdpE | source/paper.txt#thm1.5@L443-L443 | SDP in (1.5)
EDGE: def:1.3 | source/paper.txt#thm1.5@L439-L441 | directed paths in the directed FUIST map
EDGE: def:Step | source/paper.txt#thm1.5@L436-L436 | omega is the encoding walk with steps in Step
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-8: predicate form. Eq (1.5).

NODE: thm:1.5#admissible-sequence
KIND: step
TITLE: Existence of admissible sequences (footnote 3)
STATEMENT_SOURCE: source/paper.txt#thm1.5-fn3@L470-L479
PROOF_SOURCE: source/paper.txt#thm1.5-fn3@L470-L479
CONTRACT_ID: S1.thm-1.5-admissible-sequence
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: k,k' in Z
SOURCE_QUANTIFIERS: k,k'
SOURCE_CONCLUSION: there is K = K(k,k') such that w_j = x_{-K-j} are distinct vertices each reachable from both x_k and x_{k'} by a directed path
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:FutureVertex, def:xk-yk-ek, def:xVertex, def:1.3
ROUTES: -
ROUTE_FOR: -
EDGE: def:FutureVertex | source/paper.txt#thm1.5-fn3@L471-L477 | the left branch is a directed path and tree edges not on it are doubly oriented
EDGE: def:xk-yk-ek | source/paper.txt#thm1.5-fn3@L478-L479 | w_j = x_{-K-j}, non-positive subscripts
EDGE: def:1.3 | source/paper.txt#thm1.5-fn3@L471-L476 | directed paths
EDGE: def:xVertex | source/paper.txt#thm1.5-fn3@L477-L478 | the branches start from x_k and x_k' for arbitrary k,k' in Z, including positive subscripts
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Footnote 3 explains non-vacuity; needed for uniqueness in Thm 1.5 (without it the constraints might not determine X). Proof text in slice C should depend on this node (cross-slice).

NODE: thm:1.5
KIND: theorem
TITLE: Existence and uniqueness of the Busemann function (Theorem 1.5)
STATEMENT_SOURCE: source/paper.txt#thm1.5@L436-L443
PROOF_SOURCE: source/paper.txt#thm1.5-proof@L2087-L2273
CONTRACT_ID: paper.thm_1_5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: FUIST map and its orientation (random, from the one-sided walk)
SOURCE_QUANTIFIERS: omega; then X; then k,k'; then (w_j); then j large (threshold depends on k,k',(w_j))
SOURCE_CONCLUSION: almost surely there exists a unique function X: Z -> Z with X(0) = 0 such that: for all k,k' in Z and every sequence (w_j), j in Z+, of distinct vertices of M_{0,inf} such that for each j both x_k and x_k' can be joined to w_j by a directed path in the directed FUIST map, X(k') - X(k) = SDP(x_k',w_j) - SDP(x_k,w_j) for every sufficiently large j (1.5); (AUTO-8) in addition there is a measurable omega -> X(omega) that is almost surely this function
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Anchors/Thm_1_5.lean
FROZEN_DECL: DirectedUST.thm_1_5
FROZEN_ANCHOR_ID: thm.thm_1_5.v1
FROZEN_ABI_SHA256: 6fd2da89ff5cccf4cb22989cae34103c7eb665fc52a8d57bb96f97a632013565
DEPS: thm:1.5#proof, def:IsBusemann, def:walkLaw
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.5#proof | source/paper.txt#thm1.5@L445-L451 | proof owned by slice C (Prop 3.5, Lemma 3.2, Cor 3.8); includes thm:1.5#admissible-sequence
EDGE: def:IsBusemann | source/paper.txt#thm1.5@L436-L443 | the property
EDGE: def:walkLaw | source/paper.txt#thm1.5@L436-L436 | the almost sure statement and the laws refer to the one-sided simple random walk that encodes the FUIST map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1-Q5: local finiteness of M_{0,inf} is implicit. Eq (1.5). Quantifier: one a.s. event for all (k,k',(w_j)); the threshold in j depends on k,k',(w_j). Measurability of the version is part of the Lean statement (AUTO-8) and is handled in slice C. Footnote 3 (non-vacuity of the quantification) is thm:1.5#admissible-sequence, reached through thm:1.5#proof.

NODE: def:IsStrictStableUpwardLevyLaw
KIND: definition
TITLE: Law of a strictly 3/2-stable mean-zero Levy process with upward jumps
STATEMENT_SOURCE: source/paper.txt#thm1.6@L454-L458
PROOF_SOURCE: -
CONTRACT_ID: paper.IsStrictStableUpwardLevyLaw
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: alpha = 3/2
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: probability law on cadlag paths from 0 of a Levy process: independent stationary increments, strict stability X_t =d t^{1/alpha} X_1, non-degenerate, mean zero, only upward jumps
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Probability/IsStrictStableUpwardLevyLaw.lean
FROZEN_DECL: DirectedUST.IsStrictStableUpwardLevyLaw
FROZEN_ANCHOR_ID: def.IsStrictStableUpwardLevyLaw.v1
FROZEN_ABI_SHA256: f98e9c0338eb9c01ed5045ecb87ec033b7d4abceb72cc6e7a1569d2d52e031e4
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: R4 Q1: process-level predicate. The scale constant is unspecified in the source (S1-Q6); the Lean statement is existential in the law.

NODE: def:scalingPath
KIND: definition
TITLE: Rescaled path k^{-2/3} X(floor(k t))
STATEMENT_SOURCE: source/paper.txt#thm1.6@L454-L456
PROOF_SOURCE: -
CONTRACT_ID: paper.scalingPath
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X: Z -> Z; k
SOURCE_QUANTIFIERS: t in R
SOURCE_CONCLUSION: t -> (k+1)^{-2/3} X(floor((k+1) t)) as a cadlag path on R
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Probability/ScalingPath.lean
FROZEN_DECL: DirectedUST.scalingPath
FROZEN_ANCHOR_ID: def.scalingPath.v1
FROZEN_ABI_SHA256: c675d32856e71abc931504a9edc97155c7d4b1cdacc87e56bdc1d90b99652f61
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Lean uses k+1 for positivity; floor used also for t < 0 (S1-Q6).

NODE: thm:1.6#positive-half
KIND: application
TITLE: Heavy-tailed FCLT for the increments on k >= 1
STATEMENT_SOURCE: source/paper.txt#thm1.6-proof@L526-L527
PROOF_SOURCE: external:Whi02#thm4.5.1-4.5.3
CONTRACT_ID: S1.thm-1.6-positive-half
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X Busemann function
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: k^{-2/3} X(floor(k t)), t >= 0, converges in law (J1 on [0,inf)) to a strictly 3/2-stable mean zero Levy process with only upward jumps
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.7.1, thm:1.7.2, thm:1.7.3, thm:1.8, ext:whitt-fclt
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.1 | source/paper.txt#thm1.6-proof@L526-L527 | independence of increments
EDGE: thm:1.7.2 | source/paper.txt#thm1.6-proof@L526-L527 | identical distribution of increments for k >= 1
EDGE: thm:1.7.3 | source/paper.txt#thm1.6-proof@L526-L527 | lighter exponential lower tail
EDGE: thm:1.8 | source/paper.txt#thm1.6-proof@L526-L527 | mean zero and upper tail c_2 x^{-3/2} (1.8) give regular variation of index 3/2
EDGE: ext:whitt-fclt | source/paper.txt#thm1.6-proof@L526-L527 | the FCLT for i.i.d. heavy-tailed increments
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: extractor-A (no S1 ID; related S1-Q6): the one-line proof does not discharge the hypotheses of [Whi02] (regular variation, lower tail negligible). Non-i.i.d. issue: the increments are only independent identically distributed after Theorem 1.7(1),(2).

NODE: thm:1.6#negative-half
KIND: application
TITLE: Heavy-tailed FCLT for the reversed increments on k <= 0
STATEMENT_SOURCE: source/paper.txt#thm1.6-proof@L526-L527
PROOF_SOURCE: external:Whi02#thm4.5.1-4.5.3
CONTRACT_ID: S1.thm-1.6-negative-half
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X Busemann function
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: k^{-2/3} X(-floor(k t)) (left-limit version), t >= 0, converges in law to a strictly 3/2-stable mean zero Levy process with only upward jumps, with the same constant as the positive half
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.7.1, thm:1.7.2, thm:1.7.4, thm:1.8, ext:whitt-fclt
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.1 | source/paper.txt#thm1.6-proof@L526-L527 | independence of increments
EDGE: thm:1.7.2 | source/paper.txt#thm1.6-proof@L526-L527 | identical distribution for k <= 0
EDGE: thm:1.7.4 | source/paper.txt#thm1.6-proof@L526-L527 | increments X(k) - X(k-1) <= 1, so the reversed increments are bounded below
EDGE: thm:1.8 | source/paper.txt#thm1.6-proof@L526-L527 | X(0) - X(-1) has mean 0 and lower tail P[X(0) - X(-1) <= -x] = c_2 x^{-3/2} (1.9), same constant as (1.8)
EDGE: ext:whitt-fclt | source/paper.txt#thm1.6-proof@L526-L527 | the FCLT
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: extractor-A (not in S1): reversal of time and sign (reflected increments -(X(k)-X(k-1)), k <= 0) is not spelled out; uses equality of the constants in (1.8) and (1.9).

NODE: thm:1.6#joint-gluing
KIND: application
TITLE: Joint convergence of the two halves and gluing on R
STATEMENT_SOURCE: source/paper.txt#thm1.6-proof@L454-L457
PROOF_SOURCE: source/paper.txt#thm1.6-proof@L526-L527
CONTRACT_ID: S1.thm-1.6-joint-gluing
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: positive-half and negative-half limits
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: the two rescaled halves converge jointly to independent copies (independent increments of X over disjoint index sets), the glued path converges in the local Skorokhod topology on R to the process with X|[0,inf) and X(-.)|[0,inf) i.i.d.; the negative half is read through left limits (AUTO-13)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.6#positive-half, thm:1.6#negative-half, thm:1.7.1, def:scalingPath
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.6#positive-half | source/paper.txt#thm1.6-proof@L526-L527 | limit law on [0,inf)
EDGE: thm:1.6#negative-half | source/paper.txt#thm1.6-proof@L526-L527 | limit law of the reversed half
EDGE: thm:1.7.1 | source/paper.txt#thm1.6-proof@L526-L527 | independence between the increments with k >= 1 and k <= 0
EDGE: def:scalingPath | source/paper.txt#thm1.6@L454-L456 | rescaled path on R
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: extractor-A: joint convergence + gluing in D(R) with the local Skorokhod topology is not mentioned in the proof (carrier change: two half-line limits -> R). AUTO-13: X(-.) is the cadlag left-limit reversal. The limit is only determined up to a positive scalar constant (L459-460).

NODE: thm:1.6#proof
KIND: step
TITLE: Proof of Theorem 1.6 given Theorems 1.7 and 1.8
STATEMENT_SOURCE: source/paper.txt#thm1.6@L454-L462
PROOF_SOURCE: source/paper.txt#thm1.6-proof@L526-L527
CONTRACT_ID: S1.thm-1.6-proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Theorems 1.7 and 1.8
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: Theorem 1.6 follows from the heavy-tailed central limit theorem
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.6#joint-gluing
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.6#joint-gluing | source/paper.txt#thm1.6-proof@L526-L527 | assembly of the two halves into the limit process on R
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node (canonical ID). Proof is one sentence citing [Whi02, Theorems 4.5.1-4.5.3].

NODE: thm:1.6
KIND: theorem
TITLE: Scaling limit of the Busemann function (Theorem 1.6)
STATEMENT_SOURCE: source/paper.txt#thm1.6@L454-L462
PROOF_SOURCE: source/paper.txt#thm1.6-proof@L526-L527
CONTRACT_ID: paper.thm_1_6
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X the Busemann function (AUTO-8: any measurable X with X(omega) satisfying the Busemann property almost surely)
SOURCE_QUANTIFIERS: X; then limit law mu
SOURCE_CONCLUSION: under the local Skorokhod topology on R, as k -> infinity, k^{-2/3} X(floor(k t)), t in R, converges in law to a stochastic process X from R to R such that X|[0,inf) and X(-.)|[0,inf) are i.i.d. strictly stable mean zero 3/2-stable Levy processes with only upward jumps; (AUTO-13) X(-.)|[0,inf) is read as the cadlag left-limit version s -> X((-s)-) (glued on R as in wholeLineGlueZero); (R4 Q1) the common law of the two halves is a strictly 3/2-stable mean zero upward Levy law mu, existentially quantified
CONSTANT_SCOPE: limit law determined up to a deterministic positive multiplicative constant
FROZEN_FILE: DirectedUST/Frozen/Anchors/Thm_1_6.lean
FROZEN_DECL: DirectedUST.thm_1_6
FROZEN_ANCHOR_ID: thm.thm_1_6.v1
FROZEN_ABI_SHA256: 261d2f260602200671c4a7cdcb5d5b2c1bece22182a6d5948de9d4e3411a6ef2
DEPS: thm:1.6#proof, def:IsBusemann, def:IsStrictStableUpwardLevyLaw, def:scalingPath, def:walkLaw
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.6#proof | source/paper.txt#thm1.6-proof@L526-L527 | proof from Theorems 1.7 and 1.8
EDGE: def:IsBusemann | source/paper.txt#thm1.6@L454-L456 | X is the Busemann function of Theorem 1.5
EDGE: def:IsStrictStableUpwardLevyLaw | source/paper.txt#thm1.6@L456-L457 | limit law
EDGE: def:scalingPath | source/paper.txt#thm1.6@L454-L456 | rescaled path
EDGE: def:walkLaw | source/paper.txt#thm1.6@L454-L454 | the almost sure statement and the laws refer to the one-sided simple random walk that encodes the FUIST map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Does not depend on thm:1.5 in the Lean form (hypotheses hX, hB; AUTO-8): the source proof (L526-L527) uses only Thms 1.7 and 1.8 and the statement needs only def:IsBusemann. Theorem 1.5 (thm:1.5#measurable-version) discharges hX, hB at every consumer of this root; consumers must record that discharge. S1-Q6. R4 Q1. AUTO-13.

NODE: thm:1.7.1
KIND: theorem
TITLE: Independent increments (Theorem 1.7(1))
STATEMENT_SOURCE: source/paper.txt#thm1.7.1@L466-L466
PROOF_SOURCE: source/paper.txt#thm1.7.1-proof@L2675-L2700
CONTRACT_ID: paper.thm_1_7_1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X the Busemann function (AUTO-8: any measurable X: (N -> Step) -> Z -> Z whose value X(omega) satisfies the Busemann property of Theorem 1.5 for almost every omega)
SOURCE_QUANTIFIERS: X (measurable, almost surely Busemann); the family of increments over k in Z
SOURCE_CONCLUSION: the increments X(k) - X(k-1), k in Z, are independent (AUTO-6: mutually independent family)
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Anchors/Thm_1_7_1.lean
FROZEN_DECL: DirectedUST.thm_1_7_1
FROZEN_ANCHOR_ID: thm.thm_1_7_1.v1
FROZEN_ABI_SHA256: cf3f1535b0366c8e3ecd839295610c478042f59c00aefd0ce061ebe8c690dd2c
DEPS: thm:1.7.1#proof, def:IsBusemann, def:walkLaw
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.1#proof | source/paper.txt#thm1.7.1@L466-L466 | proof owned by slice D (Section 4)
EDGE: def:IsBusemann | source/paper.txt#thm1.7.1@L466-L466 | X is the Busemann function of Theorem 1.5
EDGE: def:walkLaw | source/paper.txt#thm1.7.1@L466-L466 | the almost sure statement and the laws refer to the one-sided simple random walk that encodes the FUIST map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-6: read as mutual independence of the Z-indexed family; the induction from cut independence is a step node in slice D. The strategy for the proofs is announced at L503-525 (overview, excluded); proof topology lives in slice D.

NODE: thm:1.7.2
KIND: theorem
TITLE: Stationary increments (Theorem 1.7(2))
STATEMENT_SOURCE: source/paper.txt#thm1.7.2@L468-L469
PROOF_SOURCE: source/paper.txt#thm1.7.2-proof@L2648-L2674
CONTRACT_ID: paper.thm_1_7_2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X the Busemann function (AUTO-8: any measurable X: (N -> Step) -> Z -> Z whose value X(omega) satisfies the Busemann property of Theorem 1.5 for almost every omega)
SOURCE_QUANTIFIERS: X (measurable, almost surely Busemann); the two classes k >= 1 and k <= 0
SOURCE_CONCLUSION: the increments X(k) - X(k-1), k >= 1, are identically distributed; the increments for k <= 0 are identically distributed (two classes)
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Anchors/Thm_1_7_2.lean
FROZEN_DECL: DirectedUST.thm_1_7_2
FROZEN_ANCHOR_ID: thm.thm_1_7_2.v1
FROZEN_ABI_SHA256: b5bef58eb5d2e524221647eb5ceb84bb98e2eb5866ad2dec70e6e45cf2e1d0ae
DEPS: thm:1.7.2#proof, def:IsBusemann, def:walkLaw
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.2#proof | source/paper.txt#thm1.7.2@L468-L469 | proof owned by slice D (Section 4)
EDGE: def:IsBusemann | source/paper.txt#thm1.7.2@L468-L469 | X is the Busemann function of Theorem 1.5
EDGE: def:walkLaw | source/paper.txt#thm1.7.2@L468-L469 | the almost sure statement and the laws refer to the one-sided simple random walk that encodes the FUIST map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: The strategy for the proofs is announced at L503-525 (overview, excluded); proof topology lives in slice D.

NODE: thm:1.7.3
KIND: theorem
TITLE: Exponential negative tail (Theorem 1.7(3))
STATEMENT_SOURCE: source/paper.txt#thm1.7.3@L485-L488
PROOF_SOURCE: source/paper.txt#thm1.7.3-proof@L2313-L2368
CONTRACT_ID: paper.thm_1_7_3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X the Busemann function (AUTO-8: any measurable X: (N -> Step) -> Z -> Z whose value X(omega) satisfies the Busemann property of Theorem 1.5 for almost every omega)
SOURCE_QUANTIFIERS: X (measurable, almost surely Busemann); then c_1; then x in R+
SOURCE_CONCLUSION: there is c_1 > 0 with P[X(1) - X(0) <= -x] <= exp(-c_1 x) for all x in R+ (1.6)
CONSTANT_SCOPE: c_1 is a positive absolute constant
FROZEN_FILE: DirectedUST/Frozen/Anchors/Thm_1_7_3.lean
FROZEN_DECL: DirectedUST.thm_1_7_3
FROZEN_ANCHOR_ID: thm.thm_1_7_3.v1
FROZEN_ABI_SHA256: db54084e9e7145f86aa3aa45b83aa7e1045491849cf357d0d1dd0d4545dec505
DEPS: thm:1.7.3#proof, def:IsBusemann, def:walkLaw
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.3#proof | source/paper.txt#thm1.7.3@L485-L488 | proof owned by slice D (Section 4)
EDGE: def:IsBusemann | source/paper.txt#thm1.7.3@L485-L488 | X is the Busemann function of Theorem 1.5
EDGE: def:walkLaw | source/paper.txt#thm1.7.3@L485-L485 | the almost sure statement and the laws refer to the one-sided simple random walk that encodes the FUIST map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Eq (1.6). The strategy for the proofs is announced at L503-525 (overview, excluded); proof topology lives in slice D.

NODE: thm:1.7.4
KIND: theorem
TITLE: Deterministic upper bound for k <= 0 (Theorem 1.7(4))
STATEMENT_SOURCE: source/paper.txt#thm1.7.4@L490-L491
PROOF_SOURCE: source/paper.txt#thm1.7.4-proof@L2369-L2371
CONTRACT_ID: paper.thm_1_7_4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X the Busemann function (AUTO-8: any measurable X: (N -> Step) -> Z -> Z whose value X(omega) satisfies the Busemann property of Theorem 1.5 for almost every omega)
SOURCE_QUANTIFIERS: X (measurable, almost surely Busemann); then almost surely for all k in Z<=0
SOURCE_CONCLUSION: X(k) - X(k-1) <= 1 for all k in Z<=0 (almost surely) (1.7)
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Anchors/Thm_1_7_4.lean
FROZEN_DECL: DirectedUST.thm_1_7_4
FROZEN_ANCHOR_ID: thm.thm_1_7_4.v1
FROZEN_ABI_SHA256: 7a3667aef3e48e41e6e534a012465ac751faee5b77c284b71bc22b6c47005607
DEPS: thm:1.7.4#proof, def:IsBusemann, def:walkLaw
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.4#proof | source/paper.txt#thm1.7.4@L490-L491 | proof owned by slice D (Section 4)
EDGE: def:IsBusemann | source/paper.txt#thm1.7.4@L490-L491 | X is the Busemann function of Theorem 1.5
EDGE: def:walkLaw | source/paper.txt#thm1.7.4@L490-L490 | the almost sure statement and the laws refer to the one-sided simple random walk that encodes the FUIST map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Eq (1.7). The strategy for the proofs is announced at L503-525 (overview, excluded); proof topology lives in slice D.

NODE: thm:1.8
KIND: theorem
TITLE: Mean zero and tail asymptotics of the increments (Theorem 1.8)
STATEMENT_SOURCE: source/paper.txt#thm1.8@L495-L499
PROOF_SOURCE: source/paper.txt#thm1.8-proof@L3518-L3587
CONTRACT_ID: paper.thm_1_8
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X the Busemann function (AUTO-8: any measurable X: (N -> Step) -> Z -> Z whose value X(omega) satisfies the Busemann property of Theorem 1.5 for almost every omega)
SOURCE_QUANTIFIERS: X (measurable, almost surely Busemann); then c_2; then x -> infinity
SOURCE_CONCLUSION: X(1) - X(0) and X(0) - X(-1) have mean 0; there is a single c_2 > 0 with P[X(1)-X(0) >= x] = c_2 x^{-3/2} + o(x^{-3/2}) (1.8) and P[X(0)-X(-1) <= -x] = c_2 x^{-3/2} + o(x^{-3/2}) (1.9)
CONSTANT_SCOPE: c_2 positive absolute constant, same in (1.8) and (1.9)
FROZEN_FILE: DirectedUST/Frozen/Anchors/Thm_1_8.lean
FROZEN_DECL: DirectedUST.thm_1_8
FROZEN_ANCHOR_ID: thm.thm_1_8.v1
FROZEN_ABI_SHA256: 7de842db14a73678d01d0ac4b86132861424a5a363aed0c74879eb765c58f134
DEPS: thm:1.8#proof, def:IsBusemann, def:walkLaw
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8#proof | source/paper.txt#thm1.8@L495-L499 | proof owned by slice E (Section 5, via [BG25, Proposition 6.1])
EDGE: def:IsBusemann | source/paper.txt#thm1.8@L495-L496 | X is the Busemann function
EDGE: def:walkLaw | source/paper.txt#thm1.8@L495-L495 | the almost sure statement and the laws refer to the one-sided simple random walk that encodes the FUIST map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Eq (1.8), (1.9). The strategy paragraph L521-525 is overview (excluded).

NODE: def:MeandricSystem
KIND: definition
TITLE: Meandric system of size n (Definition 1.9)
STATEMENT_SOURCE: source/paper.txt#def1.9@L551-L559
PROOF_SOURCE: -
CONTRACT_ID: paper.MeandricSystem
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z+
SOURCE_QUANTIFIERS: n
SOURCE_CONCLUSION: arc diagram of size n = non-crossing perfect matching of {1..2n}, embedded in H+ (upper) or H- (lower); MS_n = (upper arc diagram, lower arc diagram) with both of size n
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/MatedMeandric/MeandricSystem.lean
FROZEN_DECL: DirectedUST.MeandricSystem
FROZEN_ANCHOR_ID: def.MeandricSystem.v1
FROZEN_ABI_SHA256: 5e56c3e002aaff8a11dac0a36d0a618addcea8afc568c9e01de61893b4b3409c
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Planar-map structure and orientation: def:1.9. Number of meandric systems = C_n^2.

NODE: def:1.9
KIND: definition
TITLE: Planar map and orientation of a meandric system (Definition 1.9)
STATEMENT_SOURCE: source/paper.txt#def1.9@L556-L564
PROOF_SOURCE: -
CONTRACT_ID: S1.def-1.9
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: meandric system MS_n
SOURCE_QUANTIFIERS: n
SOURCE_CONCLUSION: planar map with vertices 1..2n and edges = the segments [i,i+1], 1 <= i <= 2n-1, all arcs of the upper diagram and all arcs of the lower diagram (multi-edges allowed); orientation E_MS_n = all directed edges from i to j with i < j; directed meandric system (MS_n, E_MS_n)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:MeandricSystem
ROUTES: -
ROUTE_FOR: -
EDGE: def:MeandricSystem | source/paper.txt#def1.9@L556-L559 | MS_n is the pair of arc diagrams
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Interpretation as a planar map is the content of Def 1.9 beyond the pair (Lean: MeandricPoint, sdpE on the directed map).

NODE: def:uniformMeandricSystem
KIND: definition
TITLE: Uniform meandric system (Definition 1.9)
STATEMENT_SOURCE: source/paper.txt#def1.9@L565-L567
PROOF_SOURCE: -
CONTRACT_ID: paper.uniformMeandricSystem
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: n in Z+
SOURCE_QUANTIFIERS: n
SOURCE_CONCLUSION: uniform law on the C_n^2 pairs (upper, lower)
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Probability/UniformMeandricSystem.lean
FROZEN_DECL: DirectedUST.uniformMeandricSystem
FROZEN_ANCHOR_ID: def.uniformMeandricSystem.v1
FROZEN_ABI_SHA256: 90aea69f1852e5ccad78814d23a0180d779d6897a6bb0a461c94dc41ac3f25fe
DEPS: def:MeandricSystem
ROUTES: -
ROUTE_FOR: -
EDGE: def:MeandricSystem | source/paper.txt#def1.9@L565-L567 | the finite set of meandric systems of size n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: thm:1.10
KIND: theorem
TITLE: Directed distances in the uniform meandric system (Theorem 1.10)
STATEMENT_SOURCE: source/paper.txt#thm1.10@L571-L588
PROOF_SOURCE: source/paper.txt#thm1.10-proof@L4697-L4822
CONTRACT_ID: paper.thm_1_10
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (MS_n, E_MS_n) the directed uniform meandric system of size n
SOURCE_QUANTIFIERS: p > 0; n -> infinity
SOURCE_CONCLUSION: P[n^{1/3} (log n)^{-5} <= max_{1<=i<=j<=2n} SDP_{MS_n}(i,j) <= n^{1/3} (log n)^8] = 1 - O_n(n^{-p}) for every p > 0 (1.10)
CONSTANT_SCOPE: O_n constant may depend on p
FROZEN_FILE: DirectedUST/Frozen/Anchors/Thm_1_10.lean
FROZEN_DECL: DirectedUST.thm_1_10
FROZEN_ANCHOR_ID: thm.thm_1_10.v1
FROZEN_ABI_SHA256: 2dd166e746abb1e1c0586b8a807c7cf2a63e3f8d9316098fcdfb45edfea179d4
DEPS: thm:1.10#proof, def:1.9, def:uniformMeandricSystem, def:sdpE
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.10#proof | source/paper.txt#thm1.10@L571-L588 | proof in Section 7.3 (slice G)
EDGE: def:1.9 | source/paper.txt#thm1.10@L571-L572 | directed meandric system
EDGE: def:uniformMeandricSystem | source/paper.txt#thm1.10@L571-L572 | uniform law
EDGE: def:sdpE | source/paper.txt#thm1.10@L585-L588 | SDP
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1: for n = 1 the lower bound (log n)^{-5} is undefined, quantify over n >= 2. The remark at L644-648 (adding an edge 2n -> 1) is not used. Eq (1.10).

NODE: def:IsTwoSidedPlanarBM
KIND: definition
TITLE: Two-sided planar Brownian motion
STATEMENT_SOURCE: source/paper.txt#def1.11@L598-L599
PROOF_SOURCE: -
CONTRACT_ID: paper.IsTwoSidedPlanarBM
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: none
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: Z = (L,R) with L, R independent bi-infinite one-dimensional Brownian motions, L(0) = R(0) = 0
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Brownian/IsTwoSidedPlanarBM.lean
FROZEN_DECL: DirectedUST.IsTwoSidedPlanarBM
FROZEN_ANCHOR_ID: def.IsTwoSidedPlanarBM.v1
FROZEN_ABI_SHA256: 59319fc60edc61bdfb9d00944f738144c23f10dd80932da2f93b52ef72d6a07e
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Lean: four independent one-sided Brownian motions t -> L(t), L(-t), R(t), R(-t).

NODE: def:matedCond
KIND: definition
TITLE: Edge condition (1.11)
STATEMENT_SOURCE: source/paper.txt#def1.11-cond@L601-L607
PROOF_SOURCE: -
CONTRACT_ID: paper.matedCond
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: one coordinate B; integers i < j
SOURCE_QUANTIFIERS: i,j
SOURCE_CONCLUSION: inf_{[i-1,i]} B vee inf_{[j-1,j]} B <= inf_{[i,j-1]} B
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/MatedMeandric/MatedCond.lean
FROZEN_DECL: DirectedUST.matedCond
FROZEN_ANCHOR_ID: def.matedCond.v1
FROZEN_ABI_SHA256: 79b0cdddfeb033db4356d48ee5c48e15e181f1e009e5aff7bcb3e7a233ef5e34
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Eq (1.11). Always holds if j - i = 1. S1: cell k = [k-1,k].

NODE: def:MatedCRTVertex
KIND: definition
TITLE: Vertices of the induced mated-CRT map G_{i,j}
STATEMENT_SOURCE: source/paper.txt#def1.11@L621-L631
PROOF_SOURCE: -
CONTRACT_ID: paper.MatedCRTVertex
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: integers i < j
SOURCE_QUANTIFIERS: i,j
SOURCE_CONCLUSION: vertex set {i+1,...,j} of the induced 2-mated-CRT map G_{i,j}
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/MatedMeandric/MatedCRTVertex.lean
FROZEN_DECL: DirectedUST.MatedCRTVertex
FROZEN_ANCHOR_ID: def.MatedCRTVertex.v1
FROZEN_ABI_SHA256: fbadfb4fe7be26157aa8287e2de83c082d906cfe8d458fe36e3dd51d92bedb41
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: G_{i,j} depends only on Z restricted to [i,j].

NODE: def:1.11
KIND: definition
TITLE: Infinite and induced 2-mated-CRT maps, orientation (Definition 1.11)
STATEMENT_SOURCE: source/paper.txt#def1.11@L596-L631
PROOF_SOURCE: -
CONTRACT_ID: S1.def-1.11
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z = (L,R) two-sided planar Brownian motion
SOURCE_QUANTIFIERS: i<j integers
SOURCE_CONCLUSION: G_{-inf,inf}: vertex set Z, i < j adjacent iff (1.11) holds for L (an edge embedded in H+) and/or for R (an edge in H-), two edges if both, a segment on R if j - i = 1; orientation = all directed edges i -> j with i < j; induced map G_{i,j} on vertices {i+1..j} with inherited orientation
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:IsTwoSidedPlanarBM, def:matedCond, def:MatedCRTVertex
ROUTES: -
ROUTE_FOR: -
EDGE: def:IsTwoSidedPlanarBM | source/paper.txt#def1.11@L598-L599 | the driving process
EDGE: def:matedCond | source/paper.txt#def1.11@L601-L607 | edge condition
EDGE: def:MatedCRTVertex | source/paper.txt#def1.11@L621-L631 | vertex set of the induced map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Embedding detail (L609-613) and the DMS21 remark L632-635 are not used.

NODE: thm:1.12
KIND: theorem
TITLE: Directed distances in the 2-mated-CRT map (Theorem 1.12)
STATEMENT_SOURCE: source/paper.txt#thm1.12@L637-L641
PROOF_SOURCE: source/paper.txt#thm1.12-proof@L4697-L4822
CONTRACT_ID: paper.thm_1_12
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z = (L,R) a two-sided planar Brownian motion as in Definition 1.11 (L, R independent bi-infinite one-dimensional Brownian motions, L(0) = R(0) = 0); (G_{0,n}, E_{G_{0,n}}) the induced 2-mated-CRT map of Z on the points 1,...,n
SOURCE_QUANTIFIERS: p > 0; n -> infinity
SOURCE_CONCLUSION: P[n^{1/3} (log n)^{-5} <= max_{1<=i<=j<=n} SDP_{G_{0,n}}(i,j) <= n^{1/3} (log n)^8] = 1 - O_n(n^{-p}) for every p > 0 (1.12)
CONSTANT_SCOPE: O_n constant may depend on p
FROZEN_FILE: DirectedUST/Frozen/Anchors/Thm_1_12.lean
FROZEN_DECL: DirectedUST.thm_1_12
FROZEN_ANCHOR_ID: thm.thm_1_12.v1
FROZEN_ABI_SHA256: 93e0ff08c9d6248fd67d3167445d62a5d1088b36f066b710d43bfd73c6ad734a
DEPS: thm:1.12#proof, def:1.11, def:IsTwoSidedPlanarBM, def:MatedCRTVertex, def:matedCond, def:sdpE
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.12#proof | source/paper.txt#thm1.12@L637-L641 | proof in Section 7.3 (slice G)
EDGE: def:1.11 | source/paper.txt#thm1.12@L637-L638 | induced directed map
EDGE: def:IsTwoSidedPlanarBM | source/paper.txt#thm1.12@L637-L638 | driving Brownian motion
EDGE: def:MatedCRTVertex | source/paper.txt#thm1.12@L637-L641 | vertices
EDGE: def:matedCond | source/paper.txt#thm1.12@L637-L638 | edges
EDGE: def:sdpE | source/paper.txt#thm1.12@L640-L641 | SDP
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Eq (1.12). Printed "(resp. eq. (1.10))" typos at L644-647 are S1-T1.

## Coverage

ITEM: inv:heading:L88
KIND: heading
SOURCE: source/paper.txt#inv:heading:L88@L88-L88
DISPOSITION: EXCLUDED
REASON: heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L89
KIND: heading
SOURCE: source/paper.txt#inv:heading:L89@L89-L89
DISPOSITION: EXCLUDED
REASON: heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L97:BP26
KIND: citation
SOURCE: source/paper.txt#inv:cite:L97:BP26@L97-L97
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L112:KMSW19
KIND: citation
SOURCE: source/paper.txt#inv:cite:L112:KMSW19@L112-L112
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L113:She16
KIND: citation
SOURCE: source/paper.txt#inv:cite:L113:She16@L113-L113
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L114:She16
KIND: citation
SOURCE: source/paper.txt#inv:cite:L114:She16@L114-L114
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L115:GHS23
KIND: citation
SOURCE: source/paper.txt#inv:cite:L115:GHS23@L115-L115
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L118:DDDF20
KIND: citation
SOURCE: source/paper.txt#inv:cite:L118:DDDF20@L118-L118
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L120:DG20
KIND: citation
SOURCE: source/paper.txt#inv:cite:L120:DG20@L120-L120
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L123:LG13
KIND: citation
SOURCE: source/paper.txt#inv:cite:L123:LG13@L123-L123
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L126:MS20
KIND: citation
SOURCE: source/paper.txt#inv:cite:L126:MS20@L126-L126
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L129:LG19
KIND: citation
SOURCE: source/paper.txt#inv:cite:L129:LG19@L129-L129
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L131:DG20
KIND: citation
SOURCE: source/paper.txt#inv:cite:L131:DG20@L131-L131
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L132:DG20
KIND: citation
SOURCE: source/paper.txt#inv:cite:L132:DG20@L132-L132
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L136:BG25
KIND: citation
SOURCE: source/paper.txt#inv:cite:L136:BG25@L136-L136
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L144:BG25
KIND: citation
SOURCE: source/paper.txt#inv:cite:L144:BG25@L144-L144
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:figure:1
KIND: display
SOURCE: source/paper.txt#inv:figure:1@L159-L159
DISPOSITION: EXCLUDED
REASON: figure/caption: illustration only; its content is in the text and no proof relies on content shown only in the figure
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:1.1
KIND: definition
SOURCE: source/paper.txt#inv:definition:1.1@L169-L169
DISPOSITION: NODE def:1.1
REASON: Definition 1.1 and the planar map conventions
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:1.2
KIND: definition
SOURCE: source/paper.txt#inv:definition:1.2@L211-L211
DISPOSITION: NODE def:1.2
REASON: orientation by contour exploration
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.1
KIND: display
SOURCE: source/paper.txt#inv:eq:1.1@L225-L225
DISPOSITION: NODE def:1.2
REASON: display (1.1) E = E(T) union E(T^c)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:1.3
KIND: definition
SOURCE: source/paper.txt#inv:definition:1.3@L239-L239
DISPOSITION: NODE def:1.3, def:sdpE
REASON: directed path and SDP (split into path and length)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L260:She16
KIND: citation
SOURCE: source/paper.txt#inv:cite:L260:She16@L260-L260
DISPOSITION: NODE ext:local-limit, def:uist-map
REASON: local limit of UST maps [She16, Che17]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L268:GP21
KIND: citation
SOURCE: source/paper.txt#inv:cite:L268:GP21@L268-L268
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L288:BG25
KIND: citation
SOURCE: source/paper.txt#inv:cite:L288:BG25@L288-L288
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L295:BG25
KIND: citation
SOURCE: source/paper.txt#inv:cite:L295:BG25@L295-L295
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L297:Mul67
KIND: citation
SOURCE: source/paper.txt#inv:cite:L297:Mul67@L297-L297
DISPOSITION: NODE ext:mullin-bijection
REASON: Mullin bijection cited; Theorem 2.2 is stated by citation
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L297:Ber07
KIND: citation
SOURCE: source/paper.txt#inv:cite:L297:Ber07@L297-L297
DISPOSITION: NODE ext:mullin-bijection
REASON: Mullin bijection cited; Theorem 2.2 is stated by citation
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L298:She16
KIND: citation
SOURCE: source/paper.txt#inv:cite:L298:She16@L298-L298
DISPOSITION: NODE ext:mullin-bijection
REASON: Mullin bijection cited; Theorem 2.2 is stated by citation
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.2
KIND: display
SOURCE: source/paper.txt#inv:eq:1.2@L301-L301
DISPOSITION: NODE def:Step
REASON: increment set
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L310:BG25
KIND: citation
SOURCE: source/paper.txt#inv:cite:L310:BG25@L310-L310
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L311:BG25
KIND: citation
SOURCE: source/paper.txt#inv:cite:L311:BG25@L311-L311
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L325:GHS20
KIND: citation
SOURCE: source/paper.txt#inv:cite:L325:GHS20@L325-L325
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L326:KMT76
KIND: citation
SOURCE: source/paper.txt#inv:cite:L326:KMT76@L326-L326
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L328:BG25
KIND: citation
SOURCE: source/paper.txt#inv:cite:L328:BG25@L328-L328
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L330
KIND: heading
SOURCE: source/paper.txt#inv:heading:L330@L330-L330
DISPOSITION: EXCLUDED
REASON: heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L335:She16
KIND: citation
SOURCE: source/paper.txt#inv:cite:L335:She16@L335-L335
DISPOSITION: NODE ext:local-limit, def:uist-map
REASON: local limit of UST maps [She16, Che17]
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:1.4
KIND: definition
SOURCE: source/paper.txt#inv:definition:1.4@L378-L378
DISPOSITION: NODE def:FutureVertex, def:xk-yk-ek
REASON: FUIST map (R1 walk-built) and the vertices x_k,y_k,e_k
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:figure:2
KIND: display
SOURCE: source/paper.txt#inv:figure:2@L384-L384
DISPOSITION: EXCLUDED
REASON: figure/caption: illustration only; its content is in the text and no proof relies on content shown only in the figure
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.3
KIND: display
SOURCE: source/paper.txt#inv:eq:1.3@L427-L427
DISPOSITION: EXCLUDED
REASON: heuristic definition of X(k) that the source itself says does not make literal sense (infinity minus infinity); the rigorous content is (1.5) in Theorem 1.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.4
KIND: display
SOURCE: source/paper.txt#inv:eq:1.4@L432-L432
DISPOSITION: EXCLUDED
REASON: heuristic limit expression motivating (1.5); rigorous content is in Theorem 1.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:theorem:1.5
KIND: theorem
SOURCE: source/paper.txt#inv:theorem:1.5@L436-L436
DISPOSITION: NODE thm:1.5, thm:1.5#admissible-sequence, def:IsBusemann
REASON: Theorem 1.5 statement; Busemann predicate; footnote 3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.5
KIND: display
SOURCE: source/paper.txt#inv:eq:1.5@L443-L443
DISPOSITION: NODE def:IsBusemann, thm:1.5
REASON: display (1.5)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L445:BG25
KIND: citation
SOURCE: source/paper.txt#inv:cite:L445:BG25@L445-L445
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:theorem:1.6
KIND: theorem
SOURCE: source/paper.txt#inv:theorem:1.6@L454-L454
DISPOSITION: NODE thm:1.6, def:IsStrictStableUpwardLevyLaw, def:scalingPath
REASON: Theorem 1.6 and its limit/scaling definitions
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L461:BG25
KIND: citation
SOURCE: source/paper.txt#inv:cite:L461:BG25@L461-L461
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:theorem:1.7
KIND: theorem
SOURCE: source/paper.txt#inv:theorem:1.7@L464-L464
DISPOSITION: NODE thm:1.7.1, thm:1.7.2, thm:1.7.3, thm:1.7.4
REASON: Theorem 1.7 split into the four frozen parts
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.6
KIND: display
SOURCE: source/paper.txt#inv:eq:1.6@L488-L488
DISPOSITION: NODE thm:1.7.3
REASON: display (1.6)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.7
KIND: display
SOURCE: source/paper.txt#inv:eq:1.7@L491-L491
DISPOSITION: NODE thm:1.7.4
REASON: display (1.7)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:theorem:1.8
KIND: theorem
SOURCE: source/paper.txt#inv:theorem:1.8@L495-L495
DISPOSITION: NODE thm:1.8
REASON: Theorem 1.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.8
KIND: display
SOURCE: source/paper.txt#inv:eq:1.8@L497-L497
DISPOSITION: NODE thm:1.8
REASON: display (1.8)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.9
KIND: display
SOURCE: source/paper.txt#inv:eq:1.9@L499-L499
DISPOSITION: NODE thm:1.8
REASON: display (1.9)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L500:BG25
KIND: citation
SOURCE: source/paper.txt#inv:cite:L500:BG25@L500-L500
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L501:BG25
KIND: citation
SOURCE: source/paper.txt#inv:cite:L501:BG25@L501-L501
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L518:Che17
KIND: citation
SOURCE: source/paper.txt#inv:cite:L518:Che17@L518-L518
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:proof:L526
KIND: proof-region
SOURCE: source/paper.txt#inv:proof:L526@L526-L526
DISPOSITION: NODE thm:1.6#proof, thm:1.6#positive-half, thm:1.6#negative-half, thm:1.6#joint-gluing, ext:whitt-fclt
REASON: Proof of Theorem 1.6 from 1.7 and 1.8 via the heavy-tailed CLT; expanded into hypothesis verification for both halves and gluing
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L527:Whi02
KIND: citation
SOURCE: source/paper.txt#inv:cite:L527:Whi02@L527-L527
DISPOSITION: NODE ext:whitt-fclt
REASON: [Whi02, Theorems 4.5.1-4.5.3] invoked by the proof of Theorem 1.6
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:figure:3
KIND: display
SOURCE: source/paper.txt#inv:figure:3@L530-L530
DISPOSITION: EXCLUDED
REASON: figure/caption: illustration only; its content is in the text and no proof relies on content shown only in the figure
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L533
KIND: heading
SOURCE: source/paper.txt#inv:heading:L533@L533-L533
DISPOSITION: EXCLUDED
REASON: heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L543:Bia21
KIND: citation
SOURCE: source/paper.txt#inv:cite:L543:Bia21@L543-L543
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L548:CKST19
KIND: citation
SOURCE: source/paper.txt#inv:cite:L548:CKST19@L548-L548
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:1.9
KIND: definition
SOURCE: source/paper.txt#inv:definition:1.9@L556-L556
DISPOSITION: NODE def:MeandricSystem, def:1.9, def:uniformMeandricSystem
REASON: meandric system, planar map and orientation, uniform law
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:theorem:1.10
KIND: theorem
SOURCE: source/paper.txt#inv:theorem:1.10@L571-L571
DISPOSITION: NODE thm:1.10
REASON: Theorem 1.10
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:figure:4
KIND: display
SOURCE: source/paper.txt#inv:figure:4@L578-L578
DISPOSITION: EXCLUDED
REASON: figure/caption: illustration only; its content is in the text and no proof relies on content shown only in the figure
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.10
KIND: display
SOURCE: source/paper.txt#inv:eq:1.10@L585-L585
DISPOSITION: NODE thm:1.10
REASON: display (1.10)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L592:DMS21
KIND: citation
SOURCE: source/paper.txt#inv:cite:L592:DMS21@L592-L592
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L593:GMS21
KIND: citation
SOURCE: source/paper.txt#inv:cite:L593:GMS21@L593-L593
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L594:GHS19
KIND: citation
SOURCE: source/paper.txt#inv:cite:L594:GHS19@L594-L594
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:1.11
KIND: definition
SOURCE: source/paper.txt#inv:definition:1.11@L596-L596
DISPOSITION: NODE def:1.11, def:IsTwoSidedPlanarBM, def:matedCond, def:MatedCRTVertex
REASON: infinite and induced mated-CRT map
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.11
KIND: display
SOURCE: source/paper.txt#inv:eq:1.11@L605-L605
DISPOSITION: NODE def:matedCond
REASON: edge condition (1.11)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L612:GMS19
KIND: citation
SOURCE: source/paper.txt#inv:cite:L612:GMS19@L612-L612
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L632:DMS21
KIND: citation
SOURCE: source/paper.txt#inv:cite:L632:DMS21@L632-L632
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:theorem:1.12
KIND: theorem
SOURCE: source/paper.txt#inv:theorem:1.12@L637-L637
DISPOSITION: NODE thm:1.12
REASON: Theorem 1.12
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.12
KIND: display
SOURCE: source/paper.txt#inv:eq:1.12@L640-L640
DISPOSITION: NODE thm:1.12
REASON: display (1.12)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L655:GHS20
KIND: citation
SOURCE: source/paper.txt#inv:cite:L655:GHS20@L655-L655
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L656:KMT76
KIND: citation
SOURCE: source/paper.txt#inv:cite:L656:KMT76@L656-L656
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L661:BG25
KIND: citation
SOURCE: source/paper.txt#inv:cite:L661:BG25@L661-L661
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L663
KIND: heading
SOURCE: source/paper.txt#inv:heading:L663@L663-L663
DISPOSITION: EXCLUDED
REASON: §1.4 Connection with LQG and Conjecture 1.13 (exposition; PLAN §2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L666:BG25
KIND: citation
SOURCE: source/paper.txt#inv:cite:L666:BG25@L666-L666
DISPOSITION: EXCLUDED
REASON: §1.4 Connection with LQG and Conjecture 1.13 (exposition; PLAN §2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L672:DMS21
KIND: citation
SOURCE: source/paper.txt#inv:cite:L672:DMS21@L672-L672
DISPOSITION: EXCLUDED
REASON: §1.4 Connection with LQG and Conjecture 1.13 (exposition; PLAN §2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L681:BG25
KIND: citation
SOURCE: source/paper.txt#inv:cite:L681:BG25@L681-L681
DISPOSITION: EXCLUDED
REASON: §1.4 Connection with LQG and Conjecture 1.13 (exposition; PLAN §2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L693:BG25
KIND: citation
SOURCE: source/paper.txt#inv:cite:L693:BG25@L693-L693
DISPOSITION: EXCLUDED
REASON: §1.4 Connection with LQG and Conjecture 1.13 (exposition; PLAN §2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:1.13
KIND: display
SOURCE: source/paper.txt#inv:eq:1.13@L701-L701
DISPOSITION: EXCLUDED
REASON: §1.4 Connection with LQG and Conjecture 1.13 (exposition; PLAN §2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:conjecture:1.13
KIND: claim
SOURCE: source/paper.txt#inv:conjecture:1.13@L707-L707
DISPOSITION: EXCLUDED
REASON: Conjecture 1.13 is exposition (spec section 7)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L716:DS11
KIND: citation
SOURCE: source/paper.txt#inv:cite:L716:DS11@L716-L716
DISPOSITION: EXCLUDED
REASON: §1.4 Connection with LQG and Conjecture 1.13 (exposition; PLAN §2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L720
KIND: heading
SOURCE: source/paper.txt#inv:heading:L720@L720-L720
DISPOSITION: EXCLUDED
REASON: heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L757
KIND: heading
SOURCE: source/paper.txt#inv:heading:L757@L757-L757
DISPOSITION: EXCLUDED
REASON: heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L758:Mul67
KIND: citation
SOURCE: source/paper.txt#inv:cite:L758:Mul67@L758-L758
DISPOSITION: NODE ext:mullin-bijection
REASON: Mullin bijection cited; Theorem 2.2 is stated by citation
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.1
KIND: display
SOURCE: source/paper.txt#inv:eq:2.1@L761-L761
DISPOSITION: NODE def:Step
REASON: increment set (2.1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L767:She16
KIND: citation
SOURCE: source/paper.txt#inv:cite:L767:She16@L767-L767
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L767:Che17
KIND: citation
SOURCE: source/paper.txt#inv:cite:L767:Che17@L767-L767
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L769:She16
KIND: citation
SOURCE: source/paper.txt#inv:cite:L769:She16@L769-L769
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L769:BP26
KIND: citation
SOURCE: source/paper.txt#inv:cite:L769:BP26@L769-L769
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L770:Ber07
KIND: citation
SOURCE: source/paper.txt#inv:cite:L770:Ber07@L770-L770
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:figure:5
KIND: display
SOURCE: source/paper.txt#inv:figure:5@L784-L784
DISPOSITION: EXCLUDED
REASON: figure/caption: illustration only; its content is in the text and no proof relies on content shown only in the figure
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:2.1
KIND: definition
SOURCE: source/paper.txt#inv:definition:2.1@L792-L792
DISPOSITION: NODE def:MullinTriangulation.ofWalk, claim:mullin-no-loops, def:planar-map-boundary
REASON: Mullin procedure; loop-freeness claim; planar-map-with-boundary preliminaries
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.2
KIND: display
SOURCE: source/paper.txt#inv:eq:2.2@L795-L795
DISPOSITION: NODE def:Step
REASON: display (2.2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.3
KIND: display
SOURCE: source/paper.txt#inv:eq:2.3@L806-L806
DISPOSITION: NODE def:MullinTriangulation.ofWalk
REASON: step case display of Definition 2.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.4
KIND: display
SOURCE: source/paper.txt#inv:eq:2.4@L812-L812
DISPOSITION: NODE def:MullinTriangulation.ofWalk
REASON: step case display of Definition 2.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.5
KIND: display
SOURCE: source/paper.txt#inv:eq:2.5@L821-L821
DISPOSITION: NODE def:MullinTriangulation.ofWalk
REASON: step case display of Definition 2.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.6
KIND: display
SOURCE: source/paper.txt#inv:eq:2.6@L838-L838
DISPOSITION: NODE def:MullinTriangulation.ofWalk
REASON: step case display of Definition 2.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L856:Mul67
KIND: citation
SOURCE: source/paper.txt#inv:cite:L856:Mul67@L856-L856
DISPOSITION: NODE ext:mullin-bijection
REASON: Mullin bijection cited; Theorem 2.2 is stated by citation
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:theorem:2.2
KIND: theorem
SOURCE: source/paper.txt#inv:theorem:2.2@L860-L860
DISPOSITION: NODE thm:2.2, thm:2.2#construction, thm:2.2#boundary, thm:2.2#root-edge, ext:mullin-bijection
REASON: Mullin bijection statement, construction steps, root edge (AUTO-2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L860:Mul67
KIND: citation
SOURCE: source/paper.txt#inv:cite:L860:Mul67@L860-L860
DISPOSITION: NODE ext:mullin-bijection
REASON: Mullin bijection cited; Theorem 2.2 is stated by citation
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.7
KIND: display
SOURCE: source/paper.txt#inv:eq:2.7@L863-L863
DISPOSITION: NODE thm:2.2
REASON: display (2.7)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:figure:6
KIND: display
SOURCE: source/paper.txt#inv:figure:6@L871-L871
DISPOSITION: EXCLUDED
REASON: figure/caption: illustration only; its content is in the text and no proof relies on content shown only in the figure
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:figure:7
KIND: display
SOURCE: source/paper.txt#inv:figure:7@L907-L907
DISPOSITION: EXCLUDED
REASON: figure/caption: illustration only; its content is in the text and no proof relies on content shown only in the figure
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:lemma:2.3
KIND: lemma
SOURCE: source/paper.txt#inv:lemma:2.3@L943-L943
DISPOSITION: NODE lem:2.3
REASON: Lemma 2.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.8
KIND: display
SOURCE: source/paper.txt#inv:eq:2.8@L945-L945
DISPOSITION: NODE lem:2.3
REASON: display (2.8) walk Z
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:proof:L956
KIND: proof-region
SOURCE: source/paper.txt#inv:proof:L956@L956-L956
DISPOSITION: NODE lem:2.3
REASON: one-line inductive proof of Lemma 2.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L958
KIND: heading
SOURCE: source/paper.txt#inv:heading:L958@L958-L958
DISPOSITION: EXCLUDED
REASON: heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:cite:L962:Ber07
KIND: citation
SOURCE: source/paper.txt#inv:cite:L962:Ber07@L962-L962
DISPOSITION: EXCLUDED
REASON: citation for attribution, context or announcement of a strategy; no proof of this slice invokes it as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:2.4
KIND: definition
SOURCE: source/paper.txt#inv:definition:2.4@L985-L985
DISPOSITION: NODE def:mullinMap, claim:mullin-map-wellposed, def:MullinVertex
REASON: Definition 2.4, well-posedness claims, vertex set
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:figure:8
KIND: display
SOURCE: source/paper.txt#inv:figure:8@L993-L993
DISPOSITION: EXCLUDED
REASON: figure/caption: illustration only; its content is in the text and no proof relies on content shown only in the figure
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:2.5
KIND: definition
SOURCE: source/paper.txt#inv:definition:2.5@L1014-L1014
DISPOSITION: NODE def:MMap.IsMullin, def:MMap.size
REASON: intrinsic Mullin map (AUTO-3) and size
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:figure:9
KIND: display
SOURCE: source/paper.txt#inv:figure:9@L1034-L1034
DISPOSITION: EXCLUDED
REASON: figure/caption: illustration only; its content is in the text and no proof relies on content shown only in the figure
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:2.6
KIND: definition
SOURCE: source/paper.txt#inv:definition:2.6@L1083-L1083
DISPOSITION: NODE def:MMap.encodingWalk
REASON: encoding walk
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.10
KIND: display
SOURCE: source/paper.txt#inv:eq:2.10@L1087-L1087
DISPOSITION: NODE def:MMap.encodingWalk
REASON: display (2.10)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:proposition:2.7
KIND: proposition
SOURCE: source/paper.txt#inv:proposition:2.7@L1112-L1112
DISPOSITION: NODE prop:2.7, def:MMap.Iso, prop:2.7#image-is-mullin, prop:2.7#f3f2f1, prop:2.7#surjectivity, prop:2.7#iso-invariance, prop:2.7#bijections
REASON: Proposition 2.7 with its hidden proof steps (AUTO-1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:proof:L1120
KIND: proof-region
SOURCE: source/paper.txt#inv:proof:L1120@L1120-L1120
DISPOSITION: NODE prop:2.7#image-is-mullin, prop:2.7#f3f2f1, prop:2.7#surjectivity, prop:2.7#bijections
REASON: one-line proof expanded into steps (S1-P2 SOURCE_GAP)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:figure:10
KIND: display
SOURCE: source/paper.txt#inv:figure:10@L1129-L1129
DISPOSITION: EXCLUDED
REASON: figure/caption: illustration only; its content is in the text and no proof relies on content shown only in the figure
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:lemma:2.8
KIND: lemma
SOURCE: source/paper.txt#inv:lemma:2.8@L1134-L1134
DISPOSITION: NODE lem:2.8, lem:2.8#boundary-correspondence
REASON: Lemma 2.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.11
KIND: display
SOURCE: source/paper.txt#inv:eq:2.11@L1136-L1136
DISPOSITION: NODE lem:2.8
REASON: display (2.11)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:heading:L1148
KIND: heading
SOURCE: source/paper.txt#inv:heading:L1148@L1148-L1148
DISPOSITION: EXCLUDED
REASON: heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:definition:2.9
KIND: definition
SOURCE: source/paper.txt#inv:definition:2.9@L1157-L1157
DISPOSITION: NODE def:orientation
REASON: orientation of a Mullin map
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:eq:2.13
KIND: display
SOURCE: source/paper.txt#inv:eq:2.13@L1172-L1172
DISPOSITION: NODE def:orientation
REASON: display (2.13)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:figure:11
KIND: display
SOURCE: source/paper.txt#inv:figure:11@L1176-L1176
DISPOSITION: EXCLUDED
REASON: figure/caption: illustration only; its content is in the text and no proof relies on content shown only in the figure
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:lemma:2.10
KIND: lemma
SOURCE: source/paper.txt#inv:lemma:2.10@L1204-L1204
DISPOSITION: NODE lem:2.10
REASON: Lemma 2.10
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:proof:L1212
KIND: proof-region
SOURCE: source/paper.txt#inv:proof:L1212@L1212-L1212
DISPOSITION: NODE lem:2.10#orientation-unmarked, lem:2.10#marking-count
REASON: one-line proof expanded into two steps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L149:planar-map-conventions
KIND: definition
SOURCE: source/paper.txt#inv:L149:planar-map-conventions@L149-L157
DISPOSITION: NODE def:1.1
REASON: planar map conventions, directed edges, dual map
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L184:ust-map
KIND: definition
SOURCE: source/paper.txt#inv:L184:ust-map@L184-L184
DISPOSITION: NODE def:ustWalkLaw
REASON: UST map abbreviation; walk-built (R1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L185:directed-planar-map
KIND: definition
SOURCE: source/paper.txt#inv:L185:directed-planar-map@L185-L197
DISPOSITION: NODE def:1.2
REASON: orientation, directed planar map, doubly/singly oriented edges
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L198:contour-exploration
KIND: definition
SOURCE: source/paper.txt#inv:L198:contour-exploration@L198-L209
DISPOSITION: NODE def:1.2
REASON: corner and contour exploration
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L234:directed-ust-map
KIND: definition
SOURCE: source/paper.txt#inv:L234:directed-ust-map@L234-L237
DISPOSITION: NODE def:ustWalkLaw, def:1.2
REASON: directed UST map
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L251:directed-cycle
KIND: definition
SOURCE: source/paper.txt#inv:L251:directed-cycle@L251-L253
DISPOSITION: NODE def:1.3
REASON: directed cycle
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L255:main-results-list
KIND: claim
SOURCE: source/paper.txt#inv:L255:main-results-list@L255-L293
DISPOSITION: EXCLUDED
REASON: announcement of the main results (spec section 7: overview bullet list)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L295:mating-of-trees-overview
KIND: claim
SOURCE: source/paper.txt#inv:L295:mating-of-trees-overview@L295-L328
DISPOSITION: EXCLUDED
REASON: overview of the proof strategy and tools (spec section 7); the Mullin walk definition is in Section 2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L335:uist-limit
KIND: definition
SOURCE: source/paper.txt#inv:L335:uist-limit@L335-L364
DISPOSITION: NODE def:uist-map, ext:local-limit
REASON: UIST map as local limit (R1: not formalized)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L365:xk-yk-setup
KIND: definition
SOURCE: source/paper.txt#inv:L365:xk-yk-setup@L365-L377
DISPOSITION: NODE def:xk-yk-ek
REASON: x_0, y_0, branches, lambda_0
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L396:fuist-orientation
KIND: definition
SOURCE: source/paper.txt#inv:L396:fuist-orientation@L396-L405
DISPOSITION: NODE def:FutureVertex
REASON: directed FUIST map orientation
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L407:fuist-remark
KIND: claim
SOURCE: source/paper.txt#inv:L407:fuist-remark@L407-L412
DISPOSITION: EXCLUDED
REASON: remark: reason for the name and why the left branch is singly oriented (commentary; the orientation rule is in L401-405)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L414:xk-def
KIND: definition
SOURCE: source/paper.txt#inv:L414:xk-def@L414-L419
DISPOSITION: NODE def:xVertex
REASON: e_k and x_k for k >= 1 (defined from M_{0,inf}; moved out of def:xk-yk-ek by F13/F14)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L420:busemann-heuristic
KIND: claim
SOURCE: source/paper.txt#inv:L420:busemann-heuristic@L420-L434
DISPOSITION: EXCLUDED
REASON: heuristic motivation of the Busemann function (see eq 1.3, 1.4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L445:thm1.5-strategy
KIND: proof-region
SOURCE: source/paper.txt#inv:L445:thm1.5-strategy@L445-L451
DISPOSITION: EXCLUDED
REASON: announcement of the proof of Theorem 1.5 (Prop 3.5, Lemma 3.2, Cor 3.8, Cor 3.10); the proof topology lives in slice C
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L459:thm1.6-constant
KIND: claim
SOURCE: source/paper.txt#inv:L459:thm1.6-constant@L459-L462
DISPOSITION: NODE thm:1.6
REASON: remark that the limit law is determined up to a multiplicative constant (recorded in CONSTANT_SCOPE)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L470:footnote3
KIND: claim
SOURCE: source/paper.txt#inv:L470:footnote3@L470-L479
DISPOSITION: NODE thm:1.5#admissible-sequence
REASON: footnote 3: existence of admissible sequences x_{-K-j}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L493:thm1.7-1.8-strategy
KIND: proof-region
SOURCE: source/paper.txt#inv:L493:thm1.7-1.8-strategy@L493-L525
DISPOSITION: EXCLUDED
REASON: overview paragraph announcing the proofs of Theorems 1.7 and 1.8 (spec section 7); proofs are in slices D and E (L518 cites [Che17, Prop 6] only as announcement)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L533:models-overview
KIND: claim
SOURCE: source/paper.txt#inv:L533:models-overview@L533-L555
DISPOSITION: EXCLUDED
REASON: introductory text for Section 1.3 and the definition of arc diagrams is covered by Definition 1.9; the rest is context and attribution
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L568:On-notation
KIND: claim
SOURCE: source/paper.txt#inv:L568:On-notation@L568-L569
DISPOSITION: EXCLUDED
REASON: O_n notation
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L632:dms-remark
KIND: claim
SOURCE: source/paper.txt#inv:L632:dms-remark@L632-L635
DISPOSITION: EXCLUDED
REASON: remark "not needed for this paper" (relation to SLE and LQG)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L644:finite-map-remarks
KIND: claim
SOURCE: source/paper.txt#inv:L644:finite-map-remarks@L644-L650
DISPOSITION: EXCLUDED
REASON: remarks about infinite SDP for i > j and the counterpart of Theorems 6.1 and 6.4; not used
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L651:thm1.10-1.12-strategy
KIND: proof-region
SOURCE: source/paper.txt#inv:L651:thm1.10-1.12-strategy@L651-L661
DISPOSITION: EXCLUDED
REASON: overview of the comparison argument for Theorems 1.10 and 1.12 (spec section 7); proof topology in slice G
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L720:section2-roadmap
KIND: claim
SOURCE: source/paper.txt#inv:L720:section2-roadmap@L720-L755
DISPOSITION: EXCLUDED
REASON: roadmap of Section 2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L775:planar-map-boundary
KIND: definition
SOURCE: source/paper.txt#inv:L775:planar-map-boundary@L775-L789
DISPOSITION: NODE def:planar-map-boundary
REASON: planar map with boundary, triangulation, size
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L892:loop-orientation
KIND: definition
SOURCE: source/paper.txt#inv:L892:loop-orientation@L892-L894
DISPOSITION: NODE def:planar-map-boundary
REASON: clockwise/counterclockwise convention
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L894:properties-1-3
KIND: claim
SOURCE: source/paper.txt#inv:L894:properties-1-3@L894-L917
DISPOSITION: NODE claim:mullin-prop-1, claim:mullin-prop-2, claim:mullin-prop-3
REASON: Properties (1)-(3) of Mullin triangulations (SOURCE_GAP)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L919:characterization-remark
KIND: claim
SOURCE: source/paper.txt#inv:L919:characterization-remark@L919-L920
DISPOSITION: EXCLUDED
REASON: remark that properties (1)-(3) characterize Mullin triangulations; "not needed in this work"
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L921:triangle-terminology
KIND: definition
SOURCE: source/paper.txt#inv:L921:triangle-terminology@L921-L940
DISPOSITION: NODE def:mullin-terminology
REASON: triangle names and arc notation
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L967:section22-recall
KIND: claim
SOURCE: source/paper.txt#inv:L967:section22-recall@L958-L969
DISPOSITION: EXCLUDED
REASON: introductory text of Section 2.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L970:half-edge-map
KIND: definition
SOURCE: source/paper.txt#inv:L970:half-edge-map@L970-L983
DISPOSITION: NODE def:half-edge-map
REASON: planar map with boundary and half edges, spanning tree on it
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1007:mullin-map-term
KIND: definition
SOURCE: source/paper.txt#inv:L1007:mullin-map-term@L1007-L1013
DISPOSITION: NODE def:mullinMap
REASON: a map obtained by f2 is called a Mullin map
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1042:arc-determines-corners
KIND: claim
SOURCE: source/paper.txt#inv:L1042:arc-determines-corners@L1042-L1046
DISPOSITION: EXCLUDED
REASON: remark about when the arc determines C^1, C^2 (not used)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1047:uniform-mullin-map
KIND: definition
SOURCE: source/paper.txt#inv:L1047:uniform-mullin-map@L1047-L1047
DISPOSITION: NODE def:uniformWalk
REASON: uniform Mullin map of fixed size
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1048:st-map-as-mullin-map
KIND: claim
SOURCE: source/paper.txt#inv:L1048:st-map-as-mullin-map@L1048-L1054
DISPOSITION: NODE claim:st-map-mullin-map
REASON: an ST map is a Mullin map of size 2n
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1056:bijection-claim
KIND: claim
SOURCE: source/paper.txt#inv:L1056:bijection-claim@L1056-L1061
DISPOSITION: NODE prop:2.7
REASON: Mullin maps of size n are in bijection with walks (restated as Proposition 2.7)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1062:contour-exploration-mullin
KIND: definition
SOURCE: source/paper.txt#inv:L1062:contour-exploration-mullin@L1062-L1070
DISPOSITION: NODE def:contour-exploration, claim:contour-visit-counts
REASON: contour exploration of a Mullin map and its visit counts
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1074:mullin-map-boundaries
KIND: definition
SOURCE: source/paper.txt#inv:L1074:mullin-map-boundaries@L1074-L1081
DISPOSITION: NODE def:mullin-map-boundaries, lem:2.8#boundary-correspondence
REASON: boundary pieces of a Mullin map and correspondence with t
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1105:def26-examples
KIND: claim
SOURCE: source/paper.txt#inv:L1105:def26-examples@L1105-L1110
DISPOSITION: EXCLUDED
REASON: examples of the encoding walk for Figure 9 (illustration)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1123:size-notation
KIND: definition
SOURCE: source/paper.txt#inv:L1123:size-notation@L1123-L1124
DISPOSITION: NODE lem:2.8
REASON: notation #D for Mullin maps and the sentence that Lemma 2.8 is a corollary of Lemma 2.3
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1185:half-edges-unoriented
KIND: definition
SOURCE: source/paper.txt#inv:L1185:half-edges-unoriented@L1185-L1186
DISPOSITION: NODE def:orientation
REASON: half edges are unoriented and unusable by directed paths
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1188:orientation-remarks
KIND: claim
SOURCE: source/paper.txt#inv:L1188:orientation-remarks@L1188-L1198
DISPOSITION: NODE claim:st-map-mullin-map
REASON: alignment of Definitions 1.2 and 2.9 for ST maps; the remark on directed cycles and out-of-order simple paths is commentary leading to Section 2.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

ITEM: inv:L1200:uniform-directed-mullin-map
KIND: definition
SOURCE: source/paper.txt#inv:L1200:uniform-directed-mullin-map@L1200-L1202
DISPOSITION: NODE def:uniformWalk
REASON: uniform directed Mullin map
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet

## Report

EXTRACTOR: extractor-A/sonnet. Slice A.

**Source ranges read.** `source/paper.txt` L88-L1215 in full (Sections 1 and 2.1-2.3); L1805-L1912 (start of Section 2.7, for `def:walkLaw`, `def:xVertex`, `def:FutureVertex`); L2313-L2380, L2648-L2700, L3518-L3522 (only the starts of the proofs of Thm 1.7 and 1.8, to set `PROOF_SOURCE` locators); L4697 (start of the proof of Thms 1.10 and 1.12). `ERRATA.md`, `graph/EXTRACTION_SPEC.md`, `graph/INVENTORY.md`, `graph/inventory.json`, `graph/anchor-table.md`, `review/source-audit/S1.md`, and the statement part only (after `namespace DirectedUST`) of the 34 frozen declaration files that slice A owns. Formulas were read from the transcript only; I did not open the TeX files, because the displays in my range (1.5)-(1.12), (2.2)-(2.13) were legible in the transcript and S1 already records the TeX readings. If the reviewer needs to settle the lower/upper arc macro (rules (1)-(4) of Def 2.6), S1's macro dictionary was used.

**Counts.** 75 nodes (34 frozen anchors: 11 theorem roots `prop:2.7`, `lem:2.10`, `thm:1.5`, `thm:1.6`, `thm:1.7.1-4`, `thm:1.8`, `thm:1.10`, `thm:1.12` and 23 definition anchors; 3 external; 38 other: definitions, claims, steps, applications) and 175 EDGE lines (every DEPS entry has exactly one). No ROUTES nodes (no alternative routes in slice A). Coverage: 171 records (128 inventory items plus 43 added `inv:Lnnn:slug` items); 83 mapped to nodes, 88 EXCLUDED.

**Cross-slice edges (targets I do not own).** `thm:1.5#proof` (C), `thm:1.7.1#proof`, `thm:1.7.2#proof`, `thm:1.7.3#proof`, `thm:1.7.4#proof` (D), `thm:1.8#proof` (E), `thm:1.10#proof`, `thm:1.12#proof` (G), `def:fui-mullin-map` (B; from `def:FutureVertex` and `def:xVertex`). I own `thm:1.6#proof` and the steps below it.
Nodes of slice A that other slices should depend on (they feed no root inside slice A but feed roots through other slices): `lem:2.3`, `lem:2.8`, `thm:2.2` (and `thm:2.2#construction`, `#boundary`, `#root-edge`), `claim:mullin-prop-1/2/3`, `claim:mullin-no-loops`, `def:ustWalkLaw` (Thm 6.2), `claim:st-map-mullin-map`, `def:MullinVertex`, `thm:1.5#admissible-sequence` (slice C should add it to `thm:1.5#proof`; I also made `thm:1.5` depend on it directly).

**Alternate routes.** None found in slice A.

**SOURCE_GAP nodes.** `claim:mullin-no-loops`, `claim:mullin-prop-1`, `claim:mullin-prop-2`, `claim:mullin-prop-3` (Properties (1)-(3) and loop-freeness asserted without proof; S1 Q1/S), `claim:mullin-map-wellposed` (Def 2.4 facts, S1), `thm:2.2#construction` (S1), `thm:2.2#root-edge` (S1-P1, AUTO-2), `claim:contour-visit-counts` (S1-P2), `prop:2.7#image-is-mullin`, `prop:2.7#f3f2f1`, `prop:2.7#surjectivity` (S1-P2, one-line proof), `lem:2.8#boundary-correspondence` (S1), `claim:st-map-mullin-map` (S1-Q3/Q4), `thm:1.6#positive-half`, `thm:1.6#negative-half`, `thm:1.6#joint-gluing` (extractor-proposed gaps with no S1 ID: hypotheses of [Whi02], time reversal, joint convergence and gluing in D(R); related S1-Q6). Notes on `lem:2.10#marking-count` mention that "follows directly" hides a counting step (no SOURCE_GAP tag).

**New `ext:` IDs.** None; I own the canonical ones I cite: `ext:mullin-bijection`, `ext:local-limit`, `ext:whitt-fclt`. Not created (left to the slices that use them): `ext:kmt` and `external:GHS20` (cited only in the overview L325-326, L655-656, excluded), and `external:Che17#prop6` (exponential degree tail, cited as announcement at L518 for Thm 1.7(3); slice D should add a node, suggested ID `ext:che17-degree-tail`, if its proof invokes it).

**New node IDs not in the spec's canonical list** (for the merger): `def:1.1`, `def:1.2`, `def:1.3`, `def:1.9`, `def:1.11`, `def:uist-map`, `def:xk-yk-ek`, `def:planar-map-boundary`, `def:half-edge-map`, `def:mullin-terminology`, `def:contour-exploration`, `def:mullin-map-boundaries`, `claim:mullin-prop-1/2/3`, `claim:mullin-no-loops`, `claim:mullin-map-wellposed`, `claim:contour-visit-counts`, `claim:st-map-mullin-map`, `lem:2.8#boundary-correspondence`, `lem:2.10#orientation-unmarked`, `lem:2.10#marking-count`, `prop:2.7#*`, `thm:2.2#*`, `thm:1.5#admissible-sequence`, `thm:1.6#*`. Frozen definitions that cover a numbered Definition (2.1, 2.4, 2.5, 2.6, 2.9, 1.4) are the canonical IDs for them, so there are no `def:2.1`, `def:2.4`, `def:2.5`, `def:2.9`, `def:1.4` nodes.

**Uncertainty list.**
1. Coverage `KIND` for figures and the conjecture: the inventory kinds `figure` and `conjecture` are not in the coverage schema's list; I kept them as in `inventory.json`. The merger may need to map them.
2. `def:MullinVertex` (anchor-table range L239-260) and `def:walkLaw` (range L1817-1840) have source ranges in the table that do not match their defining text; I cited the defining text (L989-990 and L1821-1824, L1910-1912) and noted the table range. The frozen docstring of `def:walkLaw` points to eq (2.19) at L1603-1640, which I did not use.
3. `def:IsBusemann` and the theorem roots depend on `def:walkLaw` and `def:Step` for the carrier; the source never names the walk in these statements. This is topology bookkeeping, not a source premise.
4. `thm:1.6` does not depend on `thm:1.5` (the Lean statement takes the Busemann property as a hypothesis, AUTO-8); the source reads "the Busemann function", which presupposes Thm 1.5. Orchestrator decides whether to add that edge.
5. `PROOF_SOURCE` of `thm:1.7.x`, `thm:1.8`, `thm:1.5`, `thm:1.10`, `thm:1.12` are locators for the start of the proof in other slices; the end line of some ranges is approximate (`thm:1.7.1` L2675-L2700, `thm:1.7.2` L2648-L2674). Slices D, E, G should replace them.
6. `def:xVertex` states the x_k via the source text only (k-th half edge of the FUI Mullin map away from lambda_0, L1895-1905); I did not read the Lean body, so I cannot say the frozen definition's hitting-time form matches; that is for the statement audit.
7. `def:ustWalkLaw` depends on `thm:2.2` (the Mullin construction defining the UST map) even though under R1 only the walk-to-map direction is formalized; `thm:2.2` is modeled with the cited bijection as `ext:mullin-bijection`, as the paper gives no proof of Thm 2.2.
8. Splitting Thm 1.6's one-line proof into three application nodes is my judgment under the step threshold (hypothesis discharge for [Whi02], carrier change walk to path on R).
9. `thm:1.10`: the (log n)^{-5} bound is undefined at n = 1 (S1); recorded in NOTE only.

**Confirmations.** No Lean evidence was sought: I read no proof bodies, `Internal/`, `Infrastructure/`, `review/plans/`, `tools/ref/`, `STATUS.md`, axioms or status. The only Lean text read was the statement part of the frozen anchor files that slice A owns (and their docstrings). No anchor ABI was edited or inferred; the `FROZEN_*` fields were copied programmatically from `graph/anchor-table.md`. No other file was changed; `graph/packets/slice-A.md` is the only output (intermediate generator scripts were kept in the session scratchpad). I did not run Lean, did not commit and did not spawn subagents.
