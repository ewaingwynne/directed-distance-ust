# Proof dependency database: Directed distances in spanning-tree-decorated planar maps

GRAPH_VERSION: 4
ROOTS: prop:2.7, lem:2.10, lem:2.18, lem:2.18.restricted, lem:2.19, prop:3.5, thm:1.5, thm:1.6, thm:1.7.1, thm:1.7.2, thm:1.7.3, thm:1.7.4, thm:1.8, thm:1.10, thm:1.12, thm:6.1, thm:6.2, thm:6.4, prop:7.1, prop:7.2, lem:7.3
CORPUS: source/paper.txt sha256:128fd448ff138491d507dcfc73f2fdb574deb18e1c75f8abecfcd2192f606cc8
CONVENTIONS: see graph/EXTRACTION_SPEC.md §3 (rulings R1-R4, AUTO-1-AUTO-13, E1)
STANDING_ASSUMPTIONS: -
EXTERNAL_POLICY: cited results and named standard theorems explicitly invoked by a proof are KIND external leaves (graph/EXTRACTION_SPEC.md §5); routine facts below the step threshold are not nodes
FROZEN_ANCHORS: prop:2.7, lem:2.10, lem:2.18, lem:2.18.restricted, lem:2.19, prop:3.5, thm:1.5, thm:1.6, thm:1.7.1, thm:1.7.2, thm:1.7.3, thm:1.7.4, thm:1.8, thm:1.10, thm:1.12, thm:6.1, thm:6.2, thm:6.4, prop:7.1, prop:7.2, lem:7.3, def:Step, def:walkLaw, def:MullinTriangulation.ofWalk, def:mullinMap, def:MMap.IsMullin, def:MMap.size, def:MMap.Iso, def:MMap.encodingWalk, def:orientation, def:MullinVertex, def:sdpE, def:uniformWalk, def:ustWalkLaw, def:FutureVertex, def:xVertex, def:IsBusemann, def:IsStrictStableUpwardLevyLaw, def:scalingPath, def:MeandricSystem, def:uniformMeandricSystem, def:matedCond, def:MatedCRTVertex, def:IsTwoSidedPlanarBM, def:leftmostGeodesic, def:geodesicCutMaps, def:boltzmannLaw, def:boltzC, def:simultaneousRunningMinTimes, def:MatedVertex, def:IsCouplingSeq, def:KMTMoment, def:Cond3, def:GoodEvent
FROZEN_MANIFEST: frozen-anchor-manifest.json | sha256:e12060a82c5876554f44211d1ae4d06de077123a230d9d4a253689024a7a0a49
WRITER: orchestrator/opus-5.5/session-764ac799
GLOBAL_REVIEWER: reviewer-global/sonnet
GLOBAL_REVIEW_REF: graph/reviews/global.review.md

The dependency direction is `NODE -> prerequisite`. `DEPS` is conjunctive. `ROUTES` lists alternative `KIND: route`
nodes; one route is sufficient. Lean fields are initialized planning metadata and are not evaluated here. Node schema:
see `~/.claude/skills/build-proof-dependency-graph/assets/DEPGRAPH.template.md`.
NODE: def:2.14#leftmost-general
KIND: definition
TITLE: Leftmost directed geodesic between two boundary vertices of a directed planar map with boundary (Definition 2.14, general form)
STATEMENT_SOURCE: source/paper.txt#def:2.14#leftmost-general@L1454-L1460
PROOF_SOURCE: -
CONTRACT_ID: B.def.2.14.leftmost-general
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (M,E) a directed map that is a planar map with boundary (possibly infinite, as m_{0,inf} in Cor 3.8); x, x' vertices of M lying on dM (not necessarily distinct); the union U of all directed geodesics of (M,E) from x to x' is neither empty nor a single vertex, or x = x' (the geodesic degenerates into a single point)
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/opus-5.5/session-764ac799
REVIEWER: verifier-global/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Record proposed by reviewer-global/sonnet (graph/reviews/global.review.md F1), entered into the graph by the central writer, independently reviewed by verifier-global/sonnet (graph/reviews/global-verify.review.md, V1). SOURCE_GAP: scope of the frozen anchor. The anchor def:leftmostGeodesic (and its step def:2.14#boundary-arc-directed, S2-P1) is the Mullin-map instance x = x1, x' = x2 of the directed Mullin map of an encoding walk; that is all the Lean file carries and all S2 verified. Cors 3.8 and 3.9 use the leftmost geodesic from x_k (not an apex) to u_{T_m}, in the infinite map m_{0,inf} and in the finite map m_{0,T_m}. For those pairs the printed claim "the union of geodesics is a directed planar map with boundary" is asserted without argument, and the clockwise boundary arc being a directed path of minimal length (a directed geodesic) is not printed at all: Def 2.14 only names the arc "the leftmost directed geodesic" and Cor 3.8 needs it to be one (to build the infinite geodesic from the P_{k,m}). Neither is covered by the anchor. The reading "leftmost geodesic from x to x is the single point" is not literal for the leftmost geodesic; it is forced by Cor 3.9 when x_k = u_{T_m} (as by Lemma 2.19 for the anchor). The hypothesis x, x' on dM is not stated by the source at the applications; it is discharged at cor:3.8#geodesics-nested and cor:3.9#leftmost-identification. This node carries the general printed definition (second half of Definition 2.14, L1454-L1460) so that those two nodes no longer consume the instance-scoped anchor. The anchor stays the dependency of the x1->x2 uses (lem:2.19 family, def:geodesicCutMaps).
EDGE: def:2.14 | source/paper.txt#def:2.14#leftmost-general@L1450-L1454 | geodesics whose union U is taken
EDGE: def:planar-map-boundary | source/paper.txt#def:2.14#leftmost-general@L1454-L1460 | planar map with boundary, dM, clockwise boundary arc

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

NODE: lem:2.11
KIND: lemma
TITLE: No clockwise directed simple cycle
STATEMENT_SOURCE: source/paper.txt#lem:2.11@L1223-L1225
PROOF_SOURCE: source/paper.txt#lem:2.11#proof@L1231-L1245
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
DEPS: def:orientation, def:MMap.IsMullin, lem:2.11#first-crossing, def:planar-map-boundary
ROUTES: -
ROUTE_FOR: -
EDGE: def:orientation | source/paper.txt#lem:2.11#proof@L1233-L1236 | Def 2.9: each edge of M minus T is singly oriented from first to second crossing of the contour exploration
EDGE: def:MMap.IsMullin | source/paper.txt#lem:2.11#proof@L1231-L1237 | Mullin map data: ST T, contour exploration eta keeping T to its left, starting at a corner of the external face
EDGE: lem:2.11#first-crossing | source/paper.txt#lem:2.11#proof@L1238-L1245 | proof body: first crossing of eta with the cycle is from unbounded to bounded component, forcing counterclockwise
EDGE: def:planar-map-boundary | source/paper.txt#lem:2.11@L1219-L1225 | clockwise / counterclockwise for a simple loop (unbounded component to the left / right) used in the statement
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Restriction to simple cycles is the paper's own (L1227-1230). Read with S2-Q7: simple cycle = distinct vertices and edges, 2-cycles allowed.

NODE: lem:2.11#first-crossing
KIND: step
TITLE: First crossing of the contour exploration with a cycle is right-to-left
STATEMENT_SOURCE: source/paper.txt#lem:2.11#proof@L1231-L1245
PROOF_SOURCE: source/paper.txt#lem:2.11#proof@L1231-L1245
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
DEPS: def:orientation, def:MMap.IsMullin, def:contour-exploration
ROUTES: -
ROUTE_FOR: -
EDGE: def:orientation | source/paper.txt#lem:2.11#proof@L1233-L1237 | orientation of e in M minus T goes from first to second crossing; eta keeps T to its left so the first crossing is right-to-left
EDGE: def:MMap.IsMullin | source/paper.txt#lem:2.11#proof@L1238-L1241 | T spanning tree so the cycle contains an edge of M minus T; eta starts at a corner of the external face
EDGE: def:contour-exploration | source/paper.txt#lem:2.11#proof@L1231-L1233 | eta is the contour exploration of m defined before Definition 2.6: it keeps T to its left and starts at a corner of the external face
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
DEPS: lem:2.11, def:orientation, lem:2.12#uniqueness, lem:2.12#ccw-arc-directed, def:planar-map-boundary
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.11 | source/paper.txt#lem:2.12#proof@L1257-L1259 | E_m satisfies requirement (4) by Lemma 2.11 (existence half of (a))
EDGE: def:orientation | source/paper.txt#lem:2.12#proof@L1257-L1259 | E_m satisfies (1)-(3) by construction in Def 2.9
EDGE: lem:2.12#uniqueness | source/paper.txt#lem:2.12#proof@L1260-L1272 | uniqueness half of (a)
EDGE: lem:2.12#ccw-arc-directed | source/paper.txt#lem:2.12#proof@L1273-L1283 | second claim (b)
EDGE: def:planar-map-boundary | source/paper.txt#lem:2.12@L1249-L1256 | clockwise/counterclockwise arcs and clockwise directed simple cycles in the statement
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
DEPS: def:MMap.IsMullin, def:mullinMap, def:mullin-map-boundaries, def:mullin-terminology
ROUTES: -
ROUTE_FOR: -
EDGE: def:MMap.IsMullin | source/paper.txt#def:boundary-sets@L1293-L1295 | finite Mullin map m, corners C1, C2 with apexes x1, x2
EDGE: def:mullinMap | source/paper.txt#def:boundary-sets@L1297-L1303 | correspondence of the four map arcs with the four triangulation arcs under Def 2.4
EDGE: def:mullin-map-boundaries | source/paper.txt#def:boundary-sets@L1294-L1297 | the four boundary arcs dL m, d-bar-L m, dR m, d-bar-R m recalled from above Definition 2.6 and #-counts
EDGE: def:mullin-terminology | source/paper.txt#def:boundary-sets@L1298-L1303 | the four boundary arcs dL t, dR t, d-bar-L t, d-bar-R t of the triangulation (yellow, purple, red, blue arcs)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
DEPS: def:MullinTriangulation.ofWalk, def:mullinMap, prop:2.7, def:orientation, def:time-pair#well-defined
ROUTES: -
ROUTE_FOR: -
EDGE: def:MullinTriangulation.ofWalk | source/paper.txt#def:time-pair@L1304-L1337 | Mullin procedure steps, triangles added at step a,b, active edges lambda_a, lambda_b
EDGE: prop:2.7 | source/paper.txt#def:time-pair@L1304-L1308 | t_n and Z attached to m_n via the Mullin bijection
EDGE: def:orientation | source/paper.txt#def:time-pair@L1304-L1306 | darts of E_{m_n}
EDGE: def:time-pair#well-defined | source/paper.txt#def:time-pair@L1316-L1337 | existence/uniqueness of the pair and the direction/nesting claims
EDGE: def:mullinMap | source/paper.txt#def:time-pair@L1317-L1328 | red and black edges of m_n as red/yellow edges and black edges crossing blue edges of t_n (Definition 2.4)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
EDGE: prop:2.7 | source/paper.txt#def:time-pair@L1332-L1335 | identification of m_b with the directed Mullin map of size b associated with t_b
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: the claims "e points from u_a to u_b" and "e belongs to E_{m_b}" (L1329-L1335) and the uniqueness of (a,b) are asserted without proof; S2 re-derives them (stack matching of N and S steps) and verifies them numerically, but lists no P-item (S2-P6 concerns only the identification of the darts of m_{c,d} inside m_{0,inf}). A doubly oriented red edge has two darts with distinct pairs (S2).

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Both endpoint hypotheses needed (S2: smallest counterexamples n=4 EWEW without hypotheses). S2-Q7: directed simple path = darts of E_m with pairwise distinct vertices, k>=1.

NODE: lem:2.13#induction
KIND: step
TITLE: Induction on j for b_j <= a_{j+1}
STATEMENT_SOURCE: source/paper.txt#lem:2.13#proof@L1358-L1437
PROOF_SOURCE: source/paper.txt#lem:2.13#proof@L1358-L1437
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
DEPS: lem:2.13#point-set-I, def:orientation, lem:2.11, def:time-pair, def:boundary-sets
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.13#point-set-I | source/paper.txt#lem:2.13#proof@L1395-L1407 | I separates u_{b_{j+1}} (bounded component) from the endpoint set on dt_n (unbounded component)
EDGE: def:orientation | source/paper.txt#lem:2.13#proof@L1413-L1421 | boundary arc edges are only singly oriented toward u_{b_j}
EDGE: lem:2.11 | source/paper.txt#lem:2.13#proof@L1419-L1421 | P_C contradicts the absence of clockwise directed simple cycles
EDGE: def:time-pair | source/paper.txt#lem:2.13#proof@L1409-L1417 | e_(a_{j+1},b_{j+1}) belongs to E_{m_bj} as b_{j+1}<=b_j
EDGE: def:boundary-sets | source/paper.txt#lem:2.13#proof@L1398-L1401 | end point u_{b_k} in V-bar(m_n): incident to an edge of d-bar-L t_n or a half edge e_end of d-bar-R m_n; P-tilde ends on dL t_n union dR t_n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: First half of Definition 2.14 (directed geodesic). The leftmost geodesic is def:2.14#leftmost-general (general pair of boundary vertices, used by Cors 3.8/3.9) and its Mullin x1->x2 instance, the frozen anchor def:leftmostGeodesic (used by Def 2.15 and Lemma 2.19). L1465-1468: a geodesic never visits a point twice (minimality), not a node.

NODE: def:leftmostGeodesic
KIND: definition
TITLE: Leftmost directed geodesic (Def 2.14, literal boundary-arc reading)
STATEMENT_SOURCE: source/paper.txt#def:leftmostGeodesic@L1450-L1470
PROOF_SOURCE: -
CONTRACT_ID: paper.leftmostGeodesic
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (M,E) directed map with boundary; x,x' on dM; either the union of all directed geodesics from x to x' is neither empty nor a single vertex, or x = x' (the geodesic degenerates into a single point)
SOURCE_QUANTIFIERS: for all directed maps with boundary and boundary vertices x,x'
SOURCE_CONCLUSION: the leftmost directed geodesic from x to x' is the clockwise boundary arc from x to x' of the directed planar map formed by the union of all directed geodesics; for x = x' it is the single point (reading forced by Lemma 2.19, L1658-L1661, and Def 2.15, L1517-L1520). Lean anchor: the instance x = x1, x' = x2 of the directed Mullin map of an encoding walk, as a list of arrows (Option; none never occurs)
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen literal form (AUTO-12): clockwise boundary arc of the union of geodesics; the greedy-leftmost description is a lemma, not part of this node. The Lean anchor is the Mullin-map instance (x1 to x2). SOURCE_GAP lives in the child step def:2.14#boundary-arc-directed.

NODE: def:2.14#boundary-arc-directed
KIND: step
TITLE: The clockwise boundary arc of the union of geodesics is a directed simple path
STATEMENT_SOURCE: source/paper.txt#def:leftmostGeodesic@L1457-L1464
PROOF_SOURCE: source/paper.txt#def:leftmostGeodesic@L1457-L1464
CONTRACT_ID: B.def.2.14.arc-directed
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (m,E_m) a finite directed Mullin map; x = x1, x' = x2; U = union of all directed geodesics from x1 to x2, nonempty and not a single vertex
SOURCE_QUANTIFIERS: for all finite directed Mullin maps (m,E_m)
SOURCE_CONCLUSION: U is a directed planar map with boundary and its clockwise boundary arc from x1 to x2 is a directed (simple) path of minimal length, i.e. a directed geodesic
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.14, def:orientation, def:MMap.IsMullin
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.14 | source/paper.txt#def:leftmostGeodesic@L1457-L1464 | geodesics are simple paths sharing endpoints; U is their union
EDGE: def:orientation | source/paper.txt#def:leftmostGeodesic@L1458-L1464 | applied to directed Mullin maps
EDGE: def:MMap.IsMullin | source/paper.txt#def:leftmostGeodesic@L1462-L1466 | the only case used: P from the apex x1 of C1 to the apex x2 of C2 of a Mullin map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P1 (the paper does not prove that the clockwise boundary arc of U is a directed path; true numerically for n<=9 and equal to the greedy leftmost path). Scoped to Mullin maps (x1 -> x2) because that is all S2 verified and all the Lean anchor carries. The general pair of boundary vertices used by Cors 3.8/3.9 is recorded separately in def:2.14#leftmost-general.

NODE: def:geodesicCutMaps
KIND: definition
TITLE: Left and right geodesic maps cut by a directed geodesic (Def 2.15)
STATEMENT_SOURCE: source/paper.txt#def:geodesicCutMaps@L1470-L1530
PROOF_SOURCE: -
CONTRACT_ID: paper.geodesicCutMaps
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: xs an encoding walk (AUTO-1; m = the Mullin map of xs, in the sense of Prop 2.7); P = the leftmost directed geodesic of (m,E_m) from x1 to x2 (Def 2.14, literal form, AUTO-12); |P| = 0 allowed
SOURCE_QUANTIFIERS: for all encoding walks xs
SOURCE_CONCLUSION: the pair (m^L, m^R) of Definition 2.15 for this P, as intrinsic maps with marked boundary path P (corners C^{1,L}, C^{2,L}, C^{1,R}, C^{2,R} as in the proof of Lemma 2.19, marked vertex x2, marked half edge empty): vertices/edges/half edges of M^L (resp. M^R) are those of M in the left (resp. right) set of I = dM(C1,C2) union P, those on P in both; T^L=T restricted, T^R = P union T restricted; E^L restriction of E_m, E^R restriction with every edge of P singly oriented along P; degenerate x1=x2: M^L a point, M^R=M
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Geodesic/GeodesicCutMaps.lean
FROZEN_DECL: DirectedUST.geodesicCutMaps
FROZEN_ANCHOR_ID: def.geodesicCutMaps.v1
FROZEN_ABI_SHA256: 6c3e77241212f1c4f86ffda98b837fdd555d51f92dba2cc6da3593f98e8ed517
DEPS: def:2.15, def:leftmostGeodesic, def:orientation, def:MMap.IsMullin
ROUTES: -
ROUTE_FOR: -
EDGE: def:leftmostGeodesic | source/paper.txt#def:geodesicCutMaps@L1470-L1475 | the frozen Lean anchor cuts along the leftmost geodesic (the only P used, Lemma 2.19 L1711-L1713)
EDGE: def:orientation | source/paper.txt#def:geodesicCutMaps@L1470-L1473 | E_m restricted to the left/right pieces
EDGE: def:MMap.IsMullin | source/paper.txt#def:geodesicCutMaps@L1470-L1473 | Mullin map data m, apexes x1, x2, boundary arc dM(C1,C2)
EDGE: def:2.15 | source/paper.txt#def:geodesicCutMaps@L1470-L1522 | Definition 2.15 for an arbitrary directed geodesic; the anchor is the instance P = leftmost geodesic
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen anchor = leftmost cut only (anchor-table "Def 2.15 (leftmost cut)"). Cuts along an arbitrary geodesic (Lemma 2.16) use def:2.15, not this node. The corrected left/right set convention of the frozen docstring (edges of ba minus P only in the left set; half edges only in the right set) is the S2-Q2 reading of the same definition. Remark L1523-L1535 is motivation.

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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
DEPS: def:2.15, def:2.14, def:orientation, lem:2.16#reduction, lem:2.16#TL-connected
ROUTES: -
ROUTE_FOR: -
EDGE: def:orientation | source/paper.txt#lem:2.16@L1539-L1542 | dM(C1,C2) is a directed path so a directed geodesic exists
EDGE: lem:2.16#reduction | source/paper.txt#lem:2.16#proof@L1549-L1553 | T^R spanning tree follows from T^L spanning tree
EDGE: lem:2.16#TL-connected | source/paper.txt#lem:2.16#proof@L1553-L1568 | connectedness of T^L
EDGE: def:2.15 | source/paper.txt#lem:2.16@L1537-L1546 | the maps M^L, M^R and sets T^L, T^R cut by an arbitrary directed geodesic P
EDGE: def:2.14 | source/paper.txt#lem:2.16@L1540-L1544 | P is an arbitrary directed geodesic from x1 to x2
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
DEPS: def:2.15, def:MMap.IsMullin
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.15 | source/paper.txt#lem:2.16#proof@L1549-L1553 | T^R = P union T restricted to M^R; T^L = T restricted to the left set
EDGE: def:MMap.IsMullin | source/paper.txt#lem:2.16#proof@L1549-L1550 | "Since T is an ST of m"
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
DEPS: lem:2.11, def:orientation, def:2.15, def:2.14, def:MMap.IsMullin
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.11 | source/paper.txt#lem:2.16#proof@L1562-L1568 | the cycle formed by P[x,x'] and S is a clockwise directed simple cycle
EDGE: def:orientation | source/paper.txt#lem:2.16#proof@L1560-L1562 | edges of T off dM(C1,C2) are doubly oriented
EDGE: def:2.15 | source/paper.txt#lem:2.16#proof@L1553-L1560 | M^R minus P, T^L, branch of T from x2
EDGE: def:2.14 | source/paper.txt#lem:2.16#proof@L1557-L1559 | P is a geodesic, hence a simple path: S meets P only at x, x'
EDGE: def:MMap.IsMullin | source/paper.txt#lem:2.16#proof@L1555-L1557 | T is an ST of m: unique branch of T from x2 to u
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P3 (the cycle P[x,x'] union S is asserted clockwise without proof; also needs S intersect P = {x,x'}, x != x').

NODE: def:boltzC
KIND: definition
TITLE: Normalizing constant C_{l,r} of the Boltzmann Mullin law (Def 2.17)
STATEMENT_SOURCE: source/paper.txt#def:boltzC@L1579-L1600
PROOF_SOURCE: -
CONTRACT_ID: paper.boltzC
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: l,r in Z>=0
SOURCE_QUANTIFIERS: for all l,r
SOURCE_CONCLUSION: C_{l,r} = sum over Mullin maps m (all sizes n, marks included) of 4^{-n} 1{#dL m = l, #dR m = r, #d-bar-L m = #d-bar-R m = 0}, read on encoding walks (AUTO-1: iso classes of Mullin maps are the encoding walks w of length n) as the sum of 4^{-|w|} over the walks ending at their simultaneous running minimum (-l,-r) (Lemma 2.8); finiteness and positivity are not part of the definition
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Boltzmann/BoltzC.lean
FROZEN_DECL: DirectedUST.boltzC
FROZEN_ANCHOR_ID: def.boltzC.v1
FROZEN_ABI_SHA256: 7de55f2564d6a3b8bb91ec9dbb4e73aa70af171444b377965e1cfe9e3b601b6d
DEPS: def:MMap.IsMullin, def:MMap.size, def:MMap.encodingWalk, lem:2.8, prop:2.7
ROUTES: -
ROUTE_FOR: -
EDGE: def:MMap.IsMullin | source/paper.txt#def:boltzC@L1579-L1585 | sum over Mullin maps with boundary-arc counts
EDGE: def:MMap.size | source/paper.txt#def:boltzC@L1579-L1585 | weight 4^{-n} with n = size of m
EDGE: def:MMap.encodingWalk | source/paper.txt#def:boltzC@L1579-L1585 | Mullin maps summed through their encoding walks
EDGE: lem:2.8 | source/paper.txt#def:boltzC@L1579-L1585 | the support {#dL = l, #dR = r, #d-bar-L = #d-bar-R = 0} equals the walks with L(n)=min L=-l, R(n)=min R=-r
EDGE: prop:2.7 | source/paper.txt#def:boltzC@L1579-L1585 | maps of size n correspond bijectively to walks of n steps
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Frozen as the sum of weights over encoding walks; never through tau (E1). Finiteness and positivity are NOT part of the definition: they are proved in lem:2.18#c-finite / lem:2.18 (S2-P5).

NODE: def:boltzmannLaw
KIND: definition
TITLE: Boltzmann Mullin map with parameter (l,r) and its orientation (Def 2.17)
STATEMENT_SOURCE: source/paper.txt#def:boltzmannLaw@L1579-L1600
PROOF_SOURCE: -
CONTRACT_ID: paper.boltzmannLaw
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Finiteness of tau a.s. is Prop 3.5 (not needed here, L1611-1613).

NODE: lem:2.18
KIND: lemma
TITLE: Normalizing constants and the free law at l=0 (corrected Lemma 2.18, E1)
STATEMENT_SOURCE: source/paper.txt#lem:2.18@L1593-L1622
PROOF_SOURCE: source/paper.txt#lem:2.18#proof@L1623-L1640
CONTRACT_ID: paper.lemma_2_18
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: l,r in Z>=0; Z one-sided simple random walk from (0,0); tau, E_{l,r} as printed (printed statement: conditional law of the Mullin map of Z|[0,tau-1] given E_{l,r} is Boltzmann(l,r); C_{l,r}=4P[E_{l,r}])
SOURCE_QUANTIFIERS: (i) for all l,r in Z>=0; (ii) l = 0 and all r in Z>=0
SOURCE_CONCLUSION: FROZEN corrected form: (i) 0<C_{l,r}<infinity for all l,r (well-definedness of Def 2.17, L1594); (ii) for l=0 and all r: P[E_{0,r}]>0, C_{0,r}=4P[E_{0,r}] and the conditional law of Z|[0,tau-1] given E_{0,r} is the Boltzmann law. The printed claim is false for l>=1 (E1) and is not a node
CONSTANT_SCOPE: none
FROZEN_FILE: DirectedUST/Frozen/Anchors/Lemma_2_18.lean
FROZEN_DECL: DirectedUST.lemma_2_18
FROZEN_ANCHOR_ID: thm.lemma_2_18.v1
FROZEN_ABI_SHA256: 89de9f71ab5409f97194964255d2ef1735bc85655011ed4854b33edb0449ffc0
DEPS: def:2.18.tau-E, def:boltzC, def:boltzmannLaw, lem:2.18#c-finite, lem:2.18#E-positive, lem:2.18#l0-identification
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.18.tau-E | source/paper.txt#lem:2.18@L1603-L1622 | tau and E_{l,r}
EDGE: def:boltzC | source/paper.txt#lem:2.18@L1603-L1640 | C_{l,r} in conclusions (i),(ii)
EDGE: def:boltzmannLaw | source/paper.txt#lem:2.18@L1603-L1622 | Boltzmann law in the conclusion (ii)
EDGE: lem:2.18#c-finite | source/paper.txt#lem:2.18@L1594-L1596 | finiteness and positivity of C_{l,r}
EDGE: lem:2.18#E-positive | source/paper.txt#lem:2.18#proof@L1623-L1624 | positive probability of E_{l,r}
EDGE: lem:2.18#l0-identification | source/paper.txt#lem:2.18#proof@L1624-L1635 | for l=0: law of the Mullin map of Z/[0,tau-1] given E_{0,r} is the Boltzmann law and C_{0,r} = 4P[E_{0,r}] (2.22)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: E1 root. Inventory item inv:lemma:2.18 maps to this node and lem:2.18.restricted.

NODE: lem:2.18.restricted
KIND: lemma
TITLE: Lemma 2.18 restricted form: conditional law on first-passage walks (E1 repair)
STATEMENT_SOURCE: source/paper.txt#lem:2.18@L1603-L1622
PROOF_SOURCE: source/paper.txt#lem:2.18#proof@L1623-L1640
CONTRACT_ID: paper.lemma_2_18_restricted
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Asserted "Clearly"; a witness walk choice (witness step).

NODE: lem:2.18#conditioning-identity
KIND: step
TITLE: Conditioning on E_{l,r}: Z|[0,n] has weight 4^{-n}; law = Boltzmann weights restricted to first-passage walks
STATEMENT_SOURCE: source/paper.txt#lem:2.18#proof@L1624-L1640
PROOF_SOURCE: source/paper.txt#lem:2.18#proof@L1624-L1640
CONTRACT_ID: B.lem.2.18.conditioning
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: tau, E_{l,r}; m the Mullin map of Z|[0,tau-1]
SOURCE_QUANTIFIERS: for all l,r
SOURCE_CONCLUSION: on E_{l,r}: L(tau-1)=min L=-l, R(tau-1)=min R=-r (2.23); Z(tau)-Z(tau-1)=(-1,0); by Lemma 2.8 #dL m=l, #dR m=r, #d-bar-L m=#d-bar-R m=0 (2.24); size n iff tau=n+1; each Z|[0,n] has probability 4^{-n} before conditioning; by Prop 2.7 the conditional law of m given E_{l,r} is proportional to 4^{-n} on the Def 2.17 support restricted to walks with no earlier simultaneous running minimum (the printed identification "tau=n+1 iff Z|[0,n] has these properties", L1633-L1635, omits this restriction; E1)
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: E1: the printed identification (L1633-L1635) is false for l>=1 (S2-F1; no earlier simultaneous running minimum is also needed). Eq (2.23),(2.24) mapped here. Not a SOURCE_GAP: a printed error, repaired in the two frozen roots. Feeds lem:2.18.restricted directly and lem:2.18 through lem:2.18#l0-identification.

NODE: lem:2.18#c-finite
KIND: step
TITLE: C_{l,r} is positive and finite
STATEMENT_SOURCE: source/paper.txt#lem:2.18@L1594-L1596
PROOF_SOURCE: source/paper.txt#lem:2.18#proof@L1623-L1640
CONTRACT_ID: B.lem.2.18.c-finite
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: l,r in Z>=0
SOURCE_QUANTIFIERS: for all l,r
SOURCE_CONCLUSION: 0<C_{l,r}<infinity (the well-definedness of Def 2.17 that L1594 attributes to Lemma 2.18); by Lemma 2.8 and Prop 2.7 the support of (2.18) is the set of walks of length n with L(n)=min L=-l, R(n)=min R=-r, so C_{l,r} = sum_n 4^{-n} #{such walks}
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P5 (the source says Def 2.17 is well defined "follows from Lemma 2.18" (L1594), but its proof only gives C=4P[E] which is false for l>=1 (E1); finiteness and positivity are never proved). Proof route of the repair (not the source's): ballot-number product formula, S2-P5; positivity via a path of length l+r. Neither argument is part of this node's source content.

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
DEPS: def:MMap.IsMullin, def:orientation, def:sdpE, def:2.14, def:mullin-map-boundaries
ROUTES: -
ROUTE_FOR: -
EDGE: def:MMap.IsMullin | source/paper.txt#def:2.19.sets@L1682-L1704 | sets of Mullin maps defined by boundary counts and marks
EDGE: def:orientation | source/paper.txt#def:2.19.sets@L1693-L1704 | orientations E_{m^L}, E_{m^R} and directed geodesics
EDGE: def:sdpE | source/paper.txt#def:2.19.sets@L1682-L1704 | SDP_m(x1,x2) = length of a shortest directed path
EDGE: def:2.14 | source/paper.txt#def:2.19.sets@L1690-L1704 | "unique directed geodesic" in (4) of M^L_{l,s}, "a directed geodesic" in (4) of M^R_{s,r}
EDGE: def:mullin-map-boundaries | source/paper.txt#def:2.19.sets@L1684-L1704 | #dL m, #dR m counts in the definitions of the three classes
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
DEPS: def:orientation, def:2.19.sets, def:leftmostGeodesic, def:sdpE
ROUTES: -
ROUTE_FOR: -
EDGE: def:orientation | source/paper.txt#lem:2.19#proof@L1681-L1682 | dM(C1,C2) is a directed path of length l, so P exists and s <= l (implicit: the source writes "positive integers l >= s")
EDGE: def:2.19.sets | source/paper.txt#lem:2.19#proof@L1681-L1704 | M_{l,r,s} and the target product set
EDGE: def:leftmostGeodesic | source/paper.txt#lem:2.19#proof@L1681-L1684 | len(P) is the length of the leftmost geodesic
EDGE: def:sdpE | source/paper.txt#lem:2.19#proof@L1684-L1686 | len(P) = SDP_m(x1,x2) = s
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Fix "positive integers l>=s" (L1681): s<=l is implicit (not stated why).

NODE: lem:2.19#Phi-well-defined
KIND: step
TITLE: Construction of Phi: cut maps m^L, m^R are Mullin maps
STATEMENT_SOURCE: source/paper.txt#lem:2.19#proof@L1706-L1727
PROOF_SOURCE: source/paper.txt#lem:2.19#proof@L1706-L1727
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
EDGE: def:leftmostGeodesic | source/paper.txt#lem:2.19#proof@L1709-L1712 | P is the leftmost directed geodesic from x1 to x2, of length s
EDGE: def:geodesicCutMaps | source/paper.txt#lem:2.19#proof@L1712-L1716 | Definition 2.15 gives (M^L,E^L), (M^R,E^R)
EDGE: lem:2.16 | source/paper.txt#lem:2.19#proof@L1724-L1725 | T^L, T^R are spanning trees; applied to the leftmost geodesic P (premise "P is a directed geodesic" via def:leftmostGeodesic -> def:2.14#boundary-arc-directed)
EDGE: def:MMap.IsMullin | source/paper.txt#lem:2.19#proof@L1716-L1725 | target carrier of intrinsic Mullin maps (AUTO-1): corners C^{1,L}, C^{2,L}, C^{1,R}, C^{2,R}
EDGE: prop:2.7 | source/paper.txt#lem:2.19#proof@L1724-L1725 | AUTO-1: the cut maps are recognized as Mullin maps, i.e. images of f2 on their encoding walks
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: AUTO-1: Lean states Lemma 2.19 on the encoding walks f3(m^L), f3(m^R); Mullin-map-ness is a conclusion of Phi, not an assumption (S2 Def 2.15 plan).

NODE: lem:2.19#Phi-orientation-left
KIND: step
TITLE: E^L equals the Def 2.9 orientation of m^L
STATEMENT_SOURCE: source/paper.txt#lem:2.19#proof@L1729-L1738
PROOF_SOURCE: source/paper.txt#lem:2.19#proof@L1729-L1738
CONTRACT_ID: B.lem.2.19.Phi-orientation-left
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m a Mullin map; dM(C1,C2) its clockwise arc from x1 to x2; M^L a sub-map of M containing dM(C1,C2) as its clockwise boundary arc from x1 to x2 such that m^L=(M^L,T^L,C^{1,L},C^{2,L},x2,empty) is a Mullin map and E^L is the restriction of E_m to M^L (this holds for the left cut map of Phi, and, in lem:2.19#inverse-orientation, for the factor m^L of a glued map)
SOURCE_QUANTIFIERS: for every such (m, m^L)
SOURCE_CONCLUSION: E^L = E_{m^L}: E^L satisfies (1)-(3) of Lemma 2.12 for m^L (dM(C1,C2) clockwise arc in both m and m^L, restriction of E_m) and (4) by Lemma 2.11
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.12, lem:2.11, def:orientation, def:geodesicCutMaps, lem:2.19#Phi-well-defined
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.12 | source/paper.txt#lem:2.19#proof@L1736-L1738 | uniqueness of the orientation satisfying (1)-(4)
EDGE: lem:2.11 | source/paper.txt#lem:2.19#proof@L1734-L1736 | (4): no clockwise directed simple cycle
EDGE: def:orientation | source/paper.txt#lem:2.19#proof@L1729-L1734 | E^L is the restriction of E_m; (1)-(3) hold in E^L
EDGE: lem:2.19#Phi-well-defined | source/paper.txt#lem:2.19#proof@L1729-L1730 | m^L is a Mullin map (forward direction)
EDGE: def:geodesicCutMaps | source/paper.txt#lem:2.19#proof@L1729-L1731 | "E^L is exactly the restriction of E_m to M^L" (Definition 2.15)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:2.19#Phi-orientation-right
KIND: step
TITLE: E^R equals the Def 2.9 orientation of m^R
STATEMENT_SOURCE: source/paper.txt#lem:2.19#proof@L1740-L1753
PROOF_SOURCE: source/paper.txt#lem:2.19#proof@L1740-L1753
CONTRACT_ID: B.lem.2.19.Phi-orientation-right
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m a Mullin map; P a directed path from x1 to x2 in E_m lying in M^R with P the clockwise boundary arc of m^R; m^R=(M^R,T^R,C^{1,R},C^{2,R},x2,empty) a Mullin map with T^R = P union T restricted; E^R the restriction of E_m to M^R with every edge of P singly oriented along P (this holds for the right cut map of Phi, and in lem:2.19#inverse-orientation for the factor m^R of a glued map)
SOURCE_QUANTIFIERS: for every such (m, m^R)
SOURCE_CONCLUSION: E^R = E_{m^R}: edges of T^R minus P are off dM(C1,C2) hence doubly oriented; P is oriented along the clockwise order; M^R minus T^R edges singly oriented; E^R subset E_m so no clockwise directed simple cycle (Lemma 2.11); apply Lemma 2.12
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.12, lem:2.11, def:orientation, def:geodesicCutMaps, lem:2.19#Phi-well-defined
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.12 | source/paper.txt#lem:2.19#proof@L1751-L1753 | uniqueness of the orientation satisfying (1)-(4)
EDGE: lem:2.11 | source/paper.txt#lem:2.19#proof@L1748-L1751 | (4): no clockwise directed simple cycle in (m^R,E^R) because E^R subset E_m
EDGE: def:orientation | source/paper.txt#lem:2.19#proof@L1740-L1748 | restriction of E_m; P directed path in E_m, edges of T^R minus P doubly oriented
EDGE: lem:2.19#Phi-well-defined | source/paper.txt#lem:2.19#proof@L1740-L1741 | m^R is a Mullin map (forward direction)
EDGE: def:geodesicCutMaps | source/paper.txt#lem:2.19#proof@L1740-L1742 | "E^R is exactly the restriction of E_m to M^R except that all edges in P are singly oriented" (Definition 2.15)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: lem:2.19#Phi-image-in-product
KIND: step
TITLE: Phi(m) lies in M^L_{l,s} x M^R_{s,r}
STATEMENT_SOURCE: source/paper.txt#lem:2.19#proof@L1755-L1756
PROOF_SOURCE: source/paper.txt#lem:2.19#proof@L1755-L1756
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
DEPS: def:2.19.sets, lem:2.19#Phi-orientation-left, lem:2.19#Phi-orientation-right, def:leftmostGeodesic, def:geodesicCutMaps, def:sdpE, def:2.14
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.19.sets | source/paper.txt#lem:2.19#proof@L1755-L1756 | membership conditions of M^L_{l,s} and M^R_{s,r}
EDGE: lem:2.19#Phi-orientation-left | source/paper.txt#lem:2.19#proof@L1755-L1756 | orientations are E_{m^L}, E_{m^R}
EDGE: lem:2.19#Phi-orientation-right | source/paper.txt#lem:2.19#proof@L1755-L1756 | orientations are E_{m^L}, E_{m^R}
EDGE: def:leftmostGeodesic | source/paper.txt#lem:2.19#proof@L1755-L1756 | P is the unique geodesic of m^L (other geodesics lie to its right) and a geodesic of m^R
EDGE: def:geodesicCutMaps | source/paper.txt#lem:2.19#proof@L1755-L1756 | #dL m^L = l, no half edges in m^L (half edges lie in the right set), #dL m^R = s
EDGE: def:sdpE | source/paper.txt#lem:2.19#proof@L1755-L1756 | SDP_{m^L} = SDP_{m^R} = s
EDGE: def:2.14 | source/paper.txt#lem:2.19#proof@L1755-L1756 | directed geodesic / uniqueness of the geodesic in (4)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P4 (gluing needs the arcs simple, i.e. the Def 2.5 repair S1-P2/AUTO-3, and that the glued object satisfies the full Def 2.5).

NODE: lem:2.19#inverse-orientation
KIND: step
TITLE: Orientation of the glued map is E^L union E^R
STATEMENT_SOURCE: source/paper.txt#lem:2.19#proof@L1779-L1797
PROOF_SOURCE: source/paper.txt#lem:2.19#proof@L1779-L1797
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
EDGE: lem:2.12 | source/paper.txt#lem:2.19#proof@L1788-L1791 | P (ccw arc of m^L) is a directed path in E^L and hence in E_m
EDGE: lem:2.19#Phi-orientation-left | source/paper.txt#lem:2.19#proof@L1785-L1787 | verbatim argument for the left part, applied to the glued m and the factor m^L (generalized hypotheses of F23, discharged by lem:2.19#gluing)
EDGE: lem:2.19#Phi-orientation-right | source/paper.txt#lem:2.19#proof@L1792-L1797 | verbatim argument for the right part, applied to the glued m and m^R (generalized hypotheses of F24, discharged by lem:2.19#gluing and the second bullet)
EDGE: lem:2.19#gluing | source/paper.txt#lem:2.19#proof@L1779-L1783 | the glued map m
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P4 (the paper only says "By comparing the definitions"; omits SDP_m=s (a shorter path could cross P back and forth) and leftmostness of P; true exhaustively for sizes<=11).

NODE: lem:2.19#bijection
KIND: step
TITLE: Phi: M_{l,r,s} -> M^L_{l,s} x M^R_{s,r} is a bijection with inverse the gluing
STATEMENT_SOURCE: source/paper.txt#lem:2.19#proof@L1799-L1800
PROOF_SOURCE: source/paper.txt#lem:2.19#proof@L1799-L1800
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
DEPS: lem:2.19#Phi-well-defined, lem:2.19#Phi-image-in-product, lem:2.19#gluing, lem:2.19#inverse-membership, def:geodesicCutMaps, def:leftmostGeodesic
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.19#Phi-well-defined | source/paper.txt#lem:2.19#proof@L1800-L1801 | Phi well defined
EDGE: lem:2.19#Phi-image-in-product | source/paper.txt#lem:2.19#proof@L1800-L1801 | Phi lands in the product set
EDGE: lem:2.19#gluing | source/paper.txt#lem:2.19#proof@L1800-L1801 | Phi^{-1} well defined
EDGE: lem:2.19#inverse-membership | source/paper.txt#lem:2.19#proof@L1800-L1801 | Phi^{-1} lands in M_{l,r,s}
EDGE: def:geodesicCutMaps | source/paper.txt#lem:2.19#proof@L1799-L1800 | Phi(Phi^{-1}(m^L,m^R)) cuts the glued map along P and returns (m^L,m^R); Phi^{-1}(Phi(m)) regluing returns m
EDGE: def:leftmostGeodesic | source/paper.txt#lem:2.19#proof@L1799-L1800 | P is the leftmost geodesic of the glued map (lem:2.19#inverse-membership), so Phi can be applied to it
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: "it is clear that the mappings Phi and Phi^{-1} are inverses of each other" (L1799-L1800) is asserted without argument (S2 verifies it by exhaustive counts, sizes <= 11: Phi injective and #S_W = sum #S_L #S_R). Carrier change: finite maps with leftmost geodesic <-> pairs of cut maps.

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
DEPS: lem:2.19#bijection, def:MMap.size, def:geodesicCutMaps
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.19#bijection | source/paper.txt#lem:2.19#proof@L1801-L1806 | edges of m split into left and right pieces under Phi
EDGE: def:MMap.size | source/paper.txt#lem:2.19#proof@L1801-L1803 | size of a Mullin map (edges plus half edges)
EDGE: def:geodesicCutMaps | source/paper.txt#lem:2.19#proof@L1804-L1807 | the s edges of P occur in both m^L and m^R, all other edges and half edges in exactly one (Definition 2.15)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
DEPS: def:boltzmannLaw, lem:2.18#c-finite, lem:2.19#nontrivial-setup, lem:2.19#size-identity, lem:2.19#bijection, lem:2.19#Phi-orientation-left, lem:2.19#Phi-orientation-right
ROUTES: -
ROUTE_FOR: -
EDGE: def:boltzmannLaw | source/paper.txt#lem:2.19#proof@L1806-L1809 | weights 4^{-n}/C_{l,r}
EDGE: lem:2.19#size-identity | source/paper.txt#lem:2.19#proof@L1806-L1809 | 4^{-s(m)} factorizes
EDGE: lem:2.19#bijection | source/paper.txt#lem:2.19#proof@L1809-L1815 | the conditional support is the product set
EDGE: lem:2.19#Phi-orientation-left | source/paper.txt#lem:2.19#proof@L1812-L1815 | M^L determines E^L
EDGE: lem:2.19#Phi-orientation-right | source/paper.txt#lem:2.19#proof@L1812-L1815 | M^R determines E^R
EDGE: lem:2.18#c-finite | source/paper.txt#lem:2.19#proof@L1806-L1809 | C_{l,r} in (0,infinity): the premise of def:boltzmannLaw, discharged here
EDGE: lem:2.19#nontrivial-setup | source/paper.txt#lem:2.19#proof@L1809-L1810 | the event {len(P)=s} is the class M_{l,r,s}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Eq (2.25) mapped here. Positivity of P[|P|=s] is implicit for s in the support; "conditionally independent" for s outside the support is vacuous.

NODE: lem:2.19
KIND: lemma
TITLE: Conditional independence of the directed left and right geodesic maps given |P|
STATEMENT_SOURCE: source/paper.txt#lem:2.19@L1643-L1672
PROOF_SOURCE: source/paper.txt#lem:2.19#proof@L1674-L1815
CONTRACT_ID: paper.lemma_2_19
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: l,r in Z>=0; m(l,r)=(M,T,C1,C2,x2,empty) Boltzmann Mullin map with orientation E(l,r); x1,x2 apexes; P the leftmost directed geodesic from x1 to x2 (exists since dM(C1,C2) is a directed path; x1=x2 allowed); (M^L,E^L),(M^R,E^R) the directed left and right geodesic maps cut by P (Def 2.15)
SOURCE_QUANTIFIERS: for all l,r in Z>=0 (and every s in Z>=0 for the conditioning on {|P|=s}; vacuous when the event is null)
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
EDGE: def:geodesicCutMaps | source/paper.txt#lem:2.19@L1661-L1663 | directed left and right geodesic maps cut by P
EDGE: lem:2.19#trivial-case | source/paper.txt#lem:2.19#proof@L1674-L1681 | case  P =0
EDGE: lem:2.19#nontrivial-setup | source/paper.txt#lem:2.19#proof@L1681-L1704 | case 1<=s<=l
EDGE: lem:2.19#Phi-orientation-left | source/paper.txt#lem:2.19@L1663-L1665 | M^L determines E^L
EDGE: lem:2.19#Phi-orientation-right | source/paper.txt#lem:2.19@L1663-L1665 | M^R determines E^R
EDGE: lem:2.19#product-formula | source/paper.txt#lem:2.19#proof@L1806-L1815 | conditional independence
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
DEPS: def:walkLaw, def:Step
ROUTES: -
ROUTE_FOR: -
EDGE: def:walkLaw | source/paper.txt#eq:2.27@L1833-L1836 | "almost surely": Z is the one-sided infinite simple random walk (law walkLaw)
EDGE: def:Step | source/paper.txt#eq:2.27@L1823-L1826 | increments of Z in {(1,0),(0,1),(-1,0),(0,-1)} (2.26)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
DEPS: def:fui-mullin-triangulation, lem:2.3, eq:2.27, claim:mullin-prop-1, claim:mullin-prop-2, claim:mullin-prop-3
ROUTES: -
ROUTE_FOR: -
EDGE: def:fui-mullin-triangulation | source/paper.txt#def:fui-mullin-triangulation@L1836-L1861 | the objects t_{0,infinity}, lambda_n
EDGE: lem:2.3 | source/paper.txt#def:fui-mullin-triangulation@L1836-L1838 | "thanks to Lemma 2.3 and the descriptions above": properties of finite triangulations pass to the union
EDGE: eq:2.27 | source/paper.txt#def:fui-mullin-triangulation@L1836-L1838 | (2.27) gives infinitely many boundary vertices on both sides and local finiteness
EDGE: claim:mullin-prop-1 | source/paper.txt#def:fui-mullin-triangulation@L1836-L1841 | Property (1) of t_{0,inf} passes from the finite t_n (colors of vertices and edges)
EDGE: claim:mullin-prop-2 | source/paper.txt#def:fui-mullin-triangulation@L1843-L1846 | Property (2): boundary arcs of t_n increase with n and are monochromatic
EDGE: claim:mullin-prop-3 | source/paper.txt#def:fui-mullin-triangulation@L1847-L1848 | Property (3): red/blue trees of t_n exhaust to spanning trees of t_{0,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
DEPS: def:fui-mullin-triangulation, def:fui-mullin-triangulation#properties, def:mullinMap, def:orientation, def:contour-exploration
ROUTES: -
ROUTE_FOR: -
EDGE: def:fui-mullin-triangulation | source/paper.txt#def:fui-mullin-map@L1879-L1893 | red and blue triangles of t_{0,infinity}
EDGE: def:fui-mullin-triangulation#properties | source/paper.txt#def:fui-mullin-map@L1886-L1893 | T_{0,infinity} is the red tree; infinite boundary
EDGE: def:mullinMap | source/paper.txt#def:fui-mullin-map@L1879-L1886 | Def 2.4 generalized to t_{0,infinity}
EDGE: def:orientation | source/paper.txt#def:fui-mullin-map@L1902-L1910 | orientation E_{0,infinity} defined as in Def 2.9
EDGE: def:contour-exploration | source/paper.txt#def:fui-mullin-map@L1905-L1909 | contour exploration eta_{0,inf} from C_{0,inf} (equivalently at lambda_0) to infinity keeping T_{0,inf} on its left; E_{0,inf} is obtained from it as in Def 2.9 with dM(C1,C2) replaced by dL t_{0,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Shift invariance of the law of Z|[a,infinity) is elementary (i.i.d. increments); not a node. Canonical ID for the shifted maps m_{a,b} (spec §6).

NODE: def:fui-mullin-map#increasing-union
KIND: step
TITLE: m_{0,infinity} is the increasing union of m_{0,n}; E_{0,infinity} of E_{0,n}
STATEMENT_SOURCE: source/paper.txt#def:shifted-maps@L1927-L1929
PROOF_SOURCE: source/paper.txt#def:shifted-maps@L1927-L1929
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
EDGE: def:fui-mullin-map | source/paper.txt#def:shifted-maps@L1927-L1929 | the infinite map and orientation
EDGE: def:shifted-maps | source/paper.txt#def:shifted-maps@L1927-L1929 | the finite maps m_{0,n}, E_{0,n}
EDGE: def:fui-mullin-triangulation | source/paper.txt#def:shifted-maps@L1927-L1929 | t_{0,inf} = union t_n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P6 (finite <-> infinite carrier change asserted without proof; identification of darts of m_{0,n} with darts of m_{0,infinity}, orientation compatibility where dM(C1,C2) is replaced by dL t).

NODE: def:fui-mullin-map#topological-lemmas
KIND: step
TITLE: Lemmas 2.11, 2.12, 2.13 hold for the infinite directed Mullin map
STATEMENT_SOURCE: source/paper.txt#def:shifted-maps@L1929-L1933
PROOF_SOURCE: source/paper.txt#def:shifted-maps@L1929-L1933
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
EDGE: lem:2.11 | source/paper.txt#def:shifted-maps@L1929-L1931 | no clockwise directed simple cycle, passed to the increasing union
EDGE: lem:2.12 | source/paper.txt#def:shifted-maps@L1929-L1931 | orientation characterization and directed boundary arc
EDGE: lem:2.13 | source/paper.txt#def:shifted-maps@L1929-L1931 | time-pair ordering along paths between boundary sets
EDGE: def:fui-mullin-map#increasing-union | source/paper.txt#def:shifted-maps@L1927-L1929 | finite maps m_{0,n} exhaust the infinite map
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P6 / S3: "We do not expand these topological results in detail here for the sake of brevity" (L1936-1937). Uses elsewhere: Lemma 2.11 at L2547 and Lemma 2.12 at L2347 and Lemma 2.13 at L2254 (slices C/D).

NODE: def:fui-mullin-map#V-exhaustion
KIND: step
TITLE: V(m_{0,n}) increases to {x_k}_{k in Z}
STATEMENT_SOURCE: source/paper.txt#def:shifted-maps@L1933-L1934
PROOF_SOURCE: source/paper.txt#def:shifted-maps@L1933-L1934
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
EDGE: def:boundary-sets | source/paper.txt#def:shifted-maps@L1933-L1934 | V(m) of the finite maps m_{0,n}
EDGE: def:fui-mullin-map#increasing-union | source/paper.txt#def:shifted-maps@L1933-L1934 | m_{0,n} exhaust m_{0,infinity}
EDGE: def:xVertex | source/paper.txt#def:shifted-maps@L1933-L1934 | the vertices x_k, k in Z
EDGE: eq:2.27 | source/paper.txt#def:shifted-maps@L1933-L1934 | limits (2.27): boundary arcs and half edges exhaust
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: asserted as a "remark" without proof (L1937-1939); consumed in slices C/D (e.g. L2241, L3895, L4293).

NODE: def:time-pair#infinite
KIND: definition
TITLE: Time pair of a dart of E_{0,infinity}
STATEMENT_SOURCE: source/paper.txt#def:time-pair#infinite@L1934-L1944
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
EDGE: def:time-pair | source/paper.txt#def:time-pair#infinite@L1934-L1943 | time pair in the finite map m_{0,n}
EDGE: def:fui-mullin-map#increasing-union | source/paper.txt#def:time-pair#infinite@L1936-L1941 | every dart of E_{0,infinity} lies in some E_{0,n}
EDGE: def:shifted-maps | source/paper.txt#def:time-pair#infinite@L1941-L1943 | all maps coupled through Z so the pair does not depend on n
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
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
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-P6 (identification of the darts of m_{c,d} and m_{c,inf} inside m_{0,inf} through time pairs is asserted ("To be specific", L1948-L1951) without proof; S2 verifies the corrected rule exhaustively for n <= 8 and on long random walks). Printed rule "c<=a" for all edges is off by one for black edges with a=c (S2-F2, AUTO-4): read as corrected (red: c<=a<b<=d, black: c<a<b<=d; E_{c,inf}: c<=a red, c<a black).

NODE: lem:2.21
KIND: lemma
TITLE: E_{0,a} and E_{a,infinity} are disjoint
STATEMENT_SOURCE: source/paper.txt#lem:2.21@L1953-L1955
PROOF_SOURCE: source/paper.txt#lem:2.21@L1945-L1953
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
DEPS: def:time-pair#window-rule, def:shifted-maps
ROUTES: -
ROUTE_FOR: -
EDGE: def:time-pair#window-rule | source/paper.txt#lem:2.21@L1948-L1955 | edges of E_{0,a} have b<=a while those of E_{a,infinity} have b>a (red: b-1>=a; black: a'>a)
EDGE: def:shifted-maps | source/paper.txt#lem:2.21@L1953-L1953 | E_{0,a} and E_{a,infinity} are the orientation sets of m_{0,a} and m_{a,infinity}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-B/sonnet
REVIEWER: reviewer-B/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S2: true for every walk, not only almost surely. Proof is the one-line "in particular" following the window rule; with the printed uncorrected rule black darts with a'=a are counted in both, hence AUTO-4.

NODE: def:2.15
KIND: definition
TITLE: Left and right geodesic maps cut by an arbitrary directed geodesic (Definition 2.15 as printed)
STATEMENT_SOURCE: source/paper.txt#def:geodesicCutMaps@L1470-L1522
PROOF_SOURCE: -
CONTRACT_ID: B.def.2.15
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: m=(M,T,C1,C2,v,e) finite Mullin map with orientation E_m; P a directed geodesic in (m,E_m) from the apex x1 of C1 to the apex x2 of C2 (x1=x2 allowed)
SOURCE_QUANTIFIERS: for all such m and P
SOURCE_CONCLUSION: M^L=(M^L,T^L,P) and M^R=(M^R,T^R,P) planar maps with boundary, marked edge sets T^L, T^R and marked boundary path P; E^L, E^R orientations (half edges unoriented); vertices/edges/half edges of M^L (resp. M^R) are those of M in the left (resp. right) set of I = dM(C1,C2) union P (those on P lie in both); T^L = T restricted to M^L; T^R = P union (T restricted to M^R); E^L = restriction of E_m to M^L; E^R = restriction of E_m to M^R with every edge of P singly oriented along P; corners, v, e forgotten; degenerate x1=x2: M^L and T^L a single vertex, E^L empty, M^R=M, T^R=T, E^R=E_m
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:2.14, def:orientation, def:MMap.IsMullin, def:2.15#left-right-sets
ROUTES: -
ROUTE_FOR: -
EDGE: def:2.14 | source/paper.txt#def:geodesicCutMaps@L1470-L1475 | P is a directed geodesic from x1 to x2
EDGE: def:orientation | source/paper.txt#def:geodesicCutMaps@L1470-L1473 | E_m restricted to the left/right pieces; dM(C1,C2) is a directed path
EDGE: def:MMap.IsMullin | source/paper.txt#def:geodesicCutMaps@L1470-L1473 | Mullin map data m, apexes x1, x2
EDGE: def:2.15#left-right-sets | source/paper.txt#def:geodesicCutMaps@L1495-L1522 | left and right sets and the restricted structures
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-B/sonnet
REVIEWER: reviewer-global/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Added by the slice-B reviewer: Definition 2.15 is printed for an arbitrary directed geodesic P and Lemma 2.16 is stated for an arbitrary directed geodesic, while the frozen anchor def:geodesicCutMaps cuts only along the leftmost geodesic. This node carries the arbitrary-P definition; the anchor node is its leftmost instance on encoding walks. Remark L1523-L1535 (T information visible in M^L, not in M^R) is motivation, folded here.

NODE: lem:2.18#l0-identification
KIND: step
TITLE: For l=0 there is no earlier simultaneous running minimum: free law and C_{0,r} = 4P[E_{0,r}]
STATEMENT_SOURCE: source/paper.txt#lem:2.18#proof@L1633-L1635
PROOF_SOURCE: source/paper.txt#lem:2.18#proof@L1633-L1635
CONTRACT_ID: B.lem.2.18.l0-identification
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: l = 0, r in Z>=0; Z, tau and E_{0,r} as in def:2.18.tau-E
SOURCE_QUANTIFIERS: for all r in Z>=0
SOURCE_CONCLUSION: for l=0 the first-passage restriction is vacuous (L(j) >= 0 for j < tau, so no earlier time satisfies L(j) = min_{i<j} L(i) - 1), hence "tau = n+1 iff Z|[0,n] has these properties" holds, the conditional law of the Mullin map of Z|[0,tau-1] given E_{0,r} is the Boltzmann law (2.18) and C_{0,r} = 4P[E_{0,r}] (2.22)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.18#conditioning-identity, def:boltzC, def:boltzmannLaw, def:2.18.tau-E
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.18#conditioning-identity | source/paper.txt#lem:2.18#proof@L1633-L1635 | restricted law specialised to l=0
EDGE: def:boltzC | source/paper.txt#lem:2.18#proof@L1635-L1635 | C_{0,r} = sum of the weights = 4P[E_{0,r}] (2.22)
EDGE: def:boltzmannLaw | source/paper.txt#lem:2.18#proof@L1635-L1635 | comparison with Definition 2.17
EDGE: def:2.18.tau-E | source/paper.txt#lem:2.18#proof@L1633-L1634 | tau = n+1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: reviewer-B/sonnet
REVIEWER: reviewer-global/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-F1 / E1 (the source asserts the identification for all l; it is true for l=0 and the corrected root lem:2.18 keeps exactly that case; the one-line reason that the restriction is vacuous at l=0 is not in the source). New step added by the reviewer so that the root lem:2.18 does not inherit the false l>=1 reading.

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

NODE: eq:5.1
KIND: display
TITLE: Definition of f and g (5.1)
STATEMENT_SOURCE: source/paper.txt#eq5.1@L3098-L3098
PROOF_SOURCE: -
CONTRACT_ID: E.eq-5.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0 (H0)
SOURCE_QUANTIFIERS: x,y in Z
SOURCE_CONCLUSION: f(x)=P[X(0)-X(-1)=x]; g(y)=P[X(1)-X(0)=y]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.5, def:IsBusemann, def:walkLaw
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.5 | source/paper.txt#eq5.1@L3096-L3098 | X is the Busemann function of Theorem 1.5
EDGE: def:IsBusemann | source/paper.txt#eq5.1@L3096-L3098 | predicate characterizing X
EDGE: def:walkLaw | source/paper.txt#eq5.1@L3098-L3098 | P is the law of the walk Z encoding the maps
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Pure definition of the two pmfs; Theorem 1.7(4) shows f(x)=0 for x>1 (used later).

NODE: eq:5.2
KIND: display
TITLE: Characteristic functions F and G (5.2)
STATEMENT_SOURCE: source/paper.txt#eq5.2@L3102-L3102
PROOF_SOURCE: -
CONTRACT_ID: E.eq-5.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f,g as in (5.1)
SOURCE_QUANTIFIERS: t,s in R
SOURCE_CONCLUSION: F(t)=sum_x f(x)e^{itx}; G(s)=sum_y g(y)e^{isy}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.1
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.1 | source/paper.txt#eq5.2@L3100-L3102 | F and G are the characteristic functions of the increments, built from f and g
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Definition. The sentence L3105-3110 (reduction of tail asymptotics to F,G via [BG25, Prop 6.1]) is realized by thm:1.8#apply-tauberian.

NODE: lem:5.1#shifted-busemann
KIND: step
TITLE: Busemann function X^1 of the shifted map and its law (stationarity)
STATEMENT_SOURCE: source/paper.txt#lem5.1-setup@L3111-L3116
PROOF_SOURCE: source/paper.txt#lem5.1-proof@L3176-L3258
CONTRACT_ID: E.lem-5.1-shifted-busemann
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann); Z started at (0,0)
SOURCE_QUANTIFIERS: k in Z>=0 (all shifts, countably many, simultaneously a.s.)
SOURCE_CONCLUSION: a.s., simultaneously for all k>=0 (one common probability-one event, countable intersection), (m_{k,inf},E_{k,inf}) is the same measurable function of the shifted walk as (m_{0,inf},E_{0,inf}) is of Z, hence has the law of (m_{0,inf},E_{0,inf}); X^k := the rule X applied to the shifted walk is a.s. the Busemann function of (m_{k,inf},E_{k,inf}) normalized X^k(0)=0 (existence and a.s. uniqueness by Theorem 1.5), and the process (X^k(j))_{j in Z} has the same law as the process (X(j))_{j in Z} (as processes, not coordinatewise), so that Theorem 1.7(1)-(4) in the AUTO-8 form apply to X^k; the shifted vertices x^1_k,y^1_k and leftmost geodesics P^1_k are the counterparts of x_k,y_k,P_k
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:shifted-maps, def:fui-mullin-map, thm:1.5, thm:1.5#measurable-version, def:xk-yk-ek, def:3.7, ext:strong-markov-walk, def:xVertex
ROUTES: -
ROUTE_FOR: -
EDGE: def:shifted-maps | source/paper.txt#lem5.1-setup@L3111-L3113 | m_{1,inf},E_{1,inf} are the shifted maps
EDGE: def:fui-mullin-map | source/paper.txt#lem5.1-setup@L3111-L3113 | m_{0,inf},E_{0,inf} are the FUI Mullin maps
EDGE: thm:1.5 | source/paper.txt#lem5.1-setup@L3113-L3115 | existence of the Busemann function for (m_{1,inf},E_{1,inf}) via equality in law with the unshifted pair
EDGE: thm:1.5#measurable-version | source/paper.txt#lem5.1-setup@L3113-L3115 | X^1 is a measurable function of the shifted map, so equality in law of maps gives equality in law of Busemann functions
EDGE: def:xk-yk-ek | source/paper.txt#lem5.1-proof@L3181-L3187 | counterpart vertices x^1_k,y^1_k in t_{1,inf} (existence by stationarity)
EDGE: def:3.7 | source/paper.txt#lem5.1-proof@L3181-L3187 | counterpart leftmost infinite geodesics P^1_k in the shifted map
EDGE: ext:strong-markov-walk | source/paper.txt#lem5.1-setup@L3111-L3113 | the walk shifted by one step (minus Z(1)) is a simple random walk independent of Z(1); stationarity of Z
EDGE: def:xVertex | source/paper.txt#lem5.1-proof@L3181-L3187 | counterpart vertices x^1_k, k>=1, of the future vertices x_k in t_{1,inf} (def:xk-yk-ek only gives k<=0)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 B.2 hidden premise: the equality in law of X^1 and X must hold as processes (jointly in the coordinates used), and the a.s. existence of X^k must hold on one common event for all k (S4 D.2). The paper states this in one sentence (L3111-3116, L3257) as 'by stationarity of Z'. The shift of the walk is a Markov-property step on the walk; the carrier change is walk -> shifted map -> Busemann function.

NODE: lem:5.1#mullin-step
KIND: step
TITLE: One step of the Mullin procedure relates t_{0,inf} and t_{1,inf}
STATEMENT_SOURCE: source/paper.txt#lem5.1-proof@L3149-L3154
PROOF_SOURCE: source/paper.txt#lem5.1-proof@L3149-L3154
CONTRACT_ID: E.lem-5.1-mullin-step
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection
SOURCE_QUANTIFIERS: first step Z(1)-Z(0) in the four steps
SOURCE_CONCLUSION: t_{0,inf} is obtained from t_{1,inf} by performing the first step of Definition 2.1 (with every yellow edge changed to red in the infinite maps): t_{0,inf}=union_n t_{0,n} and t_{1,inf}=union_n t_{1,n}, n>=1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: def:MullinTriangulation.ofWalk, def:fui-mullin-triangulation, def:shifted-maps, def:fui-mullin-map#increasing-union
ROUTES: -
ROUTE_FOR: -
EDGE: def:MullinTriangulation.ofWalk | source/paper.txt#lem5.1-proof@L3149-L3151 | the Mullin procedure of Definition 2.1 applied to the first step
EDGE: def:fui-mullin-triangulation | source/paper.txt#lem5.1-proof@L3151-L3154 | t_{0,inf} defined as the increasing union of t_{0,n} with yellow edges recolored red
EDGE: def:shifted-maps | source/paper.txt#lem5.1-proof@L3151-L3154 | t_{1,n} the shifted finite triangulations
EDGE: def:fui-mullin-map#increasing-union | source/paper.txt#lem5.1-proof@L3151-L3154 | passage from finite to infinite maps through the increasing union
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier change finite -> infinite for a single step (parenthetical L3149-3154), asserted without proof. Typo: none.

NODE: lem:5.1#geodesics-persist
KIND: step
TITLE: P_{-1} and P_1 remain directed geodesics in the shifted map (tau_1,eta_1>1)
STATEMENT_SOURCE: source/paper.txt#lem5.1-proof@L3217-L3242
PROOF_SOURCE: source/paper.txt#lem5.1-proof@L3217-L3242
CONTRACT_ID: E.lem-5.1-geodesics-persist
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: case (3) or (4) of Lemma 5.1; tau_1,eta_1 as in (4.3)
SOURCE_QUANTIFIERS: one a.s. event
SOURCE_CONCLUSION: tau_1>1 and eta_1>1 (the first step is E or N, so L,R do not decrease); hence P_{-1} and P_1 are infinite directed geodesics in (m_{1,inf},E_{1,inf}), and P_{-1}=P^1_{-2} (case 3), P_{-1}=P^1_{-1} (case 4)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:4.2, eq:4.3, def:xk-yk-ek, lem:5.1#mullin-step, def:xVertex, cor:3.8
ROUTES: -
ROUTE_FOR: -
EDGE: lem:4.2 | source/paper.txt#lem5.1-proof@L3219-L3222 | Lemma 4.2 applied: tau_1,eta_1>1 gives geodesics of the shifted map
EDGE: eq:4.3 | source/paper.txt#lem5.1-proof@L3219-L3221 | definition of tau_1,eta_1
EDGE: def:xk-yk-ek | source/paper.txt#lem5.1-proof@L3219-L3222 | the vertices x_{+-1} whose geodesics are tracked
EDGE: lem:5.1#mullin-step | source/paper.txt#lem5.1-proof@L3213-L3216 | the case-(3)/(4) identifications of shifted vertices and the edge e
EDGE: def:xVertex | source/paper.txt#lem5.1-proof@L3222-L3226 | x_1 (positive subscript) is a future vertex, defined in def:xVertex, not def:xk-yk-ek
EDGE: cor:3.8 | source/paper.txt#lem5.1-proof@L3224-L3228 | uniqueness of the leftmost infinite directed geodesic P^1_{-2}, P^1_1 (resp. P^1_{-1}, P^1_2) in the shifted map, used to identify P_{-1}, P_1 with it
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4-T3: 'Clearly tau_1>1 and eta_1>1' is correct but terse; kept as a step because it discharges the premises of Lemma 4.2.

NODE: lem:5.1#distance-identity
KIND: step
TITLE: Distance form of the geodesic choice: P_0 uses e or not (cases (3),(4))
STATEMENT_SOURCE: source/paper.txt#lem5.1-proof@L3223-L3256
PROOF_SOURCE: source/paper.txt#lem5.1-proof@L3223-L3256
CONTRACT_ID: E.lem-5.1-distance-identity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: case (3) or (4) of Lemma 5.1; e the new directed edge; w a vertex far along P_0
SOURCE_QUANTIFIERS: pairs of far vertices w
SOURCE_CONCLUSION: d(x_0,w)=min{d^1(start of the shifted geodesic not using e, w), 1+d^1(head of e, w)}: P_0 is P^1_{-1} (resp. P^1_0) or e followed by P^1_0 (resp. P^1_1), whichever is shorter up to the coalescence vertex (Corollary 3.10), and d(x_{+-1},w) is the same as in the shifted map
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.1#geodesics-persist, cor:3.10, lem:3.11, lem:5.1#mullin-step, def:3.7
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.1#geodesics-persist | source/paper.txt#lem5.1-proof@L3223-L3226 | P_{-1} and P_1 identified with shifted geodesics
EDGE: cor:3.10 | source/paper.txt#lem5.1-proof@L3226-L3233 | coalescence of geodesics and Busemann differences are path-length differences
EDGE: lem:3.11 | source/paper.txt#lem5.1-proof@L3226-L3233 | time-pair chain: geodesics from x_{+-1} do not use the new dart e
EDGE: lem:5.1#mullin-step | source/paper.txt#lem5.1-proof@L3213-L3216 | e and E_{0,inf}=E_{1,inf} union {e} (5.9),(5.10)
EDGE: def:3.7 | source/paper.txt#lem5.1-proof@L3226-L3233 | P_0 does not visit a vertex twice because every finite segment of an infinite directed geodesic is a geodesic; this is the only property used for the "best choice" argument
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P3: the proof argues with 'P_0 is P^1_{-1} or e followed by P^1_0, whichever is shorter' and 'P_0 does not visit a vertex twice'. With loops (x^1_0=x^1_1 in case (4), about 31 percent of walks) or x_1=x_0 these choices are not both paths; the formulas (5.5),(5.6) hold only as statements about distances d(x_k,w), not about geodesics. Not noted by the paper. Verified numerically by S4 (25,596 walks, 0 mismatches).

NODE: lem:5.1#case-1
KIND: step
TITLE: Lemma 5.1, case (1) of the first step
STATEMENT_SOURCE: source/paper.txt#lem5.1-proof@L3189-L3202
PROOF_SOURCE: source/paper.txt#lem5.1-proof@L3189-L3202
CONTRACT_ID: E.lem-5.1-case-1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann); Z(1)-Z(0) as stated: (-1,0): red triangle with red vertices x_{-1},x_0 and blue vertex y_0; e the directed red edge on dL t_{0,inf} from x_0 to x_{-1}
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: x_{-1}=x^1_0, x_1=x^1_1, E_{0,inf}=E_{1,inf} union {e}; x_{-1} is a boundary cut vertex so P_0 passes it (Lemma 3.2); P_{-1}=P^1_0, P_0=e followed by P^1_0, P_1=P^1_1; hence (X(-1),X(1))=(-1,X^1(1)-1) (5.3)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.1#mullin-step, lem:5.1#shifted-busemann, cor:3.10, def:3.1, lem:3.2, def:3.7, prop:3.5#cut-vertices, def:3.3#T-k, lem:2.20, lem:4.2, eq:4.3, def:xVertex
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.1#mullin-step | source/paper.txt#lem5.1-proof@L3189-L3202 | the step of the Mullin procedure producing the stated triangle and edge e
EDGE: lem:5.1#shifted-busemann | source/paper.txt#lem5.1-proof@L3189-L3202 | counterpart objects x^1_k,P^1_k and the normalized X^1
EDGE: cor:3.10 | source/paper.txt#lem5.1-proof@L3189-L3202 | Busemann differences read off from the coalescing geodesics; normalization X(0)=X^1(0)=0
EDGE: def:3.1 | source/paper.txt#lem5.1-proof@L3196-L3199 | x_{-1} is a boundary cut vertex
EDGE: lem:3.2 | source/paper.txt#lem5.1-proof@L3198-L3200 | P_0 must pass the boundary cut vertex x_{-1}
EDGE: def:3.7 | source/paper.txt#lem5.1-proof@L3200-L3202 | P_k leftmost infinite geodesic
EDGE: prop:3.5#cut-vertices | source/paper.txt#lem5.1-proof@L3196-L3200 | lambda_{T_1}=lambda_1 is critical (Z(1)=(-1,0) puts 1 in S, so T_1=1): the premise of Lemma 3.2 at n=1
EDGE: def:3.3#T-k | source/paper.txt#lem5.1-proof@L3196-L3200 | T_1=1 for the first step (-1,0)
EDGE: lem:2.20 | source/paper.txt#lem5.1-proof@L3196-L3198 | u_1=x_{-1} (L(1)=-1 is the running minimum)
EDGE: lem:4.2 | source/paper.txt#lem5.1-proof@L3200-L3202 | P_{-1}=P^1_0 (tau_1=1: leftmost geodesic of m_{1,inf}) and P_1=P^1_1 (eta_1>1) are not justified in the source; Lemma 4.2 is the natural tool
EDGE: eq:4.3 | source/paper.txt#lem5.1-proof@L3200-L3202 | tau_1=1, eta_1>1 for the step (-1,0)
EDGE: def:xVertex | source/paper.txt#lem5.1-proof@L3189-L3194 | x_1=x^1_1 (future vertices)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 B.1 (1): verified numerically (6.4k walks). Display (5.7). SOURCE_GAP: S4 B.1(1): "P_{-1} is the same as P^1_0" and "P_1 is the same as P^1_1" are asserted without argument (E_{0,inf}=E_{1,inf} union {e} with a new dart e); they follow from Lemma 4.2 (tau_1=1, eta_1>1). Criticality of lambda_1 (premise of Lemma 3.2) is taken from prop:3.5#cut-vertices with T_1=1.

NODE: lem:5.1#case-2
KIND: step
TITLE: Lemma 5.1, case (2) of the first step
STATEMENT_SOURCE: source/paper.txt#lem5.1-proof@L3203-L3212
PROOF_SOURCE: source/paper.txt#lem5.1-proof@L3203-L3212
CONTRACT_ID: E.lem-5.1-case-2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann); Z(1)-Z(0) as stated: (0,-1): blue triangle with red vertex x_0 and blue vertices y_0,y_1; no new oriented edge
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: x_{-1}=x^1_{-1}, x_0=x^1_0, x_1=x^1_0, E_{0,inf}=E_{1,inf}; P_{-1}=P^1_{-1} and P_0=P_1=P^1_0; hence (X(-1),X(1))=(X^1(-1),0) (5.4)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.1#mullin-step, lem:5.1#shifted-busemann, cor:3.10, def:3.7, def:xVertex
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.1#mullin-step | source/paper.txt#lem5.1-proof@L3203-L3212 | the step of the Mullin procedure producing the stated triangle and edge e
EDGE: lem:5.1#shifted-busemann | source/paper.txt#lem5.1-proof@L3203-L3212 | counterpart objects x^1_k,P^1_k and the normalized X^1
EDGE: cor:3.10 | source/paper.txt#lem5.1-proof@L3203-L3212 | Busemann differences read off from the coalescing geodesics; normalization X(0)=X^1(0)=0
EDGE: def:3.7 | source/paper.txt#lem5.1-proof@L3207-L3210 | P_k leftmost infinite geodesic
EDGE: def:xVertex | source/paper.txt#lem5.1-proof@L3203-L3212 | x_1 (resp. x^1_1, x^1_2) are future vertices (positive subscripts): def:xVertex
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 B.1 (2): x_1=x_0 always in this case (g(0)>=1/4), not noted by the paper. Display (5.8).

NODE: lem:5.1#case-3
KIND: step
TITLE: Lemma 5.1, case (3) of the first step
STATEMENT_SOURCE: source/paper.txt#lem5.1-proof@L3213-L3233
PROOF_SOURCE: source/paper.txt#lem5.1-proof@L3213-L3233
CONTRACT_ID: E.lem-5.1-case-3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann); Z(1)-Z(0) as stated: (1,0): red triangle with red vertices x_0,x^1_0 (x^1_0 not on dL t_{0,inf}) and blue vertex y_0; e the directed red edge from x_0 to x^1_0
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: x_{-1}=x^1_{-2}, x_0=x^1_{-1}, x_1=x^1_1, E_{0,inf}=E_{1,inf} union {e} (the reverse of e belongs to E_{1,inf}); P_{-1}=P^1_{-2}, P_1=P^1_1, P_0 is P^1_{-1} or e followed by P^1_0 whichever is shorter; hence (X(-1),X(1))=(X^1(-2)-min{X^1(-1),1},X^1(1)-min{X^1(-1),1}) (5.5)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.1#mullin-step, lem:5.1#shifted-busemann, cor:3.10, lem:5.1#geodesics-persist, lem:5.1#distance-identity, def:xVertex
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.1#mullin-step | source/paper.txt#lem5.1-proof@L3213-L3233 | the step of the Mullin procedure producing the stated triangle and edge e
EDGE: lem:5.1#shifted-busemann | source/paper.txt#lem5.1-proof@L3213-L3233 | counterpart objects x^1_k,P^1_k and the normalized X^1
EDGE: cor:3.10 | source/paper.txt#lem5.1-proof@L3213-L3233 | Busemann differences read off from the coalescing geodesics; normalization X(0)=X^1(0)=0
EDGE: lem:5.1#geodesics-persist | source/paper.txt#lem5.1-proof@L3213-L3233 | P_{-1},P_1 are shifted geodesics
EDGE: lem:5.1#distance-identity | source/paper.txt#lem5.1-proof@L3213-L3233 | the shorter-of-two-choices argument for P_0
EDGE: def:xVertex | source/paper.txt#lem5.1-proof@L3213-L3233 | x_1 (resp. x^1_1, x^1_2) are future vertices (positive subscripts): def:xVertex
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P3 (see lem:5.1#distance-identity: geodesic-language argument is valid only as a distance statement; loops x^1_0=x^1_1 possible). Display (5.9); S4-T3: 'x^1_0 not in dL t_{0,inf}' is true but only used for the vertex identification.

NODE: lem:5.1#case-4
KIND: step
TITLE: Lemma 5.1, case (4) of the first step
STATEMENT_SOURCE: source/paper.txt#lem5.1-proof@L3234-L3256
PROOF_SOURCE: source/paper.txt#lem5.1-proof@L3234-L3256
CONTRACT_ID: E.lem-5.1-case-4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann); Z(1)-Z(0) as stated: (0,1): blue triangle with red vertex x_0 and blue vertices y_0,y^1_0 (y^1_0 not on dR t_{0,inf}); e the unique black edge of E_{0,inf} crossing the blue edge y_0 y^1_0
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: x_{-1}=x^1_{-1}, x_0=x^1_0, x_1=x^1_2, E_{0,inf}=E_{1,inf} union {e}; P_{-1}=P^1_{-1}, P_1=P^1_2, P_0 is P^1_0 or e followed by P^1_1 whichever is shorter; hence (X(-1),X(1))=(X^1(-1)-min{X^1(1)+1,0},X^1(2)-min{X^1(1)+1,0}) (5.6)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.1#mullin-step, lem:5.1#shifted-busemann, cor:3.10, lem:5.1#geodesics-persist, lem:5.1#distance-identity, def:xVertex
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.1#mullin-step | source/paper.txt#lem5.1-proof@L3234-L3256 | the step of the Mullin procedure producing the stated triangle and edge e
EDGE: lem:5.1#shifted-busemann | source/paper.txt#lem5.1-proof@L3234-L3256 | counterpart objects x^1_k,P^1_k and the normalized X^1
EDGE: cor:3.10 | source/paper.txt#lem5.1-proof@L3234-L3256 | Busemann differences read off from the coalescing geodesics; normalization X(0)=X^1(0)=0
EDGE: lem:5.1#geodesics-persist | source/paper.txt#lem5.1-proof@L3234-L3256 | P_{-1},P_1 are shifted geodesics
EDGE: lem:5.1#distance-identity | source/paper.txt#lem5.1-proof@L3234-L3256 | the shorter-of-two-choices argument for P_0
EDGE: def:xVertex | source/paper.txt#lem5.1-proof@L3234-L3256 | x_1 (resp. x^1_1, x^1_2) are future vertices (positive subscripts): def:xVertex
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P3 (loops: x^1_0=x^1_1 possible, in which case P_0 = e followed by P^1_1 is not a path; formula (5.6) still correct as a distance identity). Display (5.10). Typo read as corrected: x^1_2 is the second red path vertex of t_{1,inf}.

NODE: lem:5.1
KIND: lemma
TITLE: Busemann relations under one step of the walk (Lemma 5.1)
STATEMENT_SOURCE: source/paper.txt#lem5.1@L3155-L3174
PROOF_SOURCE: source/paper.txt#lem5.1-proof@L3176-L3256
CONTRACT_ID: E.lem-5.1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
SOURCE_QUANTIFIERS: a.s.; by the value of Z(1)
SOURCE_CONCLUSION: a.s. (5.3) if Z(1)=(-1,0): (X(-1),X(1))=(-1,X^1(1)-1); (5.4) if Z(1)=(0,-1): (X(-1),X(1))=(X^1(-1),0); (5.5) if Z(1)=(1,0): (X(-1),X(1))=(X^1(-2)-min{X^1(-1),1},X^1(1)-min{X^1(-1),1}); (5.6) if Z(1)=(0,1): (X(-1),X(1))=(X^1(-1)-min{X^1(1)+1,0},X^1(2)-min{X^1(1)+1,0})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.1#case-1, lem:5.1#case-2, lem:5.1#case-3, lem:5.1#case-4, lem:5.1#shifted-busemann
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.1#case-1 | source/paper.txt#lem5.1-proof@L3189-L3256 | case (1) of the first step
EDGE: lem:5.1#case-2 | source/paper.txt#lem5.1-proof@L3189-L3256 | case (2) of the first step
EDGE: lem:5.1#case-3 | source/paper.txt#lem5.1-proof@L3189-L3256 | case (3) of the first step
EDGE: lem:5.1#case-4 | source/paper.txt#lem5.1-proof@L3189-L3256 | case (4) of the first step
EDGE: lem:5.1#shifted-busemann | source/paper.txt#lem5.1@L3155-L3157 | definition and law of X^1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Includes displays (5.3)-(5.6). The relations hold simultaneously a.s. on the union of four cases (the cases are exhaustive). Figure 24 only illustrates (EXCLUDED).

NODE: lem:5.2#support
KIND: step
TITLE: f(x)=0 for x>1; the case x>1 of (5.11) is trivial
STATEMENT_SOURCE: source/paper.txt#lem5.2-proof@L3270-L3272
PROOF_SOURCE: source/paper.txt#lem5.2-proof@L3270-L3272
CONTRACT_ID: E.lem-5.2-support
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f,g as in (5.1)
SOURCE_QUANTIFIERS: x>1, y in Z
SOURCE_CONCLUSION: f(x)=0 for x>1, hence both sides of (5.11) vanish for x>1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.7.4, eq:5.1
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.4 | source/paper.txt#lem5.2-proof@L3270-L3271 | deterministic bound X(k)-X(k-1)<=1 for k<=0, in particular X(0)-X(-1)<=1
EDGE: eq:5.1 | source/paper.txt#lem5.2-proof@L3270-L3271 | definition of f
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Note S4: every term of (5.11) has a factor f at an argument >1 or the indicator 1{x=1} when x>1.

NODE: lem:5.2#same-law-identity
KIND: step
TITLE: Recursion for the law of (-X(-1),X(1)) from Lemma 5.1 (5.12)-(5.13)
STATEMENT_SOURCE: source/paper.txt#lem5.2-proof@L3273-L3291
PROOF_SOURCE: source/paper.txt#lem5.2-proof@L3273-L3291
CONTRACT_ID: E.lem-5.2-same-law-identity
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
SOURCE_QUANTIFIERS: x<=1, y in Z
SOURCE_CONCLUSION: 4 P[(-X^1(-1),X^1(1))=(x,y)] = P[(1,X^1(1)-1)=(x,y)] + P[(-X^1(-1),0)=(x,y)] + P[(-X^1(-2)+min{X^1(-1),1},X^1(1)-min{X^1(-1),1})=(x,y)] + P[(-X^1(-1)+min{X^1(1)+1,0},X^1(2)-min{X^1(1)+1,0})=(x,y)] (5.13), and the left side equals P[(-X(-1),X(1))=(x,y)] (5.12)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.1, lem:5.1#shifted-busemann, ext:strong-markov-walk
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.1 | source/paper.txt#lem5.2-proof@L3282-L3291 | plug in the four relations, each of probability 1/4
EDGE: lem:5.1#shifted-busemann | source/paper.txt#lem5.2-proof@L3273-L3281 | (X^1(-1),X^1(1)) has the law of (X(-1),X(1)) (5.12)
EDGE: ext:strong-markov-walk | source/paper.txt#lem5.2-proof@L3282-L3283 | Z(1) is uniform on four steps and independent of X^1, which is a function of the shifted walk
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 B.2 hidden premise (not stated): (a) independence of Z(1) and X^1 (Markov property); (b) the law identity (5.12) as processes. The paper writes 'using that Z has the law of a simple random walk'.

NODE: lem:5.2#marginals
KIND: step
TITLE: Marginals of increments of X^1 (5.14)
STATEMENT_SOURCE: source/paper.txt#lem5.2-proof@L3292-L3294
PROOF_SOURCE: source/paper.txt#lem5.2-proof@L3292-L3294
CONTRACT_ID: E.lem-5.2-marginals
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
SOURCE_QUANTIFIERS: k<=0; k>=1
SOURCE_CONCLUSION: f(x)=P[X^1(k)-X^1(k-1)=x] for every k<=0 and g(y)=P[X^1(k)-X^1(k-1)=y] for every k>=1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.1#shifted-busemann, thm:1.7.2, eq:5.1
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.1#shifted-busemann | source/paper.txt#lem5.2-proof@L3292-L3294 | X^1 has the same law as X
EDGE: thm:1.7.2 | source/paper.txt#lem5.2-proof@L3292-L3294 | stationarity: increments within each of the two classes are identically distributed
EDGE: eq:5.1 | source/paper.txt#lem5.2-proof@L3292-L3294 | definitions of f and g
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display (5.14).

NODE: lem:5.2#third-term
KIND: step
TITLE: Third term of (5.11): case split on z=-X^1(-1)
STATEMENT_SOURCE: source/paper.txt#lem5.2-proof@L3299-L3312
PROOF_SOURCE: source/paper.txt#lem5.2-proof@L3299-L3312
CONTRACT_ID: E.lem-5.2-third-term
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
SOURCE_QUANTIFIERS: x,y in Z
SOURCE_CONCLUSION: P[(-X^1(-2)+min{X^1(-1),1},X^1(1)-min{X^1(-1),1})=(x,y)] = f(x) sum_{z=0}^{1} f(z) g(y-z) + g(y+1) sum_{z<=-1} f(z) f(x-z-1)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.7.1, lem:5.2#marginals, thm:1.7.4, lem:5.2#same-law-identity, lem:5.1#shifted-busemann
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.1 | source/paper.txt#lem5.2-proof@L3295-L3312 | independence of X^1(-1)-X^1(-2) and -X^1(-1) and X^1(1)-X^1(-1)
EDGE: lem:5.2#marginals | source/paper.txt#lem5.2-proof@L3299-L3312 | laws f and g of the independent increments
EDGE: thm:1.7.4 | source/paper.txt#lem5.2-proof@L3300-L3301 | -X^1(-1)<=1 so z<=1
EDGE: lem:5.2#same-law-identity | source/paper.txt#lem5.2-proof@L3299-L3300 | the third term of (5.13)
EDGE: lem:5.1#shifted-busemann | source/paper.txt#lem5.2-proof@L3295-L3312 | Theorem 1.7(1) and (4) are applied to X^1 (not X); this needs X^1 measurable, a.s. Busemann, with the law of the process X
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cases z in {0,1} (min{X^1(-1),1}=X^1(-1), (5.15)) and z<=-1 (min=1, (5.16)). Independence is of the family for the shifted Busemann function: Theorem 1.7(1) for X^1.

NODE: lem:5.2#fourth-term
KIND: step
TITLE: Fourth term of (5.11): case split on z=X^1(1)
STATEMENT_SOURCE: source/paper.txt#lem5.2-proof@L3312-L3323
PROOF_SOURCE: source/paper.txt#lem5.2-proof@L3312-L3323
CONTRACT_ID: E.lem-5.2-fourth-term
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
SOURCE_QUANTIFIERS: x,y in Z
SOURCE_CONCLUSION: P[(-X^1(-1)+min{X^1(1)+1,0},X^1(2)-min{X^1(1)+1,0})=(x,y)] = g(y+1) sum_{z<=-1} g(z) f(x-z-1) + f(x) sum_{z>=0} g(z) g(y-z)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.7.1, lem:5.2#marginals, lem:5.2#same-law-identity, lem:5.1#shifted-busemann
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.1 | source/paper.txt#lem5.2-proof@L3295-L3323 | independence of -X^1(-1), X^1(1), X^1(2)-X^1(1)
EDGE: lem:5.2#marginals | source/paper.txt#lem5.2-proof@L3312-L3323 | laws f and g
EDGE: lem:5.2#same-law-identity | source/paper.txt#lem5.2-proof@L3312-L3313 | the fourth term of (5.13)
EDGE: lem:5.1#shifted-busemann | source/paper.txt#lem5.2-proof@L3295-L3323 | Theorem 1.7(1) and (4) are applied to X^1 (not X); this needs X^1 measurable, a.s. Busemann, with the law of the process X
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Cases z<=-1 (min{X^1(1)+1,0}=X^1(1)+1, (5.17)) and z>=0 (min=0, (5.18)).

NODE: lem:5.2
KIND: lemma
TITLE: Recursive relation on f and g (Lemma 5.2)
STATEMENT_SOURCE: source/paper.txt#lem5.2@L3259-L3268
PROOF_SOURCE: source/paper.txt#lem5.2-proof@L3270-L3323
CONTRACT_ID: E.lem-5.2
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f,g as in (5.1) for X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8) (H0)
SOURCE_QUANTIFIERS: x in Z; y in Z
SOURCE_CONCLUSION: 4f(x)g(y)=1{x=1}g(y+1)+f(x)1{y=0}+f(x)sum_{z=0}^1 f(z)g(y-z)+g(y+1)sum_{z<=-1}f(z)f(x-z-1)+g(y+1)sum_{z<=-1}g(z)f(x-z-1)+f(x)sum_{z>=0}g(z)g(y-z) (5.11)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.2#support, lem:5.2#same-law-identity, lem:5.2#marginals, lem:5.2#third-term, lem:5.2#fourth-term, thm:1.7.1
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.2#support | source/paper.txt#lem5.2-proof@L3270-L3272 | case x>1
EDGE: lem:5.2#same-law-identity | source/paper.txt#lem5.2-proof@L3273-L3291 | (5.12),(5.13) for x<=1
EDGE: lem:5.2#marginals | source/paper.txt#lem5.2-proof@L3292-L3298 | (5.14) used to turn the four probabilities into f,g expressions
EDGE: lem:5.2#third-term | source/paper.txt#lem5.2-proof@L3299-L3312 | third term
EDGE: lem:5.2#fourth-term | source/paper.txt#lem5.2-proof@L3312-L3323 | fourth term
EDGE: thm:1.7.1 | source/paper.txt#lem5.2-proof@L3295-L3298 | independence of -X(-1) and X(1) (left-hand side of (5.12) equals f(x)g(y)) and of the increments used in the third and fourth terms (the latter via the step nodes)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 B.2: hand re-derivation matches (5.11) exactly. The first two terms (from cases (1),(2)) need no case split: P[(1,X^1(1)-1)=(x,y)]=1{x=1}g(y+1) and P[(-X^1(-1),0)=(x,y)]=f(x)1{y=0}. The left-hand side 4f(x)g(y) of (5.11) is obtained from (5.12) by Theorem 1.7(1) applied to X (independence of the k=0 and k=1 increments); the paper does not state this separately (it is part of the sentence at L3295-3298).

NODE: eq:5.19
KIND: display
TITLE: F supported on x<=1 (5.19)
STATEMENT_SOURCE: source/paper.txt#eq5.19@L3327-L3327
PROOF_SOURCE: -
CONTRACT_ID: E.eq-5.19
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: F as in (5.2); Theorem 1.7(4)
SOURCE_QUANTIFIERS: t in R
SOURCE_CONCLUSION: F(t)=sum_{x<=1} f(x)e^{itx}; F(0)=G(0)=1
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.2, thm:1.7.4
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.2 | source/paper.txt#eq5.19@L3325-L3331 | restating the definition of F,G
EDGE: thm:1.7.4 | source/paper.txt#eq5.19@L3328-L3329 | f(x)=0 for x>1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display (5.19); the same support remark appears in the section intro (L3126-3131).

NODE: eq:5.20
KIND: display
TITLE: Definition of c(t) and G^-(s) (5.20)
STATEMENT_SOURCE: source/paper.txt#eq5.20@L3333-L3333
PROOF_SOURCE: -
CONTRACT_ID: E.eq-5.20
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f,g as in (5.1)
SOURCE_QUANTIFIERS: t,s in R
SOURCE_CONCLUSION: c(t):=f(0)+f(1)e^{it}; G^-(s):=sum_{y<=-1} g(y)e^{isy}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.19
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.19 | source/paper.txt#eq5.20@L3331-L3333 | c collects the terms x in {0,1} of F
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Definition.

NODE: eq:5.20#smooth
KIND: step
TITLE: c and G^- are smooth near 0
STATEMENT_SOURCE: source/paper.txt#eq5.20@L3335-L3337
PROOF_SOURCE: source/paper.txt#eq5.20@L3335-L3337
CONTRACT_ID: E.eq-5.20-smooth
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f,g as in (5.1); Theorem 1.7(3)
SOURCE_QUANTIFIERS: t,s in a neighbourhood of 0
SOURCE_CONCLUSION: c is C^infty on R; G^- is C^infty in a neighbourhood of 0 (derivatives by termwise differentiation of the exponentially convergent series)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.7.3, eq:5.20
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.3 | source/paper.txt#eq5.20@L3335-L3337 | exponential tail of the negative part of X(1)-X(0) gives sum g(y) abs(y)^m e^{c abs(y)}-type control (finite moments of all orders on y<=-1)
EDGE: eq:5.20 | source/paper.txt#eq5.20@L3335-L3336 | the functions c and G^-
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Differentiation under the sum is a limit-interchange step (S4 D.5(iii)); c smooth is trivial. Note: G^- smooth in all of R near 0 needs only exponential moments of order up to the needed degree.

NODE: eq:5.21
KIND: step
TITLE: Two-variable functional equation for F and G (5.21)
STATEMENT_SOURCE: source/paper.txt#eq5.21@L3338-L3345
PROOF_SOURCE: source/paper.txt#eq5.21@L3338-L3343
CONTRACT_ID: E.eq-5.21
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f,g as in (5.1); (5.11)
SOURCE_QUANTIFIERS: t,s in R
SOURCE_CONCLUSION: 4F(t)G(s)=e^{it-is}G(s)+F(t)+F(t)G(s)c(s)+e^{it-is}F(t)G(s)(F(t)-c(t))+e^{it-is}F(t)G(s)G^-(t)+F(t)G(s)(G(s)-G^-(s))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.2, eq:5.2, eq:5.19, eq:5.20
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.2 | source/paper.txt#eq5.21@L3338-L3339 | multiply (5.11) by e^{itx+isy} and sum over x,y in Z
EDGE: eq:5.2 | source/paper.txt#eq5.21@L3338-L3339 | F,G as the transforms
EDGE: eq:5.19 | source/paper.txt#eq5.21@L3338-L3339 | sums over x<=1
EDGE: eq:5.20 | source/paper.txt#eq5.21@L3338-L3345 | c(t) and G^-
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 B.3: all six terms verified symbolically (difference <1e-140). Summation over Z^2 of absolutely convergent series (Fubini) is not remarked. The paper writes c(s) for the second f-sum in the third term (as printed) and G^-(t) in the fifth; read as printed.

NODE: eq:5.23
KIND: step
TITLE: Quadratic equation for F: specialization s=0 (5.22)-(5.23)
STATEMENT_SOURCE: source/paper.txt#eq5.23@L3347-L3356
PROOF_SOURCE: source/paper.txt#eq5.23@L3347-L3356
CONTRACT_ID: E.eq-5.23
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (5.21); G(0)=1
SOURCE_QUANTIFIERS: t in R
SOURCE_CONCLUSION: F(t)^2+F(t)(e^{-it}c(0)-c(t)-e^{-it}G^-(0)+G^-(t)-2e^{-it})+1=0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.21, eq:5.19
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.21 | source/paper.txt#eq5.23@L3347-L3350 | set s=0 in (5.21) and use G(0)=1
EDGE: eq:5.19 | source/paper.txt#eq5.23@L3347-L3350 | G(0)=1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: (5.22) is the intermediate display; (5.23) follows by multiplying by e^{-it} and rearranging. S4 B.3(ii) verified symbolically.

NODE: eq:5.25
KIND: step
TITLE: Quadratic equation for G: specialization t=0 (5.24)-(5.25)
STATEMENT_SOURCE: source/paper.txt#eq5.25@L3357-L3369
PROOF_SOURCE: source/paper.txt#eq5.25@L3357-L3369
CONTRACT_ID: E.eq-5.25
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (5.21); F(0)=1
SOURCE_QUANTIFIERS: s in R
SOURCE_CONCLUSION: G(s)^2-G(s)(e^{-is}c(0)-c(s)-e^{-is}G^-(0)+G^-(s)-2e^{-is}+4)+1=0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.21, eq:5.19
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.21 | source/paper.txt#eq5.25@L3357-L3361 | set t=0 in (5.21) and use F(0)=1
EDGE: eq:5.19 | source/paper.txt#eq5.25@L3357-L3358 | F(0)=1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: (5.24) is the intermediate display. Only these two specialisations of the two-variable equation are used (S4 B.3).

NODE: eq:5.26
KIND: display
TITLE: Definition of R (5.26)
STATEMENT_SOURCE: source/paper.txt#eq5.26@L3371-L3371
PROOF_SOURCE: -
CONTRACT_ID: E.eq-5.26
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: c,G^- as in (5.20)
SOURCE_QUANTIFIERS: t in R
SOURCE_CONCLUSION: R(t)=e^{-it}c(0)-c(t)-e^{-it}G^-(0)+G^-(t)-2e^{-it}+2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.20
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.20 | source/paper.txt#eq5.26@L3371-L3371 | c and G^- are the ingredients of R
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Definition. R(0)=0 is immediate (L3373).

NODE: eq:5.27
KIND: step
TITLE: Symmetry of R and smoothness near 0 (5.27)
STATEMENT_SOURCE: source/paper.txt#eq5.27@L3373-L3376
PROOF_SOURCE: source/paper.txt#eq5.27@L3373-L3376
CONTRACT_ID: E.eq-5.27
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: R as in (5.26)
SOURCE_QUANTIFIERS: t in R
SOURCE_CONCLUSION: R(0)=0; R smooth in a neighbourhood of 0; R(-t)=conj(R(t)) for all t
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.26, eq:5.20#smooth
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.26 | source/paper.txt#eq5.27@L3373-L3376 | evaluate the definition of R
EDGE: eq:5.20#smooth | source/paper.txt#eq5.27@L3373-L3375 | smoothness of c and G^-
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Typo read as corrected: the transcript prints R(-t)=R(t); the TeX/PDF bar over R(t) (complex conjugate) is lost; S4 verified R(-t)=conj R(t).

NODE: eq:5.28
KIND: step
TITLE: Taylor expansion of R with real coefficients (5.28)
STATEMENT_SOURCE: source/paper.txt#eq5.28@L3378-L3383
PROOF_SOURCE: source/paper.txt#eq5.28@L3378-L3383
CONTRACT_ID: E.eq-5.28
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: R smooth near 0 with R(0)=0 and R(-t)=conj R(t)
SOURCE_QUANTIFIERS: t near 0
SOURCE_CONCLUSION: R(t)=i sum_k r_{2k-1}t^{2k-1}+sum_k r_{2k}t^{2k}, r_j real (asymptotic Taylor expansion)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.27, eq:5.20#smooth
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.27 | source/paper.txt#eq5.28@L3378-L3383 | conjugation symmetry forces odd coefficients purely imaginary and even coefficients real
EDGE: eq:5.20#smooth | source/paper.txt#eq5.28@L3378-L3380 | existence of Taylor expansion
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4: r_0=0 and S4 B.4 explicit forms of r_1,r_3.

NODE: eq:5.29
KIND: step
TITLE: Pair of quadratic equations in terms of R (5.29)
STATEMENT_SOURCE: source/paper.txt#eq5.29@L3385-L3390
PROOF_SOURCE: source/paper.txt#eq5.29@L3385-L3390
CONTRACT_ID: E.eq-5.29
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (5.23),(5.25),(5.26)
SOURCE_QUANTIFIERS: t,s in R
SOURCE_CONCLUSION: F^2+(R-2)F+1=0 so (F-1)^2=-R F; G^2-(R+2)G+1=0 so (G-1)^2=R G
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.23, eq:5.25, eq:5.26
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.23 | source/paper.txt#eq5.29@L3385-L3387 | rewrite with R
EDGE: eq:5.25 | source/paper.txt#eq5.29@L3385-L3387 | rewrite with R
EDGE: eq:5.26 | source/paper.txt#eq5.29@L3385-L3390 | substitute R
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 B.3(iv) verified. S4 observation: the same R appears in both equations, giving F+1/F+G+1/G=4 (not stated).

NODE: eq:5.30
KIND: step
TITLE: Asymptotics (F-1)^2=-R+o(R) near 0 (5.30)
STATEMENT_SOURCE: source/paper.txt#eq5.30@L3391-L3395
PROOF_SOURCE: source/paper.txt#eq5.30@L3391-L3395
CONTRACT_ID: E.eq-5.30
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (5.29); F,G characteristic functions
SOURCE_QUANTIFIERS: t,s to 0
SOURCE_CONCLUSION: (F(t)-1)^2=-R(t)+o(R(t)) and (G(s)-1)^2=R(s)+o(R(s))
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.29, eq:5.2
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.29 | source/paper.txt#eq5.30@L3391-L3395 | (F-1)^2=-RF and F->1
EDGE: eq:5.2 | source/paper.txt#eq5.30@L3391-L3392 | F,G continuous at 0 with F(0)=G(0)=1
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Divide by F(t)->1 (a limit step).

NODE: lem:5.3#left-cut-vertices
KIND: step
TITLE: Infinitely many distinct boundary cut vertices x_{-k_n} on dL t_{0,inf}
STATEMENT_SOURCE: source/paper.txt#lem5.3-proof@L3412-L3417
PROOF_SOURCE: source/paper.txt#lem5.3-proof@L3412-L3417
CONTRACT_ID: E.lem-5.3-left-cut-vertices
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: there is an infinite sequence of distinct boundary cut vertices (x_{-k_n}), n>=1, of m_{0,inf} on dL t_{0,inf}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:2.20, def:3.1, prop:3.5#cut-vertices, def:xVertex
ROUTES: -
ROUTE_FOR: -
EDGE: lem:2.20 | source/paper.txt#lem5.3-proof@L3412-L3414 | critical edge lambda_n with u_n=x_{-k}: identify u_n with the vertex x_{-k} on dL
EDGE: def:3.1 | source/paper.txt#lem5.3-proof@L3412-L3414 | boundary cut vertex u_n of a critical edge
EDGE: prop:3.5#cut-vertices | source/paper.txt#lem5.3-proof@L3412-L3414 | u_{T_m}, m>=1, are boundary cut vertices (lambda_{T_m} critical) and there are infinitely many; T_m strictly increasing
EDGE: def:xVertex | source/paper.txt#lem5.3-proof@L3412-L3414 | x_{-k} with non-positive subscript are pairwise distinct (so k_n -> infinity)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Distinctness is part of the statement (uses S3 content: distinct times give distinct vertices); S4 B.5 'k_n -> infinity needed'. Kept as a step: it combines Lemma 2.20, Def 3.1 and Prop 3.5 (not a direct citation).

NODE: lem:5.3#left-nonneg
KIND: step
TITLE: X(0)-X(-k_n)>=0 for the cut vertices x_{-k_n}
STATEMENT_SOURCE: source/paper.txt#lem5.3-proof@L3414-L3417
PROOF_SOURCE: source/paper.txt#lem5.3-proof@L3414-L3417
CONTRACT_ID: E.lem-5.3-left-nonneg
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
SOURCE_QUANTIFIERS: n>=1
SOURCE_CONCLUSION: X(0)-X(-k_n)>=0 for all n>=1 (a.s.)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.3#left-cut-vertices, lem:3.2, cor:3.10, def:3.7, prop:3.5#cut-vertices
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.3#left-cut-vertices | source/paper.txt#lem5.3-proof@L3414-L3416 | the cut vertices x_{-k_n}
EDGE: lem:3.2 | source/paper.txt#lem5.3-proof@L3414-L3416 | each boundary cut vertex is visited by P_0
EDGE: cor:3.10 | source/paper.txt#lem5.3-proof@L3416-L3417 | Busemann difference as d(x_0,x_{-k_n}) when x_{-k_n} on P_0 is non-negative
EDGE: def:3.7 | source/paper.txt#lem5.3-proof@L3414-L3416 | P_0 leftmost infinite geodesic from x_0
EDGE: prop:3.5#cut-vertices | source/paper.txt#lem5.3-proof@L3414-L3416 | criticality of lambda_{T_{m_n}} (premise of Lemma 3.2) for the cut vertices x_{-k_n}=u_{T_{m_n}}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 B.5: B(0)-B(-k_n)=d(x_0,x_{-k_n})>=0 is correct.

NODE: lem:5.3#left-slln
KIND: step
TITLE: Law of large numbers for X(0)-X(-k) when the mean is -infinity
STATEMENT_SOURCE: source/paper.txt#lem5.3-proof@L3402-L3411
PROOF_SOURCE: source/paper.txt#lem5.3-proof@L3402-L3411
CONTRACT_ID: E.lem-5.3-left-slln
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann); assume E abs(X(0)-X(-1)) = infinity
SOURCE_QUANTIFIERS: k to infinity
SOURCE_CONCLUSION: (X(0)-X(-k))/k -> -infinity a.s. (5.32), in contradiction with lem:5.3#left-nonneg along k_n -> infinity; hence E abs(X(0)-X(-1))<infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.7.4, thm:1.7.1, thm:1.7.2, ext:slln, lem:5.3#left-nonneg
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.4 | source/paper.txt#lem5.3-proof@L3402-L3405 | X(0)-X(-1)<=1 forces E(X(0)-X(-1))=-infinity (5.31)
EDGE: thm:1.7.1 | source/paper.txt#lem5.3-proof@L3406-L3409 | independence of increments k<=0
EDGE: thm:1.7.2 | source/paper.txt#lem5.3-proof@L3406-L3409 | identical distribution of increments k<=0
EDGE: ext:slln | source/paper.txt#lem5.3-proof@L3406-L3409 | law of large numbers with infinite negative mean (5.32)
EDGE: lem:5.3#left-nonneg | source/paper.txt#lem5.3-proof@L3412-L3417 | contradiction with (5.32)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Displays (5.31),(5.32). Needs k_n -> infinity (distinct cut vertices) and the extended SLLN with E X^+ < infinity, E X^- = infinity (S4 B.5).

NODE: lem:5.3#special-times
KIND: step
TITLE: Infinitely many special simultaneous running minimum times T_n (5.35)
STATEMENT_SOURCE: source/paper.txt#lem5.3-proof@L3430-L3435
PROOF_SOURCE: source/paper.txt#lem5.3-proof@L3430-L3435
CONTRACT_ID: E.lem-5.3-special-times
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
SOURCE_QUANTIFIERS: a.s.
SOURCE_CONCLUSION: there are infinitely many T_n in S (simultaneous running minimum times) with R(T_n)=min_{0<=j<=T_n-1}R(j)-1 for all n>=1 (5.35)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prop:3.5, def:simultaneousRunningMinTimes, def:3.3#T-k, lem:3.4, ext:strong-markov-walk
ROUTES: -
ROUTE_FOR: -
EDGE: prop:3.5 | source/paper.txt#lem5.3-proof@L3430-L3433 | infinitely many simultaneous running minimum times
EDGE: def:simultaneousRunningMinTimes | source/paper.txt#lem5.3-proof@L3430-L3433 | the set S
EDGE: def:3.3#T-k | source/paper.txt#lem5.3-proof@L3430-L3433 | the times T_k
EDGE: lem:3.4 | source/paper.txt#lem5.3-proof@L3430-L3433 | i.i.d. excursion structure: the repair argument (S4-P1) uses Lemma 3.4
EDGE: ext:strong-markov-walk | source/paper.txt#lem5.3-proof@L3430-L3433 | independence of excursions after stopping times
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P1: '[Prop 3.5] implies there is an infinite sequence T_n with (5.35)' does not follow from #S = infinity (a T in S can tie an earlier R-minimum). True by the i.i.d. excursion structure (Lemma 3.4) plus P[first excursion is the single step S] >= 1/4 and Borel-Cantelli (S4-P1; measured p ~ 0.28). Repair size ~40 Lean lines on S3 infrastructure.

NODE: lem:5.3#right-nonpos
KIND: step
TITLE: X(-R(T_n))-X(0)<=0 for the special times T_n
STATEMENT_SOURCE: source/paper.txt#lem5.3-proof@L3436-L3443
PROOF_SOURCE: source/paper.txt#lem5.3-proof@L3436-L3443
CONTRACT_ID: E.lem-5.3-right-nonpos
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
SOURCE_QUANTIFIERS: n>=1
SOURCE_CONCLUSION: for all n>=1, u_{T_n}=x_{-R(T_n)} is a boundary cut vertex visited by P_0, T_n=eta_{-R(T_n)}, and X(-R(T_n))-X(0)<=0; here -R(T_n) -> infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.3#special-times, lem:2.20, def:3.1, lem:3.2, eq:4.3, def:3.3#T-k, cor:3.10, prop:3.5#cut-vertices, eq:4.3#active-edge-times, def:xVertex
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.3#special-times | source/paper.txt#lem5.3-proof@L3430-L3435 | the times T_n
EDGE: lem:2.20 | source/paper.txt#lem5.3-proof@L3436-L3437 | u_{T_n} on dL
EDGE: def:3.1 | source/paper.txt#lem5.3-proof@L3436-L3437 | boundary cut vertex
EDGE: lem:3.2 | source/paper.txt#lem5.3-proof@L3437-L3439 | visited by P_0
EDGE: eq:4.3 | source/paper.txt#lem5.3-proof@L3439-L3441 | T_n=eta_{-R(T_n)} by Definition 3.3 and (5.35)
EDGE: def:3.3#T-k | source/paper.txt#lem5.3-proof@L3439-L3441 | Definition 3.3
EDGE: cor:3.10 | source/paper.txt#lem5.3-proof@L3441-L3443 | Busemann difference sign along P_0
EDGE: prop:3.5#cut-vertices | source/paper.txt#lem5.3-proof@L3437-L3439 | criticality of lambda_{T_n} (premise of Lemma 3.2): T_n is some T_m
EDGE: eq:4.3#active-edge-times | source/paper.txt#lem5.3-proof@L3439-L3441 | the eta_k-th step adds the blue triangle with red vertex x_k, which gives u_{T_n}=x_{-R(T_n)} from T_n=eta_{-R(T_n)}
EDGE: def:xVertex | source/paper.txt#lem5.3-proof@L3439-L3441 | x_k with positive subscript k=-R(T_n)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 B.5: B(k_n)-B(0)=-d(x_0,x_{k_n})<=0 with k_n=-R(T_n) -> infinity.

NODE: lem:5.3#right-slln
KIND: step
TITLE: Law of large numbers for X(k)-X(0) when the mean is +infinity
STATEMENT_SOURCE: source/paper.txt#lem5.3-proof@L3418-L3429
PROOF_SOURCE: source/paper.txt#lem5.3-proof@L3418-L3429
CONTRACT_ID: E.lem-5.3-right-slln
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann); assume E abs(X(1)-X(0)) = infinity
SOURCE_QUANTIFIERS: k to infinity
SOURCE_CONCLUSION: (X(k)-X(0))/k -> +infinity a.s. (5.34), in contradiction with lem:5.3#right-nonpos; hence E abs(X(1)-X(0))<infinity
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.7.3, thm:1.7.1, thm:1.7.2, ext:slln, lem:5.3#right-nonpos
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.3 | source/paper.txt#lem5.3-proof@L3418-L3422 | negative part has an exponential tail, so the mean is +infinity (5.33)
EDGE: thm:1.7.1 | source/paper.txt#lem5.3-proof@L3425-L3427 | independence of increments k>=1
EDGE: thm:1.7.2 | source/paper.txt#lem5.3-proof@L3425-L3427 | identical distribution of increments k>=1
EDGE: ext:slln | source/paper.txt#lem5.3-proof@L3425-L3429 | law of large numbers with infinite positive mean (5.34)
EDGE: lem:5.3#right-nonpos | source/paper.txt#lem5.3-proof@L3430-L3443 | contradiction with (5.34)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Displays (5.33),(5.34).

NODE: lem:5.3
KIND: lemma
TITLE: Finite means of abs(X(0)-X(-1)) and abs(X(1)-X(0)) (Lemma 5.3)
STATEMENT_SOURCE: source/paper.txt#lem5.3@L3401-L3401
PROOF_SOURCE: source/paper.txt#lem5.3-proof@L3402-L3443
CONTRACT_ID: E.lem-5.3
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: both abs(X(0)-X(-1)) and abs(X(1)-X(0)) have finite mean
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.3#left-slln, lem:5.3#right-slln
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.3#left-slln | source/paper.txt#lem5.3-proof@L3402-L3417 | first claim
EDGE: lem:5.3#right-slln | source/paper.txt#lem5.3-proof@L3418-L3443 | second claim
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Displays (5.31)-(5.35) mapped to the step nodes.

NODE: lem:5.4#differentiable
KIND: step
TITLE: F and G are differentiable at 0 with derivative i times the mean (5.36)-(5.37)
STATEMENT_SOURCE: source/paper.txt#lem5.4-proof@L3446-L3456
PROOF_SOURCE: source/paper.txt#lem5.4-proof@L3446-L3456
CONTRACT_ID: E.lem-5.4-differentiable
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: F,G as in (5.2); Lemma 5.3
SOURCE_QUANTIFIERS: t,s to 0
SOURCE_CONCLUSION: F(t)=1+it E[X(0)-X(-1)]+o(t) and G(s)=1+is E[X(1)-X(0)]+o(s)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.3, ext:durrett-chf, eq:5.2
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.3 | source/paper.txt#lem5.4-proof@L3446-L3448 | finite first absolute moments
EDGE: ext:durrett-chf | source/paper.txt#lem5.4-proof@L3446-L3452 | E abs(X)<infinity implies differentiability of the characteristic function at 0 with phi'(0)=i E X
EDGE: eq:5.2 | source/paper.txt#lem5.4-proof@L3446-L3448 | F,G are characteristic functions
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4-P4: [Dur19, Thm 3.3.18] used in the direction E abs(X)<infinity => phi'(0)=iEX (true; not in DLQG1).

NODE: lem:5.4#second-order
KIND: step
TITLE: r_1=0 and E[(X(0)-X(-1))]^2 = r_2 = -E[X(1)-X(0)]^2 up to sign (5.38)
STATEMENT_SOURCE: source/paper.txt#lem5.4-proof@L3456-L3461
PROOF_SOURCE: source/paper.txt#lem5.4-proof@L3456-L3461
CONTRACT_ID: E.lem-5.4-second-order
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: (5.30),(5.37)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: r_1=0; -(E[X(0)-X(-1)])^2=-r_2 and -(E[X(1)-X(0)])^2=r_2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.4#differentiable, eq:5.30, eq:5.28
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.4#differentiable | source/paper.txt#lem5.4-proof@L3456-L3461 | first-order expansions of F and G
EDGE: eq:5.30 | source/paper.txt#lem5.4-proof@L3456-L3457 | (F-1)^2=-R+o(R) and (G-1)^2=R+o(R)
EDGE: eq:5.28 | source/paper.txt#lem5.4-proof@L3456-L3461 | coefficients r_1,r_2 of R
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 B.6: r_1=0 else LHS=O(t^2) vs RHS ~ -i r_1 t; then compare t^2 coefficients (RF=R+O(t^3)). Display (5.38).

NODE: lem:5.4
KIND: lemma
TITLE: r_1=r_2=0 and both increments have mean zero (Lemma 5.4)
STATEMENT_SOURCE: source/paper.txt#lem5.4@L3445-L3445
PROOF_SOURCE: source/paper.txt#lem5.4-proof@L3446-L3463
CONTRACT_ID: E.lem-5.4
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: r_1=r_2=0; E[X(0)-X(-1)]=E[X(1)-X(0)]=0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.4#second-order, lem:5.4#differentiable
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.4#second-order | source/paper.txt#lem5.4-proof@L3461-L3463 | r_2>=0 and r_2<=0, hence r_2=0 and both means vanish
EDGE: lem:5.4#differentiable | source/paper.txt#lem5.4-proof@L3446-L3448 | expansions of F,G
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Statement and conclusion; (5.37),(5.38) in the step nodes.

NODE: lem:5.5#taylor-coefficients
KIND: step
TITLE: Explicit r_1 and r_3 in terms of f and g (5.39)-(5.41)
STATEMENT_SOURCE: source/paper.txt#lem5.5-proof@L3465-L3482
PROOF_SOURCE: source/paper.txt#lem5.5-proof@L3465-L3482
CONTRACT_ID: E.lem-5.5-taylor-coefficients
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: R as in (5.26); c,G^- as in (5.20)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: r_1=-f(0)-2f(1)+sum_{y<=-1}g(y)(1+y)+2 and 6r_3=f(0)+2f(1)-sum_{y<=-1}g(y)(1+y^3)-2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.26, eq:5.20, eq:5.28, eq:5.20#smooth
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.26 | source/paper.txt#lem5.5-proof@L3465-L3473 | R recalled (5.39)
EDGE: eq:5.20 | source/paper.txt#lem5.5-proof@L3467-L3473 | c and G^- (5.40)
EDGE: eq:5.28 | source/paper.txt#lem5.5-proof@L3474-L3482 | compare Taylor coefficients with (5.28)
EDGE: eq:5.20#smooth | source/paper.txt#lem5.5-proof@L3474-L3476 | termwise Taylor expansion of c and G^- (derivatives at 0 are the termwise sums) up to order 3; the exponential tail of Thm 1.7(3) enters only through this node
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 B.4 verified with sympy (r_0=0, r_1 and 6r_3 as stated). Also S4: r_1+6r_3=sum g(y)(y-y^3)>=0.

NODE: lem:5.5#g-vanish
KIND: step
TITLE: g(y)=0 for all y<=-2 if r_3=0 (5.42)-(5.43)
STATEMENT_SOURCE: source/paper.txt#lem5.5-proof@L3485-L3495
PROOF_SOURCE: source/paper.txt#lem5.5-proof@L3485-L3495
CONTRACT_ID: E.lem-5.5-g-vanish
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: r_3=0 assumed; Lemma 5.4
SOURCE_QUANTIFIERS: y<=-2
SOURCE_CONCLUSION: P[X(1)=y]=g(y)=0 for all y<=-2
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.5#taylor-coefficients, lem:5.4, eq:5.1
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.5#taylor-coefficients | source/paper.txt#lem5.5-proof@L3485-L3489 | sum the two equations (5.41)
EDGE: lem:5.4 | source/paper.txt#lem5.5-proof@L3485-L3487 | r_1=0
EDGE: eq:5.1 | source/paper.txt#lem5.5-proof@L3491-L3494 | g is the pmf of X(1)-X(0) with X(0)=0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: y-y^3 is 0 at y=-1 and strictly positive for y<=-2; g>=0 (S4).

NODE: lem:5.5#iterated-case-1
KIND: step
TITLE: On E_k the relation (5.3) iterates: X(1)=X^j(1)-j for 1<=j<=k (5.44)-(5.45)
STATEMENT_SOURCE: source/paper.txt#lem5.5-proof@L3496-L3508
PROOF_SOURCE: source/paper.txt#lem5.5-proof@L3496-L3508
CONTRACT_ID: E.lem-5.5-iterated-case-1
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann); E_k={Z(j)-Z(j-1)=(-1,0) for 1<=j<=k}
SOURCE_QUANTIFIERS: k>=1
SOURCE_CONCLUSION: P[E_k]=4^{-k}; a.s. on E_k, X(1)=X^j(1)-j for all 1<=j<=k
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.1#case-1, lem:5.1#shifted-busemann, def:shifted-maps
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.1#case-1 | source/paper.txt#lem5.5-proof@L3503-L3508 | relation (5.3) applied to the walk shifted by j-1 steps, for each j<=k
EDGE: lem:5.1#shifted-busemann | source/paper.txt#lem5.5-proof@L3496-L3503 | X^j for every j has the law of X; stationarity of Busemann functions
EDGE: def:shifted-maps | source/paper.txt#lem5.5-proof@L3496-L3498 | m_{k,inf},E_{k,inf}
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 B.6: the relation (5.3) must hold for each shifted walk simultaneously a.s. (countable intersection, S4 D.2). Iteration by induction on j (not spelled out).

NODE: lem:5.5#markov-bound
KIND: step
TITLE: P[X(1)<=-2]>=P[X(1)<=k-2]/4^k via Markov property and stationarity (5.46)
STATEMENT_SOURCE: source/paper.txt#lem5.5-proof@L3509-L3516
PROOF_SOURCE: source/paper.txt#lem5.5-proof@L3509-L3516
CONTRACT_ID: E.lem-5.5-markov-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann); r_3=0 assumed
SOURCE_QUANTIFIERS: k>=1
SOURCE_CONCLUSION: 0>=P[X(1)<=-2]>=P[X^k(1)<=k-2,E_k]=P[X^k(1)<=k-2]P[E_k]=P[X(1)<=k-2]/4^k
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.5#iterated-case-1, ext:strong-markov-walk, lem:5.1#shifted-busemann, lem:5.5#g-vanish
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.5#iterated-case-1 | source/paper.txt#lem5.5-proof@L3509-L3511 | on E_k, X(1)=X^k(1)-k and P[E_k]=4^{-k}
EDGE: ext:strong-markov-walk | source/paper.txt#lem5.5-proof@L3509-L3511 | Markov property: X^k (function of the walk after time k) is independent of E_k
EDGE: lem:5.1#shifted-busemann | source/paper.txt#lem5.5-proof@L3511-L3514 | stationarity: X^k has the law of X
EDGE: lem:5.5#g-vanish | source/paper.txt#lem5.5-proof@L3491-L3494 | P[X(1)<=-2]=0
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display (5.46). Hidden premise (S4): independence of E_k and X^k.

NODE: lem:5.5
KIND: lemma
TITLE: r_3 is non-zero (Lemma 5.5)
STATEMENT_SOURCE: source/paper.txt#lem5.5@L3464-L3464
PROOF_SOURCE: source/paper.txt#lem5.5-proof@L3465-L3516
CONTRACT_ID: E.lem-5.5
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: r_3 != 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.5#taylor-coefficients, lem:5.5#g-vanish, lem:5.5#markov-bound
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.5#taylor-coefficients | source/paper.txt#lem5.5-proof@L3465-L3482 | explicit r_1,r_3
EDGE: lem:5.5#g-vanish | source/paper.txt#lem5.5-proof@L3485-L3495 | consequence of r_3=0
EDGE: lem:5.5#markov-bound | source/paper.txt#lem5.5-proof@L3509-L3516 | P[X(1)<=k-2]=0 for all k, impossible
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Proof by contradiction: P[X(1)<=k-2]=0 for all k>=1 is impossible since the probabilities tend to 1. S4: r_3>=0 automatically (r_1=0); positivity is what the lemma shows.

NODE: thm:1.8#mean-zero
KIND: step
TITLE: Means of X(1)-X(0) and X(0)-X(-1) vanish
STATEMENT_SOURCE: source/paper.txt#thm1.8-proof@L3518-L3519
PROOF_SOURCE: source/paper.txt#thm1.8-proof@L3518-L3519
CONTRACT_ID: E.thm-1.8-mean-zero
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: E[X(1)-X(0)]=E[X(0)-X(-1)]=0 (integrability by Lemma 5.3)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.4, lem:5.3
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.4 | source/paper.txt#thm1.8-proof@L3518-L3519 | mean zero is Lemma 5.4
EDGE: lem:5.3 | source/paper.txt#thm1.8-proof@L3518-L3519 | integrability of the increments (part of the statement)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4-Q2: integrability (Lemma 5.3) is part of the frozen statement.

NODE: thm:1.8#R-expansion
KIND: step
TITLE: R(t)=i r_3 t^3+o(t^3), r_3 real and non-zero (5.47)
STATEMENT_SOURCE: source/paper.txt#thm1.8-proof@L3520-L3523
PROOF_SOURCE: source/paper.txt#thm1.8-proof@L3520-L3523
CONTRACT_ID: E.thm-1.8-R-expansion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
SOURCE_QUANTIFIERS: t to 0
SOURCE_CONCLUSION: R(t)=i r_3 t^3+o(t^3) as t -> 0, r_3 in R\{0}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: lem:5.4, lem:5.5, eq:5.28
ROUTES: -
ROUTE_FOR: -
EDGE: lem:5.4 | source/paper.txt#thm1.8-proof@L3520-L3523 | r_1=r_2=0
EDGE: lem:5.5 | source/paper.txt#thm1.8-proof@L3520-L3523 | r_3 non-zero
EDGE: eq:5.28 | source/paper.txt#thm1.8-proof@L3520-L3523 | Taylor expansion of R with real coefficients
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Display (5.47).

NODE: thm:1.8#branch-selection
KIND: step
TITLE: Leading term of F-1 and G-1 near 0 with constants w_F,w_G (5.48)-(5.49)
STATEMENT_SOURCE: source/paper.txt#thm1.8-proof@L3524-L3537
PROOF_SOURCE: source/paper.txt#thm1.8-proof@L3524-L3537
CONTRACT_ID: E.thm-1.8-branch-selection
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
SOURCE_QUANTIFIERS: t,s to 0
SOURCE_CONCLUSION: there are constants w_F,w_G in C with F(t)=1+(w_F 1{t>0}+conj(w_F) 1{t<0})abs(t)^{3/2}+o(abs(t)^{3/2}), w_F^2=-conj(w_F)^2=-i r_3 != 0; G(s)=1+(w_G 1{s>0}+conj(w_G) 1{s<0})abs(s)^{3/2}+o(abs(s)^{3/2}), w_G^2=-conj(w_G)^2=i r_3 != 0; hence w_G=+-conj(w_F) and abs(Re w_F)=abs(Im w_F) != 0 (5.49)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: eq:5.30, thm:1.8#R-expansion, eq:5.2
ROUTES: -
ROUTE_FOR: -
EDGE: eq:5.30 | source/paper.txt#thm1.8-proof@L3524-L3526 | (F-1)^2=-R+o(R) and (G-1)^2=R+o(R)
EDGE: thm:1.8#R-expansion | source/paper.txt#thm1.8-proof@L3520-L3526 | R(t)=i r_3 t^3+o(t^3)
EDGE: eq:5.2 | source/paper.txt#thm1.8-proof@L3524-L3526 | F continuous, G continuous, F(-t)=conj F(t) as characteristic functions of real random variables
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4-P2: 'there exist constants w_F,w_G' needs a continuity/non-vanishing argument (the sign epsilon(t) in {+-1} must be constant on (0,delta)), or the shorter repair from F+1/F=2-R and abs(F)<=1; skipped in the source. Typo read as corrected: conj(w_F) is printed w_F in the transcript (bar lost). S4-T1: the 'power series in t^{1/2}' claim of the section intro is not used.

NODE: thm:1.8#wG-minus
KIND: step
TITLE: w_G^- := E[X(1)1{X(1)<=-1}] and expansion of G^- with coefficient i w_G^- (5.50)-(5.51)
STATEMENT_SOURCE: source/paper.txt#thm1.8-proof@L3538-L3557
PROOF_SOURCE: source/paper.txt#thm1.8-proof@L3538-L3557
CONTRACT_ID: E.thm-1.8-wG-minus
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
SOURCE_QUANTIFIERS: s to 0
SOURCE_CONCLUSION: p_G^-:=P[X(1)<=-1]; G^-(s)+1-p_G^- is the characteristic function of X(1)1{X(1)<=-1}; G^- is smooth near 0; w_G^-=E[X(1)1{X(1)<=-1}]<=0 and the coefficient of s in the Taylor expansion of G^- at 0 is i w_G^-
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.7.3, eq:5.20#smooth, ext:durrett-chf, eq:5.20
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.7.3 | source/paper.txt#thm1.8-proof@L3546-L3549 | exponential tail of the negative part makes G^- smooth near 0
EDGE: eq:5.20#smooth | source/paper.txt#thm1.8-proof@L3546-L3549 | smoothness of G^-
EDGE: ext:durrett-chf | source/paper.txt#thm1.8-proof@L3555-L3557 | derivative of the characteristic function (of the truncated variable) is i times its mean
EDGE: eq:5.20 | source/paper.txt#thm1.8-proof@L3546-L3547 | definition of G^-
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Displays (5.50),(5.51). Needs E[X(1)^2 1{X(1)<=-1}]<infinity (Theorem 1.7(3)) for the C^2 expansion (S4 B.7).

NODE: thm:1.8#wG-minus-negative
KIND: step
TITLE: w_G^- is strictly negative
STATEMENT_SOURCE: source/paper.txt#thm1.8-proof@L3557-L3566
PROOF_SOURCE: source/paper.txt#thm1.8-proof@L3557-L3566
CONTRACT_ID: E.thm-1.8-wG-minus-negative
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: w_G^-<0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.8#wG-minus, lem:5.3, ext:durrett-chf, lem:5.1#case-1, lem:5.1#shifted-busemann, thm:1.8#branch-selection
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8#wG-minus | source/paper.txt#thm1.8-proof@L3557-L3560 | w_G^-<=0; if w_G^-=0 then X(1)>=0
EDGE: lem:5.3 | source/paper.txt#thm1.8-proof@L3557-L3562 | integrability of X(1)
EDGE: ext:durrett-chf | source/paper.txt#thm1.8-proof@L3557-L3562 | E[X(1)]=0 from the characteristic function
EDGE: lem:5.1#case-1 | source/paper.txt#thm1.8-proof@L3562-L3566 | positive probability that X(1)=X^1(1)-1
EDGE: lem:5.1#shifted-busemann | source/paper.txt#thm1.8-proof@L3562-L3566 | X^1 has the same law as X, so X(1)=0 a.s. is impossible
EDGE: thm:1.8#branch-selection | source/paper.txt#thm1.8-proof@L3557-L3562 | E[X(1)]=0 is derived in the source from Lemma 5.3, (5.48) (no linear term in G(s)) and [Dur19], not from Lemma 5.4
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4 B.7 verified: P[X(1)=X^1(1)-1]>=1/4. If w_G^-=0 then X(1)>=0 a.s. with mean 0, hence X(1)=0 a.s., contradicting the case (1) relation.

NODE: thm:1.8#rv-expansions
KIND: step
TITLE: Characteristic functions of the nonnegative integer variables X(-1)+1 and X(1)1{X(1)>=0} (5.52)
STATEMENT_SOURCE: source/paper.txt#thm1.8-proof@L3566-L3576
PROOF_SOURCE: source/paper.txt#thm1.8-proof@L3566-L3576
CONTRACT_ID: E.thm-1.8-rv-expansions
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
SOURCE_QUANTIFIERS: t,s to 0
SOURCE_CONCLUSION: X(-1)+1 and X(1)1{X(1)>=0} take values in Z>=0; their characteristic functions are e^{it}F(-t) and G(s)-G^-(s)+p_G^-; e^{it}F(-t)=1+it+(conj(w_F)1{t>0}+w_F1{t<0})abs(t)^{3/2}+o(abs(t)^{3/2}) (bar on w_F for t>0, as in the TeX); G(s)-G^-(s)+p_G^-=1-i w_G^- s+(w_G1{s>0}+conj(w_G)1{s<0})abs(s)^{3/2}+o(abs(s)^{3/2})
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.8#branch-selection, thm:1.8#wG-minus, thm:1.7.4, eq:5.2
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8#branch-selection | source/paper.txt#thm1.8-proof@L3566-L3576 | expansions (5.48) of F,G
EDGE: thm:1.8#wG-minus | source/paper.txt#thm1.8-proof@L3566-L3576 | expansion of G^- with linear coefficient i w_G^-
EDGE: thm:1.7.4 | source/paper.txt#thm1.8-proof@L3546-L3547 | X(-1)+1>=0, so X(-1)+1 is Z>=0-valued
EDGE: eq:5.2 | source/paper.txt#thm1.8-proof@L3566-L3571 | definition of F,G as characteristic functions
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Carrier change: increments -> N-valued random variables (the form hypotheses of [BG25, Prop 6.1] require). The linear term it comes from the factor e^{it}; the expansion (5.48) of F has no linear term, so mean zero of X(-1) is not an input here. TeX (Exponent.tex, display "F and G expansion variation") reads conj(w_F) for t>0 and w_F for t<0 (F(-t)=conj F(t)); the transcript lost the bars. Display (5.52).

NODE: thm:1.8#apply-tauberian
KIND: application
TITLE: Apply [BG25, Prop 6.1 Case 2] to X(-1)+1 and X(1)1{X(1)>=0}
STATEMENT_SOURCE: source/paper.txt#thm1.8-proof@L3577-L3587
PROOF_SOURCE: source/paper.txt#thm1.8-proof@L3577-L3587
CONTRACT_ID: E.thm-1.8-apply-tauberian
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: for Y_F=X(-1)+1 and Y_G=X(1)1{X(1)>=0} (Z>=0-valued, first moments c_1=1 and c_1=-w_G^->0, singular term abs(t)^{3/2} with non-real coefficient c_2=conj(w_F) for Y_F and c_2=w_G for Y_G, c_2 for t>0 and its conjugate for t<0): Case 2 gives Im(conj(w_F))<0 and Im(w_G)<0, and P[Y_F>R]=a_F R^{-3/2}+o(R^{-3/2}), P[Y_G>R]=a_G R^{-3/2}+o(R^{-3/2}) as R -> infinity (nu=1/2)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: ext:bg25-tauberian, thm:1.8#rv-expansions, thm:1.8#wG-minus-negative, thm:1.8#branch-selection
ROUTES: -
ROUTE_FOR: -
EDGE: ext:bg25-tauberian | source/paper.txt#thm1.8-proof@L3577-L3581 | Tauberian result Case 2 (nu=1/2, exponent 3/2)
EDGE: thm:1.8#rv-expansions | source/paper.txt#thm1.8-proof@L3566-L3577 | the expansions (5.52) and integrality
EDGE: thm:1.8#wG-minus-negative | source/paper.txt#thm1.8-proof@L3577-L3579 | c_1=-w_G^->0 for Y_G
EDGE: thm:1.8#branch-selection | source/paper.txt#thm1.8-proof@L3577-L3580 | w_F,w_G in C minus R (5.49)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Premises discharged here: c_1>0 (first moment), non-real c_2 (from /Re/=/Im/!=0), conjugation pattern for t<0, nu=1/2 (S4-Q4: NOT 3/2). S4 B.7: all hypotheses of DLQG1 tauberian_above_one are met.

NODE: thm:1.8#same-constant
KIND: step
TITLE: Sign selection in (5.49) and equality of the two Tauberian constants
STATEMENT_SOURCE: source/paper.txt#thm1.8-proof@L3582-L3585
PROOF_SOURCE: source/paper.txt#thm1.8-proof@L3582-L3585
CONTRACT_ID: E.thm-1.8-same-constant
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
SOURCE_QUANTIFIERS: none
SOURCE_CONCLUSION: Im(conj(w_F))<0 and Im(w_G)<0 together with w_G=+-conj(w_F) force the sign +, so w_G=conj(w_F), Im(conj(w_F))=Im(w_G)<0 and the two Tauberian constants coincide: a_F=a_G
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.8#apply-tauberian, thm:1.8#branch-selection
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8#apply-tauberian | source/paper.txt#thm1.8-proof@L3582-L3585 | both Im(c_2)<0 and the constants a_F,a_G
EDGE: thm:1.8#branch-selection | source/paper.txt#thm1.8-proof@L3582-L3585 | w_G=+-conj(w_F) from (5.49)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S4-T2: the parenthetical "Prop 6.1 Case 2 implies Im(conj(w_F))=Im(w_G)<0" is reached by exactly this two-step argument (each Im<0 separately, then the sign). S4-Q1 (not in the source): the common value is c_mul=sqrt(r_3)/(2 sqrt(pi)) with r_3>0; r_3>0 and the explicit value are by-products of S4 and are not claimed here.

NODE: thm:1.8#real-x-transfer
KIND: step
TITLE: From tails along integers R to real x (1.8) and (1.9)
STATEMENT_SOURCE: source/paper.txt#thm1.8-proof@L3580-L3587
PROOF_SOURCE: source/paper.txt#thm1.8-proof@L3580-L3587
CONTRACT_ID: E.thm-1.8-real-x-transfer
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
SOURCE_QUANTIFIERS: x to infinity along R
SOURCE_CONCLUSION: P[X(1)-X(0)>=x]=c x^{-3/2}+o(x^{-3/2}) and P[X(0)-X(-1)<=-x]=c x^{-3/2}+o(x^{-3/2}) with the same c
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.8#same-constant, thm:1.8#apply-tauberian, thm:1.8#rv-expansions
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8#same-constant | source/paper.txt#thm1.8-proof@L3582-L3587 | common constant a
EDGE: thm:1.8#apply-tauberian | source/paper.txt#thm1.8-proof@L3577-L3587 | tails P[Y>R]
EDGE: thm:1.8#rv-expansions | source/paper.txt#thm1.8-proof@L3580-L3587 | Y_F=X(-1)+1 and Y_G=X(1)1{X(1)>=0}: the events {X(0)-X(-1)<=-x}={Y_F>ceil(x)} and {X(1)-X(0)>=x}={Y_G>ceil(x)-1} are read off from these variables
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S4 B.7 / D.5(vi): the source says 'the conclusion then follows'; the transfer P[X(1)>=x]=P[Y_G>ceil(x)-1] and P[X(0)-X(-1)<=-x]=P[X(-1)>=x]=P[Y_F>ceil(x)] with ceilings and (ceil(x)-1)^{-3/2}=x^{-3/2}(1+o(1)) is not written out.

NODE: thm:1.8#proof
KIND: step
TITLE: Proof of Theorem 1.8 (assembly)
STATEMENT_SOURCE: source/paper.txt#thm1.8@L495-L499
PROOF_SOURCE: source/paper.txt#thm1.8-proof@L3518-L3587
CONTRACT_ID: E.thm-1.8-proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
SOURCE_QUANTIFIERS: X; then c_2; then x -> infinity
SOURCE_CONCLUSION: X(1)-X(0) and X(0)-X(-1) have mean 0; there is one c_2>0 with P[X(1)-X(0)>=x]=c_2 x^{-3/2}+o(x^{-3/2}) (1.8) and P[X(0)-X(-1)<=-x]=c_2 x^{-3/2}+o(x^{-3/2}) (1.9)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: thm:1.8#mean-zero, thm:1.8#real-x-transfer
ROUTES: -
ROUTE_FOR: -
EDGE: thm:1.8#mean-zero | source/paper.txt#thm1.8-proof@L3518-L3519 | first sentence of the proof
EDGE: thm:1.8#real-x-transfer | source/paper.txt#thm1.8-proof@L3580-L3587 | tail estimates (1.8),(1.9) with a common constant
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Assembly node for the frozen anchor thm:1.8 (slice A). The consistency of 'x real' and the Tauberian R integer is in thm:1.8#real-x-transfer.

NODE: ext:bg25-tauberian
KIND: external
TITLE: Tauberian Proposition 6.1 Case 2 of [BG25] (cited)
STATEMENT_SOURCE: external:BG25#prop6.1
PROOF_SOURCE: external:BG25#proof
CONTRACT_ID: E.ext.bg25-tauberian
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X nonnegative integer-valued random variable with E[X]=c_1>0 and characteristic function 1+i c_1 t+c_2 abs(t)^{1+nu}+o(abs(t)^{1+nu}) (c_2 for t>0, conj(c_2) for t<0) as t -> 0, 0<nu<1, c_2 non-real
SOURCE_QUANTIFIERS: X; nu in (0,1); c_1; c_2
SOURCE_CONCLUSION: Im(c_2)<0 and P[X>R]=a R^{-1-nu}+o(R^{-1-nu}) as R -> infinity with a=-(1/sqrt(2 pi)) Im(c_2) for nu=1/2
CONSTANT_SCOPE: a depends only on c_2 and nu
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Canonical ID from EXTRACTION_SPEC section 5. First cited at L3106 and L3580. The precise form of Case 2 was NOT read from [BG25]; the statement is transcribed from the paper's use (L3577-3587) and S4 B.7.

NODE: ext:durrett-chf
KIND: external
TITLE: Characteristic function differentiable at 0 under a finite first moment [Dur19, Thm 3.3.18] (cited)
STATEMENT_SOURCE: external:Dur19#thm3.3.18
PROOF_SOURCE: external:Dur19#proof
CONTRACT_ID: E.ext.durrett-chf
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X real random variable with E abs(X)<infinity
SOURCE_QUANTIFIERS: X
SOURCE_CONCLUSION: its characteristic function phi is differentiable at 0 with phi'(0)=i E[X]
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Canonical ID from EXTRACTION_SPEC section 5. First cited at L3446, L3555, L3558. S4-P4: used only in the direction E abs(X)<infinity => phi'(0)=iEX (true; not in DLQG1).

NODE: ext:slln
KIND: external
TITLE: Strong law of large numbers including infinite mean (standard)
STATEMENT_SOURCE: external:standard#strong-law
PROOF_SOURCE: -
CONTRACT_ID: E.ext.slln
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X_k i.i.d. real with E[X_1^+]<infinity and E[X_1^-]=infinity (resp. the mirror case)
SOURCE_QUANTIFIERS: X_k
SOURCE_CONCLUSION: (X_1+...+X_n)/n -> -infinity (resp. +infinity) almost surely
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: Canonical ID from EXTRACTION_SPEC section 5. Used in the infinite-mean version (S4 B.5) at L3406 and L3425; the finite-mean SLLN does not suffice. Defined here because packets A-C do not define it; if slice D (alphabetically earlier) also cites it, the orchestrator keeps one definition.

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

## Append-only structural amendments

<!-- BEGIN PROOF DEPGRAPH GENERATED -->
Regenerated by `proof_depgraph.py`; do not hand-edit.

### Dashboard

* Total nodes: **475**
* Frozen anchors: **54**
* Versioned statement contracts: **475**
* Total edges: **1462**
* Root-closure nodes: **475**
* Dependency leaves in root closure: **39**
* Assumption boundary leaves: **0**
* External boundary leaves: **19**
* Alternative routes: **8**
* Topology review queue: **0**
* Explicit source gaps: **98**
* Coverage items: **619**; excluded: **158**

### Roots

* `prop:2.7` [REVIEWED; frozen] — contract `paper.prop_2_7@1`
* `lem:2.10` [REVIEWED; frozen] — contract `paper.lemma_2_10@1`
* `lem:2.18` [REVIEWED; frozen] — contract `paper.lemma_2_18@1`
* `lem:2.18.restricted` [REVIEWED; frozen] — contract `paper.lemma_2_18_restricted@1`
* `lem:2.19` [REVIEWED; frozen] — contract `paper.lemma_2_19@1`
* `prop:3.5` [REVIEWED; frozen] — contract `paper.prop_3_5@1`
* `thm:1.5` [REVIEWED; frozen] — contract `paper.thm_1_5@1`
* `thm:1.6` [REVIEWED; frozen] — contract `paper.thm_1_6@1`
* `thm:1.7.1` [REVIEWED; frozen] — contract `paper.thm_1_7_1@1`
* `thm:1.7.2` [REVIEWED; frozen] — contract `paper.thm_1_7_2@1`
* `thm:1.7.3` [REVIEWED; frozen] — contract `paper.thm_1_7_3@1`
* `thm:1.7.4` [REVIEWED; frozen] — contract `paper.thm_1_7_4@1`
* `thm:1.8` [REVIEWED; frozen] — contract `paper.thm_1_8@1`
* `thm:1.10` [REVIEWED; frozen] — contract `paper.thm_1_10@1`
* `thm:1.12` [REVIEWED; frozen] — contract `paper.thm_1_12@1`
* `thm:6.1` [REVIEWED; frozen] — contract `paper.thm_6_1@1`
* `thm:6.2` [REVIEWED; frozen] — contract `paper.thm_6_2@1`
* `thm:6.4` [REVIEWED; frozen] — contract `paper.thm_6_4@1`
* `prop:7.1` [REVIEWED; frozen] — contract `paper.prop_7_1@1`
* `prop:7.2` [REVIEWED; frozen] — contract `paper.prop_7_2@1`
* `lem:7.3` [REVIEWED; frozen] — contract `paper.lemma_7_3@1`

### Topology review queue

* _(none)_

### Dependency leaves in root closure

* `def:1.1` [REVIEWED] — ST map, dual ST map (Definition 1.1)
* `def:1.3` [REVIEWED] — Directed path, directed cycle (Definition 1.3)
* `def:2.14` [REVIEWED] — Directed geodesic
* `def:Cond3` [REVIEWED] — Condition (3) of the event E^n for one coordinate: ((7.12), (7.13))
* `def:IsStrictStableUpwardLevyLaw` [REVIEWED] — Law of a strictly 3/2-stable mean-zero Levy process with upward jumps
* `def:IsTwoSidedPlanarBM` [REVIEWED] — Two-sided planar Brownian motion
* `def:KMTMoment` [REVIEWED] — Exponential-moment property (7.9) of a coupling sequence
* `def:MatedCRTVertex` [REVIEWED] — Vertices of the induced mated-CRT map G_{i,j}
* `def:MeandricSystem` [REVIEWED] — Meandric system of size n (Definition 1.9)
* `def:Step` [REVIEWED] — Walk increments (2.2)
* `def:matedCond` [REVIEWED] — Edge condition (1.11)
* `def:planar-map-boundary` [REVIEWED] — Planar map with boundary, triangulation, size, cw/ccw convention
* `def:scalingPath` [REVIEWED] — Rescaled path k^{-2/3} X(floor(k t))
* `eq:6.27` [REVIEWED] — Stochastic boundedness X_n = O_P(f(n))
* `eq:6.39` [REVIEWED] — With high probability stochastically bounded away: X_n = Omega_P(g(n))
* `eq:7.7` [REVIEWED] — Arc criterion (7.7) for the uniform infinite meandric system
* `ext:backward-martingale` [REVIEWED] — Backward (Levy downward) martingale convergence theorem (cited)
* `ext:bg25-tauberian` [REVIEWED] — Tauberian Proposition 6.1 Case 2 of [BG25] (cited)
* `ext:brownian-strong-markov` [REVIEWED] — Strong Markov property and scaling of Brownian motion
* `ext:durrett-chf` [REVIEWED] — Characteristic function differentiable at 0 under a finite first moment [Dur19, Thm 3.3.18] (cited)
* `ext:dw15-cone` [REVIEWED] — Random walk in a cone: survival probability lower bound [DW15, Thm 1 and Example 2]
* `ext:dyck-arc-bijection` [REVIEWED] — Arc diagrams of size n correspond to Dyck paths of length 2n (standard fact)
* `ext:gaussian-tail` [REVIEWED] — Gaussian tail and reflection-principle bound
* `ext:ghs20-degree` [REVIEWED] — [GHS20, Lemma 3.4]: maximal vertex degree of the bi-infinite spanning-tree decorated map is O(log n) with high probability
* `ext:gm21a-concentration` [REVIEWED] — Concentration for i.i.d. sums bounded above [GM21a, Lemma 5.4]
* `ext:hewitt-savage` [REVIEWED] — Hewitt-Savage 0-1 law (cited)
* `ext:hoeffding` [REVIEWED] — Hoeffding's inequality
* `ext:kmt` [REVIEWED] — KMT / Zaitsev strong coupling of random walks with Brownian motion
* `ext:local-limit` [REVIEWED] — Benjamini-Schramm local limit of UST maps (cited)
* `ext:mullin-bijection` [REVIEWED] — Mullin bijection (cited)
* `ext:mullin-count` [REVIEWED] — Number of ST maps with n edges [Mul67, Eq. (4.7)]
* `ext:slln` [REVIEWED] — Strong law of large numbers including infinite mean (standard)
* `ext:stirling` [REVIEWED] — Stirling's formula
* `ext:strong-markov-walk` [REVIEWED] — Strong Markov property of the simple random walk
* `ext:whitt-fclt` [REVIEWED] — Heavy-tailed functional CLT (cited)
* `lem:7.3#bad-cell-counting` [REVIEWED] — Bad-cell counting: #cells <= K(r^2+2)<=3K r^2 with tau_k,K as in GHS20 Lemma 2.3
* `lem:7.3#ghs20-reading` [REVIEWED] — Reading of [GHS20, Lemma 2.2] for E^n(C0): constants, window [0,n], two couplings, item (iv) dropped
* `prop:3.5#ballot-formula` [REVIEWED] — Ballot/reflection count: P[simple random walk of k steps stays >= 0] = C(k,floor(k/2)) 2^{-k}
* `thm:6.1#mgf-bound` [REVIEWED] — Exponential-moment bound E exp(theta D) <= exp(K' theta^{3/2}) for theta in (0,1]

### Assumption boundary leaves

* _(none)_

### External boundary leaves

* `ext:backward-martingale` [REVIEWED] — Backward (Levy downward) martingale convergence theorem (cited)
* `ext:bg25-tauberian` [REVIEWED] — Tauberian Proposition 6.1 Case 2 of [BG25] (cited)
* `ext:brownian-strong-markov` [REVIEWED] — Strong Markov property and scaling of Brownian motion
* `ext:durrett-chf` [REVIEWED] — Characteristic function differentiable at 0 under a finite first moment [Dur19, Thm 3.3.18] (cited)
* `ext:dw15-cone` [REVIEWED] — Random walk in a cone: survival probability lower bound [DW15, Thm 1 and Example 2]
* `ext:dyck-arc-bijection` [REVIEWED] — Arc diagrams of size n correspond to Dyck paths of length 2n (standard fact)
* `ext:gaussian-tail` [REVIEWED] — Gaussian tail and reflection-principle bound
* `ext:ghs20-degree` [REVIEWED] — [GHS20, Lemma 3.4]: maximal vertex degree of the bi-infinite spanning-tree decorated map is O(log n) with high probability
* `ext:gm21a-concentration` [REVIEWED] — Concentration for i.i.d. sums bounded above [GM21a, Lemma 5.4]
* `ext:hewitt-savage` [REVIEWED] — Hewitt-Savage 0-1 law (cited)
* `ext:hoeffding` [REVIEWED] — Hoeffding's inequality
* `ext:kmt` [REVIEWED] — KMT / Zaitsev strong coupling of random walks with Brownian motion
* `ext:local-limit` [REVIEWED] — Benjamini-Schramm local limit of UST maps (cited)
* `ext:mullin-bijection` [REVIEWED] — Mullin bijection (cited)
* `ext:mullin-count` [REVIEWED] — Number of ST maps with n edges [Mul67, Eq. (4.7)]
* `ext:slln` [REVIEWED] — Strong law of large numbers including infinite mean (standard)
* `ext:stirling` [REVIEWED] — Stirling's formula
* `ext:strong-markov-walk` [REVIEWED] — Strong Markov property of the simple random walk
* `ext:whitt-fclt` [REVIEWED] — Heavy-tailed functional CLT (cited)

### Uncovered graph nodes

* _(none)_

### Nodes outside every root closure

* _(none)_

### Explicit source gaps

* `claim:7.2#arc-dyck-bijection` [REVIEWED] — Arc diagrams of size n correspond to Dyck paths of length 2n via the rule (7.7)
* `claim:contour-visit-counts` [REVIEWED] — Contour exploration visit counts
* `claim:mullin-map-wellposed` [REVIEWED] — Definition 2.4 is well posed: T is an ST, arcs form a branch, corners and marks
* `claim:mullin-no-loops` [REVIEWED] — Mullin triangulations have no self loops
* `claim:mullin-prop-1` [REVIEWED] — Mullin triangulation property (1): vertex and edge colours
* `claim:mullin-prop-2` [REVIEWED] — Mullin triangulation property (2): six boundary arcs in clockwise order
* `claim:mullin-prop-3` [REVIEWED] — Mullin triangulation property (3): red/yellow and blue/purple spanning trees
* `claim:st-map-mullin-map` [REVIEWED] — An ST map is a Mullin map of size 2n; Definitions 1.2 and 2.9 agree
* `cor:3.8#geodesics-nested` [REVIEWED] — Leftmost finite geodesics P_{k,m'} pass through u_{T_m} and restrict to P_{k,m}
* `cor:3.9#containment` [REVIEWED] — P_k(x_k,u_{T_m}) lies in (m_{0,T_m},E_{0,T_m}) and P_k(u_{T_m},inf) lies in (m_{T_m,inf},E_{T_m,inf})
* `cor:3.9#leftmost-identification` [REVIEWED] — Uniqueness of leftmost geodesics identifies the two parts of P_k with the leftmost geodesic/infinite geodesic of the sub-maps
* `def:2.14#boundary-arc-directed` [REVIEWED] — The clockwise boundary arc of the union of geodesics is a directed simple path
* `def:2.14#leftmost-general` [REVIEWED] — Leftmost directed geodesic between two boundary vertices of a directed planar map with boundary (Definition 2.14, general form)
* `def:3.7#leftmost-well-defined` [REVIEWED] — The union of infinite geodesics is a directed planar map with boundary; the leftmost infinite geodesic is its boundary arc and is unique
* `def:4.1#Pj-determined-by-map` [REVIEWED] — The geodesics P_j, j<=k (resp. j>=k), are determined by the directed left (resp. right) geodesic map at k in a manner that does not depend on k
* `def:fui-mullin-map#V-exhaustion` [REVIEWED] — V(m_{0,n}) increases to {x_k}_{k in Z}
* `def:fui-mullin-map#increasing-union` [REVIEWED] — m_{0,infinity} is the increasing union of m_{0,n}; E_{0,infinity} of E_{0,n}
* `def:fui-mullin-map#topological-lemmas` [REVIEWED] — Lemmas 2.11, 2.12, 2.13 hold for the infinite directed Mullin map
* `def:time-pair#well-defined` [REVIEWED] — Time pairs are well defined with e from u_a to u_b and e in E_{m_b}
* `def:time-pair#window-rule` [REVIEWED] — Window rule: e_(a,b) in E_{c,d} iff c<=a<b<=d
* `eq:2.27#almost-sure` [REVIEWED] — a.s. liminf/limsup of the coordinate walks
* `eq:6.30` [REVIEWED] — max of the four boundary lengths = O_P(sqrt n)
* `eq:6.34` [REVIEWED] — Coalescence at u_{T_{m(n)}} and Busemann increments as length differences in m_{0,inf} and m_{n,inf}
* `eq:6.42` [REVIEWED] — #pll m_{0,n} = Omega_P(sqrt n)
* `eq:7.25#uniform-in-block-length` [REVIEWED] — Union bound over blocks needs (7.24) uniformly in the block length m, plus the trivial bound sdp<=m-1
* `eq:7.4` [REVIEWED] — Red edge shared by Delta_i and Delta_j characterized by L(i-1)=L(j)<min_{i<=k<=j-1} L(k)
* `lem:2.10#marking-count` [REVIEWED] — Given unmarked data, (v,e) is uniform on arc-vertices x (empty + half edges)
* `lem:2.13#exclude-crossing` [REVIEWED] — Exclusion of a_{j+1}<b_j<b_{j+1} via crossing of non-crossing edges
* `lem:2.13#exclude-inside` [REVIEWED] — Exclusion of a_{j+1}<b_{j+1}<=b_j via a clockwise cycle
* `lem:2.13#point-set-I` [REVIEWED] — Construction of the point set I in the closed bounded region of dt_{b_j}
* `lem:2.16#TL-connected` [REVIEWED] — T^L is connected: no tree branch leaves the left set
* `lem:2.16#reduction` [REVIEWED] — T^R is a spanning tree once T^L is
* `lem:2.18#c-finite` [REVIEWED] — C_{l,r} is positive and finite
* `lem:2.18#conditioning-identity` [REVIEWED] — Conditioning on E_{l,r}: Z|[0,n] has weight 4^{-n}; law = Boltzmann weights restricted to first-passage walks
* `lem:2.18#l0-identification` [REVIEWED] — For l=0 there is no earlier simultaneous running minimum: free law and C_{0,r} = 4P[E_{0,r}]
* `lem:2.19#Phi-image-in-product` [REVIEWED] — Phi(m) lies in M^L_{l,s} x M^R_{s,r}
* `lem:2.19#bijection` [REVIEWED] — Phi: M_{l,r,s} -> M^L_{l,s} x M^R_{s,r} is a bijection with inverse the gluing
* `lem:2.19#gluing` [REVIEWED] — Construction of Phi^{-1}: gluing m^L and m^R along the length-s arcs
* `lem:2.19#inverse-membership` [REVIEWED] — The glued map lies in M_{l,r,s} with leftmost geodesic P
* `lem:2.8#boundary-correspondence` [REVIEWED] — Boundary pieces of m correspond to those of t under f2
* `lem:3.11#apply-2.13` [REVIEWED] — Apply Lemma 2.13 to the part of P_k from x_k to u_{T_m}: time-pair chain (3.9)
* `lem:3.11#chain-limit` [REVIEWED] — Passing m -> infinity: the time-pair chain (3.10) for all j
* `lem:3.11#m1-witness` [REVIEWED] — Choice of m_1(k) for Lemma 3.11: x_k in V(m_{0,T_m}) and x_k != u_{T_m} for all m>=m_1(k); infinitely many distinct u_{T_m}
* `lem:3.11#vertex-membership` [REVIEWED] — x_k lies in m_{0,n} iff x_k belongs to V(m_{0,n})
* `lem:4.2#P-plus-k` [REVIEWED] — P_k is an infinite directed path in (m_{eta_k,infinity},E_{eta_k,infinity})
* `lem:4.2#leftmost-in-submap` [REVIEWED] — Conclusion of Lemma 4.2: P_{-k} (resp. P_k) is the leftmost infinite directed geodesic of the tau_k- (resp. eta_k-) shifted map
* `lem:4.3#cross-edges` [REVIEWED] — Edges of E_{0,infinity} crossing dR t_{0,tau_k} are black with one half edge in m_{0,tau_k} and one in m_{tau_k,infinity}
* `lem:4.3#map-decomposition` [REVIEWED] — Gluing identities (4.5): M^{-k,L}=M^L_{tau_k}, M^{-k,R}=M^R_{tau_k} union m_{0,tau_k}, M^{k,L}=M^L_{eta_k} union m_{0,eta_k}, M^{k,R}=M^R_{eta_k}, with matching tree and orientation parts
* `lem:4.6#identify-finite-maps` [REVIEWED] — The restrictions of the infinite geodesic maps to m_{0,T_{k_m}} are the finite directed left/right geodesic maps of Definition 2.15 cut by P_0(u_0,u_{T_{k_m}})
* `lem:4.7#iid-excursions` [REVIEWED] — Reduction to the Hewitt-Savage 0-1 law for the i.i.d. excursions X_j (4.23)
* `lem:4.7#sdp-additivity` [REVIEWED] — SDP additivity (4.22) and containment of geodesics from u_{T_{k_m}} to u_{T_{k_{m+1}}} in m_{T_{k_m},infinity}
* `lem:5.1#case-1` [REVIEWED] — Lemma 5.1, case (1) of the first step
* `lem:5.1#case-3` [REVIEWED] — Lemma 5.1, case (3) of the first step
* `lem:5.1#case-4` [REVIEWED] — Lemma 5.1, case (4) of the first step
* `lem:5.1#distance-identity` [REVIEWED] — Distance form of the geodesic choice: P_0 uses e or not (cases (3),(4))
* `lem:5.1#shifted-busemann` [REVIEWED] — Busemann function X^1 of the shifted map and its law (stationarity)
* `lem:5.2#same-law-identity` [REVIEWED] — Recursion for the law of (-X(-1),X(1)) from Lemma 5.1 (5.12)-(5.13)
* `lem:5.3#special-times` [REVIEWED] — Infinitely many special simultaneous running minimum times T_n (5.35)
* `lem:7.3#bad-cell-counting` [REVIEWED] — Bad-cell counting: #cells <= K(r^2+2)<=3K r^2 with tau_k,K as in GHS20 Lemma 2.3
* `lem:7.3#cond3-reduction` [REVIEWED] — Condition (3): reduction of the hypothesis (7.12) to {T_r>=i2-i1} for B(i1+.)-B(i1), with cells j>=1
* `lem:7.3#ghs20-reading` [REVIEWED] — Reading of [GHS20, Lemma 2.2] for E^n(C0): constants, window [0,n], two couplings, item (iv) dropped
* `prop:2.7#f3f2f1` [REVIEWED] — f3 f2 f1 = identity on walks
* `prop:2.7#image-is-mullin` [REVIEWED] — f2 f1 of a walk is an intrinsic Mullin map of the same size
* `prop:2.7#surjectivity` [REVIEWED] — f2 f1 f3 = identity up to isomorphism on intrinsic Mullin maps
* `prop:3.5#ballot-formula` [REVIEWED] — Ballot/reflection count: P[simple random walk of k steps stays >= 0] = C(k,floor(k/2)) 2^{-k}
* `prop:3.5#dw15-bound` [REVIEWED] — Cone-survival lower bound P[min L = min R = 0 on [0,n]] >= c/n via [DW15] (footnote 4)
* `prop:4.4#exhaustion-s` [REVIEWED] — Exhaustion s to infinity: (M^L_s,E^L_s) and (M^R_s,E^R_s) increase to the full left and right geodesic maps, so independence passes to the limit
* `prop:4.4#limit-m` [REVIEWED] — Passage m to infinity: E[X^L X^R]=E[X^L]E[X^R] (4.31)
* `prop:4.4#submap-determined` [REVIEWED] — On E_m, (M^L_s,E^L_s) and (M^R_s,E^R_s) are directed submaps of the restrictions to m_{0,T_{k_m}} and are determined by them
* `prop:7.1#ghs20-transfer` [REVIEWED] — Reading of [GHS20, Lemma 3.4] in the one-sided setting (footnote 7)
* `prop:7.2#1-consecutive` [REVIEWED] — Step (1): consecutive elements k1<k2 of VL are joined by a directed edge of t*_{0,n} ((7.18) and (7.6))
* `prop:7.2#coupling-glue` [REVIEWED] — Joint coupling of Z|[0,n], Z~|[0,n], B|[0,n] with continuous B on [0,n] and independent coordinates
* `prop:7.2#step2-dm-to-ms` [REVIEWED] — Step (2): bound SDP_{MS~_{0,n}} above in terms of SDP_{t*_{0,n}} (first upper bound in (7.8))
* `prop:7.2#step3-g-to-dm` [REVIEWED] — Step (3): bound SDP_{t*_{0,n}} above in terms of SDP_{G_{0,n}} (second lower bound in (7.8)); (7.19)
* `sec4#boundary-arcs-directed` [REVIEWED] — The left boundary arc dL t_{0,infinity} and the right boundary arc of m_{0,infinity} (half edges excluded) are infinite directed paths from x_0 in E_{0,infinity}
* `thm:1.10#dyck-conditioning` [REVIEWED] — Conditioned on both L~|[0,2n], R~|[0,2n] being Dyck paths, (MS~_{0,2n},E~) has the law of the directed uniform meandric system of size n
* `thm:1.12#lower-bound` [REVIEWED] — Lower bound in (1.12): P[max_{1<=i<=j<=n}SDP_{G_{0,n}}(i,j)<=n^{1/3}(log n)^{-5}]=O_n(n^{-p})
* `thm:1.5#measurable-version` [REVIEWED] — Measurable version omega -> X(omega) of the Busemann function (AUTO-8)
* `thm:1.5#splitting` [REVIEWED] — Relation (1.5): splitting directed paths at the cut vertex gives (3.7), (3.8) and the subtraction
* `thm:1.6#joint-gluing` [REVIEWED] — Joint convergence of the two halves and gluing on R
* `thm:1.6#negative-half` [REVIEWED] — Heavy-tailed FCLT for the reversed increments on k <= 0
* `thm:1.6#positive-half` [REVIEWED] — Heavy-tailed FCLT for the increments on k >= 1
* `thm:1.7.1#cut-independence` [REVIEWED] — For every k in Z, (M^{k,L},E^{k,L}) and (M^{k,R},E^{k,R}) are independent
* `thm:1.7.2#increment-determined` [REVIEWED] — X(k)-X(k-1) is a k-independent function of (M^{k,L},E^{k,L}) for k<=0 and of (M^{k-1,R},E^{k-1,R}) for k>0, given P_k, P_{k-1} read from the map
* `thm:1.7.3#edges-oriented` [REVIEWED] — Each directed edge e_j (from u_{k,j-1} to u_{k,j}) lies in E_{0,infinity}
* `thm:1.8#branch-selection` [REVIEWED] — Leading term of F-1 and G-1 near 0 with constants w_F,w_G (5.48)-(5.49)
* `thm:1.8#real-x-transfer` [REVIEWED] — From tails along integers R to real x (1.8) and (1.9)
* `thm:2.2#construction` [REVIEWED] — Theorem 2.2 (1),(2),(4): the black edges, map M and tree T from t_2n
* `thm:2.2#root-edge` [REVIEWED] — Theorem 2.2 (3): root dart (local erratum AUTO-2)
* `thm:6.1#concentration-lemma` [REVIEWED] — Concentration of maximal partial sums of i.i.d. variables bounded above with x^{-3/2} left tail
* `thm:6.1#doob-optimise` [REVIEWED] — Doob maximal inequality for exp(theta S_j) and choice theta ~ (x/m)^2
* `thm:6.1#mgf-bound` [REVIEWED] — Exponential-moment bound E exp(theta D) <= exp(K' theta^{3/2}) for theta in (0,1]
* `thm:6.1#submap-monotone` [REVIEWED] — SDP_{m_{0,n}}(u_i,u_j) <= SDP_{m_{i,j}}(u_i,u_j) (m_{i,j} submaps of m_{0,n})
* `thm:6.4#case-split` [REVIEWED] — Case split on the first exit dart: Case A (e in E_{n,inf}) versus Case B (black e with a<=n<b)
* `thm:6.4#coalescence-time` [REVIEWED] — Choice of m(n) with all x_j, x^n_j in m_{0,T_{m(n)}} and T_{m(n)} >= n
* `thm:6.4#regularity-zero` [REVIEWED] — 0 is regular for (-infinity,0) for the strictly stable mean-zero spectrally positive 3/2-stable Levy process
* `thm:6.4#shifted-cut-vertex` [REVIEWED] — u_{T_{m(n)}} is a boundary cut vertex of both m_{0,inf} and m_{n,inf}
* `thm:6.4#tightness-of-X` [REVIEWED] — Tightness of sup_{abs(j)<=a sqrt n} abs(X(j))/n^{1/3} for each fixed a>0
<!-- END PROOF DEPGRAPH GENERATED -->
