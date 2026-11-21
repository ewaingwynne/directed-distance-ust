# Records added by the global root-closure review (reviewer-global/sonnet)

Records here are PROPOSED until a fresh global verifier reviews them.

## Nodes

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

