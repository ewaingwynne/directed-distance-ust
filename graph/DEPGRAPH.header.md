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
