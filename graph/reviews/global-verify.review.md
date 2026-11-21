# Global verification of the leftmost-geodesic modelling fix

REVIEWER: verifier-global/sonnet
DATE: 2026-11-21

## 0. Header

Scope: merged `DEPGRAPH.md` / `DEPGRAPH_COVERAGE.md` after the 14 fixes F1-F14 of `graph/reviews/global.review.md` were applied. Read-only: `proof_depgraph.py --json` (closures), an independent DEPS+ROUTES closure/consumer script over `DEPGRAPH.md`, the statement of `DirectedUST/Frozen/Geodesic/LeftmostGeodesic.lean` (docstring and declaration only), `source/paper.txt` L1219-L1290 (Lemmas 2.11, 2.12), L1436-L1475 (Defs 2.14, 2.15), L1596-L1642, L2125-L2273 (Def 3.7, Cors 3.8-3.10, Lemma 3.11), L2540-L2575, L2640-L2665, L2925-L2965, L3706-L3720, L4575-L4586, `ERRATA.md` AUTO-5, `graph/EXTRACTION_SPEC.md`, `graph/REVIEWER_BRIEF.md`. No Lean run, nothing but this file written.

Mechanical: every field edit of F2, F3, F5-F10, F12-F14 equals the fix block in the review (field-by-field and edge-by-edge diff); F1 equals `graph/packets/global.md`; F4 and F11 are in `DEPGRAPH_COVERAGE.md` as written. Only wording/locator issues remain, none changes a closure.

Tally.
- Roots re-verdicted (the 9 failures): 9 PASS, 0 FAIL.
- New record `def:2.14#leftmost-general`: content PASS; 1 minor NOTE/hypothesis-wording defect (V1).
- Applied fixes F2-F14: 11 OK, 2 FAIL (F3: blank-line locators, V3; F11: disposition omits lem:2.12, V6).
- Further findings: 4 (V2, V4, V5, V7), none topology-affecting for any root (the closure already contains every node involved).
- Fixes proposed: V1-V7.

## 1. Root re-verdicts

Scope of the anchor (confirmed): `DirectedUST.leftmostGeodesic (xs : List Step) : Option (List MDart) := leftmostBoundaryArcWith (MullinVertex.dist xs) xs`, "the leftmost directed geodesic from x1 to x2 of the directed Mullin map of xs". It is the Mullin x1->x2 instance only.

Graph-wide consumers of `def:leftmostGeodesic` (DEPS+ROUTES): `def:geodesicCutMaps`, `lem:2.19`, and the lem:2.19 family `#trivial-case`, `#nontrivial-setup`, `#Phi-well-defined`, `#Phi-image-in-product`, `#inverse-membership`, `#bijection`. All are about the Boltzmann/encoding-walk Mullin map from the apex x1 to the apex x2: IN SCOPE. Outside that family, the only consumers of its consumers are `lem:4.6` (consumes `lem:2.19`) and `lem:4.6#identify-finite-maps` (consumes `def:geodesicCutMaps`); both are the cut of the finite map m_{0,T_{k_m}} along P_0(u_0,u_{T_{k_m}}), where u_0 = x_0 is the apex of C^1 and u_T the apex of C^2 of the Mullin map of Z|[0,T]: IN SCOPE (x1->x2). The nodes that state a leftmost geodesic between non-apex vertices, `cor:3.8#geodesics-nested` and `cor:3.9#leftmost-identification`, now have no edge to `def:leftmostGeodesic`; they consume the new `def:2.14#leftmost-general`, whose only consumers are exactly these two.

Consumers of `def:2.14` (generic geodesic, no leftmost claim): def:3.7, def:2.15 (+#left-right-sets), lem:2.16 (+#TL-connected), def:2.19.sets, cor:3.9#visits-once, lem:4.7#sdp-additivity, and the new node. All fine. Other nodes whose statements mention a leftmost geodesic (def:3.7*, cor:3.8, cor:3.9, def:4.1*, lem:4.2*, lem:4.6#P0-prefix and #conditional-law-given-Fm, lem:5.1#shifted-busemann, thm:6.4#shifted-busemann, prop:4.4#sub-maps) are about the leftmost INFINITE geodesic (def:3.7) or reach the finite one only through cor:3.9; none has an edge to `def:leftmostGeodesic`. `def:2.14*` is not a frozen anchor for the general case, so no instance-scoped consumption remains.

Closure check (independent script, agrees with `--json`): `def:leftmostGeodesic` lies in the closure of lem:2.19, thm:1.6, 1.7.1, 1.8, 1.10, 1.12, 6.1, 6.2, 6.4, exclusively through `lem:2.19` <- `lem:4.6` (in scope as above); it is not in the closure of thm:1.7.2. `def:2.14#leftmost-general` lies in the closure of exactly the nine former failures.

PASS thm:1.6
PASS thm:1.7.1
PASS thm:1.7.2
PASS thm:1.8
PASS thm:1.10
PASS thm:1.12
PASS thm:6.1
PASS thm:6.2
PASS thm:6.4

(The list of nine matches section 1 of the review. The twelve roots that passed were not re-reviewed; none has `def:2.14#leftmost-general` in its closure and the only touched closure node of lem:2.19 is unchanged. Notes V2-V5 below refine nodes in these closures; none changes which nodes a root reaches, because all referenced nodes, e.g. `def:fui-mullin-map`, `def:fui-mullin-map#V-exhaustion`, are already in each closure through `sec3#m1-witness` or `cor:3.8`.)

## 2. New record

`def:2.14#leftmost-general`. Source re-read: L1449-L1460 (Def 2.14 as printed), L2176-L2183 (use in Cor 3.8), L2185-L2193 and L2201-L2202 (Cor 3.9).

- Statement fields: PASS. Hypotheses reproduce the printed second sentence (M planar map with boundary, x, x' on dM, union not empty or a single vertex), and the x = x' case of the first sentence; conclusion is "U is a directed planar map with boundary; the leftmost geodesic is its clockwise boundary arc from x to x'". No proof ingredient is added to the hypotheses; quantifiers (all such (M,E,x,x')) are correct; no constant.
- Locators: STATEMENT_SOURCE L1454-L1460 is exactly the second sentence; EDGE to `def:2.14` at L1450-L1454 (the union is taken over the geodesics of the first sentence) is acceptable, L1454-L1456 would be exact (cosmetic).
- Kind/placement: a `definition`; the anchor is Mullin-scoped and `def:leftmostGeodesic` still points to `def:2.14#boundary-arc-directed`; the new node introduces no frozen field (all `-`), correct.
- DEPS: `def:2.14`, `def:planar-map-boundary` is the same shape as `def:3.7`; sufficient for a definition node.
- Consumers: only `cor:3.8#geodesics-nested` and `cor:3.9#leftmost-identification`, edge locators checked (L2176-L2181 contains L2177-L2180; the Cor 3.9 locators are wrong, see F3).
- Defect (minor, V1): the NOTE says the printed claims include "its clockwise arc is a directed geodesic". That is NOT printed in Def 2.14 (it only names the arc the "leftmost directed geodesic"); it is implicit and needed by Cor 3.8 (an infinite directed geodesic is built from the P_{k,m}). The SOURCE_GAP must say "implicit, not printed". The NOTE also omits that the x = x' reading (single point) is not literal for the leftmost geodesic (it is forced by Cor 3.9 when x_k = u_{T_m}, Lemma 2.19 for the anchor), and that Def 2.14's hypothesis x, x' on dM is not discharged by the source at the two applications (see V2, V3).

## 3. Applied fixes

OK F2 (cor:3.8#geodesics-nested: no edge to the anchor; edge to the general node, L2176-L2181 contains the definition of P_{k,m} (L2177-L2178) and the uniqueness sentence (L2179); remaining edges unchanged and correct; premise discharge of dM-membership is V2)
FAIL F3: cor:3.9#leftmost-identification: anchor edge removed and general-node edge added correctly, but all four edges, STATEMENT_SOURCE and PROOF_SOURCE cite L2203-L2203, which is a blank line; the use site is L2201-L2202 ("The second claim then follows from the uniqueness of leftmost infinite directed geodesics"), the claim is L2189-L2193 (Fix V3)
OK F4 (inv:definition:2.14 lists def:2.14, def:2.14#leftmost-general, def:leftmostGeodesic, def:2.14#boundary-arc-directed; reason accurate)
OK F5 (lem:4.7#shift-recursion: edge to lem:3.4#shift-invariance at L2938-L2940 is the sentence "by Definition 3.3, (4.3) and (4.6), we have (4.21)"; the content, T_{k_{m+1}} = T_{k_m}+T(Z_m) via the shifted walk, is right)
OK F6 (lem:2.18#l0-identification: SOURCE_HYPOTHESES now l = 0, r in Z>=0; Z, tau, E_{0,r} as in def:2.18.tau-E, no proof ingredient; SOURCE_GAP tag retained; locators L1633-L1635 are the sentence "that m is of size n is equivalent to tau = n+1 ... comparing to Definition 2.17")
OK F7 (prop:3.5#ballot-formula: NOTE carries SOURCE_GAP; the closed form is correct; AUTO-5 lines L53-L55 of ERRATA.md confirmed)
OK F8 (lem:4.2#leftmost-in-submap: eq:4.3 edge added; correct; the strong-Markov edge cites L2559-L2560 and the NOTE says the source states it at L2562-L2564, acceptable because the gap text is carried)
OK F9 (def:4.1#Pj-determined-by-map: eq:4.3 edge added at L2652-L2656, the sentence "from Lemma 4.3 ... P_k and P_{k-1} are determined by (M^{k,L}...)"; the SOURCE_CONCLUSION strengthening to all P_j, j<=k, is the bridge the source leaves open and is correctly tagged SOURCE_GAP; see Q2 of the review)
OK F10 (prop:7.2#apply-lemma-7.3: def:GoodEvent edge now L4579-L4582, where Lemma 7.3 and the choice C0 are printed)
FAIL F11: inv:L1219:cw-convention: REASON says the convention is used in the statements of lem:2.11 and lem:2.12 and that "both carry an edge" to def:planar-map-boundary, but DISPOSITION lists only lem:2.11 (Fix V6)
OK F12 (lem:2.11: edge to def:planar-map-boundary at L1219-L1225 = convention sentence plus statement; the other edges unchanged and correct, first-crossing L1238-L1245)
OK F13 (lem:2.12: edge to def:planar-map-boundary at L1249-L1256 = the statement that uses clockwise/counterclockwise; the other edges unchanged and correct)
OK F14 (thm:6.1#cut-probability: edges to def:simultaneousRunningMinTimes and def:walkLaw at L3712-L3716, where "k in S" and P[k in S] >= c/k from (3.4) are written; the two ROUTES unchanged; AND/OR structure kept)

## 4. Fixes

### V1 def:2.14#leftmost-general

```
SOURCE_HYPOTHESES: (M,E) a directed map that is a planar map with boundary (possibly infinite, as m_{0,inf} in Cor 3.8); x, x' vertices of M lying on dM (not necessarily distinct); the union U of all directed geodesics of (M,E) from x to x' is neither empty nor a single vertex, or x = x' (the geodesic degenerates into a single point)
NOTE: SOURCE_GAP: scope of the frozen anchor. The anchor def:leftmostGeodesic (and its step def:2.14#boundary-arc-directed, S2-P1) is the Mullin-map instance x = x1, x' = x2 of the directed Mullin map of an encoding walk; that is all the Lean file carries and all S2 verified. Cors 3.8 and 3.9 use the leftmost geodesic from x_k (not an apex) to u_{T_m}, in the infinite map m_{0,inf} and in the finite map m_{0,T_m}. For those pairs the printed claim "the union of geodesics is a directed planar map with boundary" is asserted without argument, and the clockwise boundary arc being a directed path of minimal length (a directed geodesic) is not printed at all: Def 2.14 only names the arc "the leftmost directed geodesic" and Cor 3.8 needs it to be one (to build the infinite geodesic from the P_{k,m}). Neither is covered by the anchor. The reading "leftmost geodesic from x to x is the single point" is not literal for the leftmost geodesic; it is forced by Cor 3.9 when x_k = u_{T_m} (as by Lemma 2.19 for the anchor). The hypothesis x, x' on dM is not stated by the source at the applications; it is discharged at cor:3.8#geodesics-nested and cor:3.9#leftmost-identification. This node carries the general printed definition (second half of Definition 2.14, L1454-L1460) so that those two nodes no longer consume the instance-scoped anchor. The anchor stays the dependency of the x1->x2 uses (lem:2.19 family, def:geodesicCutMaps).
```

### V2 cor:3.8#geodesics-nested

```
DEPS: sec3#branch-through-cut, prop:3.5#cut-vertices, sec3#m1-witness, lem:3.2, def:2.14#leftmost-general, def:2.14, def:fui-mullin-map
EDGE: sec3#branch-through-cut | source/paper.txt#cor:3.8#proof@L2172-L2176 | existence of finite directed paths from x_k to u_{T_m}, so P_{k,m} is defined
EDGE: lem:3.2 | source/paper.txt#cor:3.8#proof@L2178-L2179 | every path from x_k to u_{T_{m'}} passes through u_{T_m}
EDGE: def:2.14 | source/paper.txt#cor:3.8#proof@L2176-L2181 | directed geodesic
EDGE: prop:3.5#cut-vertices | source/paper.txt#cor:3.8#proof@L2162-L2164 | lambda_{T_m} critical, the premise of Lemma 3.2; u_{T_m} is a boundary cut vertex, hence lies on dm_{0,inf}
EDGE: sec3#m1-witness | source/paper.txt#cor:3.8#proof@L2164-L2167 | the range m>=m_1(k)
EDGE: def:2.14#leftmost-general | source/paper.txt#cor:3.8#proof@L2176-L2181 | P_{k,m} is the leftmost directed geodesic from the boundary vertex x_k (not an apex) to u_{T_m} (Def 2.14, general form) and is unique
EDGE: def:fui-mullin-map | source/paper.txt#cor:3.8#proof@L2176-L2178 | (m_{0,inf},E_{0,inf}) is an infinite directed planar map with boundary and x_k, a vertex of a half edge (or x_{-j} on the left boundary arc), lies on its boundary: the premises of the general Definition 2.14 (the source does not state them)
NOTE: SOURCE_GAP: S3-P4 (restriction of the leftmost geodesic to the part before a cut vertex is the leftmost geodesic of that part: stated as 'from the uniqueness of leftmost directed geodesics' without proof; follows from geodesics being concatenations at the cut vertex). Scope: the leftmost geodesic from the boundary vertex x_k to the boundary vertex u_{T_m} of the infinite map m_{0,inf} is outside the instance (x1 -> x2 of a finite Mullin map) of the anchor def:leftmostGeodesic and of def:2.14#boundary-arc-directed (S2-P1); it is modelled by def:2.14#leftmost-general, whose planar-map-with-boundary claim and directedness of the arc are unargued in the source. The source also does not state that x_k and u_{T_m} lie on dm_{0,inf}.
```

### V3 cor:3.9#leftmost-identification

```
STATEMENT_SOURCE: source/paper.txt#cor:3.9@L2189-L2193
PROOF_SOURCE: source/paper.txt#cor:3.9#proof@L2201-L2202
DEPS: cor:3.9#containment, def:2.14#leftmost-general, def:3.7#leftmost-well-defined, cor:3.8#geodesics-nested, def:fui-mullin-map#V-exhaustion
EDGE: cor:3.9#containment | source/paper.txt#cor:3.9#proof@L2201-L2202 | both parts lie in the sub-maps
EDGE: def:3.7#leftmost-well-defined | source/paper.txt#cor:3.9#proof@L2201-L2202 | uniqueness of the leftmost infinite directed geodesic in the shifted map
EDGE: cor:3.8#geodesics-nested | source/paper.txt#cor:3.9#proof@L2201-L2202 | P_k(x_k,u_T) equals P_{k,m} as defined in Cor 3.8
EDGE: def:2.14#leftmost-general | source/paper.txt#cor:3.9#proof@L2201-L2202 | uniqueness of the leftmost directed geodesic in the finite map from x_k (not an apex) to u_{T_m}
EDGE: def:fui-mullin-map#V-exhaustion | source/paper.txt#cor:3.9#proof@L2201-L2202 | x_k a vertex of m_{0,T_m} lies in V(m_{0,T_m}) (Lemma 3.11 proof, L2234-L2237), a subset of the boundary: the premise x, x' on dM of the general Definition 2.14, not stated at this application
NOTE: SOURCE_GAP: S3-P4 (the leftmost property of the whole restricts to the part: stated 'from the uniqueness'), and S3-P3 (E_{0,inf} restricted to vertices of m_{T,inf} equals E_{T,inf} at cut times: no crossing black darts, red arc empty). The source does not state that x_k and u_{T_m} lie on the boundary of the finite map m_{0,T_m}, which Definition 2.14 requires.
```

### V4 def:3.7#leftmost-well-defined

The edge to the Mullin-scoped step `def:2.14#boundary-arc-directed` is an analogy for an infinite map with arbitrary x; point it at the general node instead (same SOURCE_GAP stays). The closure of every root that contained the step through this node still contains it through `def:leftmostGeodesic`, except thm:1.7.2, which no longer reaches the x1->x2 step.

```
DEPS: def:3.7, def:2.14#leftmost-general
EDGE: def:3.7 | source/paper.txt#def:3.7@L2147-L2153 | the object being asserted well defined
EDGE: def:2.14#leftmost-general | source/paper.txt#def:3.7@L2147-L2153 | infinite analogue of the general finite statement (the union of geodesics is a directed planar map with boundary and its boundary arc from x is the leftmost geodesic); not the Mullin x1->x2 instance
```

### V5 def:2.14

```
NOTE: First half of Definition 2.14 (directed geodesic). The leftmost geodesic is def:2.14#leftmost-general (general pair of boundary vertices, used by Cors 3.8/3.9) and its Mullin x1->x2 instance, the frozen anchor def:leftmostGeodesic (used by Def 2.15 and Lemma 2.19). L1465-1468: a geodesic never visits a point twice (minimality), not a node.
```

### V6 inv:L1219:cw-convention

```
DISPOSITION: NODE def:planar-map-boundary, lem:2.11, lem:2.12
```

### V7 def:2.14#boundary-arc-directed

```
NOTE: SOURCE_GAP: S2-P1 (the paper does not prove that the clockwise boundary arc of U is a directed path; true numerically for n<=9 and equal to the greedy leftmost path). Scoped to Mullin maps (x1 -> x2) because that is all S2 verified and all the Lean anchor carries. The general pair of boundary vertices used by Cors 3.8/3.9 is recorded separately in def:2.14#leftmost-general.
```

## 5. Unresolved questions

Q1. The graph now carries, as one unargued source claim (SOURCE_GAP in `def:2.14#leftmost-general`), that for an arbitrary pair of boundary vertices of m_{0,inf} / m_{0,T_m} the union of directed geodesics is a directed planar map with boundary whose clockwise arc is a directed geodesic. Corollaries 3.8-3.10 and everything downstream (Theorems 1.5-1.8, 6.x, 1.10, 1.12) rest on it, while the frozen anchor and S2 cover only x1 -> x2. Does the author want a second frozen anchor for the general statement, or an unfrozen proof from the anchor (this is the review's Q1, unchanged)?

Q2. Cor 3.8/3.9 in the infinite map: is "planar map with boundary" in Definition 2.14 meant to include the infinite map m_{0,inf} (with x_k a half-edge vertex)? The graph assumes yes (V1, V2); the source applies Def 2.14 there without comment.
