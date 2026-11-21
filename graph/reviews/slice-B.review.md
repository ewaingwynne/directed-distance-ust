# Slice B topology review

REVIEWER: reviewer-B/sonnet
SLICE: B (`source/paper.txt:L1216-L1961`; records with `EXTRACTOR: extractor-B/sonnet`)
DATE: 2026-11-21

## 0. Header

Scope: all 58 node records and all 63 coverage records of slice B in the merged `DEPGRAPH.md` / `DEPGRAPH_COVERAGE.md`
(a script diff shows the merged node blocks are textually identical to `graph/packets/slice-B.md`; the merge-time drop of
`def:fui-mullin-map -> def:FutureVertex` is in effect and correct, see Q-A below).

Spans re-read: `source/paper.txt` L1216-L1961 in full, line by line (all locators below were re-numbered against the
transcript); L792-L855 not re-read (Def 2.1 is slice A); `ERRATA.md` (R1, AUTO-1, AUTO-3, AUTO-4, AUTO-12, E1);
`review/source-audit/S2.md` in full (statement records, step verification, P1-P6, Q1-Q7, T1-T5, F1-F2);
`graph/EXTRACTION_SPEC.md`, `graph/anchor-table.md`, `graph/anchors.json`, `graph/inventory.json`; the slice-A context
nodes `def:orientation`, `def:MMap.IsMullin`, `def:mullinMap`, `def:mullin-map-boundaries`, `def:mullin-terminology`,
`def:contour-exploration`, `lem:2.3`, `lem:2.8`, `prop:2.7`, `claim:mullin-prop-1..3`, `def:xVertex`, `def:FutureVertex`;
and only the statement parts of the frozen files `Anchors/Lemma_2_18`, `Anchors/Lemma_2_18_Restricted`,
`Anchors/Lemma_2_19`, `Geodesic/LeftmostGeodesic`, `Geodesic/GeodesicCutMaps`, `Boltzmann/BoltzC`,
`Boltzmann/BoltzmannLaw` plus the one-line definitions of the helper declarations they cite (`IsA`, `boltzWeight`,
`EEvent`, `tauOf`, `leftGeodesicMap`, `rightGeodesicMap`, `leftRestrictedOrient`, `rightRestrictedOrient`,
`geodesicArrows`). No proof body, `Internal/`, `Infrastructure/`, `review/plans/`, `tools/ref/`, status or axiom file
was read; no Lean was run; only this report was written.

Mechanical checks done by script on the merged graph: the 7 frozen anchors of slice B match `anchors.json` (path, decl,
anchor id, ABI hash, contract id/version); every DEPS entry of slice B has exactly one EDGE and vice versa; every DEPS
target exists; the whole 466-node graph has no cycle; every slice-B node reaches a root; EDGE locator ranges were
compared with the consumer's STATEMENT_SOURCE/PROOF_SOURCE (8 out-of-range cases, folded into the fixes below); every
inventory item of slice B (43) has a coverage record, plus 20 added items.

Tally: nodes 58 = 21 PASS + 37 FAIL; coverage items 63 = 55 PASS + 8 FAIL, plus 3 new coverage items; 50 fixes (F1-F50;
F10, F18, F48-F50 are brand-new records). Most FAILs are small (a missing direct DEPS entry, a locator shifted by 3-7
lines); the substantive ones are F8-F12 (Def 2.14/2.15 modelling), F16-F18 and F19 (E1 roots), F21-F27 and F29-F30
(Lemma 2.19), F31-F33, F38.

### Rulings on the extractor's uncertainty list

1. (lem:2.18 / lem:2.18.restricted share one printed statement.) Accepted: no node for the printed false claim. But the
   shared step `lem:2.18#conditioning-identity` serves two roots with different conclusions (l=0 free law; all l restricted
   law) and silently proves (2.22). Split into the all-(l,r) restricted computation and a separate l=0 identification
   step (F17, F18, F16).
2. (c-finite has no incoming edge from `def:boltzC`/`def:boltzmannLaw`.) Accepted. The finiteness of C is a conditional
   premise of `def:boltzmannLaw`; it is a consumer-side obligation. Consumers inside slice B: `lem:2.18` (supplied by
   `lem:2.18#c-finite`), `lem:2.19#product-formula` (currently routed through the whole root `lem:2.18`, which wrongly drags
   in `E-positive` and the E1 conditioning computation; replace by `lem:2.18#c-finite`, F29). `lem:2.18.restricted` does not use
   the normalization (it conditions on E and compares with restricted weights), so no premise there. Cross-slice: the
   consumers `lem:4.5` and `lem:4.5#mullin-restriction` (slice D) also use `def:boltzmannLaw` and need `lem:2.18#c-finite`
   (or must state they derive finiteness themselves); flag to the global reviewer.
3. (def:geodesicCutMaps models Def 2.15 for an arbitrary geodesic although the anchor cuts along the leftmost geodesic.)
   REJECTED as modelled. The anchor `def:geodesicCutMaps` is leftmost-only (statement read: `geodesicCutMaps xs` cuts along
   `leftmostGeodesic xs`), while `lem:2.16` (any directed geodesic) depends on it, so the graph claims `lem:2.16` for
   arbitrary P on top of a frozen object that only exists for the leftmost P. Fix: a new ordinary node `def:2.15`
   (Definition 2.15 as printed, arbitrary directed geodesic P), consumed by `lem:2.16`, its two steps and
   `def:geodesicCutMaps`; the anchor node then states the leftmost instance and the walk-based carrier (AUTO-1, AUTO-12)
   (F10, F11, F12-F14). Applications to the leftmost geodesic (Phi) discharge the premise "P is a directed geodesic" through
   `def:leftmostGeodesic -> def:2.14#boundary-arc-directed`.
4. (def:fui-mullin-map merges four inventory units.) Accepted: all four are one definition and R1 makes the FUIST relation
   definitional. One direct dependency is missing (the contour exploration eta_{0,inf}, F33).
5. (L1930-1939 claims as three SOURCE_GAP steps.) Accepted as a three-step split (union, lemmas, V-exhaustion); a split of
   the topological-lemmas step per lemma is not needed because consumers cite the lemma ids plus this step. But all four
   locators are 3-6 lines off (F34-F37), and the window rule lacks its `SOURCE_GAP:` tag (F38).
6. (def:2.19.sets as a definition node.) Accepted; two direct dependencies are missing (F20).
7. (lem:2.19 depends on lem:2.18.) Narrowed to `lem:2.18#c-finite` (see 2).
8. (KIND lemma for theorem anchors.) Accepted (template kind of the source statement).
9. (Anchor SOURCE_* for lem:2.18.) Checked against `Lemma_2_18.lean`: conclusion (i) and (ii) match the frozen statement
   exactly; the quantifier field is imprecise and the root's STATEMENT_SOURCE does not contain the line that its
   `c-finite` edge cites (F16).

### Answers to the specific questions

- Roots `lem:2.18`, `lem:2.18.restricted` (E1). Frozen statements compared with the node fields: `lem:2.18.restricted`
  PASS (positivity, conditional law = restricted Boltzmann law, 4P[E] = restricted total mass). `lem:2.18` conclusion
  matches (all l,r: 0<C<inf; l=0, all r: positivity, C=4P[E], law = Boltzmann); its DEPS must go through a dedicated l=0
  step because the printed identification "tau = n+1 iff Z|[0,n] has these properties" (L1633-1635) is asserted without
  argument and is only true for l=0 (the no-earlier-simultaneous-minimum condition is vacuous when l=0) (F16-F18). The
  printed false claim has no node, as required. The c-finite step supplies the ballot-number repair inside its
  SOURCE_CONCLUSION; that is the repair of S2-P5, not an argument of the source; it belongs in the NOTE only (F19).
- Root `lem:2.19` (AUTO-1, AUTO-12). Fields match the frozen statement (conditional independence of the encoding walks
  of the cut maps for every s, and `m^L` determines `E^L` for every w with `IsA l r w`); the quantifier on s is missing
  (F30). The leftmost-geodesic cut is used consistently inside the proof. Defects: the inverse-direction steps re-use the
  forward steps `Phi-orientation-left/right` for a glued map that is not yet known to lie in `M_{l,r,s}` (premise not
  discharged, F23, F24, F26); `bijection` ("it is clear that the mappings are inverses") has no SOURCE_GAP tag and omits
  the dependency on the cut and on leftmostness (F27); `product-formula` omits the identification of the event {|P|=s} with the
  class `M_{l,r,s}` (F29); the support translation between "#dL m = l, ..." and the walk-level `IsA` (Lemma 2.8, Prop 2.7)
  is only recorded in two E1 steps and must hang on `def:boltzC` (F15); and 7 of the 12 proof-step locators are shifted
  by 4-7 lines.
- `def:geodesicCutMaps` (leftmost cut) vs Def 2.15 / Lemma 2.16 (any geodesic): see ruling 3.
- Time-pair window rule (AUTO-4): the node states exactly the AUTO-4 rule (red c<=a<b<=d, black c<a<b<=d; E_{c,inf}: c<=a
  red, c<a black) and `lem:2.21` follows from it (E_{0,a}: b<=a; E_{a,inf}: red b>a, black b>a'>a). Defects: no `SOURCE_GAP:`
  tag although the rule is an unproved identification of darts (S2-P6, F2 of the audit) (F38); `lem:2.21` omits the direct
  dependency on `def:shifted-maps` (it speaks of E_{a,inf}) and has a wrong PROOF_SOURCE (F39).
- SOURCE_GAP steps vs S2-P1..P6: P1 -> `def:2.14#boundary-arc-directed` (present; scope must be narrowed to the Mullin
  instance that S2 verified, F9); P2 -> `point-set-I`, `exclude-inside`, `exclude-crossing` (present); P3 ->
  `lem:2.16#reduction`, `lem:2.16#TL-connected` (present); P4 -> `gluing`, `inverse-membership` (present; but `bijection`
  and `Phi-image-in-product` also need the tag/dep fixes); P5 -> `lem:2.18#c-finite` (present); P6 -> `increasing-union`,
  `topological-lemmas`, `V-exhaustion`, `window-rule` (present; the P6 tag on `def:time-pair#well-defined` is a mis-citation,
  S2 verified that step numerically and lists no P-item for it: re-tag, F5; `window-rule` lacks the tag, F38).
- Q-A (merge cycle). `def:fui-mullin-map -> def:FutureVertex` dropped: correct. `def:FutureVertex -> def:fui-mullin-map`
  and `def:xVertex -> def:fui-mullin-map, def:FutureVertex` stay; `def:fui-mullin-map#V-exhaustion -> def:xVertex` closes no
  cycle (script-checked). No other cycle in the graph.
- Cross-slice observations for the global reviewer: (i) `lem:4.2#P-plus-k` and `lem:4.2#P-minus-k` cite `lem:2.11`/`lem:2.12`
  directly; if they apply to the infinite map m_{0,inf} they must cite `def:fui-mullin-map#topological-lemmas`; (ii) see
  ruling 2 for `lem:4.5`; (iii) `def:geodesicCutMaps` and `def:2.15#left-right-sets` consumers in slice D
  (`lem:4.6#identify-finite-maps`, `def:4.1#interface-sets`) are unaffected by F10-F11.

## 1. Node verdicts

FAIL lem:2.11: PROOF_SOURCE L1231-L1247 includes L1247, the lead-in sentence of Lemma 2.12 (F1)
FAIL lem:2.11#first-crossing: direct use of the contour exploration eta missing from DEPS; source range over-long (F2)
PASS lem:2.12
PASS lem:2.12#uniqueness
PASS lem:2.12#ccw-arc-directed
FAIL def:boundary-sets: boundary arcs dL m, d-bar-L m, dR m, d-bar-R m (defined above Def 2.6) and the four arcs of t are cited through `def:MMap.IsMullin` instead of `def:mullin-map-boundaries` / `def:mullin-terminology` (F3)
FAIL def:time-pair: red/black edges of m_n and the blue edge crossed by a black edge are objects of `def:mullinMap`; no edge to it (F4)
FAIL def:time-pair#well-defined: prop:2.7 edge locator L1304-L1308 outside the node's range; S2-P6 tag is a mis-citation (F5)
PASS lem:2.13
FAIL lem:2.13#induction: its three EDGE locators (L1376-L1437) lie outside its own STATEMENT/PROOF range L1358-L1375 (F6)
PASS lem:2.13#point-set-I
PASS lem:2.13#new-vertex-case
FAIL lem:2.13#exclude-inside: the end point u_{b_k} in V-bar(m_n) and the segment P-tilde ending on dL t_n union dR t_n use `def:boundary-sets` directly (L1398-L1401); edge missing (F7)
PASS lem:2.13#exclude-crossing
PASS def:2.14
FAIL def:leftmostGeodesic: the source reading of the degenerate case (union is a single vertex, x = x') is not recorded although Lemma 2.19 (L1658-L1661, L1674-L1676) relies on "P degenerates into a single point" (F8)
FAIL def:2.14#boundary-arc-directed: quantified over arbitrary directed planar maps with boundary, but S2-P1 verified (and the anchor uses) only the directed Mullin map instance x1 -> x2; an unscoped SOURCE_GAP claims more than the paper uses and more than is known (F9)
FAIL def:geodesicCutMaps: leftmost-only anchor modelled as the arbitrary-geodesic Def 2.15; carrier (encoding walk, AUTO-1) not stated (F11; new node F10)
PASS def:2.15#left-right-sets
FAIL lem:2.16: statement is for any directed geodesic but depends on the leftmost-only anchor (F12)
FAIL lem:2.16#reduction: "Since T is an ST of m" (L1549-L1550) is a direct use of `def:MMap.IsMullin`; depends on the leftmost-only anchor (F13)
FAIL lem:2.16#TL-connected: uses ST property of T (branch of T from x2), P simple (geodesic), M^R minus P; depends on the leftmost-only anchor (F14)
FAIL def:boltzC: the frozen anchor sums over encoding walks with the walk-level support `IsA`; the translation from boundary counts is Lemma 2.8 + Prop 2.7 and is not on the definition (F15)
PASS def:boltzmannLaw
PASS def:2.18.tau-E
FAIL lem:2.18: depends on the combined conditioning step; STATEMENT_SOURCE does not contain the L1594 line cited by its c-finite edge; quantifiers imprecise (F16)
PASS lem:2.18.restricted
PASS lem:2.18#E-positive
FAIL lem:2.18#conditioning-identity: one step serving two roots with different conclusions; (2.22) not in its conclusion; `def:boltzC` not in DEPS (F17; new step F18)
FAIL lem:2.18#c-finite: SOURCE_CONCLUSION supplies the ballot-bound repair as if it were the source's argument (F19)
FAIL def:2.19.sets: (4) of M^L_{l,s} and (4) of M^R_{s,r} use "directed geodesic" (`def:2.14`); #dL, #dR are `def:mullin-map-boundaries` objects; both missing (F20)
PASS lem:2.19#trivial-case
FAIL lem:2.19#nontrivial-setup: def:orientation edge locator L1643-L1650 outside range; "|P|=s" is the length of `def:leftmostGeodesic` = SDP (`def:sdpE`), missing (F21)
FAIL lem:2.19#Phi-well-defined: range L1706-L1722 stops before "By Lemma 2.16, m^L and m^R are Mullin maps" (L1724-L1725); lem:2.16/Mullin-ness edges mis-located (F22)
FAIL lem:2.19#Phi-orientation-left: range and edge locators shifted (actual L1729-L1738); `def:geodesicCutMaps` (E^L is the restriction, L1731) missing; hypotheses must be generalized because the inverse step reuses the argument (F23)
FAIL lem:2.19#Phi-orientation-right: range and edge locators shifted (actual L1740-L1753); `def:geodesicCutMaps` missing; same generalization (F24)
FAIL lem:2.19#Phi-image-in-product: range L1744-L1747 wrong (actual L1755-L1756); missing `def:geodesicCutMaps`, `def:2.14`, `def:sdpE` (F25)
PASS lem:2.19#gluing
FAIL lem:2.19#inverse-orientation: "verbatim argument as in (Left)/(Right)" is edge-modelled as a use of the forward nodes `Phi-orientation-left/right`, whose hypothesis m in M_{l,r,s} is not available for the glued map (premise not discharged); locators shifted by 4-5 lines (F26)
PASS lem:2.19#inverse-membership
FAIL lem:2.19#bijection: "it is clear that the mappings are inverses" is an asserted inverse claim: no SOURCE_GAP tag; the cut of the glued map along its leftmost geodesic (`def:geodesicCutMaps`, `def:leftmostGeodesic`) is missing (F27)
FAIL lem:2.19#size-identity: "the s edges of P occur in both m^L and m^R, all other edges and half edges in exactly one" is a direct use of `def:geodesicCutMaps` (L1804-L1807) (F28)
FAIL lem:2.19#product-formula: depends on whole root `lem:2.18` instead of `lem:2.18#c-finite`; the event {|P|=s} = M_{l,r,s} (`lem:2.19#nontrivial-setup`) missing (F29)
FAIL lem:2.19: quantifier on s missing; edge locators for `def:geodesicCutMaps` and the two orientation edges shifted (F30)
FAIL eq:2.27#almost-sure: DEPS `-` although the statement is about the one-sided simple random walk (`def:walkLaw`, `def:Step`) (F31)
PASS eq:2.27
PASS def:fui-mullin-triangulation
FAIL def:fui-mullin-triangulation#properties: properties (1)-(3) of t_{0,inf} are the infinite analogues of `claim:mullin-prop-1/-2/-3`; no edges to them (F32)
PASS lem:2.20
PASS lem:2.20#boundary-count
FAIL def:fui-mullin-map: the contour exploration eta_{0,inf} (L1905-L1909) is a direct use of `def:contour-exploration`; missing (F33)
PASS def:shifted-maps
FAIL def:fui-mullin-map#increasing-union: statement is L1927-L1929, not L1930-L1932 (F34)
FAIL def:fui-mullin-map#topological-lemmas: statement is L1929-L1933, not L1932-L1937; edge locator out of range (F35)
FAIL def:fui-mullin-map#V-exhaustion: statement is L1933-L1934, not L1937-L1939 (F36)
FAIL def:time-pair#infinite: statement is L1934-L1944, not L1939-L1948 (F37)
FAIL def:time-pair#window-rule: no `SOURCE_GAP:` tag although it asserts an unproved identification of darts (S2-P6) (F38)
FAIL lem:2.21: statement speaks of E_{a,inf}: direct edge to `def:shifted-maps` missing; PROOF_SOURCE L1948-L1955 wrong (F39)

## 2. Coverage verdicts

PASS inv:heading:L1216
PASS inv:heading:L1439
PASS inv:heading:L1568
PASS inv:heading:L1817
PASS inv:lemma:2.11
PASS inv:proof:L1231
PASS inv:remark:L1227:simple-cycles
PASS inv:lemma:2.12
PASS inv:proof:L1257
PASS inv:L1293:boundary-sets
PASS inv:L1304:time-pair
PASS inv:figure:12
PASS inv:lemma:2.13
PASS inv:eq:2.14
PASS inv:proof:L1358
PASS inv:eq:2.15
PASS inv:eq:2.16
PASS inv:eq:2.17
PASS inv:definition:2.14
PASS inv:remark:L1467:geodesic-simple
FAIL inv:definition:2.15: must also map the new generic node `def:2.15` (F40)
PASS inv:figure:13
PASS inv:remark:L1523:T-information
PASS inv:lemma:2.16
PASS inv:proof:L1549
PASS inv:definition:2.17
PASS inv:eq:2.18
FAIL inv:remark:L1593:well-defined: the paragraph L1593-L1599 also carries the size-0 convention, the reading "v = x2 and e empty", the 4^{-n} weight (all `def:boltzmannLaw`); only c-finite is listed (F41)
PASS inv:remark:L1600:critical
PASS inv:lemma:2.18
PASS inv:eq:2.19
PASS inv:eq:2.20
PASS inv:eq:2.21
PASS inv:eq:2.22
FAIL inv:proof:L1623: must map the new l=0 step (F42)
PASS inv:eq:2.23
PASS inv:eq:2.24
PASS inv:cite:L1639:BG25
PASS inv:lemma:2.19
PASS inv:figure:14
PASS inv:proof:L1674
PASS inv:eq:2.25
PASS inv:eq:2.26
PASS inv:eq:2.27
PASS inv:L1828:fui-triangulation
PASS inv:L1840:properties
PASS inv:L1856:active-edges
PASS inv:lemma:2.20
PASS inv:eq:2.28
PASS inv:eq:2.29
PASS inv:proof:L1873
PASS inv:L1879:fui-mullin-map
PASS inv:L1894:fuist-relation
PASS inv:L1902:directed-fui
PASS inv:L1911:shifted-maps
FAIL inv:L1924:boundary-arcs: span L1924-L1929 contains the "increasing union" sentence (L1927-L1929) that belongs to the next item (F43)
FAIL inv:L1930:increasing-union: source span wrong (actual L1927-L1929) (F44)
FAIL inv:L1932:topological-lemmas: source span wrong (actual L1929-L1933) (F45)
FAIL inv:L1937:V-exhaustion: source span wrong (actual L1933-L1934) (F46)
FAIL inv:L1939:time-pair-infinite: source span wrong (actual L1934-L1944) (F47)
PASS inv:L1947:window-rule
PASS inv:lemma:2.21
PASS inv:figure:15

Missing from the inventory/coverage (substantive text of L1216-L1961 with no item): the clockwise/counterclockwise loop convention (L1219-L1222), the remark that Lemma 2.13 is false without its two endpoint hypotheses (L1285-L1292), the remark after the statement of Lemma 2.19 (L1667-L1672). New items F48, F49, F50 below.

## 3. Fixes

Conventions: "EDGE lines to targets not shown are unchanged"; only DEPS changes list full DEPS. Locators are `source/paper.txt` line numbers re-read in this review.

### F1 lem:2.11

The proof ends at L1245 (L1246 blank, L1247 is the lead-in of Lemma 2.12). Replace the EDGE line to `lem:2.11#first-crossing`.

```
PROOF_SOURCE: source/paper.txt#lem:2.11#proof@L1231-L1245
EDGE: lem:2.11#first-crossing | source/paper.txt#lem:2.11#proof@L1238-L1245 | proof body: first crossing of eta with the cycle is from unbounded to bounded component, forcing counterclockwise
```

### F2 lem:2.11#first-crossing

```
STATEMENT_SOURCE: source/paper.txt#lem:2.11#proof@L1231-L1245
PROOF_SOURCE: source/paper.txt#lem:2.11#proof@L1231-L1245
DEPS: def:orientation, def:MMap.IsMullin, def:contour-exploration
EDGE: def:contour-exploration | source/paper.txt#lem:2.11#proof@L1231-L1233 | eta is the contour exploration of m defined before Definition 2.6: it keeps T to its left and starts at a corner of the external face
```

### F3 def:boundary-sets

```
DEPS: def:MMap.IsMullin, def:mullinMap, def:mullin-map-boundaries, def:mullin-terminology
EDGE: def:MMap.IsMullin | source/paper.txt#def:boundary-sets@L1293-L1295 | finite Mullin map m, corners C1, C2 with apexes x1, x2
EDGE: def:mullin-map-boundaries | source/paper.txt#def:boundary-sets@L1294-L1297 | the four boundary arcs dL m, d-bar-L m, dR m, d-bar-R m recalled from above Definition 2.6 and #-counts
EDGE: def:mullin-terminology | source/paper.txt#def:boundary-sets@L1298-L1303 | the four boundary arcs dL t, dR t, d-bar-L t, d-bar-R t of the triangulation (yellow, purple, red, blue arcs)
```

### F4 def:time-pair

```
DEPS: def:MullinTriangulation.ofWalk, def:mullinMap, prop:2.7, def:orientation, def:time-pair#well-defined
EDGE: def:mullinMap | source/paper.txt#def:time-pair@L1317-L1328 | red and black edges of m_n as red/yellow edges and black edges crossing blue edges of t_n (Definition 2.4)
```

### F5 def:time-pair#well-defined

The "In any case" sentence is L1329-L1335; the Prop 2.7 use is at L1332-L1335. The S2 audit lists no P-item for this step (it re-derives it); the tag is a mis-citation.

```
EDGE: prop:2.7 | source/paper.txt#def:time-pair@L1332-L1335 | identification of m_b with the directed Mullin map of size b associated with t_b
NOTE: SOURCE_GAP: the claims "e points from u_a to u_b" and "e belongs to E_{m_b}" (L1329-L1335) and the uniqueness of (a,b) are asserted without proof; S2 re-derives them (stack matching of N and S steps) and verifies them numerically, but lists no P-item (S2-P6 concerns only the identification of the darts of m_{c,d} inside m_{0,inf}). A doubly oriented red edge has two darts with distinct pairs (S2).
```

### F6 lem:2.13#induction

```
STATEMENT_SOURCE: source/paper.txt#lem:2.13#proof@L1358-L1437
PROOF_SOURCE: source/paper.txt#lem:2.13#proof@L1358-L1437
```

### F7 lem:2.13#exclude-inside

```
DEPS: lem:2.13#point-set-I, def:orientation, lem:2.11, def:time-pair, def:boundary-sets
EDGE: def:boundary-sets | source/paper.txt#lem:2.13#proof@L1398-L1401 | end point u_{b_k} in V-bar(m_n): incident to an edge of d-bar-L t_n or a half edge e_end of d-bar-R m_n; P-tilde ends on dL t_n union dR t_n
EDGE: lem:2.11 | source/paper.txt#lem:2.13#proof@L1419-L1421 | P_C contradicts the absence of clockwise directed simple cycles
```

### F8 def:leftmostGeodesic

Source reading to record: for x = x' the union of geodesics is the single vertex; Def 2.14 only defines the arc "if it is not empty or a single vertex", but Lemma 2.19 (L1658-L1661, L1674-L1676) and Def 2.15 (L1517-L1520) take P to be the single point in that case.

```
SOURCE_HYPOTHESES: (M,E) directed map with boundary; x,x' on dM; either the union of all directed geodesics from x to x' is neither empty nor a single vertex, or x = x' (the geodesic degenerates into a single point)
SOURCE_CONCLUSION: the leftmost directed geodesic from x to x' is the clockwise boundary arc from x to x' of the directed planar map formed by the union of all directed geodesics; for x = x' it is the single point (reading forced by Lemma 2.19, L1658-L1661, and Def 2.15, L1517-L1520). Lean anchor: the instance x = x1, x' = x2 of the directed Mullin map of an encoding walk, as a list of arrows (Option; none never occurs)
NOTE: Frozen literal form (AUTO-12): clockwise boundary arc of the union of geodesics; the greedy-leftmost description is a lemma, not part of this node. The Lean anchor is the Mullin-map instance (x1 to x2). SOURCE_GAP lives in the child step def:2.14#boundary-arc-directed.
```

### F9 def:2.14#boundary-arc-directed

S2-P1 verified the statement only for the directed Mullin map (m,E_m) and x1 -> x2 (349 525 walks, n <= 9); for general directed planar maps nothing is known and the paper never uses it. Scope the SOURCE_GAP step to the instance that the anchor and the paper use.

```
SOURCE_HYPOTHESES: (m,E_m) a finite directed Mullin map; x = x1, x' = x2; U = union of all directed geodesics from x1 to x2, nonempty and not a single vertex
SOURCE_QUANTIFIERS: for all finite directed Mullin maps (m,E_m)
SOURCE_CONCLUSION: U is a directed planar map with boundary and its clockwise boundary arc from x1 to x2 is a directed (simple) path of minimal length, i.e. a directed geodesic
DEPS: def:2.14, def:orientation, def:MMap.IsMullin
EDGE: def:MMap.IsMullin | source/paper.txt#def:leftmostGeodesic@L1462-L1466 | the only case used: P from the apex x1 of C1 to the apex x2 of C2 of a Mullin map
NOTE: SOURCE_GAP: S2-P1 (the paper does not prove that the clockwise boundary arc of U is a directed path; true numerically for n<=9 and equal to the greedy leftmost path). Scoped to Mullin maps because that is all S2 verified and all the paper uses (L1462-L1466); no general claim for arbitrary directed planar maps is recorded.
```

### F10 new def:2.15

```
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: Added by the slice-B reviewer: Definition 2.15 is printed for an arbitrary directed geodesic P and Lemma 2.16 is stated for an arbitrary directed geodesic, while the frozen anchor def:geodesicCutMaps cuts only along the leftmost geodesic. This node carries the arbitrary-P definition; the anchor node is its leftmost instance on encoding walks. Remark L1523-L1535 (T information visible in M^L, not in M^R) is motivation, folded here.
```

### F11 def:geodesicCutMaps

Delete the EDGE lines to `def:2.14` and `def:2.15#left-right-sets` (both now reached through `def:2.15`).

```
SOURCE_HYPOTHESES: xs an encoding walk (AUTO-1; m = the Mullin map of xs, in the sense of Prop 2.7); P = the leftmost directed geodesic of (m,E_m) from x1 to x2 (Def 2.14, literal form, AUTO-12); |P| = 0 allowed
SOURCE_QUANTIFIERS: for all encoding walks xs
SOURCE_CONCLUSION: the pair (m^L, m^R) of Definition 2.15 for this P, as intrinsic maps with marked boundary path P (corners C^{1,L}, C^{2,L}, C^{1,R}, C^{2,R} as in the proof of Lemma 2.19, marked vertex x2, marked half edge empty): vertices/edges/half edges of M^L (resp. M^R) are those of M in the left (resp. right) set of I = dM(C1,C2) union P, those on P in both; T^L=T restricted, T^R = P union T restricted; E^L restriction of E_m, E^R restriction with every edge of P singly oriented along P; degenerate x1=x2: M^L a point, M^R=M
DEPS: def:2.15, def:leftmostGeodesic, def:orientation, def:MMap.IsMullin
EDGE: def:2.15 | source/paper.txt#def:geodesicCutMaps@L1470-L1522 | Definition 2.15 for an arbitrary directed geodesic; the anchor is the instance P = leftmost geodesic
EDGE: def:leftmostGeodesic | source/paper.txt#def:geodesicCutMaps@L1470-L1475 | the frozen Lean anchor cuts along the leftmost geodesic (the only P used, Lemma 2.19 L1711-L1713)
NOTE: Frozen anchor = leftmost cut only (anchor-table "Def 2.15 (leftmost cut)"). Cuts along an arbitrary geodesic (Lemma 2.16) use def:2.15, not this node. The corrected left/right set convention of the frozen docstring (edges of ba minus P only in the left set; half edges only in the right set) is the S2-Q2 reading of the same definition. Remark L1523-L1535 is motivation.
```

### F12 lem:2.16

Delete the EDGE line to `def:geodesicCutMaps`.

```
DEPS: def:2.15, def:2.14, def:orientation, lem:2.16#reduction, lem:2.16#TL-connected
EDGE: def:2.15 | source/paper.txt#lem:2.16@L1537-L1546 | the maps M^L, M^R and sets T^L, T^R cut by an arbitrary directed geodesic P
EDGE: def:2.14 | source/paper.txt#lem:2.16@L1540-L1544 | P is an arbitrary directed geodesic from x1 to x2
```

### F13 lem:2.16#reduction

Delete the EDGE line to `def:geodesicCutMaps`. The premise "T^L is a spanning tree of M^L" is supplied at the consumer `lem:2.16` by `lem:2.16#TL-connected` (acyclicity, vertex set, no half edge are by definition, L1553-L1555).

```
DEPS: def:2.15, def:MMap.IsMullin
EDGE: def:2.15 | source/paper.txt#lem:2.16#proof@L1549-L1553 | T^R = P union T restricted to M^R; T^L = T restricted to the left set
EDGE: def:MMap.IsMullin | source/paper.txt#lem:2.16#proof@L1549-L1550 | "Since T is an ST of m"
```

### F14 lem:2.16#TL-connected

Delete the EDGE line to `def:geodesicCutMaps`.

```
DEPS: lem:2.11, def:orientation, def:2.15, def:2.14, def:MMap.IsMullin
EDGE: def:2.15 | source/paper.txt#lem:2.16#proof@L1553-L1560 | M^R minus P, T^L, branch of T from x2
EDGE: def:2.14 | source/paper.txt#lem:2.16#proof@L1557-L1559 | P is a geodesic, hence a simple path: S meets P only at x, x'
EDGE: def:MMap.IsMullin | source/paper.txt#lem:2.16#proof@L1555-L1557 | T is an ST of m: unique branch of T from x2 to u
```

### F15 def:boltzC

The frozen anchor sums over encoding walks with the walk-level support (`IsA`: ending at the simultaneous running minimum (-l,-r)); the source condition is on boundary counts of the map. The translation is Lemma 2.8 + Prop 2.7 and is a direct dependency of the definition (no cycle: neither lem:2.8 nor prop:2.7 reaches `def:boltzC`).

```
SOURCE_CONCLUSION: C_{l,r} = sum over Mullin maps m (all sizes n, marks included) of 4^{-n} 1{#dL m = l, #dR m = r, #d-bar-L m = #d-bar-R m = 0}, read on encoding walks (AUTO-1: iso classes of Mullin maps are the encoding walks w of length n) as the sum of 4^{-|w|} over the walks ending at their simultaneous running minimum (-l,-r) (Lemma 2.8); finiteness and positivity are not part of the definition
DEPS: def:MMap.IsMullin, def:MMap.size, def:MMap.encodingWalk, lem:2.8, prop:2.7
EDGE: def:MMap.encodingWalk | source/paper.txt#def:boltzC@L1579-L1585 | Mullin maps summed through their encoding walks
EDGE: lem:2.8 | source/paper.txt#def:boltzC@L1579-L1585 | the support {#dL = l, #dR = r, #d-bar-L = #d-bar-R = 0} equals the walks with L(n)=min L=-l, R(n)=min R=-r
EDGE: prop:2.7 | source/paper.txt#def:boltzC@L1579-L1585 | maps of size n correspond bijectively to walks of n steps
```

### F16 lem:2.18

Replace the EDGE to `lem:2.18#conditioning-identity` by an edge to the new `lem:2.18#l0-identification` (the root asserts the free-law identity only for l=0).

```
STATEMENT_SOURCE: source/paper.txt#lem:2.18@L1593-L1622
SOURCE_QUANTIFIERS: (i) for all l,r in Z>=0; (ii) l = 0 and all r in Z>=0
DEPS: def:2.18.tau-E, def:boltzC, def:boltzmannLaw, lem:2.18#c-finite, lem:2.18#E-positive, lem:2.18#l0-identification
EDGE: lem:2.18#l0-identification | source/paper.txt#lem:2.18#proof@L1624-L1635 | for l=0: law of the Mullin map of Z|[0,tau-1] given E_{0,r} is the Boltzmann law and C_{0,r} = 4P[E_{0,r}] (2.22)
```

### F17 lem:2.18#conditioning-identity

Make this the shared restricted computation (valid for all l,r) feeding `lem:2.18.restricted`; (2.22) is not a conclusion of this step for l>=1.

```
TITLE: Conditioning on E_{l,r}: Z|[0,n] has weight 4^{-n}; law = Boltzmann weights restricted to first-passage walks
SOURCE_CONCLUSION: on E_{l,r}: L(tau-1)=min L=-l, R(tau-1)=min R=-r (2.23); Z(tau)-Z(tau-1)=(-1,0); by Lemma 2.8 #dL m=l, #dR m=r, #d-bar-L m=#d-bar-R m=0 (2.24); size n iff tau=n+1; each Z|[0,n] has probability 4^{-n} before conditioning; by Prop 2.7 the conditional law of m given E_{l,r} is proportional to 4^{-n} on the Def 2.17 support restricted to walks with no earlier simultaneous running minimum (the printed identification "tau=n+1 iff Z|[0,n] has these properties", L1633-L1635, omits this restriction; E1)
NOTE: E1: the printed identification (L1633-L1635) is false for l>=1 (S2-F1; no earlier simultaneous running minimum is also needed). Eq (2.23),(2.24) mapped here. Not a SOURCE_GAP: a printed error, repaired in the two frozen roots. Feeds lem:2.18.restricted directly and lem:2.18 through lem:2.18#l0-identification.
```

### F18 new lem:2.18#l0-identification

```
NODE: lem:2.18#l0-identification
KIND: step
TITLE: For l=0 there is no earlier simultaneous running minimum: free law and C_{0,r} = 4P[E_{0,r}]
STATEMENT_SOURCE: source/paper.txt#lem:2.18#proof@L1633-L1635
PROOF_SOURCE: source/paper.txt#lem:2.18#proof@L1633-L1635
CONTRACT_ID: B.lem.2.18.l0-identification
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: l = 0, r in Z>=0; the restricted computation of lem:2.18#conditioning-identity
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: reviewer-B/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: S2-F1 / E1 (the source asserts the identification for all l; it is true for l=0 and the corrected root lem:2.18 keeps exactly that case; the one-line reason that the restriction is vacuous at l=0 is not in the source). New step added by the reviewer so that the root lem:2.18 does not inherit the false l>=1 reading.
```

### F19 lem:2.18#c-finite

```
SOURCE_CONCLUSION: 0<C_{l,r}<infinity (the well-definedness of Def 2.17 that L1594 attributes to Lemma 2.18); by Lemma 2.8 and Prop 2.7 the support of (2.18) is the set of walks of length n with L(n)=min L=-l, R(n)=min R=-r, so C_{l,r} = sum_n 4^{-n} #{such walks}
NOTE: SOURCE_GAP: S2-P5 (the source says Def 2.17 is well defined "follows from Lemma 2.18" (L1594), but its proof only gives C=4P[E] which is false for l>=1 (E1); finiteness and positivity are never proved). Proof route of the repair (not the source's): ballot-number product formula, S2-P5; positivity via a path of length l+r. Neither argument is part of this node's source content.
```

### F20 def:2.19.sets

```
DEPS: def:MMap.IsMullin, def:orientation, def:sdpE, def:2.14, def:mullin-map-boundaries
EDGE: def:2.14 | source/paper.txt#def:2.19.sets@L1690-L1704 | "unique directed geodesic" in (4) of M^L_{l,s}, "a directed geodesic" in (4) of M^R_{s,r}
EDGE: def:mullin-map-boundaries | source/paper.txt#def:2.19.sets@L1684-L1704 | #dL m, #dR m counts in the definitions of the three classes
```

### F21 lem:2.19#nontrivial-setup

```
DEPS: def:orientation, def:2.19.sets, def:leftmostGeodesic, def:sdpE
EDGE: def:orientation | source/paper.txt#lem:2.19#proof@L1681-L1682 | dM(C1,C2) is a directed path of length l, so P exists and s <= l (implicit: the source writes "positive integers l >= s")
EDGE: def:leftmostGeodesic | source/paper.txt#lem:2.19#proof@L1681-L1684 | |P| is the length of the leftmost geodesic
EDGE: def:sdpE | source/paper.txt#lem:2.19#proof@L1684-L1686 | |P| = SDP_m(x1,x2) = s
```

### F22 lem:2.19#Phi-well-defined

```
STATEMENT_SOURCE: source/paper.txt#lem:2.19#proof@L1706-L1727
PROOF_SOURCE: source/paper.txt#lem:2.19#proof@L1706-L1727
EDGE: def:leftmostGeodesic | source/paper.txt#lem:2.19#proof@L1709-L1712 | P is the leftmost directed geodesic from x1 to x2, of length s
EDGE: def:geodesicCutMaps | source/paper.txt#lem:2.19#proof@L1712-L1716 | Definition 2.15 gives (M^L,E^L), (M^R,E^R)
EDGE: lem:2.16 | source/paper.txt#lem:2.19#proof@L1724-L1725 | T^L, T^R are spanning trees; applied to the leftmost geodesic P (premise "P is a directed geodesic" via def:leftmostGeodesic -> def:2.14#boundary-arc-directed)
EDGE: def:MMap.IsMullin | source/paper.txt#lem:2.19#proof@L1716-L1725 | target carrier of intrinsic Mullin maps (AUTO-1): corners C^{1,L}, C^{2,L}, C^{1,R}, C^{2,R}
EDGE: prop:2.7 | source/paper.txt#lem:2.19#proof@L1724-L1725 | AUTO-1: the cut maps are recognized as Mullin maps, i.e. images of f2 on their encoding walks
```

### F23 lem:2.19#Phi-orientation-left

The argument is reused "verbatim" for the glued map (L1785-L1787); generalize the hypotheses so that both uses are applications of the same node, and fix locators.

```
STATEMENT_SOURCE: source/paper.txt#lem:2.19#proof@L1729-L1738
PROOF_SOURCE: source/paper.txt#lem:2.19#proof@L1729-L1738
SOURCE_HYPOTHESES: m a Mullin map; dM(C1,C2) its clockwise arc from x1 to x2; M^L a sub-map of M containing dM(C1,C2) as its clockwise boundary arc from x1 to x2 such that m^L=(M^L,T^L,C^{1,L},C^{2,L},x2,empty) is a Mullin map and E^L is the restriction of E_m to M^L (this holds for the left cut map of Phi, and, in lem:2.19#inverse-orientation, for the factor m^L of a glued map)
SOURCE_QUANTIFIERS: for every such (m, m^L)
DEPS: lem:2.12, lem:2.11, def:orientation, def:geodesicCutMaps, lem:2.19#Phi-well-defined
EDGE: lem:2.12 | source/paper.txt#lem:2.19#proof@L1736-L1738 | uniqueness of the orientation satisfying (1)-(4)
EDGE: lem:2.11 | source/paper.txt#lem:2.19#proof@L1734-L1736 | (4): no clockwise directed simple cycle
EDGE: def:orientation | source/paper.txt#lem:2.19#proof@L1729-L1734 | E^L is the restriction of E_m; (1)-(3) hold in E^L
EDGE: def:geodesicCutMaps | source/paper.txt#lem:2.19#proof@L1729-L1731 | "E^L is exactly the restriction of E_m to M^L" (Definition 2.15)
EDGE: lem:2.19#Phi-well-defined | source/paper.txt#lem:2.19#proof@L1729-L1730 | m^L is a Mullin map (forward direction)
```

### F24 lem:2.19#Phi-orientation-right

```
STATEMENT_SOURCE: source/paper.txt#lem:2.19#proof@L1740-L1753
PROOF_SOURCE: source/paper.txt#lem:2.19#proof@L1740-L1753
SOURCE_HYPOTHESES: m a Mullin map; P a directed path from x1 to x2 in E_m lying in M^R with P the clockwise boundary arc of m^R; m^R=(M^R,T^R,C^{1,R},C^{2,R},x2,empty) a Mullin map with T^R = P union T restricted; E^R the restriction of E_m to M^R with every edge of P singly oriented along P (this holds for the right cut map of Phi, and in lem:2.19#inverse-orientation for the factor m^R of a glued map)
SOURCE_QUANTIFIERS: for every such (m, m^R)
DEPS: lem:2.12, lem:2.11, def:orientation, def:geodesicCutMaps, lem:2.19#Phi-well-defined
EDGE: lem:2.12 | source/paper.txt#lem:2.19#proof@L1751-L1753 | uniqueness of the orientation satisfying (1)-(4)
EDGE: lem:2.11 | source/paper.txt#lem:2.19#proof@L1748-L1751 | (4): no clockwise directed simple cycle in (m^R,E^R) because E^R subset E_m
EDGE: def:orientation | source/paper.txt#lem:2.19#proof@L1740-L1748 | restriction of E_m; P directed path in E_m, edges of T^R minus P doubly oriented
EDGE: def:geodesicCutMaps | source/paper.txt#lem:2.19#proof@L1740-L1742 | "E^R is exactly the restriction of E_m to M^R except that all edges in P are singly oriented" (Definition 2.15)
EDGE: lem:2.19#Phi-well-defined | source/paper.txt#lem:2.19#proof@L1740-L1741 | m^R is a Mullin map (forward direction)
```

### F25 lem:2.19#Phi-image-in-product

```
STATEMENT_SOURCE: source/paper.txt#lem:2.19#proof@L1755-L1756
PROOF_SOURCE: source/paper.txt#lem:2.19#proof@L1755-L1756
DEPS: def:2.19.sets, lem:2.19#Phi-orientation-left, lem:2.19#Phi-orientation-right, def:leftmostGeodesic, def:geodesicCutMaps, def:sdpE, def:2.14
EDGE: def:2.19.sets | source/paper.txt#lem:2.19#proof@L1755-L1756 | membership conditions of M^L_{l,s} and M^R_{s,r}
EDGE: lem:2.19#Phi-orientation-left | source/paper.txt#lem:2.19#proof@L1755-L1756 | orientations are E_{m^L}, E_{m^R}
EDGE: lem:2.19#Phi-orientation-right | source/paper.txt#lem:2.19#proof@L1755-L1756 | orientations are E_{m^L}, E_{m^R}
EDGE: def:leftmostGeodesic | source/paper.txt#lem:2.19#proof@L1755-L1756 | P is the unique geodesic of m^L (other geodesics lie to its right) and a geodesic of m^R
EDGE: def:geodesicCutMaps | source/paper.txt#lem:2.19#proof@L1755-L1756 | #dL m^L = l, no half edges in m^L (half edges lie in the right set), #dL m^R = s
EDGE: def:sdpE | source/paper.txt#lem:2.19#proof@L1755-L1756 | SDP_{m^L} = SDP_{m^R} = s
EDGE: def:2.14 | source/paper.txt#lem:2.19#proof@L1755-L1756 | directed geodesic / uniqueness of the geodesic in (4)
```

### F26 lem:2.19#inverse-orientation

After F23/F24 the edges to the two orientation nodes are applications of the generalized statements (hypotheses discharged by `lem:2.19#gluing`: the glued m is a Mullin map and m^L, m^R are Mullin maps with the stated restriction relation).

```
STATEMENT_SOURCE: source/paper.txt#lem:2.19#proof@L1779-L1797
PROOF_SOURCE: source/paper.txt#lem:2.19#proof@L1779-L1797
EDGE: lem:2.12 | source/paper.txt#lem:2.19#proof@L1788-L1791 | P (ccw arc of m^L) is a directed path in E^L and hence in E_m
EDGE: lem:2.19#Phi-orientation-left | source/paper.txt#lem:2.19#proof@L1785-L1787 | verbatim argument for the left part, applied to the glued m and the factor m^L (generalized hypotheses of F23, discharged by lem:2.19#gluing)
EDGE: lem:2.19#Phi-orientation-right | source/paper.txt#lem:2.19#proof@L1792-L1797 | verbatim argument for the right part, applied to the glued m and m^R (generalized hypotheses of F24, discharged by lem:2.19#gluing and the second bullet)
EDGE: lem:2.19#gluing | source/paper.txt#lem:2.19#proof@L1779-L1783 | the glued map m
```

### F27 lem:2.19#bijection

```
STATEMENT_SOURCE: source/paper.txt#lem:2.19#proof@L1799-L1800
PROOF_SOURCE: source/paper.txt#lem:2.19#proof@L1799-L1800
DEPS: lem:2.19#Phi-well-defined, lem:2.19#Phi-image-in-product, lem:2.19#gluing, lem:2.19#inverse-membership, def:geodesicCutMaps, def:leftmostGeodesic
EDGE: def:geodesicCutMaps | source/paper.txt#lem:2.19#proof@L1799-L1800 | Phi(Phi^{-1}(m^L,m^R)) cuts the glued map along P and returns (m^L,m^R); Phi^{-1}(Phi(m)) regluing returns m
EDGE: def:leftmostGeodesic | source/paper.txt#lem:2.19#proof@L1799-L1800 | P is the leftmost geodesic of the glued map (lem:2.19#inverse-membership), so Phi can be applied to it
NOTE: SOURCE_GAP: "it is clear that the mappings Phi and Phi^{-1} are inverses of each other" (L1799-L1800) is asserted without argument (S2 verifies it by exhaustive counts, sizes <= 11: Phi injective and #S_W = sum #S_L #S_R). Carrier change: finite maps with leftmost geodesic <-> pairs of cut maps.
```

### F28 lem:2.19#size-identity

```
DEPS: lem:2.19#bijection, def:MMap.size, def:geodesicCutMaps
EDGE: def:geodesicCutMaps | source/paper.txt#lem:2.19#proof@L1804-L1807 | the s edges of P occur in both m^L and m^R, all other edges and half edges in exactly one (Definition 2.15)
```

### F29 lem:2.19#product-formula

Delete the EDGE line to `lem:2.18`.

```
DEPS: def:boltzmannLaw, lem:2.18#c-finite, lem:2.19#nontrivial-setup, lem:2.19#size-identity, lem:2.19#bijection, lem:2.19#Phi-orientation-left, lem:2.19#Phi-orientation-right
EDGE: lem:2.18#c-finite | source/paper.txt#lem:2.19#proof@L1806-L1809 | C_{l,r} in (0,infinity): the premise of def:boltzmannLaw, discharged here
EDGE: lem:2.19#nontrivial-setup | source/paper.txt#lem:2.19#proof@L1809-L1810 | the event {|P|=s} is the class M_{l,r,s}
```

### F30 lem:2.19

```
SOURCE_QUANTIFIERS: for all l,r in Z>=0 (and every s in Z>=0 for the conditioning on {|P|=s}; vacuous when the event is null)
EDGE: def:geodesicCutMaps | source/paper.txt#lem:2.19@L1661-L1663 | directed left and right geodesic maps cut by P
EDGE: lem:2.19#Phi-orientation-left | source/paper.txt#lem:2.19@L1663-L1665 | M^L determines E^L
EDGE: lem:2.19#Phi-orientation-right | source/paper.txt#lem:2.19@L1663-L1665 | M^R determines E^R
```

### F31 eq:2.27#almost-sure

```
DEPS: def:walkLaw, def:Step
EDGE: def:walkLaw | source/paper.txt#eq:2.27@L1833-L1836 | "almost surely": Z is the one-sided infinite simple random walk (law walkLaw)
EDGE: def:Step | source/paper.txt#eq:2.27@L1823-L1826 | increments of Z in {(1,0),(0,1),(-1,0),(0,-1)} (2.26)
```

### F32 def:fui-mullin-triangulation#properties

```
DEPS: def:fui-mullin-triangulation, lem:2.3, eq:2.27, claim:mullin-prop-1, claim:mullin-prop-2, claim:mullin-prop-3
EDGE: claim:mullin-prop-1 | source/paper.txt#def:fui-mullin-triangulation@L1836-L1841 | Property (1) of t_{0,inf} passes from the finite t_n (colors of vertices and edges)
EDGE: claim:mullin-prop-2 | source/paper.txt#def:fui-mullin-triangulation@L1843-L1846 | Property (2): boundary arcs of t_n increase with n and are monochromatic
EDGE: claim:mullin-prop-3 | source/paper.txt#def:fui-mullin-triangulation@L1847-L1848 | Property (3): red/blue trees of t_n exhaust to spanning trees of t_{0,inf}
```

### F33 def:fui-mullin-map

```
DEPS: def:fui-mullin-triangulation, def:fui-mullin-triangulation#properties, def:mullinMap, def:orientation, def:contour-exploration
EDGE: def:contour-exploration | source/paper.txt#def:fui-mullin-map@L1905-L1909 | contour exploration eta_{0,inf} from C_{0,inf} (equivalently at lambda_0) to infinity keeping T_{0,inf} on its left; E_{0,inf} is obtained from it as in Def 2.9 with dM(C1,C2) replaced by dL t_{0,inf}
```

### F34 def:fui-mullin-map#increasing-union

```
STATEMENT_SOURCE: source/paper.txt#def:shifted-maps@L1927-L1929
PROOF_SOURCE: source/paper.txt#def:shifted-maps@L1927-L1929
EDGE: def:fui-mullin-map | source/paper.txt#def:shifted-maps@L1927-L1929 | the infinite map and orientation
EDGE: def:shifted-maps | source/paper.txt#def:shifted-maps@L1927-L1929 | the finite maps m_{0,n}, E_{0,n}
EDGE: def:fui-mullin-triangulation | source/paper.txt#def:shifted-maps@L1927-L1929 | t_{0,inf} = union t_n
```

### F35 def:fui-mullin-map#topological-lemmas

```
STATEMENT_SOURCE: source/paper.txt#def:shifted-maps@L1929-L1933
PROOF_SOURCE: source/paper.txt#def:shifted-maps@L1929-L1933
EDGE: lem:2.11 | source/paper.txt#def:shifted-maps@L1929-L1931 | no clockwise directed simple cycle, passed to the increasing union
EDGE: lem:2.12 | source/paper.txt#def:shifted-maps@L1929-L1931 | orientation characterization and directed boundary arc
EDGE: lem:2.13 | source/paper.txt#def:shifted-maps@L1929-L1931 | time-pair ordering along paths between boundary sets
EDGE: def:fui-mullin-map#increasing-union | source/paper.txt#def:shifted-maps@L1927-L1929 | finite maps m_{0,n} exhaust the infinite map
```

### F36 def:fui-mullin-map#V-exhaustion

```
STATEMENT_SOURCE: source/paper.txt#def:shifted-maps@L1933-L1934
PROOF_SOURCE: source/paper.txt#def:shifted-maps@L1933-L1934
EDGE: def:boundary-sets | source/paper.txt#def:shifted-maps@L1933-L1934 | V(m) of the finite maps m_{0,n}
EDGE: def:fui-mullin-map#increasing-union | source/paper.txt#def:shifted-maps@L1933-L1934 | m_{0,n} exhaust m_{0,infinity}
EDGE: def:xVertex | source/paper.txt#def:shifted-maps@L1933-L1934 | the vertices x_k, k in Z
EDGE: eq:2.27 | source/paper.txt#def:shifted-maps@L1933-L1934 | limits (2.27): boundary arcs and half edges exhaust
```

### F37 def:time-pair#infinite

```
STATEMENT_SOURCE: source/paper.txt#def:time-pair#infinite@L1934-L1944
EDGE: def:time-pair | source/paper.txt#def:time-pair#infinite@L1934-L1943 | time pair in the finite map m_{0,n}
EDGE: def:fui-mullin-map#increasing-union | source/paper.txt#def:time-pair#infinite@L1936-L1941 | every dart of E_{0,infinity} lies in some E_{0,n}
EDGE: def:shifted-maps | source/paper.txt#def:time-pair#infinite@L1941-L1943 | all maps coupled through Z so the pair does not depend on n
```

### F38 def:time-pair#window-rule

```
NOTE: SOURCE_GAP: S2-P6 (identification of the darts of m_{c,d} and m_{c,inf} inside m_{0,inf} through time pairs is asserted ("To be specific", L1948-L1951) without proof; S2 verifies the corrected rule exhaustively for n <= 8 and on long random walks). Printed rule "c<=a" for all edges is off by one for black edges with a=c (S2-F2, AUTO-4): read as corrected (red: c<=a<b<=d, black: c<a<b<=d; E_{c,inf}: c<=a red, c<a black).
```

### F39 lem:2.21

```
PROOF_SOURCE: source/paper.txt#lem:2.21@L1945-L1953
DEPS: def:time-pair#window-rule, def:shifted-maps
EDGE: def:shifted-maps | source/paper.txt#lem:2.21@L1953-L1953 | E_{0,a} and E_{a,infinity} are the orientation sets of m_{0,a} and m_{a,infinity}
```

### F40 inv:definition:2.15

```
ITEM: inv:definition:2.15
KIND: definition
SOURCE: source/paper.txt#def:geodesicCutMaps@L1470-L1530
DISPOSITION: NODE def:2.15, def:geodesicCutMaps, def:2.15#left-right-sets
REASON: arbitrary-geodesic definition (new generic node), leftmost anchor instance, and the left/right set construction
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
```

### F41 inv:remark:L1593:well-defined

```
ITEM: inv:remark:L1593:well-defined
KIND: proof-region
SOURCE: source/paper.txt#lem:2.18@L1593-L1599
DISPOSITION: NODE lem:2.18#c-finite, def:boltzmannLaw
REASON: well-definedness of Def 2.17 (finiteness of C: SOURCE_GAP step) and the conventions of the same paragraph (size-0 map allowed, "v = x2 and e empty", weight 4^{-n}) recorded in def:boltzmannLaw
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
```

### F42 inv:proof:L1623

```
ITEM: inv:proof:L1623
KIND: proof-region
SOURCE: source/paper.txt#lem:2.18#proof@L1623-L1640
DISPOSITION: NODE lem:2.18#E-positive, lem:2.18#conditioning-identity, lem:2.18#l0-identification, lem:2.18#c-finite
REASON: positivity, restricted conditioning computation (E1), l=0 identification, finiteness of C
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
```

### F43 inv:L1924:boundary-arcs

```
ITEM: inv:L1924:boundary-arcs
KIND: definition
SOURCE: source/paper.txt#def:fui-mullin-map@L1924-L1927
DISPOSITION: NODE def:fui-mullin-map
REASON: left and right boundary arcs of m_{0,infinity}
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
```

### F44 inv:L1930:increasing-union

```
ITEM: inv:L1930:increasing-union
KIND: claim
SOURCE: source/paper.txt#def:shifted-maps@L1927-L1929
DISPOSITION: NODE def:fui-mullin-map#increasing-union
REASON: asserted bridge, SOURCE_GAP
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
```

### F45 inv:L1932:topological-lemmas

```
ITEM: inv:L1932:topological-lemmas
KIND: claim
SOURCE: source/paper.txt#def:shifted-maps@L1929-L1933
DISPOSITION: NODE def:fui-mullin-map#topological-lemmas
REASON: asserted bridge, SOURCE_GAP
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
```

### F46 inv:L1937:V-exhaustion

```
ITEM: inv:L1937:V-exhaustion
KIND: claim
SOURCE: source/paper.txt#def:shifted-maps@L1933-L1934
DISPOSITION: NODE def:fui-mullin-map#V-exhaustion
REASON: asserted bridge, SOURCE_GAP
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
```

### F47 inv:L1939:time-pair-infinite

```
ITEM: inv:L1939:time-pair-infinite
KIND: definition
SOURCE: source/paper.txt#def:time-pair#infinite@L1934-L1944
DISPOSITION: NODE def:time-pair#infinite
REASON: time pairs for E_{0,infinity}
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-B/sonnet
REVIEWER: -
```

### F48 new inv:L1219:cw-convention

```
ITEM: inv:L1219:cw-convention
KIND: definition
SOURCE: source/paper.txt#heading@L1219-L1222
DISPOSITION: NODE lem:2.11
REASON: convention "counterclockwise (resp. clockwise) = unbounded component to the right (resp. left)"; recorded in the conclusions of lem:2.11 and lem:2.12
COVERAGE_STATUS: PROPOSED
EXTRACTOR: reviewer-B/sonnet
REVIEWER: -
```

### F49 new inv:remark:L1285:endpoint-hypotheses

```
ITEM: inv:remark:L1285:endpoint-hypotheses
KIND: proof-region
SOURCE: source/paper.txt#lem:2.13@L1285-L1292
DISPOSITION: EXCLUDED
REASON: motivating remark: (2.14) is false without assumption (Figure 11) and both endpoint hypotheses (start in V(m), end in V-bar(m)) are needed; the hypotheses are in lem:2.13 and the counterexamples are an S2 verification, not a source claim used downstream
COVERAGE_STATUS: PROPOSED
EXTRACTOR: reviewer-B/sonnet
REVIEWER: -
```

### F50 new inv:remark:L1667:T-information-2.19

```
ITEM: inv:remark:L1667:T-information-2.19
KIND: proof-region
SOURCE: source/paper.txt#lem:2.19@L1667-L1672
DISPOSITION: EXCLUDED
REASON: motivating remark after the statement of Lemma 2.19: M^L records which edges of P are in T while M^R does not (T^R contains all of P, singly oriented); content is the definition of T^R, E^R in def:geodesicCutMaps / def:2.15; the sentence "without this assumption one would have to condition on additional information" is not a claim
COVERAGE_STATUS: PROPOSED
EXTRACTOR: reviewer-B/sonnet
REVIEWER: -
```
