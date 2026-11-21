# Slice A topology review

REVIEWER: reviewer-A/sonnet
SLICE: A (`source/paper.txt:L88-L1215`; records with `EXTRACTOR: extractor-A/sonnet`)
DATE: 2026-11-21

## 0. Header

Scope: all 75 node records and all 171 coverage records of slice A in the merged `DEPGRAPH.md` / `DEPGRAPH_COVERAGE.md`
(the merged blocks are textually identical to `graph/packets/slice-A.md`; the orchestrator's merge edits, including
the edge `claim:mullin-map-wellposed -> claim:mullin-no-loops`, were reviewed as part of the records).

Spans re-read: `source/paper.txt` L88-L1215 in full; L1815-L1912 (Section 2.7 start, for `def:walkLaw`,
`def:xVertex`, `def:FutureVertex`); TeX `Intro.tex` (Theorems 1.5, 1.6, 1.7, 1.8, 1.10, 1.12 as printed) and
`prelim.tex` L125-L226 (macro dictionary and Definitions 2.4-2.6, because the transcript garbles the arc macros);
`ERRATA.md` (R1, AUTO-1, AUTO-3, AUTO-8, AUTO-13 and the rest); `graph/EXTRACTION_SPEC.md`, `graph/anchor-table.md`,
`graph/anchors.json`, `graph/inventory.json`; statement parts only of the frozen files `Thm_1_5`, `Thm_1_6`,
`Thm_1_7_1`-`Thm_1_7_4`, `Thm_1_8`, `Thm_1_10`, `Thm_1_12`, `Prop_2_7`, `Lemma_2_10` (to read the rulings' effect on
the root statements; no proof bodies, no Internal/Infrastructure/plans/status). No Lean was run; no file other than
this report was written.

Mechanical checks done by script: all 34 frozen anchors of slice A match `anchors.json` (path, decl, anchor id, ABI
hash, contract id/version); every DEPS entry has exactly one EDGE and vice versa; no `|` inside EDGE text; every DEPS
target exists in the merged graph; every slice-A node reaches a root; every inventory item of slice A (128) has a
coverage record and the 43 added `inv:Lnnn:slug` items cover the remaining text; every `NODE` disposition names an
existing node; EDGE locator ranges were compared with the consumer's STATEMENT_SOURCE/PROOF_SOURCE.

Tally: nodes 75 = 52 PASS + 23 FAIL; coverage items 171 = 170 PASS + 1 FAIL; 24 fixes (F1-F23 for nodes, F24 for
coverage).

### Answers to the specific questions

1. Root statement fields. `thm:1.10` and `thm:1.12` match the source up to the omitted driving Brownian motion in
   `thm:1.12` (F8). `thm:1.5` is faithful in substance but does not spell out the premises of (1.5) (F1). `thm:1.6`
   lacks AUTO-13 (F2). `thm:1.7.1`-`1.7.4`, `thm:1.8` record AUTO-8 only for `thm:1.6`; the frozen statements
   (docstrings: "ruling AUTO-8") are all of the form "for every measurable X with `hB`", so the fields must say so
   (F3-F7). `prop:2.7` (F9) and `lem:2.10` (F10) omit the R1/AUTO-1/AUTO-3 reading (iso classes, simple arc, uniform
   Mullin map = image of the uniform walk). The remaining content of these fields (quantifier orders, constants,
   (1.5)-(1.12) displays, the single constant c_2 shared by (1.8) and (1.9), "mean 0" for both increments) matches the
   source.
2. Thm 1.6 modelling. The split is correct: positive half uses 1.7.1, 1.7.2, 1.7.3 (exponential lower tail, so the
   negative jumps vanish in the limit) and 1.8 (mean zero and the x^{-3/2} upper tail); negative half uses 1.7.1,
   1.7.2, 1.7.4 (reversed increments are >= -1) and 1.8 ((1.9) is the upper tail of the reversed increment; the equal
   constants c_2 give equal laws, so "i.i.d." in the gluing); gluing uses 1.7.1 for independence of the two sides.
   No edge is missing there. Decision on thm:1.5: do NOT add `thm:1.6 -> thm:1.5`. The source proof does not invoke
   Theorem 1.5, and under AUTO-8 the statement of Thm 1.6 (like 1.7.x, 1.8) is parameterised by `X` with the
   hypothesis `hB`, so nothing in its proof needs existence or uniqueness; its statement needs only `def:IsBusemann`
   (already a dependency). Theorem 1.5 is needed to discharge `hB` at the CONSUMERS (non-vacuity). Therefore the
   discharge must be visible at every application. Cross-slice observation for the global reviewer: `thm:6.4#regularity-zero`
   (DEPS: `def:IsStrictStableUpwardLevyLaw, thm:1.6`) and `eq:6.40` use `thm:1.6` with no `thm:1.5` / measurable-version
   dependency; `thm:6.4#tightness-of-X` reaches `thm:1.5` only through `thm:6.4#shifted-busemann`. Slice F should add
   `thm:1.5` (or `thm:1.5#measurable-version`) at those use sites.
3. Merge-time edit `claim:mullin-map-wellposed -> claim:mullin-no-loops`: acceptable (not transitive; the
   well-posedness of the black half edges needs loop-freeness), but its locator L985-L988 lies outside the node's
   STATEMENT_SOURCE; fixed in F19.
4. Extractor uncertainty items: #1 (kinds) resolved by the merger (kinds are in the template list); #2 accepted; #3
   accepted (bookkeeping edges to `def:walkLaw`/`def:Step`); #4 answered above; #5 other slices; #6 not a topology
   matter; #7 `def:ustWalkLaw -> thm:2.2` accepted (locator fix F20); #8 accepted; #9 accepted.

## 1. Node verdicts

FAIL ext:mullin-bijection: conclusion adds "generalized form ... is Section 2.1", which is not the cited result (the paper treats the generalised form as Prop 2.7 / Definitions 2.1, 2.4, 2.6) (Fix F23)
PASS ext:local-limit (external; cited at the spans listed in its NOTE)
FAIL ext:whitt-fclt: SOURCE_HYPOTHESES none, with the premises (i.i.d., regular variation, tail balance, centering) buried in the conclusion; hypotheses must be separated so the discharge at the two applications can be checked (Fix F22)
PASS def:Step (re-read paper.txt:L792-L795)
PASS def:1.1 (re-read paper.txt:L149-L182)
PASS def:1.2 (re-read paper.txt:L185-L229)
PASS def:1.3 (re-read paper.txt:L239-L253)
PASS def:sdpE (re-read paper.txt:L245-L249)
PASS def:planar-map-boundary (re-read paper.txt:L775-L789)
PASS def:half-edge-map (re-read paper.txt:L970-L983)
PASS def:MullinTriangulation.ofWalk (re-read paper.txt:L792-L855)
PASS claim:mullin-no-loops (re-read paper.txt:L797-L799)
PASS claim:mullin-prop-1 (re-read paper.txt:L894-L898)
PASS claim:mullin-prop-2 (re-read paper.txt:L899-L915)
PASS claim:mullin-prop-3 (re-read paper.txt:L916-L917)
PASS def:mullin-terminology (re-read paper.txt:L921-L940)
PASS lem:2.3 (re-read paper.txt:L943-L954, paper.txt:L956-L956)
FAIL thm:2.2#construction: statement (1) (each blue edge lies in two triangles) needs that no blue edge is on the boundary of t_2n, i.e. the arcs are empty by Lemma 2.3 for an excursion; no dependency on lem:2.3 (no cycle: lem:2.3 does not depend on thm:2.2#boundary) (Fix F18)
PASS thm:2.2#boundary (re-read paper.txt:L881-L882)
PASS thm:2.2#root-edge (re-read paper.txt:L882-L884)
PASS thm:2.2 (re-read paper.txt:L860-L890)
FAIL def:ustWalkLaw: EDGE locators to def:Step and thm:2.2 cite Theorem 2.2's own lines (L860-L889), not where the UST-map/walk identification is used (L295-L303) (Fix F20)
PASS def:walkLaw (re-read paper.txt:L1817-L1830)
PASS def:uniformWalk (re-read paper.txt:L1047-L1057)
PASS def:mullinMap (re-read paper.txt:L985-L1008)
FAIL claim:mullin-map-wellposed: STATEMENT_SOURCE L997-L1006 does not cover L985-L988 (unique red vertex of a blue/purple triangle) cited by the orchestrator-added and existing edges; conclusion adds "C1 = C2 iff arcs empty", which the source does not state (Fix F19)
PASS def:MullinVertex (re-read paper.txt:L989-L990)
PASS def:MMap.IsMullin (re-read paper.txt:L1014-L1028)
PASS def:MMap.size (re-read paper.txt:L1030-L1031)
PASS def:MMap.Iso (re-read paper.txt:L1112-L1118)
PASS def:contour-exploration (re-read paper.txt:L1062-L1067)
PASS claim:contour-visit-counts (re-read paper.txt:L1067-L1070)
FAIL def:mullin-map-boundaries: lower-right/upper-right are swapped: source (prelim.tex L213) has lower-right = half edges AFTER e (not including e), upper-right = BEFORE e (including e); with e empty all half edges are lower-right (Fix F12)
PASS def:MMap.encodingWalk (re-read paper.txt:L1083-L1103)
PASS prop:2.7#image-is-mullin (re-read paper.txt:L1112-L1118, paper.txt:L1120-L1121)
PASS prop:2.7#f3f2f1 (re-read paper.txt:L1112-L1118, paper.txt:L1120-L1121)
PASS prop:2.7#surjectivity (re-read paper.txt:L1112-L1118, paper.txt:L1120-L1121)
PASS prop:2.7#iso-invariance (re-read paper.txt:L1112-L1118)
PASS prop:2.7#bijections (re-read paper.txt:L1116-L1118, paper.txt:L1120-L1121)
FAIL prop:2.7: fields do not reflect AUTO-1/AUTO-3/R1: bijections are onto isomorphism classes of intrinsic Mullin maps with simple-arc reading; conclusion mixes the source claim with Lean conjunct wording (Fix F9)
PASS lem:2.8#boundary-correspondence (re-read paper.txt:L1079-L1081)
PASS lem:2.8 (re-read paper.txt:L1123-L1146)
FAIL claim:st-map-mullin-map: EDGE to thm:2.2 is unsupported (L1050-L1054 do not use Theorem 2.2; the claim is about an arbitrary ST map); missing direct use of def:MMap.size (size 2n) (Fix F17)
PASS def:orientation (re-read paper.txt:L1157-L1186)
PASS lem:2.10#orientation-unmarked (re-read paper.txt:L1208-L1210, paper.txt:L1212-L1212)
FAIL lem:2.10#marking-count: the counting argument is not given by the source ("follows directly from Definitions 2.5 and 2.9"); NOTE must carry the SOURCE_GAP: tag like the other asserted-without-proof steps (Fix F11)
FAIL lem:2.10: hypotheses do not record that the uniform Mullin map is the f2 f1 image of a uniform walk and that conditioning is on the isomorphism class of the unmarked data (R1/AUTO-1) (Fix F10)
PASS def:uist-map (re-read paper.txt:L335-L364)
FAIL def:xk-yk-ek: defines x_k (k>=1) and e_k through M_{0,inf} of Definition 1.4 but has no dependency on def:FutureVertex (which itself depends on this node): hidden cycle; split (Fix F13)
FAIL def:FutureVertex: EDGE to def:fui-mullin-map cites L1879-L1905 (the prerequisite's own text), not the consumer's use site in Definition 1.4 (Fix F16)
FAIL def:xVertex: must absorb e_k and x_k (k>=1) from def:xk-yk-ek; EDGE locator to def:fui-mullin-map cites slice B lines (prerequisite site) under a mismatched anchor (Fix F14)
PASS def:IsBusemann (re-read paper.txt:L436-L443)
FAIL thm:1.5#admissible-sequence: x_k, x_k' range over all of Z (including k>0) so the step needs def:xVertex; EDGE locators fine otherwise (Fix F15)
FAIL thm:1.5: premises of (1.5) (distinct w_j, reachability from x_k and x_k') are not in SOURCE_CONCLUSION; the direct DEPS edge to thm:1.5#admissible-sequence is a transitive shortcut (thm:1.5#proof already depends on it) and its locator is the footnote, not a use site of the consumer (Fix F1)
PASS def:IsStrictStableUpwardLevyLaw (re-read paper.txt:L454-L458)
PASS def:scalingPath (re-read paper.txt:L454-L456)
PASS thm:1.6#positive-half (re-read paper.txt:L526-L527)
PASS thm:1.6#negative-half (re-read paper.txt:L526-L527)
FAIL thm:1.6#joint-gluing: PROOF_SOURCE is the statement range L454-L457 under anchor thm1.6-proof, while every EDGE cites the proof L526-L527 (Fix F21)
PASS thm:1.6#proof (re-read paper.txt:L454-L462, paper.txt:L526-L527)
FAIL thm:1.6: SOURCE_CONCLUSION omits AUTO-13 (left-limit reading of X(-.)) and the R4 Q1 existential law; thm:1.5 decision recorded in NOTE (no DEPS change) (Fix F2)
FAIL thm:1.7.1: fields do not state the AUTO-8 form (measurable X, almost surely Busemann); QUANTIFIERS has a stray "(then x)"; EDGE locator anchor thm1.7-1 does not match STATEMENT_SOURCE anchor thm1.7.1 (Fix F3)
FAIL thm:1.7.2: same as thm:1.7.1 (AUTO-8 not in fields; stray "(then x)"; locator anchor thm1.7-2) (Fix F4)
FAIL thm:1.7.3: AUTO-8 not in fields; EDGE locator anchor thm1.7-3 inconsistent (Fix F5)
FAIL thm:1.7.4: AUTO-8 not in fields; stray "(then x)"; EDGE locator anchor thm1.7-4 inconsistent (Fix F6)
FAIL thm:1.8: AUTO-8 not in fields (Fix F7)
PASS def:MeandricSystem (re-read paper.txt:L551-L559)
PASS def:1.9 (re-read paper.txt:L556-L564)
PASS def:uniformMeandricSystem (re-read paper.txt:L565-L567)
PASS thm:1.10 (re-read paper.txt:L571-L588, paper.txt:L4697-L4822)
PASS def:IsTwoSidedPlanarBM (re-read paper.txt:L598-L599)
PASS def:matedCond (re-read paper.txt:L601-L607)
PASS def:MatedCRTVertex (re-read paper.txt:L621-L631)
PASS def:1.11 (re-read paper.txt:L596-L631)
FAIL thm:1.12: SOURCE_HYPOTHESES drops the driving Brownian motion Z=(L,R) of Definition 1.11 (the Lean anchor takes it as the hypothesis IsTwoSidedPlanarBM) (Fix F8)


## 2. Coverage verdicts

PASS inv:heading:L88 (re-read paper.txt:L88-L88)
PASS inv:heading:L89 (re-read paper.txt:L89-L89)
PASS inv:cite:L97:BP26 (re-read paper.txt:L97-L97)
PASS inv:cite:L112:KMSW19 (re-read paper.txt:L112-L112)
PASS inv:cite:L113:She16 (re-read paper.txt:L113-L113)
PASS inv:cite:L114:She16 (re-read paper.txt:L114-L114)
PASS inv:cite:L115:GHS23 (re-read paper.txt:L115-L115)
PASS inv:cite:L118:DDDF20 (re-read paper.txt:L118-L118)
PASS inv:cite:L120:DG20 (re-read paper.txt:L120-L120)
PASS inv:cite:L123:LG13 (re-read paper.txt:L123-L123)
PASS inv:cite:L126:MS20 (re-read paper.txt:L126-L126)
PASS inv:cite:L129:LG19 (re-read paper.txt:L129-L129)
PASS inv:cite:L131:DG20 (re-read paper.txt:L131-L131)
PASS inv:cite:L132:DG20 (re-read paper.txt:L132-L132)
PASS inv:cite:L136:BG25 (re-read paper.txt:L136-L136)
PASS inv:cite:L144:BG25 (re-read paper.txt:L144-L144)
PASS inv:figure:1 (re-read paper.txt:L159-L159)
PASS inv:definition:1.1 (re-read paper.txt:L169-L169)
PASS inv:definition:1.2 (re-read paper.txt:L211-L211)
PASS inv:eq:1.1 (re-read paper.txt:L225-L225)
PASS inv:definition:1.3 (re-read paper.txt:L239-L239)
PASS inv:cite:L260:She16 (re-read paper.txt:L260-L260)
PASS inv:cite:L268:GP21 (re-read paper.txt:L268-L268)
PASS inv:cite:L288:BG25 (re-read paper.txt:L288-L288)
PASS inv:cite:L295:BG25 (re-read paper.txt:L295-L295)
PASS inv:cite:L297:Mul67 (re-read paper.txt:L297-L297)
PASS inv:cite:L297:Ber07 (re-read paper.txt:L297-L297)
PASS inv:cite:L298:She16 (re-read paper.txt:L298-L298)
PASS inv:eq:1.2 (re-read paper.txt:L301-L301)
PASS inv:cite:L310:BG25 (re-read paper.txt:L310-L310)
PASS inv:cite:L311:BG25 (re-read paper.txt:L311-L311)
PASS inv:cite:L325:GHS20 (re-read paper.txt:L325-L325)
PASS inv:cite:L326:KMT76 (re-read paper.txt:L326-L326)
PASS inv:cite:L328:BG25 (re-read paper.txt:L328-L328)
PASS inv:heading:L330 (re-read paper.txt:L330-L330)
PASS inv:cite:L335:She16 (re-read paper.txt:L335-L335)
PASS inv:definition:1.4 (re-read paper.txt:L378-L378)
PASS inv:figure:2 (re-read paper.txt:L384-L384)
PASS inv:eq:1.3 (re-read paper.txt:L427-L427)
PASS inv:eq:1.4 (re-read paper.txt:L432-L432)
PASS inv:theorem:1.5 (re-read paper.txt:L436-L436)
PASS inv:eq:1.5 (re-read paper.txt:L443-L443)
PASS inv:cite:L445:BG25 (re-read paper.txt:L445-L445)
PASS inv:theorem:1.6 (re-read paper.txt:L454-L454)
PASS inv:cite:L461:BG25 (re-read paper.txt:L461-L461)
PASS inv:theorem:1.7 (re-read paper.txt:L464-L464)
PASS inv:eq:1.6 (re-read paper.txt:L488-L488)
PASS inv:eq:1.7 (re-read paper.txt:L491-L491)
PASS inv:theorem:1.8 (re-read paper.txt:L495-L495)
PASS inv:eq:1.8 (re-read paper.txt:L497-L497)
PASS inv:eq:1.9 (re-read paper.txt:L499-L499)
PASS inv:cite:L500:BG25 (re-read paper.txt:L500-L500)
PASS inv:cite:L501:BG25 (re-read paper.txt:L501-L501)
PASS inv:cite:L518:Che17 (re-read paper.txt:L518-L518)
PASS inv:proof:L526 (re-read paper.txt:L526-L526)
PASS inv:cite:L527:Whi02 (re-read paper.txt:L527-L527)
PASS inv:figure:3 (re-read paper.txt:L530-L530)
PASS inv:heading:L533 (re-read paper.txt:L533-L533)
PASS inv:cite:L543:Bia21 (re-read paper.txt:L543-L543)
PASS inv:cite:L548:CKST19 (re-read paper.txt:L548-L548)
PASS inv:definition:1.9 (re-read paper.txt:L556-L556)
PASS inv:theorem:1.10 (re-read paper.txt:L571-L571)
PASS inv:figure:4 (re-read paper.txt:L578-L578)
PASS inv:eq:1.10 (re-read paper.txt:L585-L585)
PASS inv:cite:L592:DMS21 (re-read paper.txt:L592-L592)
PASS inv:cite:L593:GMS21 (re-read paper.txt:L593-L593)
PASS inv:cite:L594:GHS19 (re-read paper.txt:L594-L594)
PASS inv:definition:1.11 (re-read paper.txt:L596-L596)
PASS inv:eq:1.11 (re-read paper.txt:L605-L605)
PASS inv:cite:L612:GMS19 (re-read paper.txt:L612-L612)
PASS inv:cite:L632:DMS21 (re-read paper.txt:L632-L632)
PASS inv:theorem:1.12 (re-read paper.txt:L637-L637)
PASS inv:eq:1.12 (re-read paper.txt:L640-L640)
PASS inv:cite:L655:GHS20 (re-read paper.txt:L655-L655)
PASS inv:cite:L656:KMT76 (re-read paper.txt:L656-L656)
PASS inv:cite:L661:BG25 (re-read paper.txt:L661-L661)
PASS inv:heading:L663 (re-read paper.txt:L663-L663)
PASS inv:cite:L666:BG25 (re-read paper.txt:L666-L666)
PASS inv:cite:L672:DMS21 (re-read paper.txt:L672-L672)
PASS inv:cite:L681:BG25 (re-read paper.txt:L681-L681)
PASS inv:cite:L693:BG25 (re-read paper.txt:L693-L693)
PASS inv:eq:1.13 (re-read paper.txt:L701-L701)
PASS inv:conjecture:1.13 (re-read paper.txt:L707-L707)
PASS inv:cite:L716:DS11 (re-read paper.txt:L716-L716)
PASS inv:heading:L720 (re-read paper.txt:L720-L720)
PASS inv:heading:L757 (re-read paper.txt:L757-L757)
PASS inv:cite:L758:Mul67 (re-read paper.txt:L758-L758)
PASS inv:eq:2.1 (re-read paper.txt:L761-L761)
PASS inv:cite:L767:She16 (re-read paper.txt:L767-L767)
PASS inv:cite:L767:Che17 (re-read paper.txt:L767-L767)
PASS inv:cite:L769:She16 (re-read paper.txt:L769-L769)
PASS inv:cite:L769:BP26 (re-read paper.txt:L769-L769)
PASS inv:cite:L770:Ber07 (re-read paper.txt:L770-L770)
PASS inv:figure:5 (re-read paper.txt:L784-L784)
PASS inv:definition:2.1 (re-read paper.txt:L792-L792)
PASS inv:eq:2.2 (re-read paper.txt:L795-L795)
PASS inv:eq:2.3 (re-read paper.txt:L806-L806)
PASS inv:eq:2.4 (re-read paper.txt:L812-L812)
PASS inv:eq:2.5 (re-read paper.txt:L821-L821)
PASS inv:eq:2.6 (re-read paper.txt:L838-L838)
PASS inv:cite:L856:Mul67 (re-read paper.txt:L856-L856)
PASS inv:theorem:2.2 (re-read paper.txt:L860-L860)
PASS inv:cite:L860:Mul67 (re-read paper.txt:L860-L860)
PASS inv:eq:2.7 (re-read paper.txt:L863-L863)
PASS inv:figure:6 (re-read paper.txt:L871-L871)
PASS inv:figure:7 (re-read paper.txt:L907-L907)
PASS inv:lemma:2.3 (re-read paper.txt:L943-L943)
PASS inv:eq:2.8 (re-read paper.txt:L945-L945)
PASS inv:proof:L956 (re-read paper.txt:L956-L956)
PASS inv:heading:L958 (re-read paper.txt:L958-L958)
PASS inv:cite:L962:Ber07 (re-read paper.txt:L962-L962)
PASS inv:definition:2.4 (re-read paper.txt:L985-L985)
PASS inv:figure:8 (re-read paper.txt:L993-L993)
PASS inv:definition:2.5 (re-read paper.txt:L1014-L1014)
PASS inv:figure:9 (re-read paper.txt:L1034-L1034)
PASS inv:definition:2.6 (re-read paper.txt:L1083-L1083)
PASS inv:eq:2.10 (re-read paper.txt:L1087-L1087)
PASS inv:proposition:2.7 (re-read paper.txt:L1112-L1112)
PASS inv:proof:L1120 (re-read paper.txt:L1120-L1120)
PASS inv:figure:10 (re-read paper.txt:L1129-L1129)
PASS inv:lemma:2.8 (re-read paper.txt:L1134-L1134)
PASS inv:eq:2.11 (re-read paper.txt:L1136-L1136)
PASS inv:heading:L1148 (re-read paper.txt:L1148-L1148)
PASS inv:definition:2.9 (re-read paper.txt:L1157-L1157)
PASS inv:eq:2.13 (re-read paper.txt:L1172-L1172)
PASS inv:figure:11 (re-read paper.txt:L1176-L1176)
PASS inv:lemma:2.10 (re-read paper.txt:L1204-L1204)
PASS inv:proof:L1212 (re-read paper.txt:L1212-L1212)
PASS inv:L149:planar-map-conventions (re-read paper.txt:L149-L157)
PASS inv:L184:ust-map (re-read paper.txt:L184-L184)
PASS inv:L185:directed-planar-map (re-read paper.txt:L185-L197)
PASS inv:L198:contour-exploration (re-read paper.txt:L198-L209)
PASS inv:L234:directed-ust-map (re-read paper.txt:L234-L237)
PASS inv:L251:directed-cycle (re-read paper.txt:L251-L253)
PASS inv:L255:main-results-list (re-read paper.txt:L255-L293)
PASS inv:L295:mating-of-trees-overview (re-read paper.txt:L295-L328)
PASS inv:L335:uist-limit (re-read paper.txt:L335-L364)
PASS inv:L365:xk-yk-setup (re-read paper.txt:L365-L377)
PASS inv:L396:fuist-orientation (re-read paper.txt:L396-L405)
PASS inv:L407:fuist-remark (re-read paper.txt:L407-L412)
FAIL inv:L414:xk-def: after the split of the x_k / e_k definitions (F13, F14) the item is realised by def:xVertex only; def:xk-yk-ek no longer contains it (Fix F24)
PASS inv:L420:busemann-heuristic (re-read paper.txt:L420-L434)
PASS inv:L445:thm1.5-strategy (re-read paper.txt:L445-L451)
PASS inv:L459:thm1.6-constant (re-read paper.txt:L459-L462)
PASS inv:L470:footnote3 (re-read paper.txt:L470-L479)
PASS inv:L493:thm1.7-1.8-strategy (re-read paper.txt:L493-L525)
PASS inv:L533:models-overview (re-read paper.txt:L533-L555)
PASS inv:L568:On-notation (re-read paper.txt:L568-L569)
PASS inv:L632:dms-remark (re-read paper.txt:L632-L635)
PASS inv:L644:finite-map-remarks (re-read paper.txt:L644-L650)
PASS inv:L651:thm1.10-1.12-strategy (re-read paper.txt:L651-L661)
PASS inv:L720:section2-roadmap (re-read paper.txt:L720-L755)
PASS inv:L775:planar-map-boundary (re-read paper.txt:L775-L789)
PASS inv:L892:loop-orientation (re-read paper.txt:L892-L894)
PASS inv:L894:properties-1-3 (re-read paper.txt:L894-L917)
PASS inv:L919:characterization-remark (re-read paper.txt:L919-L920)
PASS inv:L921:triangle-terminology (re-read paper.txt:L921-L940)
PASS inv:L967:section22-recall (re-read paper.txt:L958-L969)
PASS inv:L970:half-edge-map (re-read paper.txt:L970-L983)
PASS inv:L1007:mullin-map-term (re-read paper.txt:L1007-L1013)
PASS inv:L1042:arc-determines-corners (re-read paper.txt:L1042-L1046)
PASS inv:L1047:uniform-mullin-map (re-read paper.txt:L1047-L1047)
PASS inv:L1048:st-map-as-mullin-map (re-read paper.txt:L1048-L1054)
PASS inv:L1056:bijection-claim (re-read paper.txt:L1056-L1061)
PASS inv:L1062:contour-exploration-mullin (re-read paper.txt:L1062-L1070)
PASS inv:L1074:mullin-map-boundaries (re-read paper.txt:L1074-L1081)
PASS inv:L1105:def26-examples (re-read paper.txt:L1105-L1110)
PASS inv:L1123:size-notation (re-read paper.txt:L1123-L1124)
PASS inv:L1185:half-edges-unoriented (re-read paper.txt:L1185-L1186)
PASS inv:L1188:orientation-remarks (re-read paper.txt:L1188-L1198)
PASS inv:L1200:uniform-directed-mullin-map (re-read paper.txt:L1200-L1202)

## 3. Fixes

Conventions: unless a block starts with `NODE:` / `ITEM:` it contains only the changed `FIELD: value` lines; every
other field is unchanged. Where DEPS change, the full set of EDGE lines of the node is given.

### F1 thm:1.5

Delete the EDGE line(s) to `thm:1.5#admissible-sequence` (and remove it from DEPS): `thm:1.5#proof` already depends on it
directly and `thm:1.5#uniqueness` consumes it; the root edge is a transitive shortcut with a footnote locator.

```
SOURCE_CONCLUSION: almost surely there exists a unique function X: Z -> Z with X(0) = 0 such that: for all k,k' in Z and every sequence (w_j), j in Z+, of distinct vertices of M_{0,inf} such that for each j both x_k and x_k' can be joined to w_j by a directed path in the directed FUIST map, X(k') - X(k) = SDP(x_k',w_j) - SDP(x_k,w_j) for every sufficiently large j (1.5); (AUTO-8) in addition there is a measurable omega -> X(omega) that is almost surely this function
DEPS: thm:1.5#proof, def:IsBusemann, def:walkLaw
EDGE: thm:1.5#proof | source/paper.txt#thm1.5@L445-L451 | proof owned by slice C (Prop 3.5, Lemma 3.2, Cor 3.8); includes thm:1.5#admissible-sequence
EDGE: def:IsBusemann | source/paper.txt#thm1.5@L436-L443 | the property
EDGE: def:walkLaw | source/paper.txt#thm1.5@L436-L436 | the almost sure statement and the laws refer to the one-sided simple random walk that encodes the FUIST map
NOTE: S1-Q5: local finiteness of M_{0,inf} is implicit. Eq (1.5). Quantifier: one a.s. event for all (k,k',(w_j)); the threshold in j depends on k,k',(w_j). Measurability of the version is part of the Lean statement (AUTO-8) and is handled in slice C. Footnote 3 (non-vacuity of the quantification) is thm:1.5#admissible-sequence, reached through thm:1.5#proof.
```

### F2 thm:1.6

No DEPS change (decision: no edge to `thm:1.5`; see header answer 2). Slice F consumers must discharge `hB`.

```
SOURCE_CONCLUSION: under the local Skorokhod topology on R, as k -> infinity, k^{-2/3} X(floor(k t)), t in R, converges in law to a stochastic process X from R to R such that X|[0,inf) and X(-.)|[0,inf) are i.i.d. strictly stable mean zero 3/2-stable Levy processes with only upward jumps; (AUTO-13) X(-.)|[0,inf) is read as the cadlag left-limit version s -> X((-s)-) (glued on R as in wholeLineGlueZero); (R4 Q1) the common law of the two halves is a strictly 3/2-stable mean zero upward Levy law mu, existentially quantified
NOTE: Does not depend on thm:1.5 in the Lean form (hypotheses hX, hB; AUTO-8): the source proof (L526-L527) uses only Thms 1.7 and 1.8 and the statement needs only def:IsBusemann. Theorem 1.5 (thm:1.5#measurable-version) discharges hX, hB at every consumer of this root; consumers must record that discharge. S1-Q6. R4 Q1. AUTO-13.
```

### F3 thm:1.7.1

Replace the EDGE line to `def:walkLaw`.

```
SOURCE_HYPOTHESES: X the Busemann function (AUTO-8: any measurable X: (N -> Step) -> Z -> Z whose value X(omega) satisfies the Busemann property of Theorem 1.5 for almost every omega)
SOURCE_QUANTIFIERS: X (measurable, almost surely Busemann); the family of increments over k in Z
EDGE: def:walkLaw | source/paper.txt#thm1.7.1@L466-L466 | the almost sure statement and the laws refer to the one-sided simple random walk that encodes the FUIST map
```

### F4 thm:1.7.2

Replace the EDGE line to `def:walkLaw`.

```
SOURCE_HYPOTHESES: X the Busemann function (AUTO-8: any measurable X: (N -> Step) -> Z -> Z whose value X(omega) satisfies the Busemann property of Theorem 1.5 for almost every omega)
SOURCE_QUANTIFIERS: X (measurable, almost surely Busemann); the two classes k >= 1 and k <= 0
EDGE: def:walkLaw | source/paper.txt#thm1.7.2@L468-L469 | the almost sure statement and the laws refer to the one-sided simple random walk that encodes the FUIST map
```

### F5 thm:1.7.3

Replace the EDGE line to `def:walkLaw`.

```
SOURCE_HYPOTHESES: X the Busemann function (AUTO-8: any measurable X: (N -> Step) -> Z -> Z whose value X(omega) satisfies the Busemann property of Theorem 1.5 for almost every omega)
SOURCE_QUANTIFIERS: X (measurable, almost surely Busemann); then c_1; then x in R+
EDGE: def:walkLaw | source/paper.txt#thm1.7.3@L485-L485 | the almost sure statement and the laws refer to the one-sided simple random walk that encodes the FUIST map
```

### F6 thm:1.7.4

Replace the EDGE line to `def:walkLaw`.

```
SOURCE_HYPOTHESES: X the Busemann function (AUTO-8: any measurable X: (N -> Step) -> Z -> Z whose value X(omega) satisfies the Busemann property of Theorem 1.5 for almost every omega)
SOURCE_QUANTIFIERS: X (measurable, almost surely Busemann); then almost surely for all k in Z<=0
EDGE: def:walkLaw | source/paper.txt#thm1.7.4@L490-L490 | the almost sure statement and the laws refer to the one-sided simple random walk that encodes the FUIST map
```

### F7 thm:1.8

```
SOURCE_HYPOTHESES: X the Busemann function (AUTO-8: any measurable X: (N -> Step) -> Z -> Z whose value X(omega) satisfies the Busemann property of Theorem 1.5 for almost every omega)
SOURCE_QUANTIFIERS: X (measurable, almost surely Busemann); then c_2; then x -> infinity
```

### F8 thm:1.12

```
SOURCE_HYPOTHESES: Z = (L,R) a two-sided planar Brownian motion as in Definition 1.11 (L, R independent bi-infinite one-dimensional Brownian motions, L(0) = R(0) = 0); (G_{0,n}, E_{G_{0,n}}) the induced 2-mated-CRT map of Z on the points 1,...,n
```

### F9 prop:2.7

```
SOURCE_HYPOTHESES: n in Z+; f1 = Definition 2.1 from walks of n steps from (0,0) with increments (2.1) to Mullin triangulations of size n; f2 = Definition 2.4 from Mullin triangulations of size n to Mullin maps of size n; f3 = Definition 2.6 from Mullin maps of size n to such walks; Mullin maps are the intrinsic maps of Definition 2.5 read with the simple-arc repair (AUTO-3: the clockwise arc of the external boundary from C^1 to C^2 is a simple path) and are taken up to isomorphism (R1, AUTO-1)
SOURCE_CONCLUSION: f1, f2, f3 are bijections between walks of n steps, Mullin triangulations of size n and isomorphism classes of intrinsic Mullin maps of size n; in full (AUTO-1): (a) for every walk xs, f2 f1(xs) is an intrinsic Mullin map of size n and f3 f2 f1(xs) = xs; (b) every intrinsic Mullin map m has an encoding walk of length s(m) and is isomorphic to f2 f1 f3(m); (c) f3 is invariant under isomorphism of intrinsic Mullin maps
```

### F10 lem:2.10

```
SOURCE_HYPOTHESES: n in Z+; m_n = (M,T,C^1,C^2,v,e) a uniform Mullin map of size n (R1/AUTO-1: the Mullin map f2 f1 of a uniform walk of n steps; by Proposition 2.7 uniform over isomorphism classes of intrinsic Mullin maps of size n); conditioning is on the isomorphism class of the unmarked data (M,T,C^1,C^2)
NOTE: Proof paragraph L1212: "Follows directly from Definitions 2.5 and 2.9". The source states uniformity of v and of e separately; the Lean anchor proves the stronger joint statement (the pair of indices is uniform on the product), which is a modelling choice approved with the anchor and is not a source hypothesis.
```

### F11 lem:2.10#marking-count

```
NOTE: SOURCE_GAP: (no S1 ID) the proof of Lemma 2.10 is the single sentence "Follows directly from Definitions 2.5 and 2.9" (L1212); the count of Mullin maps with given unmarked data, (arc edges + 1)(half edges + 1), and the passage from this count to conditional uniformity under the bijection of Proposition 2.7 are not written in the source. Lean: second conjunct (pairs of indices uniform). S1 re-marking check.
```

### F12 def:mullin-map-boundaries

```
SOURCE_CONCLUSION: lower-left (resp. upper-left) = edges of the arc from x_1 to x_2 before (resp. after) v when traversing it from x_1 to x_2; lower-right = half edges visited after e (not including e) when started from C^2 and going around the boundary clockwise; upper-right = half edges visited before e (including e) in the same traversal; when e is empty all half edges are after e (all lower-right, upper-right empty); #D = number of edges or half edges of D; for m = f2(t) these correspond to the lower-left, upper-left, lower-right, upper-right arcs (yellow, red, purple, blue) of t
NOTE: Macro reading from source/arxiv-2609.22514v1/prelim.tex L213: \plr (underlined, lower-right) = after e not including e; \pur (overlined, upper-right) = before e including e. The extractor's text had the two swapped. The correspondence with the arcs of t (L1080-1081) is the step lem:2.8#boundary-correspondence. def:MMap.encodingWalk rules (3),(4) are already correct (upper-right gives (0,1), lower-right gives (0,-1)).
```

### F13 def:xk-yk-ek

Replacement record (the vertices x_k, k >= 1, and the edges e_k are defined from M_{0,inf} of Definition 1.4 and move to `def:xVertex`; this removes the hidden cycle with `def:FutureVertex`).

```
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
TOPOLOGY_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: -
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: S1: indexing consistent with Lemma 2.20 (x_{-k} = (k+1)-th vertex). The edges e_k and the vertices x_k for k >= 1 (L414-L419) are defined from M_{0,inf} of Definition 1.4 and are in def:xVertex; keeping them here made this node and def:FutureVertex mutually dependent. Consumers that use x_k for k >= 1 must cite def:xVertex.
```

### F14 def:xVertex

```
STATEMENT_SOURCE: source/paper.txt#xk-yk-ek@L378-L419
SOURCE_CONCLUSION: x_0 = terminal vertex of e_0; x_{-(k-1)} = k-th vertex on the left boundary branch from x_0 (k in Z+); for k in Z+, e_k = k-th edge on the right branch from y_0 (endpoints y_{k-1}, y_k) and x_k = the unique endpoint inside M_{0,inf} of the edge of M_{-inf,inf} that crosses e_k, which is the vertex of the k-th half edge of the FUI Mullin map enumerated in the order away from lambda_0 (L1895-L1905); the x_k with non-positive subscript are distinct, those with positive subscript need not be, and may coincide with some x_{-l}, l >= 0
DEPS: def:xk-yk-ek, def:FutureVertex, def:fui-mullin-map
EDGE: def:xk-yk-ek | source/paper.txt#xk-yk-ek@L414-L419 | y_{k-1} and the right branch define e_k; x_0 and the left branch give x_{-k}
EDGE: def:FutureVertex | source/paper.txt#xk-yk-ek@L414-L417 | x_k is the endpoint of the crossing edge that lies in M_{0,inf}
EDGE: def:fui-mullin-map | source/paper.txt#xk-yk-ek@L414-L419 | R1 reading of x_k, k >= 1, as the vertex of the k-th half edge of the FUI Mullin map (identification at L1895-L1905, slice B)
```

### F15 thm:1.5#admissible-sequence

```
DEPS: def:FutureVertex, def:xk-yk-ek, def:xVertex, def:1.3
EDGE: def:FutureVertex | source/paper.txt#thm1.5-fn3@L471-L477 | the left branch is a directed path and tree edges not on it are doubly oriented
EDGE: def:xk-yk-ek | source/paper.txt#thm1.5-fn3@L478-L479 | w_j = x_{-K-j}, non-positive subscripts
EDGE: def:xVertex | source/paper.txt#thm1.5-fn3@L477-L478 | the branches start from x_k and x_k' for arbitrary k,k' in Z, including positive subscripts
EDGE: def:1.3 | source/paper.txt#thm1.5-fn3@L471-L476 | directed paths
```

### F16 def:FutureVertex

Replace the EDGE line to `def:fui-mullin-map`.

```
EDGE: def:fui-mullin-map | source/paper.txt#def1.4@L407-L409 | R1: the FUIST map is the part explored by the Mullin procedure after time 0, i.e. the walk-built FUI Mullin map of Section 2.7 with half edges deleted (slice B, L1879-L1905)
```

### F17 claim:st-map-mullin-map

Delete the EDGE line(s) to `thm:2.2`.

```
DEPS: def:MMap.IsMullin, def:MMap.size, def:1.2, def:orientation
EDGE: def:MMap.IsMullin | source/paper.txt#st-as-mullin@L1048-L1054 | the resulting six-tuple satisfies Definition 2.5 (no half edges, C^1 = C^2, v = terminal vertex of e, e empty)
EDGE: def:MMap.size | source/paper.txt#st-as-mullin@L1048-L1048 | the size is 2n (2 edges per edge of M, no half edges, degenerate arc)
EDGE: def:1.2 | source/paper.txt#st-as-mullin@L1190-L1192 | orientation of Definition 1.2
EDGE: def:orientation | source/paper.txt#st-as-mullin@L1190-L1192 | orientation of Definition 2.9
```

### F18 thm:2.2#construction

```
DEPS: def:MullinTriangulation.ofWalk, lem:2.3, claim:mullin-prop-1, claim:mullin-prop-3
EDGE: def:MullinTriangulation.ofWalk | source/paper.txt#thm2.2@L866-L868 | t_2n is the Mullin triangulation of Z
EDGE: lem:2.3 | source/paper.txt#thm2.2@L875-L878 | for a quadrant excursion min L = min R = 0 and L(2n) = R(2n) = 0, so all four boundary arcs are empty and every blue edge lies in two triangles
EDGE: claim:mullin-prop-1 | source/paper.txt#thm2.2@L875-L878 | colour of triangles and the unique red vertex of each blue triangle
EDGE: claim:mullin-prop-3 | source/paper.txt#thm2.2@L885-L886 | red edges form a spanning tree of the red vertices
```

### F19 claim:mullin-map-wellposed

```
STATEMENT_SOURCE: source/paper.txt#def2.4-wellposed@L985-L1006
PROOF_SOURCE: source/paper.txt#def2.4-wellposed@L985-L1006
SOURCE_CONCLUSION: a blue/purple triangle has a unique red vertex and a unique blue or purple edge; T is an ST on M; the lower-left and upper-left arcs together form a branch of T on the boundary; C^1, C^2 are the corners of the external face containing the starting edge and the active edge; the upper-right and lower-right arcs correspond to the black half edges on the boundary and e is well defined
```

### F20 def:ustWalkLaw

Replace the EDGE lines to `def:Step` and `thm:2.2`.

```
EDGE: def:Step | source/paper.txt#ust-map@L299-L303 | the walk has increments (1.2), started and stopped at the origin, in the closed first quadrant
EDGE: thm:2.2 | source/paper.txt#ust-map@L295-L303 | the UST map with n edges is encoded by (and, R1, built from) the walk through the Mullin bijection of Theorem 2.2
```

### F21 thm:1.6#joint-gluing

```
PROOF_SOURCE: source/paper.txt#thm1.6-proof@L526-L527
```

### F22 ext:whitt-fclt

```
SOURCE_HYPOTHESES: increments i.i.d. and independent of the index; P[xi >= x] regularly varying of index -alpha with alpha in (1,2) and the opposite tail of smaller order (spectrally positive case), mean zero (centering for alpha > 1)
SOURCE_CONCLUSION: the rescaled partial-sum processes converge in law in the J1 Skorokhod topology on D[0,inf) to a strictly alpha-stable Levy process with only upward jumps
NOTE: Cited as [Whi02, Theorems 4.5.1-4.5.3] (L527). The hypotheses are discharged at thm:1.6#positive-half (i.i.d. from 1.7.1 and 1.7.2, upper tail and mean zero from 1.8, lower tail from 1.7.3) and at thm:1.6#negative-half (reversed increments: tails from (1.9) and 1.7.4).
```

### F23 ext:mullin-bijection

```
SOURCE_CONCLUSION: the Mullin construction is a bijection between walks of 2n steps with increments (2.1), started and stopped at (0,0) and staying in the closed first quadrant, and ST maps with n edges (statement of Theorem 2.2)
NOTE: Cited as [Mul67, Ber07, She16] (Theorem 2.2 header, L860; L297, L758, L856). The generalised walks of Sections 2.1-2.2 are treated in the paper itself (Definitions 2.1, 2.4, 2.6, Proposition 2.7), not cited. R1: only the walk-to-map direction (injectivity) is formalized; surjectivity onto abstract ST maps is a coverage gap, not a Lean deliverable.
```

### F24 inv:L414:xk-def

```
ITEM: inv:L414:xk-def
KIND: definition
SOURCE: source/paper.txt#inv:L414:xk-def@L414-L419
DISPOSITION: NODE def:xVertex
REASON: e_k and x_k for k >= 1 (defined from M_{0,inf}; moved out of def:xk-yk-ek by F13/F14)
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-A/sonnet
REVIEWER: reviewer-A/sonnet
```

## 4. Remarks not requiring a fix

- Consumers of `def:xk-yk-ek` outside slice A that use positive subscripts (`lem:5.1#shifted-busemann`,
  `thm:6.4#shifted-busemann`, ...) already also cite `def:xVertex` or should; the orchestrator should grep after F13.
- `prop:2.7#bijections` is an assembly node with no Lean conjunct of its own; the root keeps direct edges to
  `prop:2.7#f3f2f1` and `prop:2.7#surjectivity` because conjuncts (a) and (b) of the anchor consume them directly, so
  those edges are not shortcuts.
- `prop:2.7#image-is-mullin`: the equality "size = n" for f2 f1(xs) is a counting step that plausibly consumes the arc
  lengths of Lemma 2.8; the source does not say so and the node is already tagged SOURCE_GAP, so no edge was added.
- `def:orientation -> def:mullinMap` is a Lean-carrier edge (R1) rather than a use in Definition 2.9's text; accepted
  because "Mullin map" in Definition 2.9 is also the image of Definition 2.4.
- `def:scalingPath` records the Lean variant `(k+1)^{-2/3} X(floor((k+1) t))` of the printed `k^{-2/3} X(floor(k t))`;
  harmless for the limit but it is a Lean-side modification noted in its NOTE (statement-audit matter, not topology).
- `thm:1.10`: the n = 1 case of `(log n)^{-5}` is recorded in NOTE only; PASS.
