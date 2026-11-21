# Slice E topology review

REVIEWER: reviewer-E/sonnet
SLICE: E (`source/paper.txt:L3094-L3587`, Section 5; records with `EXTRACTOR: extractor-E/sonnet`)
DATE: 2026-11-21

## 0. Header

Scope: all 56 node records with `EXTRACTOR: extractor-E/sonnet` in the merged `DEPGRAPH.md` (53 ordinary, 3 external: `ext:bg25-tauberian`, `ext:durrett-chf`, `ext:slln`) and all 85 coverage records of `DEPGRAPH_COVERAGE.md` with that extractor.

Spans re-read: `source/paper.txt` L3094-L3587 in full, with every formula taken from `source/arxiv-2609.22514v1/Exponent.tex` (Lemma 5.1 four cases and (5.7)-(5.10); (5.11)-(5.18); (5.19)-(5.30); Lemmas 5.3-5.5 and (5.31)-(5.46); the proof of Thm 1.8, (5.47)-(5.52) and the closing sentence); `Intro.tex` L150-L185 (Thms 1.7, 1.8); `Increments.tex` L55-L75 and the proof of Lemma 4.2 (tau_k, eta_k, the blue triangle at x_k); `review/source-audit/S4.md` in full; `graph/EXTRACTION_SPEC.md`; `graph/INVENTORY.md` (every slice-E row against the coverage items: none missing); `graph/reviews/slice-A.review.md`, `slice-D.review.md`, `global-notes.md` (AUTO-8 form, Lemma 3.2 ruling); the merged records of every cross-slice target of slice E (`lem:3.2`, `prop:3.5#cut-vertices`, `def:3.1`, `def:3.3#T-k`, `lem:2.20`, `cor:3.8`-`3.10`, `lem:3.11`, `lem:4.2`, `eq:4.3`, `eq:4.3#active-edge-times`, `def:xVertex`, `def:xk-yk-ek`, `def:shifted-maps`, `thm:1.5#measurable-version`, `thm:1.7.1`-`1.7.4`, `thm:1.8`). No Lean file, proof body, status, `Internal/`, `Infrastructure/`, `review/plans/` or `tools/ref/` was read.

Mechanical checks (script): every DEPS entry has exactly one EDGE and conversely (56/56 consistent); every DEPS target exists in the merged graph; no cycle inside slice E; every EDGE locator has the form `source/paper.txt#anchor@Lx-Ly`. By hand I re-derived (5.21) term by term from (5.11), (5.23) and (5.25) from (5.21), the R-forms in (5.29), the r_1 coefficient, and checked (5.48)-(5.52) against the TeX (including conjugation bars lost in the transcript).

Tally: nodes 56 = 19 PASS + 37 FAIL; coverage items 85 = 84 PASS + 1 FAIL; 38 fixes (F1-F37 for nodes, F38 for coverage), no new nodes.

### Rulings on the extractor's uncertainty list

1. `ext:bg25-tauberian` (statement not read from [BG25]): accepted, PASS. The premises (nonnegative integer valued, E X=c_1>0, expansion 1+i c_1 t+c_2 abs(t)^(1+nu)+o with c_2 for t>0 and conj(c_2) for t<0, c_2 non-real) and the conclusion (Im c_2<0, P[X>R]=a R^(-1-nu)+o) are exactly what the paper uses at L3577-L3587 and what S4 B.7 matched to the Lean-side Tauberian statement. The explicit a=-(1/sqrt(2 pi)) Im(c_2) at nu=1/2 is not printed in the paper; the global reviewer should compare it with [BG25, Prop 6.1] (the shared-constant argument needs only that a depends on c_2 through Im c_2).
2. `lem:5.1#case-3/#case-4` depending on both `#geodesics-persist` and `#distance-identity`: accepted. The case nodes use persistence for P_(-1), P_1 and the distance node for P_0; the edges are not merely transitive. (The distance node's own edges are corrected in F5.)
3. Typos read as corrected: R(-t)=conj R(t) (5.27) correct; (5.48) conj(w_F) for t<0 correct; (5.52) first line: the node has the conjugation pattern REVERSED (TeX: conj(w_F) for t>0, w_F for t<0, because F(-t)=conj F(t)), see F33. The printed (5.21) (c(s) in the third and G^-(t) in the fifth term) is correct as printed.
4. `eq:5.20#smooth` and `lem:5.5#taylor-coefficients` depending on `thm:1.7.3`: `eq:5.20#smooth` correct (the source cites the exponential tail there); `lem:5.5#taylor-coefficients` must depend on `eq:5.20#smooth` instead (F24).
5. `eq:5.k` numbering: accepted (compiled-PDF numbering; (5.12)-(5.18) are absorbed in `lem:5.2#*`, (5.22)/(5.24) in `eq:5.23`/`eq:5.25`).
6. S4-T1 (power series in t^(1/2)): exclusion in `inv:L3105:strategy` accepted; never used.
7. `lem:5.2` listing `thm:1.7.1`: kept (needed to factorize the left-hand side 4P[(-X(-1),X(1))=(x,y)]=4f(x)g(y)), with corrected edge text; `lem:5.2 -> lem:5.1` is merely transitive and is deleted (F15).

### Answers to the points flagged for this review

- **AUTO-8 premise.** 34 nodes about X (`eq:5.1`, `lem:5.2`, `thm:1.8#proof` and the boilerplate nodes) state "X the Busemann function of Theorem 1.5", dropping that X is any measurable map, a.s. Busemann (as the frozen `thm:1.7.x`, `thm:1.8` carry it), and X^k is not tied to the same rule. Lemma 5.2 applies Thm 1.7(1),(2),(4) to X^1, so `lem:5.1#shifted-busemann` must state that X^1 (= the rule applied to the shifted walk) is measurable, a.s. Busemann, with the law of the process X, and `lem:5.2#third-term`/`#fourth-term` need the direct edge to it (F2, F13, F14).
- **Lemma 3.2 / criticality ruling.** Consumers of `lem:3.2` in slice E are `lem:5.1#case-1`, `lem:5.3#left-nonneg`, `lem:5.3#right-nonpos` (plus the supplier `lem:5.3#left-cut-vertices`, which cites `prop:3.5` instead of `prop:3.5#cut-vertices`). None takes the criticality of lambda_(T_k) from `prop:3.5#cut-vertices`: fixed in F6, F16, F17, F20.
- **Lemma 5.1 (four cases, S4 B.1, S4-P3).** (5.3)-(5.6) and (5.7)-(5.10) are transcribed correctly in all four case nodes. Defects: case (1) tacitly asserts P_(-1)=P^1_0, P_1=P^1_1 (needs Lemma 4.2 with tau_1=1, eta_1>1; add SOURCE_GAP) and lacks the criticality edge; `#distance-identity` cites `cor:3.9` (P_k visits u_(T_m) once) for "P_0 visits no vertex twice", which is Def 3.7; positive-index vertices x_1, x^1_1, x^1_2 need `def:xVertex`; the case-node anchors do not match their locators. The S4-P3 SOURCE_GAP tags on `#distance-identity`, `#case-3`, `#case-4` are correct. The AUTO-8 shifted function (S4 B.2) is the content of `#shifted-busemann`, repaired above.
- **Lemma 5.2 (5.11).** Structure right: the first two terms need only the marginals; the third and fourth need independence of the X^1 increments with k=-1,0,1 (resp. 0,1,2) and `thm:1.7.4` for X^1; the case splits match (5.15)-(5.18). The hidden premise (Z(1) independent of X^1; same law as processes) is tagged in `#same-law-identity`.
- **(5.13)-(5.30).** All displays re-derived and correct; only the AUTO-8 scoping of `lem:5.2` and the dependency repairs above.
- **Lemmas 5.3-5.5.** S4-P1 tagged correctly (`#special-times`); S4-P4 ([Dur19] direction) correct in `ext:durrett-chf` and `lem:5.4#differentiable`. Defects: criticality edges, def:xVertex and `eq:4.3#active-edge-times` for u_(T_n)=x_(-R(T_n)), the `lem:5.5#taylor-coefficients` edge.
- **Assembly of `thm:1.8#proof`.** The structure (`#rv-expansions` -> `#apply-tauberian` -> `#same-constant` -> `#real-x-transfer`, S4-P2, B.7, one shared constant) is right. Defects: the conjugation pattern of e^(it)F(-t) is reversed in `#rv-expansions` (F33) and `#apply-tauberian` states the sign for w_F instead of conj(w_F) (F34); `#same-constant` over-claims the explicit constant and r_3>0 (F35); `#wG-minus-negative` takes E X(1)=0 from Lemma 5.4 where the source uses (5.48) and [Dur19] (F32).

## 1. Node verdicts

FAIL eq:5.1: SOURCE_HYPOTHESES "X the Busemann function of Theorem 1.5" drops the AUTO-8 premise (measurable, a.s. Busemann version) (Fix F1)
PASS eq:5.2 [re-read L3102-L3102]
FAIL lem:5.1#shifted-busemann: AUTO-8 clause (X measurable, a.s. Busemann) missing and X^k not identified as the same rule on the shifted walk; the conclusion does not say that Theorem 1.7 applies to X^k (needed by lem:5.2#third-term/#fourth-term); counterpart vertices x^1_k for k>=1 need def:xVertex (def:xk-yk-ek note); PROOF_SOURCE anchor does not match the EDGE locators (Fix F2)
FAIL lem:5.1#mullin-step: SOURCE_HYPOTHESES mentions X/X^k although the node is purely about the maps t_{0,inf}, t_{1,inf}; reduce to the setting (Fix F3)
FAIL lem:5.1#geodesics-persist: missing DEPS def:xVertex (x_1) and cor:3.8 (the identification "P_{-1} is the same as P^1_{-2}" uses uniqueness of the leftmost infinite geodesic) (Fix F4)
FAIL lem:5.1#distance-identity: edge to cor:3.9 is wrong: Cor 3.9 says P_k visits u_{T_m} once, not that P_0 is a simple path; the source reason is the geodesic property of Def 3.7 (the node lacks def:3.7 although it uses it) (Fix F5)
FAIL lem:5.1#case-1: AUTO-8; Lemma 3.2 consumer: criticality of lambda_{T_1} must come from prop:3.5#cut-vertices (ruling of earlier slice reviews), with T_1=1 and u_1=x_{-1}; persistence of P_{-1},P_1 in the shifted map is asserted without argument and not tagged SOURCE_GAP; missing def:xVertex; STATEMENT/PROOF anchor does not match the EDGE locators (Fix F6)
FAIL lem:5.1#case-2: SOURCE_HYPOTHESES states X as "the Busemann function of Theorem 1.5", dropping the AUTO-8 premise (X measurable, a.s. Busemann) that the frozen Thms 1.7/1.8 carry; X^k is not tied to the same measurable rule; missing DEPS def:xVertex (x_1, x^1_1, x^1_2); STATEMENT/PROOF anchor does not match the EDGE locators (Fix F7)
FAIL lem:5.1#case-3: SOURCE_HYPOTHESES states X as "the Busemann function of Theorem 1.5", dropping the AUTO-8 premise (X measurable, a.s. Busemann) that the frozen Thms 1.7/1.8 carry; X^k is not tied to the same measurable rule; missing DEPS def:xVertex (x_1, x^1_1, x^1_2); STATEMENT/PROOF anchor does not match the EDGE locators (Fix F8)
FAIL lem:5.1#case-4: SOURCE_HYPOTHESES states X as "the Busemann function of Theorem 1.5", dropping the AUTO-8 premise (X measurable, a.s. Busemann) that the frozen Thms 1.7/1.8 carry; X^k is not tied to the same measurable rule; missing DEPS def:xVertex (x_1, x^1_1, x^1_2); STATEMENT/PROOF anchor does not match the EDGE locators (Fix F9)
FAIL lem:5.1: SOURCE_HYPOTHESES states X as "the Busemann function of Theorem 1.5", dropping the AUTO-8 premise (X measurable, a.s. Busemann) that the frozen Thms 1.7/1.8 carry; X^k is not tied to the same measurable rule (Fix F10)
PASS lem:5.2#support [re-read L3270-L3272]
FAIL lem:5.2#same-law-identity: SOURCE_HYPOTHESES states X as "the Busemann function of Theorem 1.5", dropping the AUTO-8 premise (X measurable, a.s. Busemann) that the frozen Thms 1.7/1.8 carry; X^k is not tied to the same measurable rule (Fix F11)
FAIL lem:5.2#marginals: SOURCE_HYPOTHESES states X as "the Busemann function of Theorem 1.5", dropping the AUTO-8 premise (X measurable, a.s. Busemann) that the frozen Thms 1.7/1.8 carry; X^k is not tied to the same measurable rule (Fix F12)
FAIL lem:5.2#third-term: SOURCE_HYPOTHESES states X as "the Busemann function of Theorem 1.5", dropping the AUTO-8 premise (X measurable, a.s. Busemann) that the frozen Thms 1.7/1.8 carry; X^k is not tied to the same measurable rule; Thm 1.7(1)/(4) is applied to X^1, so a direct edge to lem:5.1#shifted-busemann (the node that carries the AUTO-8 premise for X^1) is missing (Fix F13)
FAIL lem:5.2#fourth-term: SOURCE_HYPOTHESES states X as "the Busemann function of Theorem 1.5", dropping the AUTO-8 premise (X measurable, a.s. Busemann) that the frozen Thms 1.7/1.8 carry; X^k is not tied to the same measurable rule; Thm 1.7(1)/(4) is applied to X^1, so a direct edge to lem:5.1#shifted-busemann (the node that carries the AUTO-8 premise for X^1) is missing (Fix F14)
FAIL lem:5.2: AUTO-8 premise not stated; DEPS lem:5.1 is merely transitive (lem:5.2#same-law-identity consumes it; the first two terms of (5.13) are read off from (5.14) only); the edge to thm:1.7.1 is correct but its role (factorizing the LHS 4P[(-X(-1),X(1))=(x,y)]=4f(x)g(y), and the right-hand terms) must be recorded (Fix F15)
PASS eq:5.19 [re-read L3327-L3327]
PASS eq:5.20 [re-read L3333-L3333]
PASS eq:5.20#smooth [re-read L3335-L3337]
PASS eq:5.21 [re-read L3338-L3345]
PASS eq:5.23 [re-read L3347-L3356]
PASS eq:5.25 [re-read L3357-L3369]
PASS eq:5.26 [re-read L3371-L3371]
PASS eq:5.27 [re-read L3373-L3376]
PASS eq:5.28 [re-read L3378-L3383]
PASS eq:5.29 [re-read L3385-L3390]
PASS eq:5.30 [re-read L3391-L3395]
FAIL lem:5.3#left-cut-vertices: consumer of the critical-edge premise: must cite prop:3.5#cut-vertices (not prop:3.5) per the earlier-slice ruling; distinctness / k_n -> infinity needs def:xVertex; X is not used (SOURCE_HYPOTHESES boilerplate) (Fix F16)
FAIL lem:5.3#left-nonneg: SOURCE_HYPOTHESES states X as "the Busemann function of Theorem 1.5", dropping the AUTO-8 premise (X measurable, a.s. Busemann) that the frozen Thms 1.7/1.8 carry; X^k is not tied to the same measurable rule; Lemma 3.2 consumer: criticality of lambda_{T_k} must be taken from prop:3.5#cut-vertices (Fix F17)
FAIL lem:5.3#left-slln: SOURCE_HYPOTHESES states X as "the Busemann function of Theorem 1.5", dropping the AUTO-8 premise (X measurable, a.s. Busemann) that the frozen Thms 1.7/1.8 carry; X^k is not tied to the same measurable rule (Fix F18)
FAIL lem:5.3#special-times: SOURCE_HYPOTHESES states X as "the Busemann function of Theorem 1.5", dropping the AUTO-8 premise (X measurable, a.s. Busemann) that the frozen Thms 1.7/1.8 carry; X^k is not tied to the same measurable rule (Fix F19)
FAIL lem:5.3#right-nonpos: SOURCE_HYPOTHESES states X as "the Busemann function of Theorem 1.5", dropping the AUTO-8 premise (X measurable, a.s. Busemann) that the frozen Thms 1.7/1.8 carry; X^k is not tied to the same measurable rule; Lemma 3.2 consumer: criticality must come from prop:3.5#cut-vertices; the identification u_{T_n}=x_{-R(T_n)} (future vertex) needs eq:4.3#active-edge-times and def:xVertex (Fix F20)
FAIL lem:5.3#right-slln: SOURCE_HYPOTHESES states X as "the Busemann function of Theorem 1.5", dropping the AUTO-8 premise (X measurable, a.s. Busemann) that the frozen Thms 1.7/1.8 carry; X^k is not tied to the same measurable rule (Fix F21)
FAIL lem:5.3: SOURCE_HYPOTHESES states X as "the Busemann function of Theorem 1.5", dropping the AUTO-8 premise (X measurable, a.s. Busemann) that the frozen Thms 1.7/1.8 carry; X^k is not tied to the same measurable rule (Fix F22)
PASS lem:5.4#differentiable [re-read L3446-L3456]
PASS lem:5.4#second-order [re-read L3456-L3461]
FAIL lem:5.4: SOURCE_HYPOTHESES states X as "the Busemann function of Theorem 1.5", dropping the AUTO-8 premise (X measurable, a.s. Busemann) that the frozen Thms 1.7/1.8 carry; X^k is not tied to the same measurable rule (Fix F23)
FAIL lem:5.5#taylor-coefficients: the Taylor coefficients are read off from the smooth functions c, G^-: the direct dependency is eq:5.20#smooth (termwise differentiation); thm:1.7.3 is consumed there (extractor uncertainty 4: the edge is redundant and mis-targeted) (Fix F24)
PASS lem:5.5#g-vanish [re-read L3485-L3495]
FAIL lem:5.5#iterated-case-1: SOURCE_HYPOTHESES states X as "the Busemann function of Theorem 1.5", dropping the AUTO-8 premise (X measurable, a.s. Busemann) that the frozen Thms 1.7/1.8 carry; X^k is not tied to the same measurable rule (Fix F25)
FAIL lem:5.5#markov-bound: SOURCE_HYPOTHESES states X as "the Busemann function of Theorem 1.5", dropping the AUTO-8 premise (X measurable, a.s. Busemann) that the frozen Thms 1.7/1.8 carry; X^k is not tied to the same measurable rule (Fix F26)
FAIL lem:5.5: SOURCE_HYPOTHESES states X as "the Busemann function of Theorem 1.5", dropping the AUTO-8 premise (X measurable, a.s. Busemann) that the frozen Thms 1.7/1.8 carry; X^k is not tied to the same measurable rule (Fix F27)
FAIL thm:1.8#mean-zero: SOURCE_HYPOTHESES states X as "the Busemann function of Theorem 1.5", dropping the AUTO-8 premise (X measurable, a.s. Busemann) that the frozen Thms 1.7/1.8 carry; X^k is not tied to the same measurable rule (Fix F28)
FAIL thm:1.8#R-expansion: SOURCE_HYPOTHESES states X as "the Busemann function of Theorem 1.5", dropping the AUTO-8 premise (X measurable, a.s. Busemann) that the frozen Thms 1.7/1.8 carry; X^k is not tied to the same measurable rule (Fix F29)
FAIL thm:1.8#branch-selection: SOURCE_HYPOTHESES states X as "the Busemann function of Theorem 1.5", dropping the AUTO-8 premise (X measurable, a.s. Busemann) that the frozen Thms 1.7/1.8 carry; X^k is not tied to the same measurable rule (Fix F30)
FAIL thm:1.8#wG-minus: AUTO-8; edge to thm:1.7.4 is unnecessary here (-X(-1)<=1 concerns the other variable and is used in thm:1.8#rv-expansions, which already has it) (Fix F31)
FAIL thm:1.8#wG-minus-negative: AUTO-8; the source derives E[X(1)]=0 from (5.48) and [Dur19] ("by Lemma 5.3, (5.48) and [Dur19, Thm 3.3.18] again"), so the edge must go to thm:1.8#branch-selection, not lem:5.4 (the node NOTE itself says "via (5.48) and Dur19") (Fix F32)
FAIL thm:1.8#rv-expansions: AUTO-8; SOURCE_CONCLUSION has the conjugation pattern of e^{it}F(-t) reversed (the TeX has conj(w_F) for t>0, w_F for t<0; S4 B.7 agrees), which flips the sign of Im c_2 handed to the Tauberian step; edge to lem:5.4 is unnecessary (the expansion (5.48) has no linear term; the linear coefficient i is the factor e^{it}) (Fix F33)
FAIL thm:1.8#apply-tauberian: AUTO-8; SOURCE_CONCLUSION says "Im(w_F) and Im(w_G) have the sign dictated by Case 2", but c_2 for Y_F is conj(w_F) (source: Im(conj(w_F))=Im(w_G)<0); the sign must be stated for conj(w_F), otherwise the sign selection in thm:1.8#same-constant is wrong (Fix F34)
FAIL thm:1.8#same-constant: AUTO-8; SOURCE_CONCLUSION asserts the explicit value sqrt(r_3)/(2 sqrt(pi)) and r_3>0, which the source never establishes (it is an S4 by-product, S4-Q1) - an over-claim for a source-statement field; move to NOTE (Fix F35)
FAIL thm:1.8#real-x-transfer: SOURCE_HYPOTHESES states X as "the Busemann function of Theorem 1.5", dropping the AUTO-8 premise (X measurable, a.s. Busemann) that the frozen Thms 1.7/1.8 carry; X^k is not tied to the same measurable rule; the transfer uses the identification of the events with tails of Y_F, Y_G, defined in thm:1.8#rv-expansions (direct edge missing) (Fix F36)
FAIL thm:1.8#proof: SOURCE_HYPOTHESES drops the AUTO-8 premise (the frozen thm:1.8 is for every measurable, a.s.-Busemann X); DEPS thm:1.8#same-constant is merely transitive (thm:1.8#real-x-transfer already concludes both tails with the same constant) (Fix F37)
PASS ext:bg25-tauberian [re-read external:BG25#prop6.1]
PASS ext:durrett-chf [re-read external:Dur19#thm3.3.18]
PASS ext:slln [re-read external:standard#strong-law]

## 2. Coverage verdicts

PASS inv:heading:L3094
PASS inv:eq:5.1
PASS inv:eq:5.2
PASS inv:cite:L3106:BG25
PASS inv:cite:L3108:BG25
PASS inv:cite:L3109:BG25
FAIL inv:figure:24: the Figure 24 caption (L3140ff.) is the only place admitting x^1_0=x^1_1 ("it is also possible that x_0^1=x_1^1"), the loop situation behind the S4-P3 SOURCE_GAP; per spec section 7 a figure whose content a proof relies on must be mapped, not plainly excluded (Fix F38)
PASS inv:lemma:5.1
PASS inv:eq:5.3
PASS inv:eq:5.4
PASS inv:eq:5.5
PASS inv:eq:5.6
PASS inv:proof:L3176
PASS inv:eq:5.7
PASS inv:eq:5.8
PASS inv:eq:5.9
PASS inv:eq:5.10
PASS inv:lemma:5.2
PASS inv:proof:L3270
PASS inv:eq:5.12
PASS inv:eq:5.13
PASS inv:eq:5.15
PASS inv:eq:5.16
PASS inv:eq:5.17
PASS inv:eq:5.18
PASS inv:eq:5.19
PASS inv:eq:5.20
PASS inv:eq:5.23
PASS inv:eq:5.24
PASS inv:eq:5.25
PASS inv:eq:5.26
PASS inv:eq:5.27
PASS inv:eq:5.28
PASS inv:eq:5.29
PASS inv:lemma:5.3
PASS inv:proof:L3402
PASS inv:eq:5.31
PASS inv:eq:5.32
PASS inv:eq:5.33
PASS inv:eq:5.34
PASS inv:eq:5.35
PASS inv:lemma:5.4
PASS inv:proof:L3446
PASS inv:cite:L3446:Dur19
PASS inv:eq:5.37
PASS inv:eq:5.38
PASS inv:lemma:5.5
PASS inv:proof:L3465
PASS inv:eq:5.39
PASS inv:eq:5.40
PASS inv:eq:5.41
PASS inv:eq:5.42
PASS inv:eq:5.43
PASS inv:eq:5.44
PASS inv:eq:5.45
PASS inv:proof:L3518
PASS inv:eq:5.47
PASS inv:eq:5.49
PASS inv:eq:5.50
PASS inv:eq:5.51
PASS inv:cite:L3555:Dur19
PASS inv:cite:L3580:BG25
PASS inv:L3105:strategy
PASS inv:L3132:setting
PASS inv:L3149:mullin-step-infinite
PASS inv:L3257:law-lead-in
PASS inv:L3264:eq-5.11
PASS inv:L3292:eq-5.14
PASS inv:L3299:term-split
PASS inv:L3336:smoothness
PASS inv:L3342:eq-5.21
PASS inv:L3351:eq-5.22
PASS inv:L3395:eq-5.30
PASS inv:L3398:r-preview
PASS inv:L3451:eq-5.36
PASS inv:L3513:eq-5.46
PASS inv:L3518:mean-zero
PASS inv:L3524:branch
PASS inv:L3527:eq-5.48
PASS inv:L3538:p-G-minus
PASS inv:L3557:wG-negative
PASS inv:L3566:integer-valued
PASS inv:L3573:eq-5.52
PASS inv:L3582:sign-choice
PASS inv:L3586:transfer

## 3. Fixes

Conventions: a block with `DEPS:` replaces the node's DEPS and lists ALL of its EDGE lines (they replace every existing EDGE line of the node); other field lines replace only those fields; fields not shown are unchanged.

### F1 eq:5.1

```
SOURCE_HYPOTHESES: X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0 (H0)
```

### F2 lem:5.1#shifted-busemann

```
PROOF_SOURCE: source/paper.txt#lem5.1-proof@L3176-L3258
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann); Z started at (0,0)
SOURCE_CONCLUSION: a.s., simultaneously for all k>=0 (one common probability-one event, countable intersection), (m_{k,inf},E_{k,inf}) is the same measurable function of the shifted walk as (m_{0,inf},E_{0,inf}) is of Z, hence has the law of (m_{0,inf},E_{0,inf}); X^k := the rule X applied to the shifted walk is a.s. the Busemann function of (m_{k,inf},E_{k,inf}) normalized X^k(0)=0 (existence and a.s. uniqueness by Theorem 1.5), and the process (X^k(j))_{j in Z} has the same law as the process (X(j))_{j in Z} (as processes, not coordinatewise), so that Theorem 1.7(1)-(4) in the AUTO-8 form apply to X^k; the shifted vertices x^1_k,y^1_k and leftmost geodesics P^1_k are the counterparts of x_k,y_k,P_k
DEPS: def:shifted-maps, def:fui-mullin-map, thm:1.5, thm:1.5#measurable-version, def:xk-yk-ek, def:3.7, ext:strong-markov-walk, def:xVertex
EDGE: def:shifted-maps | source/paper.txt#lem5.1-setup@L3111-L3113 | m_{1,inf},E_{1,inf} are the shifted maps
EDGE: def:fui-mullin-map | source/paper.txt#lem5.1-setup@L3111-L3113 | m_{0,inf},E_{0,inf} are the FUI Mullin maps
EDGE: thm:1.5 | source/paper.txt#lem5.1-setup@L3113-L3115 | existence of the Busemann function for (m_{1,inf},E_{1,inf}) via equality in law with the unshifted pair
EDGE: thm:1.5#measurable-version | source/paper.txt#lem5.1-setup@L3113-L3115 | X^1 is a measurable function of the shifted map, so equality in law of maps gives equality in law of Busemann functions
EDGE: def:xk-yk-ek | source/paper.txt#lem5.1-proof@L3181-L3187 | counterpart vertices x^1_k,y^1_k in t_{1,inf} (existence by stationarity)
EDGE: def:3.7 | source/paper.txt#lem5.1-proof@L3181-L3187 | counterpart leftmost infinite geodesics P^1_k in the shifted map
EDGE: ext:strong-markov-walk | source/paper.txt#lem5.1-setup@L3111-L3113 | the walk shifted by one step (minus Z(1)) is a simple random walk independent of Z(1); stationarity of Z
EDGE: def:xVertex | source/paper.txt#lem5.1-proof@L3181-L3187 | counterpart vertices x^1_k, k>=1, of the future vertices x_k in t_{1,inf} (def:xk-yk-ek only gives k<=0)
```

### F3 lem:5.1#mullin-step

```
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection
```

### F4 lem:5.1#geodesics-persist

```
DEPS: lem:4.2, eq:4.3, def:xk-yk-ek, lem:5.1#mullin-step, def:xVertex, cor:3.8
EDGE: lem:4.2 | source/paper.txt#lem5.1-proof@L3219-L3222 | Lemma 4.2 applied: tau_1,eta_1>1 gives geodesics of the shifted map
EDGE: eq:4.3 | source/paper.txt#lem5.1-proof@L3219-L3221 | definition of tau_1,eta_1
EDGE: def:xk-yk-ek | source/paper.txt#lem5.1-proof@L3219-L3222 | the vertices x_{+-1} whose geodesics are tracked
EDGE: lem:5.1#mullin-step | source/paper.txt#lem5.1-proof@L3213-L3216 | the case-(3)/(4) identifications of shifted vertices and the edge e
EDGE: def:xVertex | source/paper.txt#lem5.1-proof@L3222-L3226 | x_1 (positive subscript) is a future vertex, defined in def:xVertex, not def:xk-yk-ek
EDGE: cor:3.8 | source/paper.txt#lem5.1-proof@L3224-L3228 | uniqueness of the leftmost infinite directed geodesic P^1_{-2}, P^1_1 (resp. P^1_{-1}, P^1_2) in the shifted map, used to identify P_{-1}, P_1 with it
```

### F5 lem:5.1#distance-identity

delete the EDGE line(s) to `cor:3.9` (the block lists the full remaining set).

```
DEPS: lem:5.1#geodesics-persist, cor:3.10, lem:3.11, lem:5.1#mullin-step, def:3.7
EDGE: lem:5.1#geodesics-persist | source/paper.txt#lem5.1-proof@L3223-L3226 | P_{-1} and P_1 identified with shifted geodesics
EDGE: cor:3.10 | source/paper.txt#lem5.1-proof@L3226-L3233 | coalescence of geodesics and Busemann differences are path-length differences
EDGE: lem:3.11 | source/paper.txt#lem5.1-proof@L3226-L3233 | time-pair chain: geodesics from x_{+-1} do not use the new dart e
EDGE: lem:5.1#mullin-step | source/paper.txt#lem5.1-proof@L3213-L3216 | e and E_{0,inf}=E_{1,inf} union {e} (5.9),(5.10)
EDGE: def:3.7 | source/paper.txt#lem5.1-proof@L3226-L3233 | P_0 does not visit a vertex twice because every finite segment of an infinite directed geodesic is a geodesic; this is the only property used for the "best choice" argument
```

### F6 lem:5.1#case-1

```
STATEMENT_SOURCE: source/paper.txt#lem5.1-proof@L3189-L3202
PROOF_SOURCE: source/paper.txt#lem5.1-proof@L3189-L3202
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann); Z(1)-Z(0) as stated: (-1,0): red triangle with red vertices x_{-1},x_0 and blue vertex y_0; e the directed red edge on dL t_{0,inf} from x_0 to x_{-1}
DEPS: lem:5.1#mullin-step, lem:5.1#shifted-busemann, cor:3.10, def:3.1, lem:3.2, def:3.7, prop:3.5#cut-vertices, def:3.3#T-k, lem:2.20, lem:4.2, eq:4.3, def:xVertex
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
NOTE: S4 B.1 (1): verified numerically (6.4k walks). Display (5.7). SOURCE_GAP: S4 B.1(1): "P_{-1} is the same as P^1_0" and "P_1 is the same as P^1_1" are asserted without argument (E_{0,inf}=E_{1,inf} union {e} with a new dart e); they follow from Lemma 4.2 (tau_1=1, eta_1>1). Criticality of lambda_1 (premise of Lemma 3.2) is taken from prop:3.5#cut-vertices with T_1=1.
```

### F7 lem:5.1#case-2

```
STATEMENT_SOURCE: source/paper.txt#lem5.1-proof@L3203-L3212
PROOF_SOURCE: source/paper.txt#lem5.1-proof@L3203-L3212
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann); Z(1)-Z(0) as stated: (0,-1): blue triangle with red vertex x_0 and blue vertices y_0,y_1; no new oriented edge
DEPS: lem:5.1#mullin-step, lem:5.1#shifted-busemann, cor:3.10, def:3.7, def:xVertex
EDGE: lem:5.1#mullin-step | source/paper.txt#lem5.1-proof@L3203-L3212 | the step of the Mullin procedure producing the stated triangle and edge e
EDGE: lem:5.1#shifted-busemann | source/paper.txt#lem5.1-proof@L3203-L3212 | counterpart objects x^1_k,P^1_k and the normalized X^1
EDGE: cor:3.10 | source/paper.txt#lem5.1-proof@L3203-L3212 | Busemann differences read off from the coalescing geodesics; normalization X(0)=X^1(0)=0
EDGE: def:3.7 | source/paper.txt#lem5.1-proof@L3207-L3210 | P_k leftmost infinite geodesic
EDGE: def:xVertex | source/paper.txt#lem5.1-proof@L3203-L3212 | x_1 (resp. x^1_1, x^1_2) are future vertices (positive subscripts): def:xVertex
```

### F8 lem:5.1#case-3

```
STATEMENT_SOURCE: source/paper.txt#lem5.1-proof@L3213-L3233
PROOF_SOURCE: source/paper.txt#lem5.1-proof@L3213-L3233
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann); Z(1)-Z(0) as stated: (1,0): red triangle with red vertices x_0,x^1_0 (x^1_0 not on dL t_{0,inf}) and blue vertex y_0; e the directed red edge from x_0 to x^1_0
DEPS: lem:5.1#mullin-step, lem:5.1#shifted-busemann, cor:3.10, lem:5.1#geodesics-persist, lem:5.1#distance-identity, def:xVertex
EDGE: lem:5.1#mullin-step | source/paper.txt#lem5.1-proof@L3213-L3233 | the step of the Mullin procedure producing the stated triangle and edge e
EDGE: lem:5.1#shifted-busemann | source/paper.txt#lem5.1-proof@L3213-L3233 | counterpart objects x^1_k,P^1_k and the normalized X^1
EDGE: cor:3.10 | source/paper.txt#lem5.1-proof@L3213-L3233 | Busemann differences read off from the coalescing geodesics; normalization X(0)=X^1(0)=0
EDGE: lem:5.1#geodesics-persist | source/paper.txt#lem5.1-proof@L3213-L3233 | P_{-1},P_1 are shifted geodesics
EDGE: lem:5.1#distance-identity | source/paper.txt#lem5.1-proof@L3213-L3233 | the shorter-of-two-choices argument for P_0
EDGE: def:xVertex | source/paper.txt#lem5.1-proof@L3213-L3233 | x_1 (resp. x^1_1, x^1_2) are future vertices (positive subscripts): def:xVertex
```

### F9 lem:5.1#case-4

```
STATEMENT_SOURCE: source/paper.txt#lem5.1-proof@L3234-L3256
PROOF_SOURCE: source/paper.txt#lem5.1-proof@L3234-L3256
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann); Z(1)-Z(0) as stated: (0,1): blue triangle with red vertex x_0 and blue vertices y_0,y^1_0 (y^1_0 not on dR t_{0,inf}); e the unique black edge of E_{0,inf} crossing the blue edge y_0 y^1_0
DEPS: lem:5.1#mullin-step, lem:5.1#shifted-busemann, cor:3.10, lem:5.1#geodesics-persist, lem:5.1#distance-identity, def:xVertex
EDGE: lem:5.1#mullin-step | source/paper.txt#lem5.1-proof@L3234-L3256 | the step of the Mullin procedure producing the stated triangle and edge e
EDGE: lem:5.1#shifted-busemann | source/paper.txt#lem5.1-proof@L3234-L3256 | counterpart objects x^1_k,P^1_k and the normalized X^1
EDGE: cor:3.10 | source/paper.txt#lem5.1-proof@L3234-L3256 | Busemann differences read off from the coalescing geodesics; normalization X(0)=X^1(0)=0
EDGE: lem:5.1#geodesics-persist | source/paper.txt#lem5.1-proof@L3234-L3256 | P_{-1},P_1 are shifted geodesics
EDGE: lem:5.1#distance-identity | source/paper.txt#lem5.1-proof@L3234-L3256 | the shorter-of-two-choices argument for P_0
EDGE: def:xVertex | source/paper.txt#lem5.1-proof@L3234-L3256 | x_1 (resp. x^1_1, x^1_2) are future vertices (positive subscripts): def:xVertex
```

### F10 lem:5.1

```
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
```

### F11 lem:5.2#same-law-identity

```
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
```

### F12 lem:5.2#marginals

```
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
```

### F13 lem:5.2#third-term

```
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
DEPS: thm:1.7.1, lem:5.2#marginals, thm:1.7.4, lem:5.2#same-law-identity, lem:5.1#shifted-busemann
EDGE: thm:1.7.1 | source/paper.txt#lem5.2-proof@L3295-L3312 | independence of X^1(-1)-X^1(-2) and -X^1(-1) and X^1(1)-X^1(-1)
EDGE: lem:5.2#marginals | source/paper.txt#lem5.2-proof@L3299-L3312 | laws f and g of the independent increments
EDGE: thm:1.7.4 | source/paper.txt#lem5.2-proof@L3300-L3301 | -X^1(-1)<=1 so z<=1
EDGE: lem:5.2#same-law-identity | source/paper.txt#lem5.2-proof@L3299-L3300 | the third term of (5.13)
EDGE: lem:5.1#shifted-busemann | source/paper.txt#lem5.2-proof@L3295-L3312 | Theorem 1.7(1) and (4) are applied to X^1 (not X); this needs X^1 measurable, a.s. Busemann, with the law of the process X
```

### F14 lem:5.2#fourth-term

```
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
DEPS: thm:1.7.1, lem:5.2#marginals, lem:5.2#same-law-identity, lem:5.1#shifted-busemann
EDGE: thm:1.7.1 | source/paper.txt#lem5.2-proof@L3295-L3323 | independence of -X^1(-1), X^1(1), X^1(2)-X^1(1)
EDGE: lem:5.2#marginals | source/paper.txt#lem5.2-proof@L3312-L3323 | laws f and g
EDGE: lem:5.2#same-law-identity | source/paper.txt#lem5.2-proof@L3312-L3313 | the fourth term of (5.13)
EDGE: lem:5.1#shifted-busemann | source/paper.txt#lem5.2-proof@L3295-L3323 | Theorem 1.7(1) and (4) are applied to X^1 (not X); this needs X^1 measurable, a.s. Busemann, with the law of the process X
```

### F15 lem:5.2

delete the EDGE line(s) to `lem:5.1` (the block lists the full remaining set).

```
SOURCE_HYPOTHESES: f,g as in (5.1) for X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8) (H0)
DEPS: lem:5.2#support, lem:5.2#same-law-identity, lem:5.2#marginals, lem:5.2#third-term, lem:5.2#fourth-term, thm:1.7.1
EDGE: lem:5.2#support | source/paper.txt#lem5.2-proof@L3270-L3272 | case x>1
EDGE: lem:5.2#same-law-identity | source/paper.txt#lem5.2-proof@L3273-L3291 | (5.12),(5.13) for x<=1
EDGE: lem:5.2#marginals | source/paper.txt#lem5.2-proof@L3292-L3298 | (5.14) used to turn the four probabilities into f,g expressions
EDGE: lem:5.2#third-term | source/paper.txt#lem5.2-proof@L3299-L3312 | third term
EDGE: lem:5.2#fourth-term | source/paper.txt#lem5.2-proof@L3312-L3323 | fourth term
EDGE: thm:1.7.1 | source/paper.txt#lem5.2-proof@L3295-L3298 | independence of -X(-1) and X(1) (left-hand side of (5.12) equals f(x)g(y)) and of the increments used in the third and fourth terms (the latter via the step nodes)
NOTE: S4 B.2: hand re-derivation matches (5.11) exactly. The first two terms (from cases (1),(2)) need no case split: P[(1,X^1(1)-1)=(x,y)]=1{x=1}g(y+1) and P[(-X^1(-1),0)=(x,y)]=f(x)1{y=0}. The left-hand side 4f(x)g(y) of (5.11) is obtained from (5.12) by Theorem 1.7(1) applied to X (independence of the k=0 and k=1 increments); the paper does not state this separately (it is part of the sentence at L3295-3298).
```

### F16 lem:5.3#left-cut-vertices

delete the EDGE line(s) to `prop:3.5` (the block lists the full remaining set).

```
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection
DEPS: lem:2.20, def:3.1, prop:3.5#cut-vertices, def:xVertex
EDGE: lem:2.20 | source/paper.txt#lem5.3-proof@L3412-L3414 | critical edge lambda_n with u_n=x_{-k}: identify u_n with the vertex x_{-k} on dL
EDGE: def:3.1 | source/paper.txt#lem5.3-proof@L3412-L3414 | boundary cut vertex u_n of a critical edge
EDGE: prop:3.5#cut-vertices | source/paper.txt#lem5.3-proof@L3412-L3414 | u_{T_m}, m>=1, are boundary cut vertices (lambda_{T_m} critical) and there are infinitely many; T_m strictly increasing
EDGE: def:xVertex | source/paper.txt#lem5.3-proof@L3412-L3414 | x_{-k} with non-positive subscript are pairwise distinct (so k_n -> infinity)
```

### F17 lem:5.3#left-nonneg

```
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
DEPS: lem:5.3#left-cut-vertices, lem:3.2, cor:3.10, def:3.7, prop:3.5#cut-vertices
EDGE: lem:5.3#left-cut-vertices | source/paper.txt#lem5.3-proof@L3414-L3416 | the cut vertices x_{-k_n}
EDGE: lem:3.2 | source/paper.txt#lem5.3-proof@L3414-L3416 | each boundary cut vertex is visited by P_0
EDGE: cor:3.10 | source/paper.txt#lem5.3-proof@L3416-L3417 | Busemann difference as d(x_0,x_{-k_n}) when x_{-k_n} on P_0 is non-negative
EDGE: def:3.7 | source/paper.txt#lem5.3-proof@L3414-L3416 | P_0 leftmost infinite geodesic from x_0
EDGE: prop:3.5#cut-vertices | source/paper.txt#lem5.3-proof@L3414-L3416 | criticality of lambda_{T_{m_n}} (premise of Lemma 3.2) for the cut vertices x_{-k_n}=u_{T_{m_n}}
```

### F18 lem:5.3#left-slln

```
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann); assume E abs(X(0)-X(-1)) = infinity
```

### F19 lem:5.3#special-times

```
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
```

### F20 lem:5.3#right-nonpos

```
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
DEPS: lem:5.3#special-times, lem:2.20, def:3.1, lem:3.2, eq:4.3, def:3.3#T-k, cor:3.10, prop:3.5#cut-vertices, eq:4.3#active-edge-times, def:xVertex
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
```

### F21 lem:5.3#right-slln

```
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann); assume E abs(X(1)-X(0)) = infinity
```

### F22 lem:5.3

```
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
```

### F23 lem:5.4

```
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
```

### F24 lem:5.5#taylor-coefficients

delete the EDGE line(s) to `thm:1.7.3` (the block lists the full remaining set).

```
DEPS: eq:5.26, eq:5.20, eq:5.28, eq:5.20#smooth
EDGE: eq:5.26 | source/paper.txt#lem5.5-proof@L3465-L3473 | R recalled (5.39)
EDGE: eq:5.20 | source/paper.txt#lem5.5-proof@L3467-L3473 | c and G^- (5.40)
EDGE: eq:5.28 | source/paper.txt#lem5.5-proof@L3474-L3482 | compare Taylor coefficients with (5.28)
EDGE: eq:5.20#smooth | source/paper.txt#lem5.5-proof@L3474-L3476 | termwise Taylor expansion of c and G^- (derivatives at 0 are the termwise sums) up to order 3; the exponential tail of Thm 1.7(3) enters only through this node
```

### F25 lem:5.5#iterated-case-1

```
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann); E_k={Z(j)-Z(j-1)=(-1,0) for 1<=j<=k}
```

### F26 lem:5.5#markov-bound

```
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann); r_3=0 assumed
```

### F27 lem:5.5

```
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
```

### F28 thm:1.8#mean-zero

```
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
```

### F29 thm:1.8#R-expansion

```
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
```

### F30 thm:1.8#branch-selection

```
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
```

### F31 thm:1.8#wG-minus

delete the EDGE line(s) to `thm:1.7.4` (the block lists the full remaining set).

```
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
DEPS: thm:1.7.3, eq:5.20#smooth, ext:durrett-chf, eq:5.20
EDGE: thm:1.7.3 | source/paper.txt#thm1.8-proof@L3546-L3549 | exponential tail of the negative part makes G^- smooth near 0
EDGE: eq:5.20#smooth | source/paper.txt#thm1.8-proof@L3546-L3549 | smoothness of G^-
EDGE: ext:durrett-chf | source/paper.txt#thm1.8-proof@L3555-L3557 | derivative of the characteristic function (of the truncated variable) is i times its mean
EDGE: eq:5.20 | source/paper.txt#thm1.8-proof@L3546-L3547 | definition of G^-
```

### F32 thm:1.8#wG-minus-negative

delete the EDGE line(s) to `lem:5.4` (the block lists the full remaining set).

```
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
DEPS: thm:1.8#wG-minus, lem:5.3, ext:durrett-chf, lem:5.1#case-1, lem:5.1#shifted-busemann, thm:1.8#branch-selection
EDGE: thm:1.8#wG-minus | source/paper.txt#thm1.8-proof@L3557-L3560 | w_G^-<=0; if w_G^-=0 then X(1)>=0
EDGE: lem:5.3 | source/paper.txt#thm1.8-proof@L3557-L3562 | integrability of X(1)
EDGE: ext:durrett-chf | source/paper.txt#thm1.8-proof@L3557-L3562 | E[X(1)]=0 from the characteristic function
EDGE: lem:5.1#case-1 | source/paper.txt#thm1.8-proof@L3562-L3566 | positive probability that X(1)=X^1(1)-1
EDGE: lem:5.1#shifted-busemann | source/paper.txt#thm1.8-proof@L3562-L3566 | X^1 has the same law as X, so X(1)=0 a.s. is impossible
EDGE: thm:1.8#branch-selection | source/paper.txt#thm1.8-proof@L3557-L3562 | E[X(1)]=0 is derived in the source from Lemma 5.3, (5.48) (no linear term in G(s)) and [Dur19], not from Lemma 5.4
```

### F33 thm:1.8#rv-expansions

delete the EDGE line(s) to `lem:5.4` (the block lists the full remaining set).

```
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
SOURCE_CONCLUSION: X(-1)+1 and X(1)1{X(1)>=0} take values in Z>=0; their characteristic functions are e^{it}F(-t) and G(s)-G^-(s)+p_G^-; e^{it}F(-t)=1+it+(conj(w_F)1{t>0}+w_F1{t<0})abs(t)^{3/2}+o(abs(t)^{3/2}) (bar on w_F for t>0, as in the TeX); G(s)-G^-(s)+p_G^-=1-i w_G^- s+(w_G1{s>0}+conj(w_G)1{s<0})abs(s)^{3/2}+o(abs(s)^{3/2})
DEPS: thm:1.8#branch-selection, thm:1.8#wG-minus, thm:1.7.4, eq:5.2
EDGE: thm:1.8#branch-selection | source/paper.txt#thm1.8-proof@L3566-L3576 | expansions (5.48) of F,G
EDGE: thm:1.8#wG-minus | source/paper.txt#thm1.8-proof@L3566-L3576 | expansion of G^- with linear coefficient i w_G^-
EDGE: thm:1.7.4 | source/paper.txt#thm1.8-proof@L3546-L3547 | X(-1)+1>=0, so X(-1)+1 is Z>=0-valued
EDGE: eq:5.2 | source/paper.txt#thm1.8-proof@L3566-L3571 | definition of F,G as characteristic functions
NOTE: Carrier change: increments -> N-valued random variables (the form hypotheses of [BG25, Prop 6.1] require). The linear term it comes from the factor e^{it}; the expansion (5.48) of F has no linear term, so mean zero of X(-1) is not an input here. TeX (Exponent.tex, display "F and G expansion variation") reads conj(w_F) for t>0 and w_F for t<0 (F(-t)=conj F(t)); the transcript lost the bars. Display (5.52).
```

### F34 thm:1.8#apply-tauberian

```
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
SOURCE_CONCLUSION: for Y_F=X(-1)+1 and Y_G=X(1)1{X(1)>=0} (Z>=0-valued, first moments c_1=1 and c_1=-w_G^->0, singular term abs(t)^{3/2} with non-real coefficient c_2=conj(w_F) for Y_F and c_2=w_G for Y_G, c_2 for t>0 and its conjugate for t<0): Case 2 gives Im(conj(w_F))<0 and Im(w_G)<0, and P[Y_F>R]=a_F R^{-3/2}+o(R^{-3/2}), P[Y_G>R]=a_G R^{-3/2}+o(R^{-3/2}) as R -> infinity (nu=1/2)
```

### F35 thm:1.8#same-constant

```
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
SOURCE_CONCLUSION: Im(conj(w_F))<0 and Im(w_G)<0 together with w_G=+-conj(w_F) force the sign +, so w_G=conj(w_F), Im(conj(w_F))=Im(w_G)<0 and the two Tauberian constants coincide: a_F=a_G
NOTE: S4-T2: the parenthetical "Prop 6.1 Case 2 implies Im(conj(w_F))=Im(w_G)<0" is reached by exactly this two-step argument (each Im<0 separately, then the sign). S4-Q1 (not in the source): the common value is c_mul=sqrt(r_3)/(2 sqrt(pi)) with r_3>0; r_3>0 and the explicit value are by-products of S4 and are not claimed here.
```

### F36 thm:1.8#real-x-transfer

```
SOURCE_HYPOTHESES: Section 5 setting: all maps coupled through one one-sided infinite simple random walk Z=(L,R) on Z^2 from (0,0) via the Mullin bijection; X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8), normalized X(0)=0; X^k the same rule applied to the walk shifted by k steps, a.s. the Busemann function of (m_{k,inf},E_{k,inf}) (see lem:5.1#shifted-busemann)
DEPS: thm:1.8#same-constant, thm:1.8#apply-tauberian, thm:1.8#rv-expansions
EDGE: thm:1.8#same-constant | source/paper.txt#thm1.8-proof@L3582-L3587 | common constant a
EDGE: thm:1.8#apply-tauberian | source/paper.txt#thm1.8-proof@L3577-L3587 | tails P[Y>R]
EDGE: thm:1.8#rv-expansions | source/paper.txt#thm1.8-proof@L3580-L3587 | Y_F=X(-1)+1 and Y_G=X(1)1{X(1)>=0}: the events {X(0)-X(-1)<=-x}={Y_F>ceil(x)} and {X(1)-X(0)>=x}={Y_G>ceil(x)-1} are read off from these variables
```

### F37 thm:1.8#proof

delete the EDGE line(s) to `thm:1.8#same-constant` (the block lists the full remaining set).

```
SOURCE_HYPOTHESES: X any measurable map (N -> Step) -> Z -> Z whose value satisfies the Busemann property (1.5) of Theorem 1.5 for almost every omega (AUTO-8)
DEPS: thm:1.8#mean-zero, thm:1.8#real-x-transfer
EDGE: thm:1.8#mean-zero | source/paper.txt#thm1.8-proof@L3518-L3519 | first sentence of the proof
EDGE: thm:1.8#real-x-transfer | source/paper.txt#thm1.8-proof@L3580-L3587 | tail estimates (1.8),(1.9) with a common constant
```

### F38 inv:figure:24

```
ITEM: inv:figure:24
KIND: display
SOURCE: source/paper.txt#figure-24@L3140-L3140
DISPOSITION: NODE lem:5.1#distance-identity
REASON: illustration of the four cases; the proof restates (5.7)-(5.10) in text, but the caption's remark that x_0^1=x_1^1 is also possible (the loop situation behind the S4-P3 SOURCE_GAP) appears only here, so the item is mapped to the node that carries that gap
COVERAGE_STATUS: PROPOSED
EXTRACTOR: extractor-E/sonnet
REVIEWER: -
```
