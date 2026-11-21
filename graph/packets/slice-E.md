# Slice E packet: Section 5 (L3094-L3587)

## Nodes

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

## Coverage

ITEM: inv:heading:L3094
KIND: heading
SOURCE: source/paper.txt#heading-L3094@L3094-L3094
DISPOSITION: EXCLUDED
REASON: heading
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.1
KIND: display
SOURCE: source/paper.txt#eq-5.1@L3098-L3098
DISPOSITION: NODE eq:5.1
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.2
KIND: display
SOURCE: source/paper.txt#eq-5.2@L3102-L3102
DISPOSITION: NODE eq:5.2
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L3106:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L3106-BG25@L3106-L3106
DISPOSITION: NODE ext:bg25-tauberian, thm:1.8#apply-tauberian
REASON: the Tauberian result is used in the proof of Theorem 1.8
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L3108:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L3108-BG25@L3108-L3108
DISPOSITION: EXCLUDED
REASON: attribution/context: analogy with [BG25, Theorem 1.8]; not used as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L3109:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L3109-BG25@L3109-L3109
DISPOSITION: EXCLUDED
REASON: attribution/context: [BG25, Section 6] is the counterpart section; not used as an input
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:figure:24
KIND: display
SOURCE: source/paper.txt#figure-24@L3140-L3140
DISPOSITION: NODE lem:5.1#distance-identity
REASON: illustration of the four cases; the proof restates (5.7)-(5.10) in text, but the caption's remark that x_0^1=x_1^1 is also possible (the loop situation behind the S4-P3 SOURCE_GAP) appears only here, so the item is mapped to the node that carries that gap
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:5.1
KIND: lemma
SOURCE: source/paper.txt#lemma-5.1@L3155-L3155
DISPOSITION: NODE lem:5.1
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.3
KIND: display
SOURCE: source/paper.txt#eq-5.3@L3161-L3161
DISPOSITION: NODE lem:5.1#case-1, lem:5.1
REASON: display (5.3) is the case-(1) relation of Lemma 5.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.4
KIND: display
SOURCE: source/paper.txt#eq-5.4@L3165-L3165
DISPOSITION: NODE lem:5.1#case-2, lem:5.1
REASON: display (5.4) is the case-(2) relation of Lemma 5.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.5
KIND: display
SOURCE: source/paper.txt#eq-5.5@L3169-L3169
DISPOSITION: NODE lem:5.1#case-3, lem:5.1
REASON: display (5.5) is the case-(3) relation of Lemma 5.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.6
KIND: display
SOURCE: source/paper.txt#eq-5.6@L3173-L3173
DISPOSITION: NODE lem:5.1#case-4, lem:5.1
REASON: display (5.6) is the case-(4) relation of Lemma 5.1
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L3176
KIND: proof-region
SOURCE: source/paper.txt#proof-L3176@L3176-L3176
DISPOSITION: NODE lem:5.1#shifted-busemann, lem:5.1#mullin-step, lem:5.1#geodesics-persist, lem:5.1#distance-identity, lem:5.1#case-1, lem:5.1#case-2, lem:5.1#case-3, lem:5.1#case-4
REASON: proof of Lemma 5.1 split into shifted objects, the Mullin step, geodesic persistence, distance identity and four cases
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.7
KIND: display
SOURCE: source/paper.txt#eq-5.7@L3194-L3194
DISPOSITION: NODE lem:5.1#case-1
REASON: vertex/edge correspondence of case (1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.8
KIND: display
SOURCE: source/paper.txt#eq-5.8@L3207-L3207
DISPOSITION: NODE lem:5.1#case-2
REASON: vertex/edge correspondence of case (2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.9
KIND: display
SOURCE: source/paper.txt#eq-5.9@L3219-L3219
DISPOSITION: NODE lem:5.1#case-3
REASON: vertex/edge correspondence of case (3)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.10
KIND: display
SOURCE: source/paper.txt#eq-5.10@L3241-L3241
DISPOSITION: NODE lem:5.1#case-4
REASON: vertex/edge correspondence of case (4)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:5.2
KIND: lemma
SOURCE: source/paper.txt#lemma-5.2@L3259-L3259
DISPOSITION: NODE lem:5.2
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L3270
KIND: proof-region
SOURCE: source/paper.txt#proof-L3270@L3270-L3270
DISPOSITION: NODE lem:5.2#support, lem:5.2#same-law-identity, lem:5.2#marginals, lem:5.2#third-term, lem:5.2#fourth-term
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.12
KIND: display
SOURCE: source/paper.txt#eq-5.12@L3274-L3274
DISPOSITION: NODE lem:5.2#same-law-identity
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.13
KIND: display
SOURCE: source/paper.txt#eq-5.13@L3282-L3282
DISPOSITION: NODE lem:5.2#same-law-identity
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.15
KIND: display
SOURCE: source/paper.txt#eq-5.15@L3304-L3304
DISPOSITION: NODE lem:5.2#third-term
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.16
KIND: display
SOURCE: source/paper.txt#eq-5.16@L3310-L3310
DISPOSITION: NODE lem:5.2#third-term
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.17
KIND: display
SOURCE: source/paper.txt#eq-5.17@L3316-L3316
DISPOSITION: NODE lem:5.2#fourth-term
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.18
KIND: display
SOURCE: source/paper.txt#eq-5.18@L3321-L3321
DISPOSITION: NODE lem:5.2#fourth-term
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.19
KIND: display
SOURCE: source/paper.txt#eq-5.19@L3327-L3327
DISPOSITION: NODE eq:5.19
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.20
KIND: display
SOURCE: source/paper.txt#eq-5.20@L3333-L3333
DISPOSITION: NODE eq:5.20
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.23
KIND: display
SOURCE: source/paper.txt#eq-5.23@L3355-L3355
DISPOSITION: NODE eq:5.23
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.24
KIND: display
SOURCE: source/paper.txt#eq-5.24@L3359-L3359
DISPOSITION: NODE eq:5.25
REASON: (5.24) is the t=0 specialization giving (5.25)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.25
KIND: display
SOURCE: source/paper.txt#eq-5.25@L3365-L3365
DISPOSITION: NODE eq:5.25
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.26
KIND: display
SOURCE: source/paper.txt#eq-5.26@L3371-L3371
DISPOSITION: NODE eq:5.26
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.27
KIND: display
SOURCE: source/paper.txt#eq-5.27@L3376-L3376
DISPOSITION: NODE eq:5.27
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.28
KIND: display
SOURCE: source/paper.txt#eq-5.28@L3382-L3382
DISPOSITION: NODE eq:5.28
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.29
KIND: display
SOURCE: source/paper.txt#eq-5.29@L3388-L3388
DISPOSITION: NODE eq:5.29
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:5.3
KIND: lemma
SOURCE: source/paper.txt#lemma-5.3@L3401-L3401
DISPOSITION: NODE lem:5.3
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L3402
KIND: proof-region
SOURCE: source/paper.txt#proof-L3402@L3402-L3402
DISPOSITION: NODE lem:5.3#left-cut-vertices, lem:5.3#left-nonneg, lem:5.3#left-slln, lem:5.3#special-times, lem:5.3#right-nonpos, lem:5.3#right-slln
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.31
KIND: display
SOURCE: source/paper.txt#eq-5.31@L3405-L3405
DISPOSITION: NODE lem:5.3#left-slln
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.32
KIND: display
SOURCE: source/paper.txt#eq-5.32@L3410-L3410
DISPOSITION: NODE lem:5.3#left-slln
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.33
KIND: display
SOURCE: source/paper.txt#eq-5.33@L3422-L3422
DISPOSITION: NODE lem:5.3#right-slln
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.34
KIND: display
SOURCE: source/paper.txt#eq-5.34@L3428-L3428
DISPOSITION: NODE lem:5.3#right-slln
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.35
KIND: display
SOURCE: source/paper.txt#eq-5.35@L3433-L3433
DISPOSITION: NODE lem:5.3#special-times
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:5.4
KIND: lemma
SOURCE: source/paper.txt#lemma-5.4@L3445-L3445
DISPOSITION: NODE lem:5.4
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L3446
KIND: proof-region
SOURCE: source/paper.txt#proof-L3446@L3446-L3446
DISPOSITION: NODE lem:5.4#differentiable, lem:5.4#second-order, ext:durrett-chf
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L3446:Dur19
KIND: citation
SOURCE: source/paper.txt#cite-L3446-Dur19@L3446-L3446
DISPOSITION: NODE ext:durrett-chf, lem:5.4#differentiable
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.37
KIND: display
SOURCE: source/paper.txt#eq-5.37@L3455-L3455
DISPOSITION: NODE lem:5.4#differentiable
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.38
KIND: display
SOURCE: source/paper.txt#eq-5.38@L3459-L3459
DISPOSITION: NODE lem:5.4#second-order
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:lemma:5.5
KIND: lemma
SOURCE: source/paper.txt#lemma-5.5@L3464-L3464
DISPOSITION: NODE lem:5.5
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L3465
KIND: proof-region
SOURCE: source/paper.txt#proof-L3465@L3465-L3465
DISPOSITION: NODE lem:5.5#taylor-coefficients, lem:5.5#g-vanish, lem:5.5#iterated-case-1, lem:5.5#markov-bound
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.39
KIND: display
SOURCE: source/paper.txt#eq-5.39@L3467-L3467
DISPOSITION: NODE lem:5.5#taylor-coefficients
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.40
KIND: display
SOURCE: source/paper.txt#eq-5.40@L3471-L3471
DISPOSITION: NODE lem:5.5#taylor-coefficients
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.41
KIND: display
SOURCE: source/paper.txt#eq-5.41@L3479-L3479
DISPOSITION: NODE lem:5.5#taylor-coefficients
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.42
KIND: display
SOURCE: source/paper.txt#eq-5.42@L3488-L3488
DISPOSITION: NODE lem:5.5#g-vanish
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.43
KIND: display
SOURCE: source/paper.txt#eq-5.43@L3494-L3494
DISPOSITION: NODE lem:5.5#g-vanish
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.44
KIND: display
SOURCE: source/paper.txt#eq-5.44@L3501-L3501
DISPOSITION: NODE lem:5.5#iterated-case-1
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.45
KIND: display
SOURCE: source/paper.txt#eq-5.45@L3507-L3507
DISPOSITION: NODE lem:5.5#iterated-case-1
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:proof:L3518
KIND: proof-region
SOURCE: source/paper.txt#proof-L3518@L3518-L3518
DISPOSITION: NODE thm:1.8#proof, thm:1.8#mean-zero, thm:1.8#R-expansion, thm:1.8#branch-selection, thm:1.8#wG-minus, thm:1.8#wG-minus-negative, thm:1.8#rv-expansions, thm:1.8#apply-tauberian, thm:1.8#same-constant, thm:1.8#real-x-transfer
REASON: proof of Theorem 1.8 split into assembly and steps
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.47
KIND: display
SOURCE: source/paper.txt#eq-5.47@L3522-L3522
DISPOSITION: NODE thm:1.8#R-expansion
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.49
KIND: display
SOURCE: source/paper.txt#eq-5.49@L3536-L3536
DISPOSITION: NODE thm:1.8#branch-selection
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.50
KIND: display
SOURCE: source/paper.txt#eq-5.50@L3540-L3540
DISPOSITION: NODE thm:1.8#wG-minus
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:eq:5.51
KIND: display
SOURCE: source/paper.txt#eq-5.51@L3553-L3553
DISPOSITION: NODE thm:1.8#wG-minus
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L3555:Dur19
KIND: citation
SOURCE: source/paper.txt#cite-L3555-Dur19@L3555-L3555
DISPOSITION: NODE ext:durrett-chf, thm:1.8#wG-minus
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:cite:L3580:BG25
KIND: citation
SOURCE: source/paper.txt#cite-L3580-BG25@L3580-L3580
DISPOSITION: NODE ext:bg25-tauberian, thm:1.8#apply-tauberian
REASON: represented by the listed node(s)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3105:strategy
KIND: proof-region
SOURCE: source/paper.txt#L3105-strategy@L3111-L3131
DISPOSITION: EXCLUDED
REASON: overview of the strategy of Section 5 (announces Lemmas 5.1-5.5); all substantive claims are proved in the lemmas. The sentence that F,G are power series in t^{1/2},s^{1/2} (L3121) is never proved or used (S4-T1)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3132:setting
KIND: proof-region
SOURCE: source/paper.txt#L3132-setting@L3132-L3135
DISPOSITION: EXCLUDED
REASON: section-wide setting (all maps coupled through one walk Z): recorded as H0 in the SOURCE_HYPOTHESES of consuming nodes; supplied by def:walkLaw, def:shifted-maps, thm:1.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3149:mullin-step-infinite
KIND: proof-region
SOURCE: source/paper.txt#L3149-mullin-step-infinite@L3149-L3154
DISPOSITION: NODE lem:5.1#mullin-step
REASON: one step of the Mullin procedure also works for t_{0,inf}, t_{1,inf} (carrier change finite -> infinite)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3257:law-lead-in
KIND: proof-region
SOURCE: source/paper.txt#L3257-law-lead-in@L3257-L3258
DISPOSITION: NODE lem:5.1#shifted-busemann
REASON: X^1 has the same law as X by stationarity of Z (used in Lemma 5.2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3264:eq-5.11
KIND: display
SOURCE: source/paper.txt#L3264-eq-5.11@L3264-L3268
DISPOSITION: NODE lem:5.2
REASON: (5.11) is the statement of Lemma 5.2
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3292:eq-5.14
KIND: display
SOURCE: source/paper.txt#L3292-eq-5.14@L3292-L3294
DISPOSITION: NODE lem:5.2#marginals
REASON: (5.14) marginals of X^1 increments
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3299:term-split
KIND: proof-region
SOURCE: source/paper.txt#L3299-term-split@L3299-L3323
DISPOSITION: NODE lem:5.2#third-term, lem:5.2#fourth-term
REASON: the case splits on z for the third and fourth terms
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3336:smoothness
KIND: proof-region
SOURCE: source/paper.txt#L3336-smoothness@L3335-L3337
DISPOSITION: NODE eq:5.20#smooth
REASON: c and G^- smooth near 0 (Theorem 1.7(3))
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3342:eq-5.21
KIND: display
SOURCE: source/paper.txt#L3342-eq-5.21@L3342-L3345
DISPOSITION: NODE eq:5.21
REASON: two-variable functional equation
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3351:eq-5.22
KIND: display
SOURCE: source/paper.txt#L3351-eq-5.22@L3351-L3353
DISPOSITION: NODE eq:5.23
REASON: (5.22) is the s=0 specialization giving (5.23)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3395:eq-5.30
KIND: display
SOURCE: source/paper.txt#L3395-eq-5.30@L3395-L3397
DISPOSITION: NODE eq:5.30
REASON: (F-1)^2=-R+o(R)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3398:r-preview
KIND: proof-region
SOURCE: source/paper.txt#L3398-r-preview@L3398-L3400
DISPOSITION: EXCLUDED
REASON: announcement of Lemmas 5.4 and 5.5
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3451:eq-5.36
KIND: display
SOURCE: source/paper.txt#L3451-eq-5.36@L3451-L3452
DISPOSITION: NODE lem:5.4#differentiable
REASON: (5.36) derivative formulas
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3513:eq-5.46
KIND: display
SOURCE: source/paper.txt#L3513-eq-5.46@L3513-L3515
DISPOSITION: NODE lem:5.5#markov-bound
REASON: (5.46) Markov/stationarity chain of inequalities
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3518:mean-zero
KIND: proof-region
SOURCE: source/paper.txt#L3518-mean-zero@L3518-L3519
DISPOSITION: NODE thm:1.8#mean-zero
REASON: mean zero from Lemma 5.4
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3524:branch
KIND: proof-region
SOURCE: source/paper.txt#L3524-branch@L3524-L3526
DISPOSITION: NODE thm:1.8#branch-selection
REASON: continuity, conjugation symmetry and choice of w_F,w_G (S4-P2)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3527:eq-5.48
KIND: display
SOURCE: source/paper.txt#L3527-eq-5.48@L3527-L3534
DISPOSITION: NODE thm:1.8#branch-selection
REASON: (5.48)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3538:p-G-minus
KIND: proof-region
SOURCE: source/paper.txt#L3538-p-G-minus@L3538-L3556
DISPOSITION: NODE thm:1.8#wG-minus
REASON: p_G^- and G^- as characteristic function (5.50)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3557:wG-negative
KIND: proof-region
SOURCE: source/paper.txt#L3557-wG-negative@L3557-L3566
DISPOSITION: NODE thm:1.8#wG-minus-negative
REASON: w_G^- strictly negative
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3566:integer-valued
KIND: proof-region
SOURCE: source/paper.txt#L3566-integer-valued@L3566-L3576
DISPOSITION: NODE thm:1.8#rv-expansions
REASON: characteristic functions of X(-1)+1 and X(1)1{X(1)>=0}
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3573:eq-5.52
KIND: display
SOURCE: source/paper.txt#L3573-eq-5.52@L3573-L3576
DISPOSITION: NODE thm:1.8#rv-expansions
REASON: (5.52)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3582:sign-choice
KIND: proof-region
SOURCE: source/paper.txt#L3582-sign-choice@L3582-L3585
DISPOSITION: NODE thm:1.8#same-constant
REASON: choice of + in the +-; Im(w_F)=Im(w_G)<0
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

ITEM: inv:L3586:transfer
KIND: proof-region
SOURCE: source/paper.txt#L3586-transfer@L3586-L3587
DISPOSITION: NODE thm:1.8#real-x-transfer
REASON: from Tauberian conclusion to (1.8),(1.9); implicit
COVERAGE_STATUS: REVIEWED
EXTRACTOR: extractor-E/sonnet
REVIEWER: reviewer-E/sonnet

## Report

**Slice E (§5, source/paper.txt L3094-L3587), extractor-E/sonnet.**

- Source ranges read: paper.txt L3094-L3587 in full (plus L3588-3595 boundary); Exponent.tex (heads of sections, labels, and the displays for (5.1)-(5.2), Lemma 5.1/5.2, (5.21)-(5.30) cross-checked against S4's sympy-verified forms); `review/source-audit/S4.md` in full; `graph/INVENTORY.md` slice E rows; `graph/anchor-table.md` (no anchor is owned by E; thm:1.8 is a slice-A anchor and E owns only `thm:1.8#proof`); packets A-D for IDs only.
- Nodes: 56 (53 ordinary: 2 displays/definitions, lemmas `lem:5.1`-`lem:5.5` and `lem:5.2`..., step/application nodes, assembly `thm:1.8#proof`; 3 externals). Edges (EDGE lines): 185. No frozen anchors owned, no route nodes (no alternative routes in §5).
- Coverage: 85 items (62 inventory items of slice E + 23 added `inv:Lnnn:slug` items for unnumbered displays and proof paragraphs); 78 mapped to nodes, 7 EXCLUDED (heading L3094; Figure 24; cites [BG25, Thm 1.8] and [BG25, Sec 6]; the §5 strategy paragraph; the section-wide setting paragraph (recorded as H0 in consuming nodes); the r-preview L3398). Inventory display numbers follow the transcript; displays missing from the inventory ((5.11),(5.14),(5.21),(5.22),(5.30),(5.36),(5.46),(5.48),(5.52)) were added as extra items.
- Cross-slice edges (to IDs not owned by E): `thm:1.5`, `thm:1.5#measurable-version`, `def:IsBusemann`, `def:walkLaw`, `def:xk-yk-ek`, `def:shifted-maps`, `def:fui-mullin-map`, `def:fui-mullin-map#increasing-union`, `def:fui-mullin-triangulation`, `def:MullinTriangulation.ofWalk` (Definition 2.1), `lem:2.20`, `def:3.1`, `lem:3.2`, `def:simultaneousRunningMinTimes`, `def:3.3#T-k`, `lem:3.4`, `prop:3.5`, `def:3.7`, `cor:3.9`, `cor:3.10`, `lem:3.11`, `eq:4.3`, `lem:4.2`, `thm:1.7.1`-`thm:1.7.4` (statement nodes), `ext:strong-markov-walk`. All were checked to exist as NODE lines in packets A-D.
- Alternate routes: none.
- SOURCE_GAP nodes: `lem:5.1#shifted-busemann` (S4 B.2 process-level law and a.s.-for-all-shifts premise), `lem:5.1#distance-identity`, `lem:5.1#case-3`, `lem:5.1#case-4` (S4-P3), `lem:5.2#same-law-identity` (independence of Z(1) and X^1), `lem:5.3#special-times` (S4-P1), `thm:1.8#branch-selection` (S4-P2), `thm:1.8#real-x-transfer` (S4 B.7: ceilings). S4-P4 (Durrett direction) is recorded in `ext:durrett-chf` and `lem:5.4#differentiable` NOTE (not a source gap in topology).
- New `ext:` IDs: none outside the spec table. Owned (first cited here): `ext:bg25-tauberian`, `ext:durrett-chf`, and `ext:slln` (defined here because packets A-D do not define it; the orchestrator should dedupe if another slice also defines it).
- Uncertainty list: (1) the statement of `ext:bg25-tauberian` Case 2 is transcribed from the paper's use and S4 B.7, not read from [BG25]; (2) `lem:5.1#case-3/4` depend on both `lem:5.1#geodesics-persist` and `lem:5.1#distance-identity` (a modeling choice to isolate S4-P3); (3) typos read as corrected: R(-t)=conj R(t) (5.27) and the lost conjugation bars in (5.48), (5.52); the printed (5.21) terms c(s), G^-(t) kept as printed; (4) `eq:5.20#smooth` and `lem:5.5#taylor-coefficients` depend on `thm:1.7.3` for term-by-term differentiation/moments, an inferred but standard edge; (5) node IDs `eq:5.k` follow the compiled-PDF numbering as in the inventory (differs from the TeX label order); (6) no node was made for the unused "power series in t^{1/2}" claim (S4-T1), excluded with reason; (7) `lem:5.2` lists `thm:1.7.1` directly in addition to via sub-steps (consumer use at the independence factorization).
- Confirmation: no Lean evidence was sought (no Lean files, proof bodies, status, axioms or `DirectedUST/Internal`/`Infrastructure`/`review/plans`/`tools/ref` were read), no anchor ABI was edited or inferred (E owns no frozen anchors), and no file other than `graph/packets/slice-E.md` was changed (scratch scripts only in the session scratchpad).
