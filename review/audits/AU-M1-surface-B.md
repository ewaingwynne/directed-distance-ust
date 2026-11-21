# AU-M1-surface-B: statement audit of the probability carriers, premises and main theorems

Candidate: `.lake/probes/surface2/Surface.lean`
sha256 verified (recomputed, matches the launch message): `eb674f2b7c2b9cae5065f97bfea9ec90486271695c6817f91ee022840b77ee2f` (1490 lines).
Auditor: fresh Sonnet auditor, part B. Skill: `lean-statement-audit`. Hard rules: `briefs/_hard_rules.md`.
Transient probes (`.lake/probes/AU-B/`) were deleted at the end; commands and outcomes are listed in section 5.

Part B anchors: thm_1_5, thm_1_6, thm_1_7_1..4, thm_1_8, thm_1_10, thm_1_12, thm_6_1, thm_6_2, thm_6_4, prop_7_2, lemma_7_3.
(prop_7_1 belongs to part A; remarks on it are in section 4 only where it shares carriers.)

## 0. Summary

| item | count | result |
|---|---|---|
| anchors audited | 14 | 12 PASS, 2 FAIL (prop_7_2, lemma_7_3; MINOR, one local fix: finding B-1) |
| BLOCKER findings | 0 | |
| MAJOR findings | 0 | |
| MINOR findings | 4 (B-1..B-4) | B-1 is the only one that changes a frozen statement |
| NOTE items | 6 (B-5..B-10) | process / non-vacuity / conventions |
| definition groups (section 3) | 7 groups covering every probability-section declaration | 6 PASS, 1 FAIL (`IsCouplingSeq` in 3.7, B-1) |
| EXCESS binders | 1 (`IsCouplingSeq.hLR`, whole-path independence; reaches prop_7_2 as a conclusion field and lemma_7_3 as a premise) | all other binders SOURCE / STANDING / TYPING / RULED |

Answers to the points the launch message asked me to look at:

* AUTO-8 (Thms 1.6-1.8 over every measurable version; Thm 1.5 measurable version): sound. `thm_1_5.2` supplies `∃ X, Measurable X ∧ ∀ᵐ ω, IsBusemann ω (X ω)`, so the hypotheses `(hX, hB)` of 1.6-1.8 are inhabited once 1.5 is proved. A term-level composition probe compiled: `obtain ⟨X,hX,hB⟩ := thm_1_5.2; thm_1_6 X hX hB; thm_1_7_3 X hX hB`. By `thm_1_5.1` (a.s. uniqueness) any two measurable versions agree a.s., so "for every measurable version" is equivalent to the paper's "for the Busemann function". Non-vacuous provided `IsBusemann` is satisfiable, which is exactly the content of `thm_1_5`. PASS.
* One shared `c₂` in Thm 1.8: yes, a single `∃ c, 0 < c ∧ (asymptotic 1) ∧ (asymptotic 2)`.
* Constants vs `n`, `C` (6.1/6.2/6.4): `∃ c₃ c₄, 0<c₃ ∧ 0<c₄ ∧ ∀ n ≥ 2, ∀ C > 0` (6.1, 6.2); `∀ δ ∈ (0,1), ∃ A > 1, ∃ N, ∀ n ≥ N` (6.4). Matches the source quantifier order. PASS.
* "1 − O_n(n^{-p}) for every p": `p` is a theorem binder (1.10, 1.12) or `∀ p > 0` inside the conclusion (7.2, 7.3); the O is applied to the failure probability `P[¬event]`, equivalent to `P[event] = 1 − O(n^{-p})`.
* Prop 7.2 coupling order: one coupling sequence is chosen first (`∃ Ω P Z S L R, IsCouplingSeq ∧ ∀ p, ∃ c, …`), `c` depends on `p` after the coupling. Matches "There is a sequence of couplings … For each p there is c_du(p)". PASS modulo B-1.
* Lemma 7.3 reading: `∃ c₀ > 0` (after `b₀ b₁ p`), `∀` coupling sequences with `IsCouplingSeq` and `KMTMoment b₀ b₁`, `∀ c ≥ c₀`. Justified: c₀ must grow like `(p + b₁)/b₀`, so "depending only on p" in the source can only mean with the absolute KMT constants `b₀, b₁` fixed; the Lean form quantifies over all `(b₀, b₁)` and is therefore at least as strong. AUTO-10 is implemented exactly (`1 ≤ j` in `Cond3`). PASS modulo B-1.
* Non-vacuity of the Brownian premise: `IsTwoSidedPlanarBM` and `IsBrownianRealOn` in the candidate are byte-identical to `Infrastructure/Brownian/Planar.lean:30-36` and `Wiener.lean:318-321`; `exists_twoSidedPlanarBM` (Planar.lean:108) is landed. PASS.

## 1. Source reconstruction and anchors

Notation: `Bu` is the Busemann function. Source locators are to `source/arxiv-2609.22514v1/*.tex`.

### 1.0 Shared expansion of the Busemann premise (used by 1.6, 1.7, 1.8)

`hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)` expands (Surface.lean:1219-1226, 872-880, 858-870, 847-855) as:

| # | binder / conjunct | bin | citation |
|---|---|---|---|
| s1 | `X ω 0 = 0` | SOURCE | Intro.tex Thm 1.5 "such that Bu(0) is 0" |
| s2 | `k k' : ℤ` | SOURCE | "Let k, k' ∈ ℤ" |
| s3 | `a b : FutureVertex ω` with `xVertex ω k = some a`, `xVertex ω k' = some b` | TYPING | `x_k, x_{k'}` are vertices of `M_{0,∞}`; `xVertex` is the walk description of `x_k` (checked in 3.1: `x_{-k}` = red end of `λ_{τ_k}` (Lemma 2.20), `x_k` = red vertex of the blue triangle added at `η_k` (Sec 4.2, paper.txt:L2380-2400)); a non-existing `x_k` imposes nothing (a.s. never happens) |
| s4 | `w : ℕ → FutureVertex ω`, `Function.Injective w` | SOURCE | "arbitrary sequence of distinct vertices of `M_{0,∞}`" |
| s5 | `∀ j, sdp a (w j) ≠ ⊤ ∧ sdp b (w j) ≠ ⊤` | SOURCE | "each of `x_k` and `x_{k'}` can be joined to `w_j` by a directed path" (`sdp = ⊤` iff not reachable, `Distance.lean:36`) |
| s6 | conclusion `∃ J, ∀ j ≥ J, X k' - X k = sdp b (w j) - sdp a (w j)` (via `toNat`, finite by s5) | SOURCE | "for each sufficiently large j, (eq:Busemann exists)" |
| s7 | `∀ᵐ ω ∂walkLaw` | RULED | AUTO-8 (a.s. version) |
| s8 | `X : (ℕ → Step) → ℤ → ℤ`, `hX : Measurable X` | RULED | AUTO-8 |

Counts: SOURCE 5, TYPING 1, RULED 2, STANDING 0, EXCESS 0.
The quiver of `FutureVertex ω` (`instQuiverFutureVertex`, L865-870) has one arrow per dart of `⋃_n orientation(prefix n)` with tail/head read at stage `n`; this is the paper's "E_{0,∞} is the increasing union of E_{0,n}" (paper.txt:L1925-1935). Empirical check in 5.2: stage-`n` triples `(dart, tail, head)` are contained in stage-`m ≥ n` triples for 3 walks and 3 pairs `(n,m)`.

### 1.1 thm_1_5 (Intro.tex:136-148)

Source: a.s. there exists a unique `Bu : ℤ → ℤ` with `Bu(0)=0` and the stabilisation property (1.0). AUTO-8 adds: there is a measurable version.
Lean (L1326): `(∀ᵐ ω, ∃! X, IsBusemann ω X) ∧ ∃ X, Measurable X ∧ ∀ᵐ ω, IsBusemann ω (X ω)`.
Binders: none (0). Conclusion: matches in quantifier order and scope (uniqueness is among all functions `ℤ → ℤ`, as in the source). The measurable-version clause is RULED (AUTO-8) and is what makes 1.6-1.8 non-vacuous.
Verdict: PASS.

### 1.2 thm_1_6 (Intro.tex:149-153)

Source: under the local Skorokhod topology on ℝ, `k^{-2/3} Bu(⌊kt⌋)_{t∈ℝ}` converges in law to `X` with `X|[0,∞)` and `X(-·)|[0,∞)` i.i.d. strictly stable mean zero 3/2-stable Lévy processes with only upward jumps.
Lean (L1335-1343): for every `(X, hX, hB)` as in 1.0, `∃ μ : ProbabilityMeasure CadlagLocalZero`, `IsStrictStableUpwardLevyLaw (3/2) μ ∧ TendstoInDistribution (fun k ω => scalingPath (X ω) k) atTop wholeLineGlueZero (fun _ => walkLaw) (μ.prod μ)`.
Binder table: 1.0 (s1-s8). The conclusion adds no binder.
Checks:
* Topology/measurable structure: `#synth` and `pp.explicit` show `TendstoInDistribution` is elaborated with `wholeLineLocalTopologicalSpace` and `wholeLineLocalMeasurableSpace` (DLQG1 local J1 and its Borel algebra) on `WholeLineCadlag`, not the subtype-of-pointwise topology; `CadlagLocalZero` uses the subtype instances over `CadlagLocal`.
* Whole-line gluing and left-limit reversal (read `SkorokhodJ1WholeLineGlue.lean:20-40`): `wholeLineGlue x y t = x t` for `t ≥ 0` and `= y.leftLim (-t)` for `t < 0`. For the discrete path, the negative side `s ↦ k^{-2/3} Bu(-⌈ks⌉)` is left-continuous in `s` with upward jumps just after grid points, so its cadlag-in-`t` limit is `Y(s-)`; the literal `X(-t) = Y(t)` would not be cadlag on the negative axis and so cannot be an element of `WholeLineCadlag`. The convention is forced, not optional. It is inherited from DLQG1 and is not recorded in `ERRATA.md` (finding B-2).
* `μ.prod μ` order: positive half from `p.1`, negative half from `p.2`; i.i.d. as stated.
* `scalingPath` (L1249): `(k+1)^{-2/3} X(⌊(k+1)t⌋)`; reindexing `k ↦ k+1` leaves the limit statement unchanged. `k ∈ ℕ` (the source's `k → ∞` is over `ℤ₊`).
* Lévy predicate (L1235-1246, checked against the source term by term): `isProb`; independent increments over every monotone partition from `t₀ ≥ 0`; stationary increments for `s, h ≥ 0`; strict stability `X_t =d t^{1/α} X_1` for `t > 0` (with `α = 3/2` this is the `k^{-2/3}` scaling); non-degenerate; `X_1` integrable with mean zero; a.s. `leftLim ≤ value` (no negative jump). A strictly 3/2-stable process has no Gaussian part and no drift, so these fields determine the spectrally positive 3/2-stable law up to the scale, which is what "only specifies the law up to a constant" (Intro.tex after Thm 1.6) says. A path with `α = 2`-type behaviour is excluded by strict stability with `t^{2/3}`.
Verdict: PASS.

### 1.3 thm_1_7_1..4 (Intro.tex:154-170)

| anchor | source | Lean | binders | verdict |
|---|---|---|---|---|
| 1_7_1 | increments `{Bu(k)-Bu(k-1)}_{k∈ℤ}` independent | `iIndepFun (fun k ω => X ω k - X ω (k-1)) walkLaw`, ℤ-indexed, mutual independence (AUTO-6) | 1.0 | PASS |
| 1_7_2 | increments `k ≥ 1` identically distributed; increments `k ≤ 0` identically distributed | two `IdentDistrib` clauses against `X ω 1 - X ω 0` resp. `X ω 0 - X ω (-1)` | 1.0 | PASS |
| 1_7_3 | `∃ c_exp > 0, P[Bu(1)-Bu(0) ≤ -x] ≤ exp(-c_exp x)` for all `x ∈ ℝ₊` | `∃ c > 0, ∀ x ≥ 0, walkLaw.real {…} ≤ exp(-(c x))`; `∃c` before `∀x` | 1.0 | PASS |
| 1_7_4 | `Bu(k)-Bu(k-1) ≤ 1` for all `k ≤ 0` | `∀ᵐ ω, ∀ k ≤ 0, X ω k - X ω (k-1) ≤ 1` | 1.0 | PASS |

Exact-type probe (5.3): `thm_1_7_3` in `ENNReal` form (`walkLaw {…} ≤ ofReal (exp (-(c x)))`) follows from the anchor by `ENNReal.le_ofReal_iff_toReal_le`.

### 1.4 thm_1_8 (Intro.tex:172-182)

Source: both `Bu(1)-Bu(0)` and `Bu(0)-Bu(-1)` have mean 0; there is one `c_mul > 0` with `P[Bu(1)-Bu(0) ≥ x] = c x^{-3/2} + o(x^{-3/2})` and `P[Bu(0)-Bu(-1) ≤ -x] = c x^{-3/2} + o(x^{-3/2})`.
Lean (L1378-1390): `(Integrable ∧ ∫ = 0) ∧ (Integrable ∧ ∫ = 0) ∧ ∃ c, 0 < c ∧ (IsLittleO …) ∧ (IsLittleO …)` — one `c` shared by both tails, `x → ∞` along `ℝ`. "Mean 0" is rendered as integrable plus zero integral, which is the correct meaning for a heavy-tailed variable (3/2 > 1).
Binder table: 1.0. Verdict: PASS.

### 1.5 thm_1_10 (Intro.tex:237-246)

Source: for `MS_n` the directed uniform meandric system, for every `p > 0`, `P[n^{1/3}(log n)^{-5} ≤ max_{1≤i≤j≤2n} sdp(i,j) ≤ n^{1/3}(log n)^8] = 1 - O_n(n^{-p})`.
Lean (L1392-1402): `∀ p>0`, `(fun n => (uniformMeandricSystem n).real {M | ¬((∃ a b, a ≤ b ∧ lower ≤ sdpE a b) ∧ (∀ a b, a ≤ b → sdpE a b ≤ upper))}) =O[atTop] n^{-p}`.
Binder table: `p` SOURCE ("for every p > 0"); `hp : 0 < p` SOURCE. 2 rows, 0 EXCESS.
Comparison: `max ≥ L ⇔ ∃ pair ≥ L`; `max ≤ U ⇔ ∀ pair ≤ U` (finite set; for `i ≤ j` the segments `[i,i+1]` make `sdp` finite). Failure probability `= O(n^{-p})` is `1 - P[event] = O(n^{-p})`. The exponents `1/3`, `-5`, `8`, the index range `1 ≤ i ≤ j ≤ 2n` (`Fin (2n)`), and the law (uniform pair of arc diagrams, Def 1.9) agree. Verdict: PASS.

### 1.6 thm_1_12 (Intro.tex:272-281)

Source: same statement for `G_{0,n}`, the induced `√2`-mated-CRT map of `B = (L, R)` on the points `1..n`.
Lean (L1404-1414): `{Ω} [MeasurableSpace Ω] (P) [IsProbabilityMeasure P] (L R) (hB : IsTwoSidedPlanarBM L R P) (p) (hp)`.

| # | binder | bin | citation |
|---|---|---|---|
| 1 | `Ω`, `[MeasurableSpace Ω]`, `P`, `[IsProbabilityMeasure P]` | TYPING | probability space carrying `B` (also implied by `IsBrownianReal`) |
| 2 | `L R : ℝ → Ω → ℝ` | TYPING | the pair `B = (L,R)` |
| 3 | `brownian`: the four one-sided paths `L(±t)`, `R(±t)` are `IsBrownianReal` (finite-dimensional laws + a.s. continuity, so `L(0)=R(0)=0` a.s.) | SOURCE | Def 1.11 "bi-infinite 1-d Brownian motions with `L(0)=R(0)=0`" |
| 4 | `indep`: the four one-sided paths are `iIndepFun` as `ℝ≥0 → ℝ`-valued | SOURCE | "L and R independent"; a bi-infinite BM is two independent one-sided BMs |
| 5 | `p`, `hp : 0 < p` | SOURCE | "for every p > 0" |

Counts: SOURCE 3, TYPING 2, EXCESS 0.
Carrier check: `matedCond` (L1020) is (1.11) verbatim (`sInf` of images of compact intervals, a minimum for a continuous path; paths are a.s. continuous on ℝ by item 3). The quiver (L1035) puts one arrow `a → b` for `a < b` per satisfied condition. Vertices `lo < k ≤ hi` with `lo = 0, hi = n` (ints `1..n`). `max_{1≤i≤j≤n}` is `∃`/`∀` over `a.val ≤ b.val`. Verdict: PASS (see B-4 for multiplicities at `j - i = 1`, invisible to `sdp`).

### 1.7 thm_6_1 (Finite.tex:16-23)

Source: `∃ c_ba, c_rta > 0`, for all `n ≥ 2`, `C > 0`: `P[max_{0≤i≤j≤n} sdp_{m_{0,n}}(u_i,u_j) ≥ C n^{1/3}(log n)^2] ≤ c_ba exp(-c_rta C^{3/4})`.
Lean (L1416-1423): `∃ c₃ c₄, 0<c₃ ∧ 0<c₄ ∧ ∀ n ≥ 2, ∀ C > 0, walkLaw.real {ω | ∃ i j : Fin (n+1), i ≤ j ∧ ofReal(C n^{1/3}(log n)^2) ≤ sdpE (u i) (u j)} ≤ c₃ exp(-(c₄ C^{3/4}))`.
Binders: none beyond the quantifiers (`n ≥ 2`, `C > 0` are SOURCE). The uniform Mullin map of size `n` is the Mullin map of `Z|[0,n]` under `walkLaw` (the source footnote: `(m_{0,n}, E_{0,n})` is a directed uniform Mullin map; Prop 2.7), and `u_t` is indexed by `Fin (n+1)` (AUTO-12), `u_t` the red end of `λ_t` (`MullinVertex.u`, L666). Constants precede `n` and `C`. Verdict: PASS.

### 1.8 thm_6_2 (Finite.tex:102-110)

Source: `∃ c_b, c_rt > 0`, for every `n ≥ 2` and `C > 0`: `P[max_{x,x'} sdp_{M_n}(x,x') ≥ C n^{1/3}(log n)^2] ≤ c_b exp(-c_rt C^{3/4})` for the directed UST map with `n` edges.
Lean (L1425-1433): same shape with `ustWalkLaw n` (uniform on quadrant excursions of length `2n`, R1) and `∃ x y : MullinVertex (List.ofFn w)`.
Binders: none beyond SOURCE quantifiers. The law is R1 (ruled): directed UST map with `n` edges = Mullin construction of a uniform quadrant excursion of length `2n` (Thm 2.2). `IsQuadrantExcursion` (L996): all partial positions in the closed first quadrant and endpoint `(0,0)`. The set is non-empty for every `n` (`e₁ⁿ e₂ⁿ n₁ⁿ n₂ⁿ`), so `uniformOn` is a probability measure. Verdict: PASS.

### 1.9 thm_6_4 (Finite.tex:152-165)

Source: for each `δ ∈ (0,1)` there is `A = A(δ) > 1` and `N(δ)` such that for `n ≥ N`, with probability at least `1-δ`, both (1) every `u_i ∈ LV(m)` has some `u_j ∈ UV(m)` with `sdp(u_i,u_j) ≤ A n^{1/3}`, and (2) some `u_i ∈ LV(m)` has `sdp(u_0,u_i) ≥ A^{-1} n^{1/3}`.
Lean (L1435-1448): `∀ δ, 0<δ → δ<1 → ∃ A, 1<A ∧ ∃ N, ∀ n ≥ N, walkLaw.real {ω | ¬(((∀ v, v ∈ lowerVertices → ∃ w ∈ upperVertices, sdpE v w ≤ ofReal(A n^{1/3})) ∧ (∃ v ∈ lowerVertices, ofReal(A⁻¹ n^{1/3}) ≤ sdpE u₀ v)))} ≤ δ`.
Order `δ → A → N → n` matches the source; the two parts are one joint event (the source says "the following holds with probability at least 1-δ"). `LV`/`UV` are `lowerVertices`/`upperVertices` (L672-686) = `{x¹} ∪` vertices of `∂_L m` edges / `∂_R m` half edges (paper.txt:L1292-1300); part A audits the underlying `MData` arcs. Exact-type probe 5.3: the complement form `walkLaw {good}ᶜ ≤ ofReal δ` follows from the anchor. Verdict: PASS.

### 1.10 prop_7_2 (Universality.tex:133-143)

Source: there is a sequence of couplings (labelled by `n`) of `Z|[0,n]`, `Z̃|[0,n]`, `B|[0,n]` such that for each `p > 0` there is `c_du(p) > 0` with, with probability `1 - O_n(n^{-p})`, for all `1 ≤ i < j ≤ n`: `c^{-1}(log n)^{-3} sdp_{DM_{0,n}}(i*,j*) ≤ sdp_{IMS_{0,n}}(i,j) ≤ c (log n)^3 sdp_{DM_{0,n}}(i*,j*)`, and the same for `G_{0,n}`.
Lean (L1465-1475): `∃ Ω _ P Z S L R, IsCouplingSeq P Z S L R ∧ ∀ p>0, ∃ c>0, (fun n => (P n).real {ω | ¬ CompEvent n c (Z n ω) (S n ω) (L n · ω) (R n · ω)}) =O[atTop] n^{-p}`.
Quantifier order: coupling first, then `p`, then `c`. Correct.
Binder (conclusion) rows, with `IsCouplingSeq` expanded (L1104-1112):

| # | field | bin | citation |
|---|---|---|---|
| 1 | `Ω : ℕ → Type`, `MeasurableSpace`, `P n` | TYPING | the `n`-th probability space |
| 2 | `prob : IsProbabilityMeasure (P n)` | TYPING | "coupling" |
| 3 | `hZ : HasLaw (Z n) (uniformWalk n) (P n)` | SOURCE | `Z|[0,n]` simple walk on ℤ² |
| 4 | `hS : HasLaw (S n) (pi uniformSignPair) (P n)` | SOURCE | `Z̃|[0,n]` pair of independent simple walks on ℤ (four steps `(±1,±1)`, independent fair coordinates) |
| 5 | `hL, hR : IsBrownianRealOn n (L n)` / `(R n)` (finite-dimensional laws at times ≤ n, a.s. continuous on `[0,n]`) | SOURCE | `B|[0,n]` |
| 6 | `hLR : IndepFun (fun ω t => L n t ω) (fun ω t => R n t ω)` over all `t ∈ ℝ≥0` | **EXCESS** | the source couples only `B|[0,n]`; independence of the paths after time `n` is not part of the coupling (finding B-1) |
| 7 | `p`, `c`, `c > 0` | SOURCE | `c_du(p) > 0` |

Counts: SOURCE 5, TYPING 2, EXCESS 1 (row 6).
`CompEvent` (L1133-1150): `∀ a b : MatedVertex (ofFn z) 0 n, a.val < b.val` (the vertices `i*` of `DM_{0,n}`, `1 ≤ i < j ≤ n`), both two-sided comparisons for `IMS_{0,n}` (arcs by (7.7) from `signWalk`) and `G_{0,n}` (from `bl, br`), with `ofReal(c⁻¹ (log n)⁻³) * sdpE` and `ofReal(c (log n)^3) * sdpE` in `ℝ≥0∞`. For `n ≥ 3` the multipliers are positive finite so the `⊤` conventions are harmless (and `sdp_{DM}(i*,j*) < ⊤` for `i<j` via the path `i*,(i+1)*,…`).
Non-vacuity: the conclusion is not satisfiable by an independent product coupling (it forces the KMT-type coupling); `exists_kmt_coupling` is planned only (KMT-design.md:270), see B-8.
Verdict: FAIL (MINOR): the sole defect is row 6; everything else matches.

### 1.11 lemma_7_3 (Universality.tex:174-178; [GHS20, Lemma 2.2])

Source: for each `p > 0`, if the constant `c_En` is chosen large enough depending only on `p`, then `P_n[E^n] = 1 - O_n(n^{-p})`, where `E^n` is the event of conditions (1)-(3) (Prop 7.2's proof), in the setting of couplings satisfying (7.8) with constants `b₀, b₁` (the KMT constants of the proof).
Lean (L1477-1485): `(b₀ b₁) (hb₀ : 0 < b₀) (p) (hp : 0 < p) : ∃ c₀ > 0, ∀ {Ω} [..] P Z S L R, IsCouplingSeq … → KMTMoment … b₀ b₁ → ∀ c ≥ c₀, (fun n => (P n).real {ω | ¬ GoodEvent n c …}) =O[atTop] n^{-p}`.

| # | binder | bin | citation |
|---|---|---|---|
| 1 | `b₀`, `hb₀ : 0 < b₀` | SOURCE | "positive constants `b₀` and `b₁`" (Universality.tex:156) |
| 2 | `b₁` (any real) | SOURCE (generalised) | source `b₁ > 0`; admitting any real `b₁` only makes the lemma stronger |
| 3 | `p`, `hp` | SOURCE | "for each p > 0" |
| 4 | `Ω P Z S L R` | TYPING | the sequence of couplings |
| 5 | `IsCouplingSeq` fields `prob hZ hS hL hR` | SOURCE/TYPING | as in 1.10 rows 2-5 |
| 6 | `IsCouplingSeq.hLR` over all `t ∈ ℝ≥0` | **EXCESS** | as in 1.10 row 6; it is a premise here, so the lemma is slightly weaker than the source |
| 7 | `KMTMoment b₀ b₁`: `∃ C, ∀ᶠ n, ∫⁻ ofReal(exp(b₀ max_{j≤n} |√2 Z(j) - B(j)|)) ≤ ofReal(C n^{b₁})` and the same for `Z̃` | SOURCE | (7.8) `O_n(n^{b₁})`; `lintegral` so that a non-integrable moment cannot satisfy it |
| 8 | `c₀` (existential, depends on `p, b₀, b₁`), `c ≥ c₀` | SOURCE | "chosen sufficiently large"; reading justified above |

Counts: SOURCE 6, TYPING 1, EXCESS 1 (row 6).
`GoodEvent` vs the source's conditions: (1) `∀ j ≤ n`, `|√2 Z(j) - B(j)|, |Z̃(j) - B(j)| ≤ (c/10) log n` (Euclidean norm, as in (7.9)-(7.12)); (2) for each `i ∈ [1,n]` and `u, v ∈ [i-1,i]`, `|B(u) - B(v)| ≤ log n`; (3) `Cond3` for `L` and for `R`: for `0 ≤ i₁ < i₂ ≤ n` with `inf_{[i₁,i₂]}(b - b(i₁)) ≥ -6c log n` and `|b(i₂) - b(i₁)| ≤ 6c log n`, `#{j ∈ [i₁,i₂] ∩ ℤ, j ≥ 1 : inf_{[j-1,j]}(b - b(i₁)) ≤ 7c log n} ≤ c³ (log n)³`. The only deviation is `j ≥ 1` (AUTO-10, ruled and implemented literally; it removes the cell `[-1,0]` outside `[0,n]`). `Cond3` is byte-identical to the landed `Infrastructure/Brownian/Cond3.lean:37-44`.
Non-vacuity of the premises: `IsCouplingSeq ∧ KMTMoment` needs `exists_kmt_coupling` (planned, B-8). Nothing else.
Verdict: FAIL (MINOR): the sole defect is row 6.

## 2. Findings

| id | severity | where | finding | correction |
|---|---|---|---|---|
| B-1 | MINOR (statement-changing, local) | Surface.lean:1112 (`IsCouplingSeq.hLR`), consumed by prop_7_2 (L1465) and lemma_7_3 (L1477) | `hLR` asks independence of the whole path `t ↦ L n t ω`, `t ↦ R n t ω` on `ℝ≥0`, while `hL`, `hR` constrain `L n`, `R n` only on `[0,n]` (`IsBrownianRealOn`) and the source couples only `B|[0,n]` (Universality.tex:134-138). The values of `L n`, `R n` after time `n` are junk, so the premise reaches beyond the source. Not mathematically harmful (a coupling can always be modified after `n` to be independent), but it is an input not in the source: EXCESS in the five-bin test. | `hLR : ∀ n, IndepFun (fun ω (t : {t : ℝ≥0 // t ≤ n}) => L n t ω) (fun ω (t : {t : ℝ≥0 // t ≤ n}) => R n t ω) (P n)`. Same one-line change in `Infrastructure/KMT` consumers of the predicate. |
| B-2 | MINOR | Surface.lean:1249, 1335 (thm_1_6); DLQG1 `SkorokhodJ1WholeLineGlue.lean:20-40` | The left-limit reversal on the negative half-line is a convention inherited from DLQG1 and absent from `ERRATA.md`. It is forced by the carrier (see 1.2), so I classify it TYPING, but the project convention is to record such choices. | Add an `AUTO-13` entry in `ERRATA.md`: "negative half of the limit in Thm 1.6 is the left-limit reversal of the second half-path (cadlag carrier); the statement is otherwise the printed one." |
| B-3 | MINOR | L1228 `evalAt`, L1054 `signWalk`, L79 `listWalkAt`, L1020 `matedCond` | Total functions with out-of-range/junk behaviour on a public carrier: `evalAt t x` for `t < 0` returns `x 0 = 0`; `signWalk ε k` returns `0` for `k ≤ 0` and the full sum for `k ≥ n`; `listWalkAt xs j` is constant for `j ≥ |xs|`; `matedCond` uses `sInf` (junk for unbounded-below images). No frozen statement observes the junk (every use has `t ≥ 0`, `0 ≤ k ≤ n`, `j ≤ n`, continuous paths), but AUTO-12 asks for typed indices wherever the source index is bounded. | Prefer `evalAt : ℝ≥0 → …`, document the range of `signWalk`/`listWalkAt` as `[0,n]`, or leave and record the use domain; not blocking. |
| B-4 | MINOR | L1035 `instQuiverMatedCRTVertex`, L935 `instQuiverMeandricPoint` | For `j - i = 1` in `G_{0,n}` (1.11 always holds) the quiver has two parallel arrows (one per coordinate) while Def 1.11 draws one segment; for meandric systems the segment and an arc of length 1 are two edges as in Def 1.9. `sdp` ignores multiplicities, so no anchor is affected. | Document "parallel arrows, `sdp`-neutral" (already in the docstrings); no change. |
| B-5 | NOTE | L872-880 `xVertex` | The `else none` branch (`u_n` not red) is unreachable: `u_n` is always red (steps `(0,±1)` keep `u`, steps `(±1,0)` move to a red vertex). No junk is observable, but the proof of `thm_1_5` needs the lemma "`u_n` is red" to show `xVertex ω k ≠ none` a.s. | Land `u_n red` early (it is also needed for `MullinVertex.u`, whose `⟨0, _⟩` fallback is likewise unreachable). |
| B-6 | NOTE | L1235 `IsStrictStableUpwardLevyLaw` | A `Prop` package that appears in a conclusion (not a premise). Hard rule 3 asks for a satisfiability lemma for real objects. DLQG1 has `SpectrallyPositiveStableLaw` (`StrictStableLaws.lean:37`) for one-dimensional laws but not the path-space Lévy predicate. If the predicate were unsatisfiable, `thm_1_6` would be false rather than vacuous. | Add `exists_isStrictStableUpwardLevyLaw : ∃ μ, IsStrictStableUpwardLevyLaw (3/2) μ` as part of the proof of `thm_1_6`, before sealing. |
| B-7 | NOTE | L1009, L1001, L991 | `uniformMeandricSystem`, `ustWalkLaw`, `uniformWalk` have no `IsProbabilityMeasure` instance (unlike `walkLaw`, `uniformStep`). `MeandricSystem n` and `ArcDiagram n` are plain `def`s, so `Finite`/`Fintype` do not unfold automatically (`#synth Finite (MeandricSystem 3)` fails). The statements are well-formed; the facts (non-empty, finite) are needed in the proofs. | Prove the three instances next to the definitions (statement-neutral); non-emptiness of quadrant excursions and of arc diagrams for all `n`. |
| B-8 | NOTE | KMT-design.md:270 | `exists_kmt_coupling` (non-vacuity of `IsCouplingSeq ∧ KMTMoment`, and the content of prop_7_2) is planned, not landed. Lemma 7.3 is vacuous for every `(b₀,b₁)` for which no coupling exists; the statement itself is fine. | Keep it as a mandatory companion of lemma_7_3 / prop_7_2 in the graph. |
| B-9 | NOTE | L1477 | Lemma 7.3 admits any real `b₁` (source `b₁ > 0`) and its constant `c₀` depends on `(p, b₀, b₁)`; both are strengthenings relative to a literal reading of "depending only on p" and are the only reading under which the lemma is true. | None; recorded for the author's information. |
| B-10 | NOTE | L1249 | `scalingPath` uses `k+1` instead of `k` and `k ∈ ℕ`; equivalent to the printed `k → ∞`. | None. |

No BLOCKER and no MAJOR finding. The only finding that changes a frozen declaration is B-1 (one field of `IsCouplingSeq`).

## 3. Definition verdict blocks

Common sanity (all groups): every definition compiles in the candidate; instance resolution for the topological/measurable structure on `WholeLineCadlag` and `CadlagLocalZero` was inspected (1.2).

### 3.1 Busemann and its vertices: `hitTimeL`, `hitTimeR`, `FutureVertex`, `instQuiverFutureVertex`, `xVertex`, `IsBusemann`
* BODY_MATCH: OK. `hitTimeL/R k` is `τ_k/η_k` of (4.3) (first `n` with `L(n) = -k`, resp. `R(n) = -k`). `xVertex k`: `k = 0 ↦ u_0` (id 0); `k ≥ 1 ↦ u_{η_k}` (the red vertex of the blue triangle added at `η_k`; steps `(0,-1)` keep `u`, so `u_{η_k} = u_{η_k - 1}`), as in paper.txt:L2380-2400; `k < 0 ↦ u_{τ_{-k}}` (Lemma 2.20). Index off-by-one checked: `Int.negSucc j ↦ τ_{j+1}`. Probe 5.2 on a 300-step walk: `x_0 → x_{-1} → x_{-2} → x_{-3}` is a directed path of distances `3,2,1,0` (so `Bu(k) - Bu(k-1) = 1` for `k ≤ 0` on that sample, consistent with Thm 1.7(4)); `x_1, x_2` have distance `2` to `x_{-3}` against `3` for `x_0` and the differences are constant over three choices of `w`; `x_3` coincides with `x_{-3}`, matching the paper's remark that `x_k` (`k > 0`) may coincide with some `x_{-ℓ}`.
* PUBLIC_CARRIER: OK. Vertex ids are append-only in `MullinTriangulation.vred`, so ids are stable in `n`; `FutureVertex` is the set of red ids over all `n` (a proof-field structure, extensionality by `val`). Arrow stability: probe 5.2.
* WELL_DEFINEDNESS: N/A_LITERAL. CHARACTERIZATION: N/A_LITERAL. CHOICE_INDEPENDENCE: N/A.
* `IsBusemann` is a literal definition of the printed predicate of Thm 1.5 (table 1.0), not an assumption package. DEFINITION_VERDICT: PASS (the arrow set depends on part A's `orientation`; part A audits it).

### 3.2 Walk laws: `uniformStep`, `walkLaw`, `uniformWalk`, `prefixList`, `walkAt`, `listWalkAt`, `IsQuadrantExcursion`, `ustWalkLaw`, `uniformSignPair`, `signWalk`
* BODY_MATCH: OK. `walkLaw = infinitePi (uniformStep)` on `ℕ → Step`, steps `W(j) - W(j-1) = Z (j-1)`; `prefixList Z n` are the first `n` increments; `uniformWalk n` the first `n` steps; `ustWalkLaw n` uniform on quadrant excursions of length `2n` (R1); `signWalk ε k` is the position at time `k` of the `±1` walk (`+1` for `true`); `uniformSignPair` uniform on `Bool × Bool`.
* PUBLIC_CARRIER: OK for the laws (`Fin n`, `Fin (2n)` indices). `listWalkAt`/`signWalk` have junk outside `[0,n]` (B-3), unobserved.
* Others N/A_LITERAL / N/A. DEFINITION_VERDICT: PASS (with B-3, B-7 notes).

### 3.3 Meandric: `uniformMeandricSystem`, `ArcDiagram`, `MeandricSystem`, `MeandricPoint`, quiver, `IsMeandricArc`, `OpenMeandricVertex`, quiver
* BODY_MATCH: OK. `ArcDiagram n`: fixed-point-free involution of `Fin (2n)` without crossing (`a < b < U a < U b` is the only crossing configuration up to relabelling, since a pair with `U a < a` cannot satisfy `b < U a` with `a < b`); `MeandricSystem n` = pair; the uniform law is `uniformOn univ` with the discrete σ-algebra (`#synth MeasurableSpace (MeandricSystem 3)` gives `instMeasurableSpaceMeandricSystem`, no product-instance conflict). Arrows `a → b` (`a < b`) of kinds segment/upper arc/lower arc (Def 1.9, "edges go from i to j with i < j"). `IsMeandricArc S i j` is (7.7) verbatim (`S(i-1) = S(j) < min_{i≤k≤j-1} S(k)`).
* PUBLIC_CARRIER: OK. DEFINITION_VERDICT: PASS (B-4, B-7).

### 3.4 Mated-CRT and induced maps: `sdpE`, `matedCond`, `MatedCRTVertex`, quiver, `MatedVertex.toMatedCRT`, `MatedVertex.toOpenMeandric`
* BODY_MATCH: OK. `matedCond` is the printed (1.11) with `inf` as `sInf` of a compact image. Quiver: one arrow per satisfied condition, `a < b`. `sdpE` is `ℕ∞ → ℝ≥0∞` with `⊤ ↦ ⊤`. `toMatedCRT/toOpenMeandric` carry the integer `i`; the proofs of `0 < i ≤ n` are `exact_mod_cast`. The discrete mated map's arrows (for part A's `MatedVertex`/`dualEdge`, used by my `CompEvent`): checked numerically against the walk characterization (7.6): `{(i,j) | i<j, L(i-1)=L(j)<min L ∨ R-version ∨ j-i=1}` equals the set of pairs from `dualEdge` on 12 pseudo-random walks (lengths 40 and 70).
* PUBLIC_CARRIER: OK (B-3, B-4). DEFINITION_VERDICT: PASS.

### 3.5 Brownian predicates: `IsBrownianRealOn`, `IsTwoSidedPlanarBM`, `eucl`
* BODY_MATCH: OK. `IsBrownianRealOn T B P` is `IsBrownianReal` on `[0,T]` (finite-dimensional laws for `I ⊆ [0,T]` and a.s. continuity on `{t ≤ T}`); `IsTwoSidedPlanarBM` is Def 1.11 (bi-infinite = two independent one-sided BMs; `L`, `R` independent). `eucl` is the Euclidean norm.
* Non-vacuity: `exists_twoSidedPlanarBM` / `exists_twoSidedPlanarBM_continuous` landed; definitions byte-identical to the landed ones.
* DEFINITION_VERDICT: PASS.

### 3.6 Lévy and scaling: `evalAt`, `IsStrictStableUpwardLevyLaw`, `scalingPath`
* BODY_MATCH: OK (1.2); PUBLIC_CARRIER: OK with B-3 (`evalAt` on `t < 0`); WELL_DEFINEDNESS/CHARACTERIZATION: N/A_LITERAL (the source defines the object by properties, not as a unique object; the predicate is the literal list). B-6 for satisfiability. DEFINITION_VERDICT: PASS.

### 3.7 Coupling and event predicates: `Cond3`, `IsCouplingSeq`, `KMTMoment`, `CompEvent`, `GoodEvent`
* `Cond3`, `KMTMoment`, `CompEvent`, `GoodEvent`: BODY_MATCH OK (1.10, 1.11), PUBLIC_CARRIER OK, N/A_LITERAL, PASS.
* `IsCouplingSeq`: BODY_MATCH FAIL (field `hLR`, B-1). DEFINITION_VERDICT: FAIL (MINOR, local).

## 4. Remarks on part A items touched by part B (not audited here)

`orientation`, `MullinTriangulation.tailM/headM`, `MData.orient` (arc singly oriented, window rule AUTO-4), `lowerVertices/upperVertices` arcs, `MatedVertex`/`dualEdge`, `prop_7_1` (statement read: `p ≥ 0`, `∃ c > 0` after `p`, `O_n(n^{-p})` of the failure probability, both inequalities of (eq:comparison Mullin cell and cubic map) over `1 ≤ i < j ≤ n`; quantifiers match Universality.tex:62-70).

## 5. Transient checks (all under `.lake/probes/AU-B/`, deleted afterwards)

All run as `cd ~/directed-distance-ust && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake env lean .lake/probes/AU-B/<File>.lean`.

1. Candidate compiled unchanged (sorry warnings only for the 21 anchors).
2. Instance and elaboration checks: `#synth TopologicalSpace WholeLineCadlag` = `wholeLineLocalTopologicalSpace`; `#synth MeasurableSpace WholeLineCadlag` = `wholeLineLocalMeasurableSpace`; `TopologicalSpace/MeasurableSpace CadlagLocalZero` = subtype instances; `pp.explicit` on `thm_1_6` shows the local J1 instances inside `TendstoInDistribution`; `MeasurableSpace (MeandricSystem 3)` = `instMeasurableSpaceMeandricSystem`; `Finite (MeandricSystem 3)` fails to synthesize (B-7).
3. `#eval` sanity (SplitMix-style pseudo-random walks): (a) stage-`n` orientation triples `(dart, tail, head)` are contained in stage-`m` for `(n,m) ∈ {(10,20), (20,40), (25,26)}`, 3 seeds each: all `true`; (b) on a 300-step walk the directed distances to `x_{-3}, x_{-4}, x_{-5}` from `x_{-2}, x_{-1}, x_0, x_1, x_2, x_3` are `1,2,3,2,2,0 / 2,3,4,3,3,1 / 3,4,5,4,4,2` (constant differences over `w`, left boundary a directed path, `x_3 = x_{-3}`); (c) dual-edge pair sets of `ofWalk` coincide with the (7.6) walk description for 12 walks.
4. Exact-type / composition probes (compiled without errors): (i) `thm_1_5.2 → thm_1_6 X hX hB`, `thm_1_7_3 X hX hB` composition giving `∃ X, Measurable X ∧ a.s. IsBusemann ∧ ∃ μ, IsStrictStableUpwardLevyLaw (3/2) μ ∧ ∃ c > 0`; (ii) `thm_1_7_3` in `ENNReal` form (`walkLaw {…} ≤ ofReal (exp (-(c x)))`) proved from the anchor; (iii) `thm_6_4` with the joint good event written as `walkLaw {good}ᶜ ≤ ofReal δ` proved from the anchor.
5. The remaining anchors have reconstructions that coincide syntactically with the candidate (1_5, 1_7_1, 1_7_2, 1_7_4, 1_8, 1_10, 1_12, 6_1, 6_2, prop_7_2, lemma_7_3); no further example was needed.

Not checked: the proofs (all `sorry`); the truth of the statements beyond reading (e.g. that `∃!` holds, that `IsStrictStableUpwardLevyLaw` is satisfiable); part A's carriers (`orientation`, `MData`, `dualEdge`) except through the numerical samples above; `prop_7_1` beyond the quick reading in section 4.

## 6. Decisions genuinely open (for the author)

1. B-1: change `IsCouplingSeq.hLR` to independence on `[0,n]` (recommended; no mathematical content change; keeps prop_7_2 and lemma_7_3 exact).
2. B-2: record the left-limit reversal as an `AUTO` ruling in `ERRATA.md` (recommended: accept the DLQG1 convention).
3. B-3: optional typing of `evalAt` (`ℝ≥0`) and documentation of `signWalk`/`listWalkAt` domains (recommended: `evalAt : ℝ≥0 → …`; leave the other two with a docstring since all uses are bounded).
