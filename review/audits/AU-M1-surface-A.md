# AU-M1-surface-A: refute-first statement audit of the frozen-candidate surface, part A (combinatorial carriers and anchors)

- Candidate: `.lake/probes/surface2/Surface.lean`, **sha256 verified** `eb674f2b7c2b9cae5065f97bfea9ec90486271695c6817f91ee022840b77ee2f` (1490 lines; recomputed before and the file was never edited).
- Auditor: fresh Sonnet, part A. Source authority: `source/arxiv-2609.22514v1/*.tex`, `ERRATA.md` (R0-R3, AUTO-1...12, E1). Prior audits and the author's tables used as evidence only.
- Anchors in part A: `prop_2_7`, `lemma_2_10`, `lemma_2_18`, `lemma_2_18_restricted`, `lemma_2_19`, `prop_3_5`, `prop_7_1`. Definitions: lines 49-960 (132 declarations) plus the walk-event helpers they use (`IsMinOver`, `IsTauCandidate`, `tauOf`, `EEvent`, `FirstPassage`, `firstPassageWeight`, `boltzmannLawFirst`, `leftRestrictedOrient`, `rightRestrictedOrient`, `uniformStep`, `walkLaw`, `uniformWalk`).
- All theorem bodies are `sorry` (DRAFT): `PROOF_STATUS: FROZEN_UNPROVED` for every anchor; nothing here promotes a proof.

## 0. Evidence gathered (independent of the author's batteries)

All probes were written by me in `.lake/probes/AU-A/` (deleted at the end), compiled against the exact candidate bytes (`Base.lean` = byte copy), and compared with the independent Python oracles `tools/ref/{mullin,geodesic,mated}.py` (read-only, `python3 -I`, own comparator).

| probe | content | result |
|---|---|---|
| E1 | all 5461 walks of length <= 6 plus the paper's Figure walks `ENESNSSNWESNWWWE` (16) and `SSEEENWESNNWWSNEWWNN` (20): `IsMullin` (decided), `size`, `encodingWalk = xs`, `vIdx`, `eIdx`, `arcLen`, `halfCount`, orientation as the multiset of `(tail,head)` vertex ids, `V(m)`, `V̄(m)` (`lowerVertices`, `upperVertices`), literal leftmost geodesic (`leftmostBoundaryArcWith` with a BFS stand-in for `sdp`) as arrows, and the encoding walks and sizes of both cut maps vs `geodesic.leftmost_boundary` / `geodesic.geodesic_maps` / `mullin.f3` | 5463 / 5463 agree, 0 mismatches |
| E2 | all 16384 walks of length 7 (cheap fields + the dual-edge multiset `dualEdge` vs `mated.mated_edges`) and 40 pseudo-random walks of length 8-14 (all fields incl. leftmost geodesic and cut maps) | 16424 / 16424 agree, 0 mismatches |
| E3 | mutation test of the intrinsic `IsMullin` (is it too weak?): for every walk of length <= 3, every `(c1, c2, vidx, ebar)` over the image data (39084 candidates; 1708 accepted by `IsMullin`); for each accepted one: `encodingWalk.length = size` and `canon (mullinMap (encodingWalk m)) = canon m` (canonical BFS relabelling from `c1`, i.e. second half of `prop_2_7`) | 0 failures |
| E4 | `IsA ℓ r w` vs `#∂_L = ℓ ∧ #∂_R = r ∧ #∂^L = #∂^R = 0` (Lemma 2.4 / Def 2.17 reading), all walks <= 6, ℓ,r <= 6 | 267589 triples, 0 mismatches |
| E5 | non-vacuity of `lemma_2_19`: of the 987 `IsA` walks of length <= 6 (all (ℓ,r)), `leftmostGeodesic w` is `some _` for all 987 | OK |
| E6 | structure of Lemma 2.19 on the 38 groups `(ℓ,r,s)` of `IsA` walks <= 6: `w ↦ (enc m^L, enc m^R)` is injective, `|enc m^L| + |enc m^R| - |w|` is constant on each group, and the image is the full product (every `(a,b)` of the two marginals with the right total length is attained). This is exactly the bijection Φ of the proof, i.e. the weights factorize | 0 failures |
| E7 | exact-type `example`s in `AU-A/T6.lean` (prop_3_5 re-stated from Def 3.3; lemma_2_18 split into its two conjuncts; lemma_2_19 second conjunct as `∩`-form independence; prop_2_7 as four named facts) | all elaborate (one `∧`/`∀` regrouping needed for 3.5, no semantic difference); `#print axioms prop_3_5` = `[propext, sorryAx, Classical.choice, Quot.sound]` (sorryAx expected, DRAFT) |

A fourth run (mutation test up to walk length 4, ~1.7M `IsMullin` evaluations) was still running when this report was written; see "Not checked".

## 1. Theorem anchors

### 1.1 `prop_2_7` (Surface.lean 1258-1264) — Proposition 2.7, `paper.txt:L1112-1134` (`prelim.tex` ~230)

**Source reconstruction.** For n >= 1 (the text of the proposition says "Fix n ∈ ℤ₊"; the Mullin procedure, Def 2.1, is for n >= 0), f1 (walks of n steps → Mullin triangulations of size n), f2 (triangulations → Mullin maps of size n), f3 (Mullin maps of size n → walks of n steps, Def 2.6) are bijections. The proof: f3∘f2∘f1, f2∘f1∘f3, f1∘f3∘f2 are identities. "Mullin maps" are the 6-tuples of Def 2.5 up to isomorphism (a bijection onto a set of labelled darts is meaningless). Rulings: R1 (maps literal; triangulations not intrinsic), AUTO-1 (full Prop 2.7 for intrinsic maps: f3 bijection incl. surjectivity f2∘f1∘f3 = id up to iso), AUTO-3 (`ba` simple path).

**Lean.** `(∀ xs, (mullinMap xs).IsMullin ∧ size = |xs| ∧ encodingWalk = xs) ∧ (∀ D m, m.IsMullin → |enc m| = size m ∧ MMap.Iso m (mullinMap (enc m)))`.

**Binder table** (expanded; every `IsMullin` conjunct is a premise of the second part):

| # | binder | bin | cite |
|---|---|---|---|
| 1 | `xs : List Step` (walk with increments in {(1,0),(0,1),(-1,0),(0,-1)}) | TYPING | Def 2.1 |
| 2 | `D : Type`, `[DecidableEq D]` (dart type of an intrinsic map) | TYPING | Def 2.5 (map on any dart set); `DecidableEq` is a computational convenience for list functions, no logical content |
| 3 | `m : MMap D` | TYPING | Def 2.5 / D1A-7 (point map for size 0) |
| 4 | `m.IsMullin` = `.point` or `MData.IsMullin`, whose conjuncts are rows 5-16 | SOURCE (Def 2.5) / RULED (AUTO-3) | |
| 5 | `dom.Nodup` | TYPING | Def 2.5(1): dart set |
| 6 | `dom` closed under α̂, σ̂, σ̂⁻¹; α̂²=σ̂σ̂⁻¹=σ̂⁻¹σ̂=id | TYPING | rotation system = planar map with half edges |
| 7 | `#vertices - #edges + #faces = 2` (half edges not edges) | SOURCE | Def 2.5(1) "planar map" |
| 8 | tree closed under α̂ and contains no fixed point | SOURCE | Def 2.5(2) "T contains no half edge" |
| 9 | `#T-edges + 1 = #vertices` | SOURCE | Def 2.5(2) spanning tree |
| 10 | every dart is in the `T`-reach of the vertex of `c1` (connectivity) | SOURCE | Def 2.5(2) spanning tree is connected |
| 11 | `c1, c2 ∈ dom`, `c2 ∈ φ̂-orbit of c1` (corners of one face = the external face) | SOURCE | Def 2.5(3) |
| 12 | every dart of `ba` (φ̂-arc from `c1` to `c2`) is in `T` | SOURCE | Def 2.5(3) |
| 13 | `ba` has no repeated vertex | RULED AUTO-3 | |
| 14 | `vidx <= |ba|` | SOURCE | Def 2.5(4) v̄ on `ba` |
| 15 | every half edge lies on the external-face segment from `C²` to `C¹` | SOURCE | Def 2.5: half edges are in corners of the external face, `ba` has none (Def 2.5(3)) |
| 16 | `ebar = none` or a half edge of `dom` | SOURCE | Def 2.5(5) |

EXCESS count: 0 (SOURCE 9 = rows 7-12, 14-16; TYPING 5 = rows 1,2,3,5,6; RULED 1 = row 13; row 4 is the wrapper; no gate, no witness).

**Comparison of the conclusion.** Part 1 gives f3∘f2∘f1 = id on the nose, `size = n`, and that the image is intrinsic. Part 2 gives surjectivity of f2∘f1 up to isomorphism and that f3 preserves size. Oracle/mutation evidence E1, E3 supports both parts (no mutant of any image is accepted by `IsMullin` without round-tripping).

**Gap (finding A-1).** The statement does not say that `encodingWalk` is invariant under `MMap.Iso`. Without it, "f2∘f1 is injective up to isomorphism" (f1, f2 bijections onto the set of Mullin maps, which are iso classes) is not a consequence: from `m ≅ mullinMap (enc m)` and `enc (mullinMap w) = w` one cannot conclude that `mullinMap w ≅ mullinMap w'` forces `w = w'`. Exactly the well-definedness of f3 on iso classes is missing. It is true for the Lean definitions (all inputs of `encodingWalk` are preserved by `IsIso`; I checked each: contour, `baSeg`, `restSeg`, `halves`, `vidx`, `ebar`, `tree`, `alp`, and `dom.length` by the bijection). The conclusion is therefore strictly weaker than "f1, f2, f3 are bijections".

**Non-vacuity.** No premise on the first part; second part's premise `IsMullin` is satisfied by every `mullinMap xs` (E1/E2, 21,887 walks; E3 even by 1708 non-image-labelled data).

**Verdict: FAIL (MAJOR A-1, one-conjunct repair).** `DECLARATION_FIDELITY: FAIL`, `DRAFT_ALLOWLIST: PASS`, `PROOF_STATUS: FROZEN_UNPROVED`. Repair: add the third conjunct `∀ (D D' : Type) [DecidableEq D] [DecidableEq D'] (m : MMap D) (m' : MMap D'), m.IsMullin → m'.IsMullin → MMap.Iso m m' → m.encodingWalk = m'.encodingWalk` (needs both `IsMullin` for `σ̂⁻¹` on `dom`, as `IsIso` does not mention `sigInv`).

### 1.2 `lemma_2_10` (1270-1281) — Lemma 2.10 (`prelim.tex` 294, `paper.txt:L1204-1220`)

**Source reconstruction.** Fix n ∈ ℤ₊; `m_n = (M̄,T,C¹,C²,v̄,ē)` uniform Mullin map of size n. Given `(M̄,T,C¹,C²)`, `v̄` is uniform on the vertices of `ba` and `ē` is uniform on `{∅} ∪ half edges`. Moreover `E_{m_n}` depends only on `(M̄,T,C¹,C²)` and is independent of `(v̄,ē)` given it. (Uniform Mullin map of size n = Mullin map of the uniform walk, Prop 2.7.)

**Lean.** (1) For any walks `w,w'` of length n whose Mullin maps are proper data `m,m'` and any `f` with `IsUnmarkedIso f m m'`, `d ∈ m.orient ↔ f d ∈ m'.orient` for all `d ∈ m.dom`; (2) for any `w₀`, `i <= |ba|`, `j <= H`: `P_unif[vIdx = i ∧ eIdx = j | unmarked class of w₀] = 1/((|ba|+1)(H+1))`.

| # | binder | bin | cite |
|---|---|---|---|
| 1 | `n : ℕ` | TYPING (n = 0 allowed: part 1 vacuous, part 2 true, stronger than ℤ₊) | |
| 2 | `w w' : Fin n → Step`, `m m' : MData MDart`, hypotheses `mullinMap (ofFn w) = .proper m` etc. | TYPING | R1: maps are walk-built; names the data of the uniform map |
| 3 | `f : MDart → MDart`, `IsUnmarkedIso f m m'` (bijection of dart sets commuting with α̂, σ̂, tree and preserving `C¹,C²`, marks ignored) | SOURCE | Lemma 2.10: depends only on `(M̄,T,C¹,C²)` |
| 4 | `w₀ : Fin n → Step`; `i j : ℕ` | TYPING | |
| 5 | `i <= arcLen w₀`, `j <= halfCount w₀` | TYPING (range of the marks; outside the range the event is empty, value would be 0) | AUTO-12: index bounded as in source |
| 6 | law `uniformWalk n = Measure.pi (uniformStep)`, conditioning event `UnmarkedIso` class | SOURCE | uniform Mullin map via Prop 2.7 |

EXCESS: 0. **Conclusion check.** "uniform over vertices of `ba`" = `|ba|+1` values `0..|ba|` for `vidx` (E1 confirms `vIdx` ranges there and `arcLen` equals the oracle's `|m.arc|`); "uniform over `∅ ∪ halves`" = `0..H` for `eIdx` (0 = ∅, else 1 + rank from `C²`; matches `half_order` of the oracle, E1). Joint uniformity gives both marginals uniform and independence given the unmarked data, i.e. exactly the statement. Equality as `ℝ≥0∞` with the conditioning set of positive mass (contains `w₀`), so not vacuous. The orientation invariance (part 1) is true for the Lean definitions: `orient` uses `contour`, `baSeg`, `tree`, `alp` only (no `vidx`, `ebar`).

**Verdict: PASS.** `DECLARATION_FIDELITY: PASS`, `DRAFT_ALLOWLIST: PASS`, `PROOF_STATUS: FROZEN_UNPROVED`.

### 1.3 `lemma_2_18` (1285-1289) and `lemma_2_18_restricted` (1294-1298) — Lemma 2.18 (`prelim.tex` 443, `paper.txt:L1603-1640`), erratum E1

**Source reconstruction.** τ = least n ∈ ℤ₊ with `L(n) = min_{0<=j<=n-1} L(j) - 1` and `R(n) = min_{0<=j<=n} R(j)` (else ∞). `E_{ℓ,r} = {τ<∞, L(τ-1) = -ℓ, R(τ) = -r}`. Printed: for all ℓ,r, `P[E_{ℓ,r}] > 0`, conditionally on `E_{ℓ,r}` the map of `W|[0,τ-1]` is Boltzmann(ℓ,r), and `C_{ℓ,r} = 4P[E_{ℓ,r}]`; Def 2.17: `C_{ℓ,r} ∈ (0,∞)`. By E1 the printed statement is false for ℓ >= 1 (conditional law is Boltzmann restricted to walks with no earlier simultaneous running minimum); true for ℓ = 0; well-definedness `0 < C < ∞` follows from the walk representation.

I rechecked E1 mathematically: for `ℓ = 0` the first-passage walks of length n with `L(τ-1) = 0` are exactly the walks of `A_{0,r}`, since `L >= 0` throughout makes an earlier candidate time impossible (a candidate needs `L(k) = min - 1 <= -1`), and the closing W step is forced; conversely `L(τ-1) = 0 = min` forces `L >= 0`. So `C_{0,r} = Σ_{w ∈ A_{0,r}} 4^{-|w|} = Σ_{w first passage} 4^{-|w|} = 4P[E_{0,r}]`.

**Lean.** `lemma_2_18`: `(∀ ℓ r, 0 < boltzC ℓ r < ⊤) ∧ ∀ r, P[E_{0,r}] ≠ 0 ∧ boltzC 0 r = 4 P[E_{0,r}] ∧ law(prefix of length τ-1 | E_{0,r}) = boltzmannLaw 0 r`. `lemma_2_18_restricted`: for all ℓ,r: `P[E] ≠ 0`, law of the prefix given `E` equals `boltzmannLawFirst ℓ r`, and `4P[E_{ℓ,r}] = Σ firstPassageWeight`.

| # | binder | bin | cite |
|---|---|---|---|
| 1 | `ℓ r : ℕ` (all, resp. `r` with ℓ = 0) | SOURCE for 2.18(1); RULED E1 for the restriction ℓ = 0 | printed Lemma 2.18 is false for ℓ >= 1 |
| 2 | (`lemma_2_18_restricted`) `ℓ r : ℕ` | RULED E1 (candidate B, true τ-statement) | E1, D1A-1 |
| 3 | law `walkLaw`, event `EEvent`, `tauOf` | SOURCE | Lemma 2.18 |

No hypotheses at all: EXCESS 0, non-vacuous (the first conjunct is a pure statement about numbers; positivity of `P[E]` is a conclusion).

**Conclusion check (3.).** `tauOf` is the literal least element of `{n >= 1 | IsMinOver L (n-1) (L n + 1) ∧ IsMinOver R n (R n)}` (`IsMinOver f m a` = `a = min_{0<=j<=m} f j` as `(∀ j<=m, a <= f j) ∧ ∃ j<=m, f j = a`), `⊤` if empty (`⨅` over `ℕ∞`). `EEvent` literal. The law is taken on the walk `Z|[0,τ-1]` (prefix of length `τ-1`) rather than on maps; by Prop 2.7 these are the same (AUTO-1). The function `ω ↦ prefixList ω (τ.toNat - 1)` is measurable (finitely determined on each piece of a countable partition), so `Measure.map` is not the junk 0.

**Verdicts.** `lemma_2_18`: PASS (author decision A-O1 below: which of (A)/(C)/(B) is frozen). `lemma_2_18_restricted`: PASS. Both `PROOF_STATUS: FROZEN_UNPROVED`.

### 1.4 `lemma_2_19` (1305-1318) — Lemma 2.19 (`prelim.tex` 475, `paper.txt:L1643-1680`)

**Source reconstruction.** For ℓ,r ≥ 0, `m(ℓ,r)` Boltzmann Mullin map (Def 2.17), `P` its leftmost directed geodesic from `x¹` to `x²` (Def 2.14: clockwise boundary arc of the union of directed geodesics; may degenerate), `(m^L,E^L)`, `(m^R,E^R)` the left/right geodesic maps (Def 2.15). Then `m^L` determines `E^L`, `m^R` determines `E^R`, and the directed maps are conditionally independent given `|P|`. AUTO-1: stated on the (canonical) encoding walks `f₃(m^L)`, `f₃(m^R)` (with the D1A-2 corrections, marks `x²`, `∅`, corners on `ba`, resp. `P`).

| # | binder | bin | cite |
|---|---|---|---|
| 1 | `ℓ r s : ℕ` | SOURCE (`s` = the value of `|P|` conditioned on; `s > ℓ` gives probability 0 on both sides) | Lemma 2.19 |
| 2 | `w : List Step`, `IsA ℓ r w` | SOURCE (support of the Boltzmann law: `#∂_L=ℓ, #∂_R=r, #∂^L=#∂^R=0`, E4) | Def 2.17 |
| 3 | `P : List MDart`, `leftmostGeodesic w = some P` | TYPING (names the literal leftmost geodesic; existence for `IsA` walks is E5 and a lemma of the source) | AUTO-12 literal Def 2.14 |
| 4 | `a b : List Step`, the events | SOURCE | |
| 5 | law `boltzmannLaw ℓ r`, conditioning on `{∃ P, leftmost = some P ∧ |P| = s}` | SOURCE | Def 2.17 |

EXCESS: 0. **Conclusion check.** Part 1 states `ori(m^L) = E_m|_L` and `ori(m^R) = E_m|_R` with `P`-edges singly oriented along `P` (Def 2.15: "every edge in P only singly oriented"). This is stronger than "determines" and is the content of the (Left)/(Right) steps of the proof (`prelim.tex`, after "We further show that their orientations ... are exactly"). Part 2: `P(A ∩ B | |P| = s) = P(A | …)P(B | …)` for all walks `a`, `b`, `A = {enc m^L = a}`, `B = {enc m^R = b}` (E7 shows the `∩`-form version is derivable by a trivial rewrite). Because `enc` is injective on Mullin maps and the corners of `m^L`, `m^R` are canonical (determined by `ba`, resp. `P`), the pair `(enc m^L, enc m^R)` carries the same information as `(dm^L, dm^R)`. E6 supports the factorization.

**Verdict: FAIL on closure, pending A-2.** The statement text is faithful; it consumes `leftGeodesicMap`/`rightGeodesicMap`/`geodesicCutMaps`, whose definition verdict is FAIL (A-2, MAJOR). `DECLARATION_FIDELITY: FAIL (via definition closure)`; becomes PASS once A-2 is repaired and nothing else changes. `PROOF_STATUS: FROZEN_UNPROVED`.

### 1.5 `prop_3_5` (1321-1322) — Proposition 3.5 (`Cut_vertex.tex` 60, `paper.txt:L2053`) and Definition 3.3

**Source.** `n ∈ ℤ₊` is a simultaneous running minimum time if `L(n) = min_{0<=j<=n} L(j)` and `R(n) = min_{0<=j<=n} R(j)`; a.s. there are infinitely many (a.s. `#S = ∞`, all `T_k` finite).

| # | binder | bin |
|---|---|---|
| 1 | `ω` under `walkLaw` (one-sided infinite SRW on ℤ², `infinitePi` of the uniform step law) | SOURCE (the walk of Lemma 2.18/§2.7, `paper.txt:L1817-1840`) |

No other binders; EXCESS 0; non-vacuous. `IsSimultaneousRunningMin Z n := 1 <= n ∧ ∀ j <= n, W(n).1 <= W(j).1 ∧ W(n).2 <= W(j).2` matches (3.2) literally (the `j = n` term is trivial). E7: the independently written set is accepted by `exact`/`convert` from the anchor. Conclusion `Set.Infinite` = `#S = ∞` (all `T_k < ∞` is equivalent).

**Verdict: PASS.** `PROOF_STATUS: FROZEN_UNPROVED`.

### 1.6 `prop_7_1` (1450-1461) — Proposition 7.1 (`Universality.tex` ~ "prop:comparison Mullin cell and cubic map", `paper.txt:L4242-4260`)

**Source reconstruction.** For every p ≥ 0 there is `c_pd = c_pd(p)` such that with probability `1 - O_n(n^{-p})`: `sdp_{DM_{0,n}}(i*,j*) >= sdp_{m_{0,n}}(u_i,u_j)` for all `1 <= i < j <= n`, and `sdp_{DM_{0,n}}(1*,n*) <= c_pd log n (sdp_{m_{0,n}}(u_0,u_n) + 1)`. `DM_{0,n}` = the subgraph of the FUI discrete mated map (dual cubic map of `t_{0,∞}` minus the external face) induced on `{1*,…,n*}`, with the orientation `i* → j*` for `i < j`.

| # | binder | bin | cite |
|---|---|---|---|
| 1 | `p : ℝ`, `hp : 0 <= p` | SOURCE | statement |
| 2 | `∃ c : ℝ, 0 < c` quantified after `p` | SOURCE (c depends on p only) | `c_pd(p)` |
| 3 | `n`, `ω` (event `¬(…)` under `walkLaw`, `walkLaw.real`, `=O[atTop] n^{-p}`) | SOURCE | "1 - O_n(n^{-p})" |
| 4 | `a b : MatedVertex (prefixList ω n) 0 n'` with `a.val < b.val` (`n' = |prefixList ω n|`) | TYPING (`1 <= i < j <= n`: `lo < val <= hi` with `lo = 0`) | |
| 5 | `a.val = 1 → b.val = n'` | SOURCE (the pair `1*, n*`) | |

EXCESS: 0; no premises that could be unsatisfiable (non-vacuous).

**Carrier checks.** `DM_{0,n}`: `dualEdge k` pairs the (at most two) triangles containing the darts `2k`, `2k+1` of the finite `t_n`; for triangles `Δ_i, Δ_j` with `i < j <= n`, sharing an edge in `t_{0,∞}` is equivalent to sharing it in `t_n` (the edge exists after step `j <= n`), so the induced subgraph on `{1..n}` is the dual of `t_n` minus the external face. E2 confirms `dualEdge` multiset = `mated_edges(w)` of the oracle (which implements (7.6)) for all 16384 walks of length 7 (multiplicities included: parallel arrows, D1A-10) and for E1 (length <= 6) exhaustively. `m_{0,n}` quiver (`instQuiverMullinVertex`) = oriented darts of `orientation xs` between red vertex ids; `MullinVertex.u xs t` = red end of the `t`-th active edge (`ofWalk (xs.take t)`), `Fin (n+1)`-typed; orientation and vertex ids agree with the oracle (E1/E2). `sdpE` = `sdp` coerced from `ℕ∞` to `ℝ≥0∞` (`⊤` stays `⊤`, so `⊤ <= ⊤` holds and the inequalities mean the same as in the source for unreachable pairs, which the source excludes by a.s. claims).

**Verdict: PASS.** `PROOF_STATUS: FROZEN_UNPROVED`. (Minor remark A-5 on `MatedVertex` typing.)

## 2. Definition verdict blocks

Legend: BM = BODY_MATCH, PC = PUBLIC_CARRIER, WD = WELL_DEFINEDNESS, CH = CHARACTERIZATION, CI = CHOICE_INDEPENDENCE, DV = DEFINITION_VERDICT. Unless stated, WD/CH are `N/A_LITERAL` (literal definition by a formula or algorithm) and CI is `N/A` (no choice). Line ranges refer to `Surface.lean`.

**D1. Walks and steps** — `Step`, `Step.vec`, `walkPos`, `prefixList`, `walkAt`, `listWalkAt` (49-80), `uniformStep`, `instMeasurableSpaceStep`, `instMeasurableSingletonClassStep`, `instFintypeStep`, `walkLaw`, instances (962-985), `uniformWalk` (~993). BM OK (four increments, `walkAt Z n` = `W(n)` with `W(j)-W(j-1) = Z (j-1)`, E1 for `walkPos`), PC OK, DV **PASS**.

**D2. Mullin procedure** — `EdgeColor`, `TEdge`, `TTri`, `MullinTriangulation`, `dartRev`, `.init`, `dtail/dhead/dcol`, `pushL`, `popL`, `pushR`, `popR`, `step`, `ofWalk`, `u` (82-223). BM OK against Def 2.1 case by case: (1,0): red `u_j`, red edge `u_{j-1}→u_j` pushed on the left stack, green `u_j→v_{j-1}`, new active; (0,1): symmetric; (-1,0): pop the preceding edge iff it is red (`dcol p = .red`) closing with a green `x → v`, else a new yellow edge (empty stack = `λ₀` green ⇒ yellow, the `j=1` convention); (0,-1): symmetric with blue/purple; triangle `Δ_j` is built at `ofWalk` step `j` from `t_{j-1}` (`p.2 + 1`; no off-by-one: `tri j = tris[j-1]`, E1). Boundary orientation (external face on the left of each boundary dart, clockwise) is consistent with the triangle dart cycles (I checked u→v→w→u in `pushL`, `p,a,rev` in `popL`). PC: arbitrary `MullinTriangulation` values exist, but every use in anchors is through `ofWalk` (junk `[d/2]!` of `dtail` unobservable; A-3). DV **PASS** (A-3 minor).

**D3. Boundary pieces and face structure** — `lowerLeft`, `upperRight` (of triangulations), `bdry`, `cycNext`, `triOf`, `phi`, `rotCW`, `isRY`, `TTri.darts`, `ng`, `isBlueTri`, `tri`, `redV`, `outD`, `fuel`, `nextFromAux`, `nextFrom`, `sig`, `alp`, `tailM`, `headM`, `inT`, `mdarts`, `sigInv`, `startM`, `endM`, `vidx`, `ebar`, `iterList`, `MDart`, `MDart.key` (225-374, 739-742). These realize Def 2.4 (`M̄`: red/yellow edges, black edges and half edges of blue/purple triangles, rotation `σ̂`, involution `α̂`, corners named by the following dart, `v̄` index `#yellow`, `ē` = half edge of the last blue triangle from the active edge, none if the blue arc is empty). BM OK (E1: all derived quantities `vIdx, eIdx, arcLen, halfCount, V, V̄, orient` equal the oracle on 21,887 walks). `nextFromAux` has a fuel `inl 0` default at fuel 0 and `cycNext`, `ng`, `redV`, `outD`, `sigInv` have `0`/identity defaults: unobservable for darts of `ofWalk` outputs (fuel `2|E|+3` exceeds the vertex degree; E1/E2). PC: finite `fuel` bounded loops, no source-domain junk reached. DV **PASS** (A-3 minor, bounded loops / defaults are internal).

**D4. Mullin map data and intrinsic definition** — `MData`, `MMap`, `MData.phi`, `cstep`, `contour`, `baSeg`, `restSeg`, `halves`, `orbit`, `orbKey`, `orbCount`, `treeReach`, `IsMullin`, `MMap.IsMullin`, `IsUnmarkedIso`, `IsIso`, `Iso`, `MMap.Iso`, `MMap.UnmarkedIso`, `vIdx`, `eIdx`, `arcLen`, `halfCount`, `lowerLeft`/`upperLeft`/`upperRight`/`lowerRight` (of maps), `MullinTriangulation.toData`, `mullinMap` (387-648). `IsMullin` row by row: see 1.1 (all conjuncts source-backed, AUTO-3 repair present, no theorem-shaped content). `contour` starts at `σ̂⁻¹ c1`, stops before `σ̂⁻¹ c2`, bounded by `|dom|+2`, "at least one step, a full tour if `C¹ = C²`" (matches the source, Figure 9 middle, E1). The four boundary pieces match Lemma 2.4/2.12 counts (E4 and E1). `IsIso` preserves α̂, σ̂, tree, `C¹`, `C²`, `vidx`, `ebar` (does not mention `σ̂⁻¹`, which is the inverse of `σ̂` on `dom` for `IsMullin` data: fine). `mullinMap xs = if xs.isEmpty then .point else .proper (toData ..)`: the `isEmpty` split is the size-0 case required by D1A-7, not a junk branch. BM OK, WD N/A, CH N/A. PC: `MData` is an unrestricted structure; every anchor guards it by `IsMullin` or takes it from `mullinMap`. Hard edge cases (C¹ ≠ C² with equal apex): `IsMullin` rejects them (the arc is a non-simple loop) which is exactly AUTO-3 and E3 shows that the accepted data round-trips. DV **PASS**.

**D5. Orientation and directed maps** — `MData.orient`, `MMap.orient`, `orientation`, `MullinVertex` (structure), `instQuiverMullinVertex`, `MullinVertex.u`, `MullinVertex.dist`, `lowerVertices`, `upperVertices` (629-693). `orient` = tree darts outside `ba` both ways (`ba.contains x || !ba.contains (alp x)`), `ba` darts clockwise, non-tree darts crossed first by the contour (`idxOf x < idxOf (alp x)`), half edges excluded: literal Def 2.9, E1/E2 agree with `mullin.orientation` on all tested walks. Quiver: one arrow per oriented dart, multiplicity-blind `sdp`. `MullinVertex.u`: `Fin (n+1)` index (no out-of-range value); the `dite` fallback `⟨0, _⟩` in the proof field (666-668) is dead by the lemma "u_t is a red vertex of `t_t`" and is flagged A-3. `MullinVertex.dist` returns `none` off-vertex or unreachable (used only to define geodesic arrows; fine). BM OK. DV **PASS** (A-3).

**D6. Geodesics, leftmost geodesic** — `geodesicArrows`, `leftmostBoundaryArcWith`, `leftmostGeodesic`, `firstIn`, `sigOn`, `sigInvOn`, `faceId`, `edgeId`, `phiM`, `floodFaces` (695-773). Literal Def 2.14: `G` = arrows with `dist x tail + 1 + dist head y = dist x y` (all finite); restrict `σ̂` to `G ∪ α̂ G` by "first dart of the set clockwise at or after `z`", follow the restricted face permutation from the corner `C¹` (first dart of the set after `startM`) until the corner `C²`; `[]` when `u₀ = uₙ`; `none` if unreachable. No greedy rule (AUTO-12 respected). `dist`-parameter is generic (`leftmostBoundaryArcWith dist`); the public `leftmostGeodesic` instantiates `MullinVertex.dist`; the oracle comparison (E1, E2; BFS stand-in with identical values) matches `geodesic.leftmost_boundary` including the edge cases where the union of geodesics is not a simple tree. BM OK, WD N/A, CH N/A (literal boundary arc, not a choice). DV **PASS** (A-6 minor on the generic `dist`).

**D7. Cut maps (Def 2.15)** — `geodesicCutMaps`, `leftGeodesicMap`, `rightGeodesicMap`, `leftRestrictedOrient`, `rightRestrictedOrient` (775-812, ~1200-1213). With the D1A-2 corrections BM OK for `P` a directed geodesic from `x¹` to `x²` (E1/E2: encoding walks and sizes of both maps equal `geodesic_maps` + `f3`, E6: the Φ factorization). **FAIL on PUBLIC_CARRIER**: the definition is total on every `P : List MDart` (list of arbitrary darts), and has a default branch `| _, _, _, _ => (.point, mullinMap xs)` (802) which is reached not only for `P = []` (source: left map is a point, right map is `m`, correct) but also for nonempty `P` when the boundary stack is empty, and the dart-wise formulas assign unconditioned "invented semantics" to a `P` that is not a directed geodesic. BM OK on the source domain, PC FAIL, WD N/A, CH N/A, CI N/A, **DV FAIL (A-2, MAJOR)**. The restricted-orientation helpers (`leftRestrictedOrient`, `rightRestrictedOrient`) are literal; DV PASS but inherit the A-2 closure.

**D8. Boltzmann law (Def 2.17)** — `IsA`, `instMeasurableSpaceListStep`, `boltzWeight`, `boltzC`, `boltzmannLaw` (814-842). `IsA ℓ r w`: end point `(-ℓ,-r)` and both coordinates `>=` their final values; equal (E4) to `#∂_L=ℓ ∧ #∂_R=r ∧ #∂^L = #∂^R = 0` of the encoded map. `boltzC = Σ' 4^{-|w|} 1_A` literal, never through τ (D1A-1); `boltzmannLaw = C⁻¹ • Σ_w weight(w) δ_w`. BM OK, WD OK (the value `C ∈ (0,∞)` is the first conjunct of `lemma_2_18`; no choice involved), CH N/A_LITERAL, CI N/A. PC: the law lives on walks, the maps are their images under f2∘f1 (R1, AUTO-1); no junk. DV **PASS** (A-4: statement-level reading only).

**D9. τ, E, first passage (Lemma 2.18 support)** — `IsMinOver`, `IsTauCandidate`, `tauOf`, `EEvent`, `FirstPassage`, `firstPassageWeight`, `boltzmannLawFirst`, `hitTimeL`, `hitTimeR` (845-854, 1160-1196). Literal (2.20), (2.21), (4.1): `tauOf` = least candidate in `ℕ∞` (`⊤` if none), `EEvent` ∃-form. `hitTimeL/R` use `Nat.find` under `open Classical`: classical decidability of an `∃` only; `Nat.find` is a function of a proved `∃`, not a choice among several values. BM OK, DV **PASS**.

**D10. FUI Mullin map and `x_k`** — `FutureVertex`, `instQuiverFutureVertex`, `xVertex` (856-882). Vertices = red ids of some `t_{0,n}`; dart ids and vertex ids are stable (append-only), so the arrows are the increasing union of `orientation (prefixList Z n)` (source: "`E_{0,∞}` is the increasing union of `E_{0,n}`", `paper.txt` near L1925). `x_0 = u_0`, `x_{-k} = u_{τ_k}` (`hitTimeL`), `x_k = u_{η_k}` (`hitTimeR`): consistent with the source (`x_{-(k-1)}` is the k-th vertex of `∂_L t_{0,∞}`; `x_k`, k >= 1, is the vertex of the k-th half edge = the red vertex of the blue triangle created at the `k`-th new running minimum of `R`). `Option` result with `none` when the hitting time is infinite (a.s. not, thm_1_5) and in a dead `dite` branch (`u_n` is always red). BM OK. DV **PASS** (A-3 minor).

**D11. Simultaneous running minima (Def 3.3)** — `IsSimultaneousRunningMin`, `simultaneousRunningMinTimes` (884-891). Literal. DV **PASS**.

**D12. Discrete mated map (§7.1)** — `dualEdge`, `MatedVertex`, `instQuiverMatedVertex` (893-914). BM OK (E2, multigraph, `a < b` orientation = `DO_{0,∞}`). PC: `MatedVertex xs lo hi` is typed `lo < val <= hi` but not `<= xs.length`; vertices beyond `xs.length` are isolated: not observable in `prop_7_1` (hi = length), flagged A-5. DV **PASS** (A-5 minor).

**D13. Arc diagrams, meandric systems, induced open meandric systems** — `ArcDiagram`, `MeandricSystem`, `MeandricPoint`, `instQuiverMeandricPoint`, `IsMeandricArc`, `OpenMeandricVertex`, `instQuiverOpenMeandricVertex`, `uniformMeandricSystem` instance (916-960, ~1004-1010). `ArcDiagram n` = fixed-point-free involutions of `Fin (2n)` without crossing `a < b < U a < U b`; the crossing condition is vacuous when `a > U a`, so it constrains each pair of arcs once: equivalent to non-crossing perfect matchings. `Hom a b` = three arrow kinds (segment, upper arc, lower arc), orientation `a < b`, parallel arrows allowed. `IsMeandricArc` = (7.7). BM OK, WD N/A, CH N/A, DV **PASS**.

**D14. Other helpers in my line range** — `instMeasurableSpaceListStep`, `instMeasurableSpace..`, trivial; DV PASS.

## 3. Findings

| id | severity | where | finding | correction |
|---|---|---|---|---|
| **A-1** | **MAJOR** | `prop_2_7`, 1258-1264 (source `paper.txt:L1112-1134`, `prelim.tex` Prop "Mullin bijection") | Conclusion weaker than "f1, f2, f3 are bijections": the invariance of `encodingWalk` under `MMap.Iso` (f3 well defined on isomorphism classes, hence injectivity of f2∘f1 up to isomorphism) is not stated nor derivable from the two conjuncts. | Add the conjunct `∀ (D D' : Type) [DecidableEq D] [DecidableEq D'] (m : MMap D) (m' : MMap D'), m.IsMullin → m'.IsMullin → MMap.Iso m m' → m.encodingWalk = m'.encodingWalk` (true for the Lean definitions: all inputs of `encodingWalk` are `IsIso`-invariant). Needs author approval (statement change). |
| **A-2** | **MAJOR** | `geodesicCutMaps`, `leftGeodesicMap`, `rightGeodesicMap`, 784-812 (Def 2.15, `paper.txt:L1470-1530`); consumed by `lemma_2_19` | Public definitions are total on every `P : List MDart`, with a default branch (802) for any `P`/boundary combination other than the four-`some` case: invented off-source semantics and a junk branch observable on the public carrier (AUTO-12: public index arguments typed where the source index is bounded; here the source domain is "directed geodesic from `x¹` to `x²`"). The anchor `lemma_2_19` only applies them under `leftmostGeodesic w = some P`, so no theorem is false, but the skill treats the carrier itself as failing (no waiver). | Restrict the domain: either take `P` as a subtype/structure `{P : List MDart // IsDirectedGeodesicFromTo xs P}` with a literal predicate (arrows of `orientation`, consecutive, `length = dist u₀ uₙ`), or define `leftCutMaps xs : Option (MMap × MMap)` from `leftmostGeodesic xs` only. Keep the `P = []` case explicit. Then `lemma_2_19` reads `∀ w, IsA ℓ r w → ∃ P, …`. |
| A-3 | MINOR | 666-668 (`MullinVertex.u` fallback `⟨0,_⟩`), 872-882 (`xVertex` `none` in the `dite`), 131-141, 241-242, 273, 285, 290, 300, 349 (junk `[·]!`, `getD 0`, fuel 0) | Dead default branches / junk values that are never reached on `ofWalk` data (needs the lemma "u_t is red", fuel exceeds degree). Not observable through any anchor (E1/E2: no mismatch). | Optional: make `MullinVertex.u` a subtype value by proving redness inside (needs a lemma), or record in the audit that these are internal and unreachable. Recommend accept. |
| A-4 | MINOR | 814-842 (`IsA`, `boltzmannLaw`) | The Boltzmann law of Def 2.17 is a law on Mullin maps with `#∂_L = ℓ, …`; Lean defines it on walks of `IsA` (R1 walk-built, AUTO-1). The equivalence is Lemma 2.4 + Prop 2.7 (not an anchor). Numerically verified (E4: 267,589 pairs, 0 mismatches). | Accept (AUTO-1/R1); no code change. |
| A-5 | MINOR | 903-914 (`MatedVertex xs lo hi`) | Not bounded by `xs.length`: vertices beyond `|xs|` are isolated. Not observable (the anchor has `hi = |xs|`). | Optional: add the bound `hi <= xs.length` as a field or to the quiver domain; recommend no change. |
| A-6 | MINOR | 704-732 (`geodesicArrows dist`, `leftmostBoundaryArcWith dist`) | Public helpers parametrised by an arbitrary `dist`; semantic only at `dist = MullinVertex.dist`. | Mark them `private`/internal or document; no semantic effect. |
| A-7 | MINOR (cosmetic) | 30-38 (module docstring) | Garbled sentence "and the \nThe theorem anchors  The anchors are `sorry`-bodied …" (a paragraph is truncated). | Rewrite the docstring before freezing (does not affect meaning). |
| A-8 | INFO | — | `E_{c,d}` windows (AUTO-4) and `y_k` are not defined in the surface, hence not audited here; `MullinVertex.dist` returns `none` for non-vertex ids, used only inside `geodesicArrows`. | none |

No BLOCKER. No EXCESS binder in any anchor.

## 4. Summary

| item | result |
|---|---|
| anchors PASS | `lemma_2_10`, `lemma_2_18`, `lemma_2_18_restricted`, `prop_3_5`, `prop_7_1` (5) |
| anchors FAIL | `prop_2_7` (A-1, MAJOR, one conjunct), `lemma_2_19` (via closure on A-2, MAJOR; text faithful) (2) |
| definitions PASS | D1-D6, D8-D14 (all except D7 and its restricted-orientation siblings' closure) |
| definitions FAIL | D7: `geodesicCutMaps`, `leftGeodesicMap`, `rightGeodesicMap` (3 declarations) |
| EXCESS binders | 0 (prop_2_7: 0, lemma_2_10: 0, lemma_2_18: 0, lemma_2_18_restricted: 0, lemma_2_19: 0, prop_3_5: 0, prop_7_1: 0) |
| binder counts (SOURCE/STANDING/TYPING/RULED/EXCESS) | prop_2_7: 9/0/5/1/0 · lemma_2_10: 2/0/4/0/0 · lemma_2_18: 1/0/0/1/0 · lemma_2_18_restricted: 0/0/0/1/0 (+ walk law SOURCE) · lemma_2_19: 4/0/1/0/0 · prop_3_5: 1/0/0/0/0 · prop_7_1: 3/0/1/0/0 |
| proof status | all `FROZEN_UNPROVED` (sorry bodies) |

## 5. Open author decisions (genuinely open)

- **A-O1 (`lemma_2_18`).** Which Lemma 2.18 candidates to freeze: (A+C) as is (`lemma_2_18`, the ℓ = 0 identity plus `0 < C < ∞` for all ℓ,r), and/or (B) `lemma_2_18_restricted` (the true τ-statement for all ℓ,r). Both elaborate and are non-vacuous; (B) is not in the source but is the E1-corrected statement. Recommend freezing both (the second is unused downstream, harmless, and documents E1).
- **A-O2 (`prop_2_7`, A-1).** Approve the extra iso-invariance conjunct (statement change). Recommend yes.
- **A-O3 (`lemma_2_19`, A-2).** Choose the repair (subtype `P` vs `Option`-valued cut from the walk). Recommend the subtype with a literal geodesic predicate, because Def 2.15 is stated for any directed geodesic.
- **A-O4 (A-3/A-5).** Accept the unreachable junk branches (recommend yes: unobservable, and removing them costs dependent-type plumbing).

## 6. Not checked

- The mutation test for walks of length 4 (`T3`) did not finish in the available time; lengths <= 3 passed (E3).
- No exhaustive check that `IsMullin` accepts no non-image data on larger dart sets than the mutants of images (a true enumeration of all intrinsic Mullin maps is out of reach); the evidence is E3 + the rule-by-rule reading in 1.1.
- Probability-side objects (`walkLaw`, `uniformWalk` measure-theoretic properties, `cond` conventions) were read but not given independent numeric tests; Part B owns the probability carriers.
- Lemma 2.19's conditional independence for large n was not tested (E6 is exhaustive only for walks <= 6).
- No theorem body was examined (all `sorry`).
