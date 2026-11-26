# T110 design: proofs of Theorems 1.10 and 1.12 (meandric systems, the √2-mated-CRT map)

Author: D9 design agent (Sonnet), 2026-11-26. Nothing here is tracked Lean code. Every statement in the code blocks was
elaborated in transient probes (`.lake/probes/D9/P1..P4.lean`; `sorry` only there; directory deleted at the end).
Numerics: `tools/ref/mated.py`, `tools/ref/mullin.py` and a few lines of Python (§1.3).

## 0. Summary

* **No defect in the frozen statements or definitions of Thms 1.10/1.12** (§1). Nothing needs an author ruling. Three
  source repairs (SOURCE_GAP, statements unchanged): the uniformity of the union bound (7.25), the exponent of the one-window bound
  needed for (7.32) (`31/4`, not `8`), and the step `sdp(u_1,u_j) ≥ sdp(u_0,u_j) − 1` hidden in (7.27) (§2.1).
* **§6 inputs.** Only the *statements* of the frozen `thm_6_1` (at `(i,j) = (0,n)`, `C = (log n)^{5/3}`) and `thm_6_4` (part (2) only, from the
  conjunction) are consumed. Neither `sec6_tail_prefix` (AUTO-24) nor any internal §6 lemma is needed. Because both anchors are `DRAFT_SORRY`
  until S6-D / S6-J seal, everything is built as `thm_1_10_of_scales` / `thm_1_12_of_scales` with the two statements as `Prop` hypotheses
  (`Thm61Stmt`, `Thm64Stmt`, elaborated equal to the anchors' types); the providers are one line each once the anchors seal (§4).
* **Prop 7.1, 7.2, Lemma 7.3, the window lemmas, the KMT coupling are all sealed/landed**: no new Mullin-side mathematics is needed except two small
  facts (every vertex is some `u_t`; `sdpE (u_0) (u_1) ≤ 1`).
* **Thm 1.12 law transfer (Q-D5-4) is designed concretely** (§3): *countable-time ("rational") versions of the events*, measurable on
  `ℚ∩[0,m] → ℝ`, compared through finite-dimensional-law uniqueness (`IsProjectiveLimit.unique`) on the Pi σ-algebra; **no canonical space and no
  measurable-version of the paths is needed**; `P.real` of the (non-measurable) frozen event is the outer measure, handled by `measure_mono_ae`.
* **Packets T1–T11 ≈ 9.7k lines** (all S/M), two workers; riskiest first: the law transfer (T5), the Dyck/arc bijection with the pi-measure
  bookkeeping (T9, T10), the gate on `thm_6_4(2)` (S6-I).

## 1. Frozen-definition reconnaissance

### 1.1 What each object is (read from the frozen files)

| Object | Reading |
|---|---|
| `ArcDiagram n` | fixed-point-free involutions `U` of `Fin (2n)` with no `a < b < U a < U b` (a crossing pair always has this form after naming the left endpoints). |
| `MeandricSystem n = ArcDiagram n × ArcDiagram n`, `MeasurableSpace = ⊤`, `uniformMeandricSystem n = uniformOn univ` | uniform on pairs; `⊤` makes every event measurable, and the type is finite so `uniformOn` is the counting ratio. |
| `MeandricPoint M` (`pt : Fin (2n)`, 0-indexed) | point `pt + 1` of the paper. Quiver: `Hom a b = {e : Fin 3 // a.pt < b.pt ∧ (e=0 → b = a+1) ∧ (e=1 → M.1.1 a = b) ∧ (e=2 → M.2.1 a = b)}`: one arrow per edge kind, orientation `i<j`: Def 1.9. |
| `MatedCRTVertex L R 0 n` | `{val : ℤ // 0 < val ≤ n}`; `L R` are phantom parameters of the *type*, they only enter the quiver. Quiver: arrow `a→b` (`a<b`) of kind `0` iff `matedCond L`, kind `1` iff `matedCond R` (so `j = i+1` gives two arrows, as in the paper). |
| `matedCond B i j` | `max (sInf (B '' [i-1,i])) (sInf (B '' [j-1,j])) ≤ sInf (B '' [i,j-1])` = (1.11). Genuine infima iff the three images are bounded below; true for continuous `B`, i.e. off a null set (otherwise `sInf = 0` junk). |
| `sdpE a b` | `(sdp a b : ℕ∞)` cast to `ℝ≥0∞`; `⊤` iff unreachable. `sdpE a a = 0`. |
| thm_1_10 | `¬(∃ a b, a.pt ≤ b.pt ∧ n^{1/3}/(log n)^5 ≤ sdpE a b) ∧ (∀ a b, a.pt ≤ b.pt → sdpE a b ≤ n^{1/3}(log n)^8)` has `uniformMeandricSystem n`-real-measure `=O n^{-p}`. Real powers and `log`; for `n ≤ 1` the thresholds degenerate (irrelevant for `=O[atTop]`). |
| thm_1_12 | same with `P.real {ω | ¬(…)}` for an arbitrary `IsTwoSidedPlanarBM L R P`, vertices of `G_{0,n}(L · ω, R · ω)` = `1..n`, i.e. `max_{1≤i≤j≤n}`. |
| `IsTwoSidedPlanarBM L R P` | the four one-sided paths are `IsBrownianReal` (finite-dim laws **and** a.s. continuity) and independent as `Bool×Bool`-indexed path families. Only the forward halves `t ↦ L t`, `t ↦ R t`, `t ≥ 0` matter for `G_{0,n}`. |

**Measurability (the one point needing care).** For an arbitrary `Ω` the event `{ω | ¬(…)}` of thm_1_12 is not measurable (`sInf` over uncountable
images, paths only a.s. continuous, `L t` only `AEMeasurable` through `IsBrownianReal.hasLaw`). `P.real` of it is the outer measure
`(P S).toReal` (it equals the measure of the completion, since the event differs from a measurable set by a null set); so the frozen statement bounds the
outer probability, which is the correct reading and is *stronger* than any inner reading. Proof consequence: only the inequality direction
`P(event) ≤ P(measurable superset) + 0` is available, and the design of §3 is built to use exactly that.

### 1.2 Verdict

**No defect.** In particular: (a) the arc-diagram predicate is the Catalan family (counts below); (b) `MeandricPoint`'s arrows realise (7.7) via
`IsMeandricArc` (SEC7 A3, `IsMeandricArc (signWalk ε)` = stack matching for all `2^n` words `n ≤ 10`); (c) `matedCond`/(1.11) have the paper's orientation
and coordinates `L`, `R` (SEC7 A1: the discrete (7.6) arrows equal the dual of `t_{0,n}` for all 21 845 walks `n ≤ 7`); (d) the thresholds and the `=O[atTop]` form
match (1.10), (1.12); (e) `thm_1_12` is meaningful for every `Ω` (see 1.1).

### 1.3 Numerics (Python oracle on the same conventions; the frozen Lean objects were already cross-checked in SEC7 §1.2)

* Frozen `ArcDiagram` predicate enumerated over all perfect matchings: counts `1,1,2,5,14,42,132` for `n = 0..6` = Catalan. Dyck→arc map via (7.7) injective with
  Catalan image for `n ≤ 5`; `mated.check_meandric_bijection(5)` passes (IMS of a Dyck pair = the meandric system's edge multiset).
* `n³·P[both walks Dyck] = n³ (C_n/4^n)²` for `n = 1..399`: min `0.0625` (n=1), increasing to `1/π ≈ 0.318`. So the paper's `≥ c n^{-3}` is true; the proof needs only some
  polynomial lower bound, and `C_n ≥ 4^n/((2n+1)(n+1))` (Mathlib `four_pow_le_two_mul_add_one_mul_centralBinom`) gives `(2n+1)^{-2}(n+1)^{-2}` (no Stirling).
* All 21 844 walks `1 ≤ |w| ≤ 7`: `sdp(u_0,u_1) ≤ 1` and the map `t ↦ u_t` is **onto** the vertex set (both used by the lower bound, §2.1).
* Sanity MC of `max sdp` on `MS_n`, `n = 50, 200, 800`: `23, 42, 80` (growth ratio ≈ 1.8 per ×4 in n, vs `4^{1/3} = 1.59` asymptotically; finite-size). The frozen window
  `[n^{1/3}/(log n)^5, n^{1/3}(log n)^8]` is vacuous at these sizes, so no check of the statement is possible by MC.

## 2. Lemma chains

Notation: `T_n := n^{1/3}(log n)^8`, `T'_m := m^{1/3}(log m)^{31/4}`, `τ_n := n^{1/3}(log n)^{-5}`, `τ'_m := m^{1/3}(log m)^{-17/4}`.
`G_{i,j}` = the frozen quiver on `MatedCRTVertex L R i j`; `IMS_{i,j}` = `OpenMeandricVertex SL SR i j`.

### 2.1 Shared Mullin-side layer (packets T1–T3) — graph nodes (7.22)–(7.24), (7.27)–(7.29)

```lean
def Thm61Stmt : Prop := ∃ c₃ c₄ : ℝ, 0 < c₃ ∧ 0 < c₄ ∧ ∀ n : ℕ, 2 ≤ n → ∀ C : ℝ, 0 < C → walkLaw.real {ω | ∃ i j : Fin (…+1), i ≤ j ∧ …} ≤ c₃ * Real.exp (-(c₄ * C ^ (3/4 : ℝ)))
theorem thm61_match : Thm61Stmt := DirectedUST.thm_6_1      -- elaborates: the Prop is the anchor's type (same for Thm64Stmt)
def MullinUpperScale : Prop := ∀ p > 0, (fun n => walkLaw.real {ω | ofReal (n^(1/3) * (log n)^(11/3)) ≤ sdpE (u (prefixList ω n) 0) (u (prefixList ω n) (Fin.last _))}) =O[atTop] (n^(-p))
def MullinLowerScale : Prop := ∀ δ, 0<δ → δ<1 → ∃ A > 1, ∃ N, ∀ n ≥ N, walkLaw.real {ω | ¬ ∃ a b : Fin (…+1), 1 ≤ a.val ∧ a ≤ b ∧ ofReal (A⁻¹ * n^(1/3) - 1) ≤ sdpE (u … a) (u … b)} ≤ δ
theorem scaleUp_of_thm_6_1 (h : Thm61Stmt) : MullinUpperScale     -- C = (log n)^{5/3} ⇒ C^{3/4} = (log n)^{5/4}; exp(-c (log n)^{5/4}) = O(n^{-p}) (7.22)
theorem scaleLow_of_thm_6_4 (h : Thm64Stmt) : MullinLowerScale     -- (7.27); needs the two facts below
theorem exists_u_eq (xs) (v : MullinVertex xs) : ∃ t : Fin (xs.length+1), MullinVertex.u xs t = v          -- new (also needed by S6-E)
theorem sdpE_u_zero_one (xs) (h : 1 ≤ xs.length) : sdpE (u xs 0) (u xs ⟨1,_⟩) ≤ 1                          -- new: first step is E or yellow W
theorem walkLaw_map_prefix (m) : walkLaw.map (prefixFn m) = uniformWalk m                                  -- Measure.infinitePi_map_restrict
theorem real_ofFn_event {Z} (hZ : HasLaw Z (uniformWalk m) P) (Q : List Step → Prop) : P.real {ω | Q (List.ofFn (Z ω))} = walkLaw.real {ω | Q (prefixList ω m)}
theorem exp_neg_logpow_isBigO (hc : 0 < c) (p) : (fun n => exp (-(c * (((log n)^(5/3))^(3/4))))) =O[atTop] (n^(-p))
```
*SOURCE_GAP 1 (7.27).* The text derives "max_{1≤i≤j≤n} sdp(u_i,u_j) ≥ A⁻¹n^{1/3} − 1" from Thm 6.4(2), which gives a *vertex* `v ∈ V(m)` with `sdp(u_0,v) ≥ A⁻¹n^{1/3}`.
Repair: `v = u_t` (`exists_u_eq`), `t ≠ 0` (else `sdp = 0`), and `sdp(u_0,u_t) ≤ sdp(u_0,u_1) + sdp(u_1,u_t) ≤ 1 + sdp(u_1,u_t)` (`sdpE_u_zero_one`, `sdpE_triangle`): the pair `(1,t)`.
`sdpE_u_zero_one`: the first step is `E` (red dart `u_0→u_1`) or yellow `W` (`stack = [0]`: dart `0→new`), or `N/S` (`u_1 = u_0`); in Lean from `uIdx_succ_of_lazy` + `sdpE_le_one_of_dart` (`Prop71/Arrow`) and `tpair`/`TimePairs` for the red dart.
`exists_u_eq`: a red vertex is created at an `E` step or a yellow `W` step and equals `u_t` at that time (`Prop71/Vertex`, `Level`; same lemma as S6-E "vertex surjectivity" — **one owner, see §4**).
Thm 6.4 is the conjunction `(1) ∧ (2)` with one `A, N`; `P[¬(1∧2)] ≤ δ ⇒ P[¬(2)] ≤ δ`, so only the `(2)` half of the S6 chain is *used*.

Deterministic chains on a space carrying the coupling `(Z, S, L, R)` of `prop_7_2` (all elaborated; `m ≥ 2`):
```lean
theorem sdp_G_le (hm : 2 ≤ m) (hc : CompEvent m c z s bl br) (h71 : <prop_7_1 (b) for List.ofFn z with constant c₇₁>) (a b) (ha : a.val = 1) (hb : b.val = m) :
    sdpE (a.toMatedCRT bl' br') (b.toMatedCRT bl' br') ≤ ofReal (c*(log m)^3) * (ofReal (c₇₁*log m) * (sdpE (u 0) (u last) + 1))      -- (7.23), bl' = fun t => bl t.toNNReal
theorem chain_up_arith (c c₇₁) (hc : 0<c) (hc' : 0<c₇₁) : ∃ N, ∀ m ≥ N, ∀ x, x < ofReal (m^(1/3) * (log m)^(11/3)) →
    ofReal (c*(log m)^3) * (ofReal (c₇₁*log m) * (x+1)) < ofReal (m^(1/3) * (log m)^(31/4))                                          -- 4 + 11/3 = 23/3 < 31/4
theorem chain_low_arith (c A) (hc : 1 ≤ c) (hA : 1 < A) : ∃ N, ∀ m ≥ N, ∀ x, ofReal (A⁻¹*m^(1/3) - 1) ≤ x →
    ofReal (m^(1/3) * (log m)^(-(17/4))) ≤ ofReal (c⁻¹*((log m)^3)⁻¹) * x                                                           -- (7.28)+(7.27); Prop 7.1(a) gives sdp_DM ≥ sdp_m(u_a,u_b)
```
*SOURCE_GAP 2 (exponent).* For Thm 1.10 (7.32) the paper "replaces `n` by `2n`" verbatim; windows then have length `m ≤ 2n` and the one-window bound at threshold
`m^{1/3}(log m)^8` does **not** imply the bound at `T_n = n^{1/3}(log n)^8` (`(2n)^{1/3}(log 2n)^8 > T_n`). Repair: the one-window theorems are stated with exponent `31/4`
(the chain gives `23/3 < 31/4 < 8`), and `m^{1/3}(log m)^{31/4} ≤ T_n` for every `1 ≤ m ≤ 2n`, `n ≥ n₀`. Same exponent for Thm 1.12 (uniform treatment).

### 2.2 Generic analysis (packet T1, `Infrastructure/Mated/Analytic.lean`)

```lean
/-- (7.25)/(7.32): union over all windows 0 ≤ i < j ≤ c·n; c = 1 for G, c = 2 for MS_n -/
theorem union_windows_upper (P) [IsProbabilityMeasure P] (c : ℕ) (E : ℕ → ℕ → ℕ → Set Ω) (p C : ℝ) (hp : 0 < p) (N : ℕ)
    (hsmall : ∀ n i j, i < j → j ≤ c*n → ((j-i : ℕ):ℝ) ≤ n^(1/3) * (log n)^8 → P (E n i j) = 0)
    (hbig : ∀ n i j, i < j → j ≤ c*n → N ≤ j-i → P.real (E n i j) ≤ C * ((j-i : ℕ):ℝ)^(-(3*(p+2)))) :
    (fun n => P.real (⋃ i ∈ range (c*n+1), ⋃ j ∈ range (c*n+1), ⋃ (_ : i<j), E n i j)) =O[atTop] (n^(-p))
/-- (7.31)/(7.33): ⌊(log n)²⌋ blocks, each of probability ≤ 1/2, product bound ⇒ O(n^{-p}) -/
theorem block_lower (P) [IsProbabilityMeasure P] (Bad : ℕ → Set Ω) (F : ℕ → ℕ → Set Ω) (p) (N)
    (hsub : ∀ n, Bad n ⊆ ⋂ a ∈ Icc 1 ⌊(log n)^2⌋₊, F n a)
    (hmul : ∀ n, P.real (⋂ a ∈ Icc 1 ⌊(log n)^2⌋₊, F n a) ≤ ∏ a ∈ Icc 1 ⌊(log n)^2⌋₊, P.real (F n a))
    (hhalf : ∀ n, N ≤ n → ∀ a ∈ Icc 1 ⌊(log n)^2⌋₊, P.real (F n a) ≤ 1/2) : (fun n => P.real (Bad n)) =O[atTop] (n^(-p))
theorem cond_bound (P) [IsProbabilityMeasure P] (D Bad) (hD : MeasurableSet D) (c) (hc : 0<c) (hDlow : c ≤ P.real D) : (P[|D]).real Bad ≤ P.real Bad / c
```
*SOURCE_GAP 3 (7.25).* The paper unions `n²` windows, each `P[sdp_{G_{0,m}}(1,m) ≥ T_n] = O_m(m^{-p})` "by (7.24)" — the `O_m` is not uniform for small `m`.
Repair (this lemma): windows with `m = j − i ≤ T_n` are empty a.s. (the green path `i+1 → … → j` has `m−1 < T_n` arrows); windows with `m > T_n ≥ n^{1/3}` use `m^{-p₁} ≤ n^{-p₁/3}` with `p₁ = 3(p+2)` and the monotone threshold
`T'_m ≤ T_n`; `n²·C·n^{-(p+2)} ≤ C n^{-p}`. The `(log n)²` blocks: `(1/2)^{⌊(log n)²⌋} = n^{-Ω(log n)} = O(n^{-p})`.

### 2.3 Thm 1.12 (packets T4–T8)

**Countable-time events** (§3 explains why): `TIdx m = {q : ℚ // 0 ≤ q ≤ m}`, `TPath m = TIdx m → ℝ`.
```lean
noncomputable def infT (x : TPath m) (a b : ℝ) : ℝ := ⨅ q : {q : TIdx m // a ≤ q ∧ q ≤ b}, x q.1
noncomputable def matedCondT (x : TPath m) (i j : ℤ) : Prop := max (infT x (i-1) i) (infT x (j-1) j) ≤ infT x i (j-1)
structure CRTVQ (x y : TPath m) where (val : ℤ) (pos : 0 < val) (le : val ≤ m)          -- Quiver: kinds 0/1 by matedCondT x / y
def crtUp (T) (x y : TPath m) : Prop := ∃ a b : CRTVQ x y, a.val = 1 ∧ b.val = m ∧ T ≤ sdpE a b
def crtLow (τ) (x y : TPath m) : Prop := ∀ a b : CRTVQ x y, a.val ≤ b.val → sdpE a b < τ
theorem measurableSet_crtUp (m T) : MeasurableSet {p : TPath m × TPath m | crtUp T p.1 p.2}     -- + crtLow
theorem sdpE_crt_eq_crtQ (hL : ContinuousOn L {t | t ≤ m}) (hR : …) (a b : MatedCRTVertex (fun t => L t.toNNReal) (fun t => R t.toNNReal) 0 m) :
    sdpE a b = sdpE (⟨a.val,_,_⟩ : CRTVQ (restrictT m L) (restrictT m R)) ⟨b.val,_,_⟩        -- continuous: countable inf = sInf
theorem sdpE_crt_shift (hL : ContinuousOn L (Icc i (i+m))) (hR : …) (a b : MatedCRTVertex L R i (i+m)) :
    sdpE a b = sdpE (⟨a.val - i,_,_⟩ : MatedCRTVertex (fun t => L (i+t) - L i) (fun t => R (i+t) - R i) 0 m) ⟨b.val - i,_,_⟩
```
Measurability of `{crtUp}`: `sdpE` of the finite quiver is a function of its finite adjacency pattern; each pattern entry is `matedCondT` = `max (⨅) (⨅) ≤ ⨅` of countable infima of coordinate evaluations (`Measurable.iInf`, `measurableSet_le`); the set is a finite union (over patterns satisfying the predicate) of finite intersections.
`sdpE_crt_eq_crtQ`: for continuous `B`, `⨅_{q∈ℚ∩[a,b]} B q = sInf (B '' [a,b])` (density + `ContinuousOn` + compactness; for the degenerate cell `[i,i]` the integer `i ∈ ℚ`), then `sdpE_eq_of_adj_iff` (Stretch) with the identity equivalence.
`sdpE_crt_shift`: translation commutes with `sInf` for bounded images (continuous paths) and `sdpE_eq_of_adj_iff` with the shift equivalence.

**Transfer** (§3) and one-window bounds (uniform in the probability space):
```lean
structure FwdPair (L R : ℝ≥0 → Ω → ℝ) (P) : Prop := (prob : IsProbabilityMeasure P) (hL : IsBrownianReal L P) (hR : IsBrownianReal R P) (hLR : IndepFun (fun ω t => L t ω) (fun ω t => R t ω) P)
structure BMPairOn (m) (L R) (P) : Prop := (prob) (hL : IsBrownianRealOn m L P) (hR) (hLR : IndepFun (… Set.Icc 0 m …) (…) P)     -- exactly the fields of IsCouplingSeq at index m
theorem fwdPair_of_twoSided [IsProbabilityMeasure P] (h : IsTwoSidedPlanarBM L R P) : FwdPair (fun (t:ℝ≥0) ω => L t ω) (fun t ω => R t ω) P     -- iIndepFun ⇒ pair; IsBrownianReal fields
theorem FwdPair.on (h) (m) : BMPairOn m L R P
theorem FwdPair.shift (h) (t₀) : FwdPair (fun t ω => L (t₀+t) ω - L t₀ ω) (fun t ω => R (t₀+t) ω - R t₀ ω) P      -- IsBrownianReal.shift (Mathlib) + IndepFun.comp
theorem map_pair_eq (h : BMPairOn m L R P) (h' : BMPairOn m L' R' P') : P.map (fun ω => (restrictT m (L · ω), restrictT m (R · ω))) = P'.map (…)   -- Ω Ω' : Type*, arbitrary universes
theorem measure_pair_eq (h h') {A} (hA : MeasurableSet A) : P {ω | (…) ∈ A} = P' {ω | (…) ∈ A}                       -- Measure.map_apply_of_aemeasurable
theorem exists_crt_coupling_up (h61 : Thm61Stmt) : ∃ Ω P L R, (∀ m, BMPairOn m (L m) (R m) (P m)) ∧ ∀ p>0, (fun m => (P m).real {ω | ∃ a b : MatedCRTVertex (L m · ω) (R m · ω) 0 m, a.val = 1 ∧ b.val = m ∧ ofReal (T'_m) ≤ sdpE a b}) =O (m^(-p))
theorem exists_crt_coupling_low (h64 : Thm64Stmt) (δ) : ∃ Ω P L R, (∀ m, BMPairOn m …) ∧ ∃ N, ∀ m ≥ N, (P m).real {ω | ∀ a b : MatedCRTVertex …, a.val ≤ b.val → sdpE a b < ofReal (τ'_m)} ≤ δ
theorem crtUp_prob_le (h61) (p) : ∃ C N, ∀ {Ω : Type u} {L R} {P}, FwdPair L R P → ∀ m ≥ N, P {ω | crtUp (ofReal T'_m) (restrictT m (L · ω)) (restrictT m (R · ω))} ≤ ofReal (C * m^(-p))
theorem crtLow_prob_le (h64) (δ) : ∃ N, ∀ {Ω : Type u} {L R} {P}, FwdPair L R P → ∀ m ≥ N, P {ω | crtLow (ofReal τ'_m) (…) (…)} ≤ ofReal δ
theorem fwdPair_block_prob (h : FwdPair L R P) (K N) {A} (hA : MeasurableSet A) :
    P {ω | ∀ a ∈ range N, (restrictT K (fun t => L (a*K + t) ω - L (a*K) ω), restrictT K (fun t => R (a*K+t) ω - R (a*K) ω)) ∈ A} = P {ω | (restrictT K (L · ω), restrictT K (R · ω)) ∈ A} ^ N
```
Proof of the coupling theorems: `prop_7_2` gives `(Ω, P, Z, S, L, R)` with `IsCouplingSeq` (⇒ `BMPairOn m` for every `m`) and, for `p₁`, a `c`; `prop_7_1 p₁` gives `c₇₁`; `scaleUp`/`scaleLow` the Mullin event. The bad set at index `m` is contained in
`{¬CompEvent m c (Z m ω) (S m ω) (L m · ω) (R m · ω)} ∪ {¬ prop_7_1 event of List.ofFn (Z m ω)} ∪ {Mullin scale event of List.ofFn (Z m ω)}`;
the last two are rewritten with `real_ofFn_event` (all subsets of `Fin m → Step` are measurable) and bounded by `prop_7_1`, `scaleUp` (resp. `prop_7_1(a)` + `scaleLow`); off their union `sdp_G_le`+`chain_up_arith` (resp. `chain_low_arith`) conclude.
`crtUp_prob_le`: `P{crtUp…} = P_m{crtUp…}` (`measure_pair_eq` with `measurableSet_crtUp`, `FwdPair.on`) `≤ P_m(true event)` (`measure_mono_ae` with a.e. continuity from `hL.cont`, `sdpE_crt_eq_crtQ`) `≤` the coupling bound; the constants `C, N` come from the single coupling, hence do not depend on `Ω`.

**Assembly** `thm_1_12_of_scales (h61 h64) … : <thm_1_12 verbatim>` (elaborated). Let `X = fwdPair_of_twoSided hB`.
* *Upper.* `{upper-bad_n} ⊆ ⋃_{0≤i<j≤n} E n i j`, `E n i j = {ω | ofReal T_n ≤ sdpE ⟨i+1⟩ ⟨j⟩ in G_{i,j}(L,R)}` (`sdpE_crt_window` (Window.lean), `a = b` gives `0 < T_n`).
  `hsmall`: the green path (a.e., from continuity) has `j−i−1 < T_n` arrows. `hbig` (`m = j−i > T_n ≥ n^{1/3}`): `sdpE_crt_shift` a.e., `X.shift i`, `crtUp_prob_le` at `m`, `T'_m ≤ T_n`. Then `union_windows_upper` (c = 1).
* *Lower.* `K = ⌊n/(log n)²⌋₊`, `N = ⌊(log n)²⌋₊` (`N K ≤ n`). `F n a = {ω | block a ∈ crtLow (ofReal τ_n)}`; a.e. `Bad_n ⊆ ⋂ F` (window + `sdpE_crt_shift` + `sdpE_crt_eq_crtQ`);
  `τ_n ≤ τ'_K` for large `n` (`17/4 + 2/3 < 5`), `crtLow_prob_le` with `δ = 1/2` gives `P(F n a) ≤ 1/2` (law invariance: `X.shift`, `measure_pair_eq`);
  `fwdPair_block_prob` gives the product; `block_lower`.
  `fwdPair_block_prob`: induction on `N` with `IsPreBrownianReal.indepFun_shift` (Mathlib, weak Markov) at `t₀ = (N−1)K`; for the *pair* `(L,R)` combine `L ⊥ R`, `past_L ⊥ shift_L`, `past_R ⊥ shift_R` into `(shift_L,shift_R) ⊥ (past_L,past_R)` via `indepFun_iff_map_prod_eq_prod_map_map` (small lemma, ~80 lines).

### 2.4 Thm 1.10 (packets T9–T11) — graph nodes (7.32), (7.33), MT4

Sign model: `SignPair m = Fin m → Bool×Bool`, `signMeasure m = Measure.pi (fun _ => uniformSignPair)` (the law of the coupling's `S m`, and `signMeasure_apply : signMeasure m A = A.ncard * 4⁻¹^m`).
```lean
def IsDyckSign (ε : Fin (2n) → Bool) : Prop := (∀ k : ℤ, 0 ≤ signWalk ε k) ∧ signWalk ε (2n) = 0;  abbrev DyckSign n := {ε // IsDyckSign ε}
theorem exists_arc_of_dyck (ε : DyckSign n) : ∃! U : ArcDiagram n, ∀ i j, (U.1 i = j ∧ i < j) ↔ IsMeandricArc (signWalk ε.1) (i+1) (j+1)     -- (7.7)
noncomputable def arcOfDyck (ε) : ArcDiagram n := (exists_arc_of_dyck ε).choose
theorem arcOfDyck_bijective (n) : Function.Bijective (arcOfDyck (n := n))               -- MT4
theorem card_dyckSign (n) : Nat.card (DyckSign n) = catalan n                          -- ≃ {p : DyckWord // p.semilength = n} (Mathlib card_dyckWord_semilength_eq_catalan)
theorem dyckPair_prob_lower (n) : ofReal (1/((2n+1)(n+1))^2) ≤ signMeasure (2n) (DyckPair n)
noncomputable def meandricOfSigns (n) (s) : MeandricSystem n          -- (arcOfDyck, arcOfDyck) on DyckPair, junk (choice) elsewhere
theorem uniformMeandricSystem_eq (n) (Bad) : uniformMeandricSystem n Bad = (signMeasure (2n))[| DyckPair n] (meandricOfSigns n ⁻¹' Bad)
theorem sdpE_meandric_eq_open (s) (hs : s ∈ DyckPair n) (a b : MeandricPoint (meandricOfSigns n s)) : sdpE a b = sdpE (openOfPoint … a) (openOfPoint … b)     -- pt+1, arrows ⇔ segment/IsMeandricArc
theorem ims_window_up (h61) (p) : (fun m => (signMeasure m).real {s | ∃ a b : OpenMeandricVertex (signWalk fun i => (s i).1) (signWalk fun i => (s i).2) 0 m, a.val = 1 ∧ b.val = m ∧ ofReal T'_m ≤ sdpE a b}) =O (m^(-p))
theorem ims_window_low (h64) (δ) : ∃ N, ∀ m ≥ N, (signMeasure m).real {s | ∀ a b : OpenMeandricVertex … 0 m, a.val ≤ b.val → sdpE a b < ofReal τ'_m} ≤ δ
theorem thm_1_10_of_scales (h61 h64) (p) (hp) : <thm_1_10 verbatim>
```
`ims_window_*`: same coupling as §2.3 on the `S`-side (`CompEvent` first conjunct, `sdp_G_le` analogue `sdp_IMS_le`, `real_ofFn_event`, `hS : HasLaw (S m) (signMeasure m)`; events measurable since the type is finite).
`arcOfDyck_bijective`: existence/uniqueness of `U` by the first-return characterisation (for a Dyck word the arc of an opener is its first return; between `i` and `U i` every point is matched inside by the non-crossing predicate, so levels balance); surjectivity by reading `ε_i = decide (i < U i)` and showing it is Dyck with `arcOfDyck ε = U` (strong induction on the arc length, using `a < b < U a < U b → False`); counting by `DyckWord` (Mathlib `DyckWord.card_dyckWord_semilength_eq_catalan`, `firstReturn`/`insidePart`).
`sdpE_meandric_eq_open`: `IsMeandricArc S i j` for a Dyck `S` iff `U (i−1) = j−1 ∧ i < j` (A3-type: stack matching = first return; closers fail `S j < S i`); `sdpE_eq_of_adj_iff` with `a ↦ a.pt+1`.
**Assembly.** `Bad^{up}_{MS}`: `uniformMeandricSystem_eq`, `cond_bound` with `c_n = ((2n+1)(n+1))^{-2} ≥ 1/(36 n⁴)`; on `DyckPair`, `Bad ⊆ ⋃_{0≤i<j≤2n} E n i j` with `E n i j = {s | ofReal T_n ≤ sdpE (IMS_{i,j}(s)) (i+1) j}` (`sdpE_meandric_eq_open`, `sdpE_open_window`);
`signMeasure (2n) (E n i j) = signMeasure (j−i) (E'_{j−i})` — `IMS_{i,j}` depends only on the increments of `signWalk` on `[i,j]`, which are `signWalk` of the block `s|[i,j)` (integer identity, no continuity needed) and `(signMeasure (2n)).map (block i j) = signMeasure (j−i)` (`Measure.pi` marginal, ~150 lines);
`ims_window_up` + `T'_m ≤ T_n` for `m ≤ 2n` (`31/4`); `union_windows_upper` with `c = 2`, exponent `p+4`.
`Bad^{low}_{MS}`: `Bad_S = {s | ∀ a≤b in IMS_{0,2n}, sdp < τ_n} ⊆ ⋂_{a ∈ [1,N]} F n a` (`F n a` = block `a` of length `K = ⌊2n/(log n)²⌋₊` is in the `ims_window_low` event at threshold `τ'_K ≥ τ_n`); `hmul` with equality by independence of disjoint coordinate blocks of `Measure.pi`
(`iIndepFun_pi` + `iIndepFun.indepFun_finset`/`finsets_comp`); `hhalf` from `ims_window_low`, `δ = 1/2` and `block_lower`; `cond_bound` as above.

## 3. The law transfer for Thm 1.12 (answer to Q-D5-4)

**Problem.** The coupling of `prop_7_2` is the only source of `sdp`-comparison, and its Brownian motion `(L m, R m)` lives on an unrelated space and only on `[0,m]`. The statement must hold for *every* `(Ω,P,L,R)` with `IsTwoSidedPlanarBM`.
The frozen event is not measurable, `L t` is only `AEMeasurable`, paths only a.s. continuous.

**Design.**
1. *Countable-time events.* On `TPath m = (ℚ∩[0,m]) → ℝ` define `infT`, `matedCondT`, the quiver `CRTVQ x y` and the events `crtUp`, `crtLow` (code above). They are measurable for the Pi σ-algebra (finite union of finite intersections of `{max (⨅) (⨅) ≤ ⨅}`, `Measurable.iInf` over a countable index). Probe: all definitions and both measurability statements elaborate.
2. *Pathwise equivalence on continuous paths.* `sdpE_crt_eq_crtQ`: for `ContinuousOn B [0,m]`, the true events (`sInf` over images, frozen `MatedCRTVertex`) coincide with the countable ones. Consequence: `{true event} ⊆ᵐ {path ∈ A}` and `{path ∈ A} ⊆ᵐ {true event}` for `A = crtUp/crtLow`.
3. *Law identification.* `BMPairOn m L R P` (the exact fields of `IsCouplingSeq` at index `m`) ⇒ the map `F ω = (restrictT m (L · ω), restrictT m (R · ω))` is `AEMeasurable` (`aemeasurable_pi_iff`, countable index; each coordinate from `hasLaw` on a singleton) and `P.map F` depends only on `m`: for each finite `J ⊆ TIdx m` the restriction has law
   `projectiveFamily (J.image toNNReal)` (`hasLaw`, transported along the injective `q ↦ (q:ℝ).toNNReal`), so by `IsProjectiveLimit.unique` the law of one coordinate path is a fixed measure `μ_m`; `hLR` (restricted along the measurable precomposition `TIdx m → Icc 0 m`) and `indepFun_iff_map_prod_eq_prod_map_map` give `P.map F = μ_m.prod μ_m`. This is `map_pair_eq`; `measure_pair_eq` follows from `Measure.map_apply_of_aemeasurable` (valid for the outer measure of non-measurable preimages).
4. *Use.* Coupling side: `P_m(F⁻¹A) ≤ P_m(true event)` (a.e. continuity). Target side: `P.real(true event) ≤ P(F⁻¹A)` for the upper event, and `P(F⁻¹A) ≤ ..` for the lower one via `measure_mono_ae`; only these two inequalities, never measurability of the frozen event.
5. *Shifts.* `FwdPair.shift` (Mathlib `IsBrownianReal.shift`) plus `IndepFun.comp` keep the hypothesis, so one-window bounds apply to `(L(i+·)−L(i), R(i+·)−R(i))`; the pathwise identity `sdpE_crt_shift` is applied a.e.

**Why not the canonical space `ContPath`/`exists_wiener`.** It needs the same fdd-uniqueness (identify the law of `ω ↦ path` with `wienerMeasure`), a measurable (a.e.-defined) map `Ω → ContPath`, and still leaves the coupling's `[0,m]`-only Brownian motion to be compared; no saving, more bookkeeping.
**Existing infrastructure used:** Mathlib `IsBrownianReal`, `.shift`, `IsPreBrownianReal.indepFun_shift`, `IsProjectiveLimit.unique`, `Measurable.iInf`, `Measure.infinitePi_map_restrict`; project: `Window.lean`, `Stretch.lean`
(`sdpE_eq_of_adj_iff`, `sdpE_le_mul_of_adj`), `Infrastructure/Brownian/{Wiener,Planar}` (non-vacuity: `exists_twoSidedPlanarBM` gives an `Ω` for the hypothesis; sanity only), prop_7_1/7_2.
**Missing (to write):** everything in packets T4–T6.

## 4. Packet plan (S < 500, M < 3000 lines)

New names live in `DirectedUST.Internal.Thm110`, `…Thm112`, `DirectedUST.Mated`; grep-checked unused: `infT TPath TIdx CRTVQ FwdPair BMPairOn IsDyckSign DyckSign signMeasure DyckPair arcOfDyck restrictT Thm61Stmt Thm64Stmt union_windows_upper block_lower cond_bound matedCondT crtUp crtLow meandricOfSigns openOfPoint` (re-check at landing).

| Id | Content | File(s) | Size | Depends on |
|---|---|---|---|---|
| **T1** | `union_windows_upper`, `block_lower`, `cond_bound`, `exp_neg_logpow_isBigO`, `chain_up_arith`, `chain_low_arith` (real analysis, ENNReal arithmetic) | `Infrastructure/Mated/Analytic.lean` | S 450 | — |
| **T2** | `Thm61Stmt`, `Thm64Stmt` (+ `_match` lemmas only in the provider), `scaleUp_of_thm_6_1`, `scaleLow_of_thm_6_4`, `exists_u_eq`, `sdpE_u_zero_one` | `Internal/Thm110/Scales.lean` | M 900 | T1; Prop71/{Vertex,Level,Arrow}; **coordinate `exists_u_eq` with S6-E** |
| **T3** | `walkLaw_map_prefix`, `real_ofFn_event`, `sdp_G_le`, `sdp_IMS_le` (deterministic chains) | `Internal/Thm110/Bridge.lean` | S 400 | T1 |
| **T4** | countable-time events: `infT … crtLow`, measurability, `sdpE_crt_eq_crtQ` | `Internal/Thm112/Countable.lean` | M 900 | Stretch, Window |
| **T5** | `FwdPair`, `BMPairOn`, `map_pair_eq`, `measure_pair_eq`, `fwdPair_of_twoSided`, `FwdPair.on/shift` | `Internal/Thm112/Transfer.lean` | M 1200 | T4 |
| **T6** | `sdpE_crt_shift`, `fwdPair_block_prob` (Markov + pair lemma) | `Internal/Thm112/Shift.lean` | M 900 | T5 |
| **T7** | `exists_crt_coupling_up/low`, `crtUp_prob_le`, `crtLow_prob_le` | `Internal/Thm112/Coupling.lean` | M 800 | T2, T3, T5; sealed prop_7_1/7_2 |
| **T8** | `thm_1_12_of_scales`; provider `Internal/Anchors/Thm_1_12.lean` (`thm_1_12_of_scales thm_6_1 thm_6_4`) | `Internal/Thm112/Assembly.lean` | S 500 | T1, T6, T7; **gate: thm_6_1 (S6-D), thm_6_4 (S6-J) sealed for the provider only** |
| **T9** | `IsDyckSign`, `exists_arc_of_dyck`, `arcOfDyck_bijective`, `card_dyckSign`, `catalan_ge` | `Infrastructure/Mated/Dyck.lean` (+ `Infrastructure/Walk/DyckSign.lean` shared with S6-E) | M 1300 | — |
| **T10** | `signMeasure_apply`, `dyckPair_prob_lower`, `meandricOfSigns`, `uniformMeandricSystem_eq`, `sdpE_meandric_eq_open`, block marginal/independence for `Measure.pi`, IMS window shift | `Internal/Thm110/Sign.lean`, `Window.lean` | M 1400 | T9, `Window.lean` |
| **T11** | `ims_window_up/low`, `thm_1_10_of_scales`; provider `Internal/Anchors/Thm_1_10.lean` | `Internal/Thm110/Assembly.lean` | M 1000 | T1, T2, T3, T10; same gate |

Total ≈ 9.75k lines (SEC7-design §4 estimated the exports at 1.5k; the Brownian transfer, the Markov blocks and the `pi`-measure bookkeeping were not counted).
**Two workers.** A: T4 → T5 → T6 → T7 → T8. B: T1 → T3 → T9 → T10 → T2 → T11 (T2's Mullin lemmas are independent of the rest; T7 needs T2/T3, so B does T1, T3, T2 first if A is ready earlier: order B = T1, T3, T2, T9, T10, T11).
`_of_scales` theorems can land and be audited before S6 seals; the two providers wait for the seals (rule 4); AUTO candidate: use conditional helpers with distinct names (`thm_1_12_of_scales`, rule 3), satisfiability = the provider instantiation.

## 5. Risks (riskiest first)

1. **T5 law transfer** (index conversions between `Finset ℝ≥0`, `Finset (TIdx m)` and `Icc 0 m`; `AEMeasurable` bookkeeping; product of laws from `hLR`). New code, no template; ~1.2k estimated at ±50%. Fallback: restrict to dyadic rationals `k/2^r` (same proof, simpler index arithmetic).
2. **T9/T10**: `arcOfDyck_bijective` (non-crossing ⇒ Dyck, strong induction on arc length) and `Measure.pi` block marginals/independence; many small fiddly lemmas; ×2 size uncertainty.
3. **Gate on `thm_6_4(2)`** (S6-I, Lévy regularity of 0, itself the riskiest §6 item). Suggestion to the §6 orchestrator: the `(2)` half used here also follows from a discrete big-jump argument that avoids the limit process: `-X(-j)` is a sum of i.i.d. `D_i` (Thm 1.7 (1),(2)) with `P[D ≤ -x] ≥ c x^{-3/2}` (Thm 1.8, (1.9)); with `k = a√n` terms, `P[no D_i ≤ -x] ≤ (1 - c x^{-3/2})^k → 0` for `x = c' n^{1/3}`, and the remaining sum is controlled by `concentration_max_partialSum_exists` (S6-C). Only a polylog loss is allowed here (our thresholds have `(log n)^{-5}` of slack), so even `n^{1/3}/(log n)^{1/2}` suffices.
4. **T6 Markov blocks for the pair** (`indepFun_shift` is for one process; the pair combination lemma and the induction with outer-measure events).
5. **Uniform constants over `Ω`** (`∃ C N, ∀ {Ω : Type u}`): by construction (constants from the single coupling) but easy to break by stating the lemma per space; keep the `∃` outside.
6. Exponent bookkeeping (`23/3 < 31/4 < 8`, `T'_m ≤ T_n`, `K^{1/3}(log K)^{-17/4} ≥ τ_n`, `NK ≤ n`): linear but long in `rpow`/`log` form.
7. `exists_u_eq` / `sdpE_u_zero_one` duplication with S6-E (one owner).

## 6. Open questions

* **Q1 (orchestrator/AUTO).** Approve building `thm_1_10_of_scales`/`thm_1_12_of_scales` with `Thm61Stmt`/`Thm64Stmt` as hypotheses (conditional, distinct names, rule 3) so that T1–T11 do not wait for S6; providers after the seals. Alternative: serialize after S6-J.
* **Q2.** Who owns `exists_u_eq` (surjectivity of `t ↦ u_t`): S6-E (needs it for Thm 6.2) or T2? Proposal: whoever starts first; the other imports it.
* **Q3.** The shared Dyck-word equivalence `{ε // IsDyckSign ε} ≃ {DyckWord // semilength = n}` (T9) is also what S6-E's `ust_count_lower` needs; put it in `Infrastructure/Walk/DyckSign.lean` and tell S6-E.
* **Q4 (no ruling needed, record only).** Thm 1.12's frozen statement is about `P.real` of a possibly non-measurable event, i.e. the outer measure; we prove the bound for it (stronger than for any measurable modification). Suggest logging as AUTO-25 (reading, statement unchanged).
