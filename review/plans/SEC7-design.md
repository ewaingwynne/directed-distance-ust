# SEC7 design: discrete mated maps, meandric systems, the mated-CRT map; Props 7.1 and 7.2 on the frozen carriers

Author: D5 design agent (Sonnet), 2026-11-21. Nothing here is tracked Lean code; every statement below was elaborated in transient
probes (`.lake/probes/D5/{S1,S2,S3}.lean`, deleted at the end; `sorry` only there). Evaluations: `A1`-`A5` (same directory).

## 0. Summary of findings

* **No defect in any frozen §7 definition.** Evaluated by `#eval` on the frozen Lean objects (not the Python model): see §1.
* **Correction to the brief's premise.** `prop:7.1` is *not* free of the planar topology: its DEPGRAPH closure (72 nodes after
  deduplication) contains `lem:2.11`, `lem:2.12`, `lem:2.13` (Result A/B use (7.3) = Lemma 2.13 on a geodesic). Only part (a) of Prop 7.1
  and all of Prop 7.2 are topology-free. Prop 7.1(b) consumes the already-designed `lemma_2_13` (INF-design Appendix C / D4); §3.3 states the
  exact interface (`geodesic_time_chain`) so that nobody needs `tpair` in the §7 statements.
* **Structural simplification.** The frozen discrete mated map is *literally* an open meandric system: with `coordL xs, coordR xs : ℤ → ℤ`
  the two (lazy) coordinate walks, `t*_{0,n} ≅ IMS_{0,n}(coordL xs, coordR xs)` as quivers (segments = green, arcs of L = red, arcs of R = blue).
  Steps (1), (2), (3) of Prop 7.2 are then three instances of one **integer level-set lemma**; step (4) is its Brownian twin (§2.2).
* **Prop 7.2 needs no new probability:** `exists_kmt_coupling` + sealed `lemma_7_3` + a deterministic comparison `GoodEvent n c → CompEvent n (c^3)`
  (assembly elaborated, §2.4). No `coupling-glue`, no `apply-lemma-7.3` work beyond ten lines.
* **Degree route: AUTO-9, sharpened** (§3.4): `triDeg v ≤ 2·#{t ≤ n : u_t = v}` and `u_a = u_b ⇒ L(a) = L(b) ∧ L ≥ L(a) on [a,b]`
  (both verified by evaluation); then a union over *all* start times `t₀ ∈ [0,n]` of the geometric visit count (3/4)^k. No creation-time bookkeeping, no [Che17].
* **Sizes:** Prop 7.2 ≈ 4.5k lines, Prop 7.1 ≈ 4.5k lines, exports for Thms 1.10/1.12 ≈ 1.5k; two workers.

## 1. Frozen-definition reconnaissance (with evaluations)

### 1.1 What each frozen object computes

| Object | Computation |
|---|---|
| `MatedVertex xs lo hi` | structure `{val, lo < val ≤ hi}`; the window enters only through the vertex set. |
| `Quiver (MatedVertex xs lo hi)` | `Hom a b = {k : ℕ // (ofWalk xs).dualEdge k = some (a.val, b.val) ∧ a.val < b.val}`; `dualEdge k = (min,max)` of the births of the triangles containing darts `2k`, `2k+1` (`triOf = tris.find?`), `none` unless both darts lie in triangles. One arrow per interior edge of `t_n`: **a multigraph** (green/red/blue edge between the same triangles gives parallel arrows, harmless for `sdpE`). Self-glued edges (same triangle) give no arrow. |
| `MatedVertex.toMatedCRT/toOpenMeandric` | same integer `val` (cast), only defined for `lo = 0`. |
| `matedCond B i j` | `max (sInf (B '' [i-1,i])) (sInf (B '' [j-1,j])) ≤ sInf (B '' [i,j-1])`. For `j = i+1`, `[i,i] = {i}` and the condition holds (the cell infimum is `≤ B i`): matches "(1.11) always holds if j - i = 1". |
| `Quiver (MatedCRTVertex L R lo hi)` | arrow `a → b` of kind `e : Fin 2` for `a < b`: `e = 0` iff `matedCond L`, `e = 1` iff `matedCond R` (so `j = i+1` gives two arrows, as in the paper). |
| `IsMeandricArc S i j` | `i < j ∧ S(i-1) = S j ∧ ∀ k ∈ [i, j-1], S j < S k` (= (7.7), (7.6) red/blue). Uses only `S` on `[i-1, j]`. |
| `Quiver (OpenMeandricVertex SL SR lo hi)` | kinds `0` segment (`b = a+1`), `1` arc of `SL`, `2` arc of `SR`; arrows `a < b`. |
| `signWalk ε k` | `∑_{j < k} ±1` (`0` for `k ≤ 0`, constant `= S(n)` for `k ≥ n`). |
| `listWalkAt xs j` | `(walkPos (xs.take j)).getLastD 0`; first coordinate `L`: `e1 = (1,0)`, `n1 = (-1,0)`; second `R`: `e2, n2`. |
| `CompEvent n c z s bl br` | for all `a < b` in `MatedVertex (ofFn z) 0 n`: `(c log³n)⁻¹·sdpE a b ≤ sdpE_IMS ≤ c log³n·sdpE a b` (IMS of the two `signWalk`s of `s`), and the same for `G_{0,n}` of `(bl, br)` clamped by `toNNReal`. For `n ≥ 3`, `log n ≥ 1`; for `n ≤ 1` no pair exists. |
| `GoodEvent n c z s bl br` | (1) all integers `j ≤ n`: `|√2 Z(j) - B(j)|, |Z̃(j) - B(j)| ≤ (c/10) log n` (Euclidean); (2) cell oscillation `≤ log n` on `[i-1,i]`, `1 ≤ i ≤ n`; (3) `Cond3` for `bl` and `br`. |
| `sdpE a b` | `(DirectedDistances.sdp a b : ℕ∞)` cast to `ℝ≥0∞` (`⊤` iff unreachable); `sdp_triangle`, `sdp_le_length`, `exists_length_eq_sdp`, `sdp_map_le` available. |

Observations that matter for the proofs:

* **`GoodEvent (2)` makes every `sInf` genuine**: every cell image is bounded, so `sInf` is the true infimum and no continuity of `bl, br` is
  used outside the sealed `lemma_7_3` (whose `IsBrownianRealOn` carries a.e. continuity). `CompEvent` is therefore comparable with
  `GoodEvent` pointwise; `P.real` of a non-measurable set is an outer measure, so `measureReal_mono` suffices (assembly §2.4 elaborates).
* `Cond3` counts cells with `1 ≤ j`; all level sets used below lie in `[i₁, i₂] ⊆ [1, n]`.
* The orientation is `a < b` everywhere; so every directed path is strictly increasing and `sdpE` in `G_{0,n}` between `a < b` equals `sdpE` in
  any larger window (needed for (7.25), §4).

### 1.2 Evaluations (all on the frozen definitions)

* **A1**: multiset of `dualEdge`-pairs of `ofWalk xs` (`k` over `edges.length`, `p.1 < p.2`) **equals the literal (7.6) multiset**
  (`L(i-1)=L(j)<min_{[i,j-1]}L` red, same for `R` blue, `j = i+1` green, with multiplicity) for **all 4^n walks, n = 0..7** (21 845 walks, 0 mismatches).
  This pins both the colour-to-coordinate assignment (`e1/n1 ↔ L`, `e2/n2 ↔ R`) and the orientation `a < b`.
* **A2**: with the frozen `orientation`, `tailM/headM`, `MullinVertex.u`'s definition, and the frozen `dualEdge`, a BFS in Lean gives
  `sdp_{DM}(a*, b*) ≥ sdp_{M}(u_a, u_b)` for **all walks n ≤ 6 and 12 random walks of length 60, 4 of length 200** (first inequality of Prop 7.1:
  no failure), including `sdp_DM(1*, n*) ≤ 4(D+1)` where `D` is the maximal triangle degree.
* **A3**: `IsMeandricArc (signWalk ε)` on `1..n` equals the stack matching (first `-1` returning to the level) for **all `2^n` sign words, n ≤ 10**.
* **A4**: the frozen `ArcDiagram n` has Catalan cardinality for `n = 0..3` (1, 1, 2, 5): no defect in the involution/non-crossing predicate (`a < b < U a < U b` forbidden).
* **A5**: (i) for every red vertex `v` of `t_n`: `#{j ∈ [1,n] : v ∈ Δ_j} ≤ 2·#{t ≤ n : u_t = v}`; (ii) `u_a = u_b` (`a ≤ b`) `⇒ L(a) = L(b)` and `L(r) ≥ L(a)` on `[a,b]`;
  all walks `n ≤ 7` and 30 random walks of length 80: **0 failures**. (These two facts drive the degree route, §3.4.)
* Python oracle `tools/ref/mated.py` selftest (S5): (7.6) = dual of `t_{0,n}`, first inequality, chain bound `≤ (D-1)(k+1)+k`, Dyck/arc bijection: unchanged.

**Verdict: no frozen definition deviates from the paper's object; nothing needs an author ruling.** (Two benign conventions: parallel arrows in both
`t*` and `G`; `MatedVertex.toMatedCRT/toOpenMeandric` only for `lo = 0`, which is all `CompEvent` and Prop 7.1 use.)

## 2. Prop 7.2

### 2.1 Adequacy lemma first (the only Mullin-specific input): (7.4)-(7.6)

```lean
def coordL (xs : List Step) (k : ℤ) : ℤ := (listWalkAt xs k.toNat).1     -- coordR: .2
theorem matedVertex_nonempty_hom_iff (xs : List Step) {lo hi : ℕ} (a b : MatedVertex xs lo hi) :
    Nonempty (a ⟶ b) ↔ a.val < b.val ∧
      (b.val = a.val + 1 ∨ IsMeandricArc (coordL xs) a.val b.val ∨ IsMeandricArc (coordR xs) a.val b.val)
def matedEquivOpen (xs) (n) : MatedVertex xs 0 n ≃ OpenMeandricVertex (coordL xs) (coordR xs) 0 n   -- toOpenMeandric
theorem sdpE_matedVertex_eq_open (xs n) (a b : MatedVertex xs 0 n) :
    sdpE (a.toOpenMeandric (coordL xs) (coordR xs)) (b.toOpenMeandric (coordL xs) (coordR xs)) = sdpE a b
```
(elaborated; `matedEquivOpen` elaborates with `right_inv` needing `0 < val`.) Proof route: induction on `xs` (append-only, `step_facts`, `orientation_snoc_stable`
style): `dualEdge` pairs of `ofWalk (xs ++ [x])` = those of `ofWalk xs` ++ the new ones: pushes add the green pair `(n, n+1)` (`n ≥ 1`; dart `act` was in `Δ_n`);
a pop adds that green pair and the pair `(i, n+1)` where `i` is the birth of the triangle owning the reverse of the popped dart. Needed invariant (new, built on
`ofWalk_lst_inv`/`lemma_2_3`): `lst = reds ++ yellows`, and `reds.map (birth of triOf (dartRev ·))` is exactly the stack of unmatched `+1` steps of `L` (times `i` with `L(i-1) < L(k)`
for all later `k`), similarly `rst`/`R`. Then (7.4) = "pop at the first return to level `L(i-1)`" (stack matching = `IsMeandricArc`, A3), green = `λ_n` shared by `Δ_n, Δ_{n+1}`.
Multiplicity is not needed (existence of an arrow suffices for `sdpE`). Size M.

### 2.2 Generic comparison lemmas (no Mullin, no probability)

```lean
theorem sdpE_eq_of_adj_iff (f : V ≃ W) (h : ∀ a b, Nonempty (a ⟶ b) ↔ Nonempty (f a ⟶ f b)) (a b) : sdpE (f a) (f b) = sdpE a b
theorem sdpE_le_mul_of_adj (φ : V → W) (K : ℝ≥0∞) (h : ∀ x y, Nonempty (x ⟶ y) → sdpE (φ x) (φ y) ≤ K) (a b) :
    sdpE (φ a) (φ b) ≤ K * sdpE a b                  -- induction on a shortest path; sdp_triangle
theorem sdpE_le_of_adj ... (h : ... ≤ 1) : sdpE (φ a) (φ b) ≤ sdpE a b                     -- K = 1 (Prop 7.1 (a))
theorem two_sided_of_stretch (hK : 0 < K) (h1 : x ≤ ofReal K * y) (h2 : y ≤ ofReal K * x) :
    ofReal K⁻¹ * x ≤ y ∧ y ≤ ofReal K * x                                                       -- (proved in the probe)

/-- integer level-set lemma: steps (1), (2), (3) -/
theorem sdpE_open_le_levelSet (S SR : ℤ → ℤ) (hstep : ∀ k, |S (k+1) - S k| ≤ 1) {lo hi : ℤ}
    (a b : OpenMeandricVertex S SR lo hi) (hab : a.val < b.val) (m : ℤ)
    (ha : min (S (a.val-1)) (S a.val) ≤ m) (hb : min (S (b.val-1)) (S b.val) ≤ m) :
    sdpE a b ≤ (((Finset.Icc a.val b.val).filter fun k => min (S (k-1)) (S k) ≤ m).card : ℝ≥0∞) - 1
-- + primed copy for kind 2 (SR); Brownian twin for steps (4):
def cellInf (B : ℝ → ℝ) (k : ℤ) : ℝ := sInf (B '' Set.Icc ((k:ℝ)-1) k)
theorem sdpE_crt_le_levelSet (L R) (hL : ∀ k : ℤ, BddBelow (L '' Set.Icc ((k:ℝ)-1) k)) (a b : MatedCRTVertex L R lo hi)
    (hab : a.val < b.val) (h : ℝ) (ha : cellInf L a.val ≤ h) (hb : cellInf L b.val ≤ h) :
    sdpE a b ≤ (((Finset.Icc a.val b.val).filter fun k => cellInf L k ≤ h).card : ℝ≥0∞) - 1      -- + primed for R
```
Proof of the level-set lemma: let `V = {k ∈ [a,b] : min(S(k-1),S k) ≤ m}`; for consecutive `k₁ < k₂` in `V` with `k₂ > k₁+1`, every `k ∈ [k₁,k₂-1]` has `S k > m`
(from `min(S(k-1),S k) > m` for the strictly intermediate indices); hence `S(k₁-1) ≤ m < S k₁` and `|S k₁ - S(k₁-1)| ≤ 1` force `S(k₁-1) = m`, and
`S(k₂) ≤ m < S(k₂-1)` forces `S k₂ = m`: **exactly `IsMeandricArc S k₁ k₂`** (this is the paper's "lattice remark", S5-T3, valid for lazy steps).
`k₂ = k₁+1` is the segment. Concatenate along `V`. The Brownian twin: consecutive `k₁<k₂` have all strictly intermediate cell infima `> h ≥ max(cellInf k₁, cellInf k₂)`,
and `sInf` over `[k₁,k₂-1]` is the min of the intermediate cell infima (bounded cells) so `matedCond` holds.
Sizes: S + S.

### 2.3 The four steps from `GoodEvent` (statements elaborated)

With `K := c³ (log n)³`, `n ≥ 3`, `c ≥ 1`, `h : GoodEvent n c z s bl br`, `a b : MatedVertex (ofFn z) 0 n`, `SL, SR := signWalk (·.1 / ·.2 ∘ s)`:

```lean
step1_ims_to_dm : Nonempty (a.toOpenMeandric SL SR ⟶ b.toOpenMeandric SL SR) → sdpE a b ≤ ofReal K
step2_dm_to_ims : Nonempty (a ⟶ b) → sdpE (a.toOpenMeandric SL SR) (b.toOpenMeandric SL SR) ≤ ofReal K
step3_crt_to_dm : Nonempty (a.toMatedCRT bl' br' ⟶ b.toMatedCRT bl' br') → sdpE a b ≤ ofReal K     -- bl' = fun t => bl t.toNNReal
step4_dm_to_crt : Nonempty (a ⟶ b) → sdpE (a.toMatedCRT bl' br') (b.toMatedCRT bl' br') ≤ ofReal K
```
Mapping to graph nodes and proof (coordinates `L`; the `R` case is the primed lemma). Write `A := √2·coordL z`, `ε := (c/10)log n`, `λ := log n`.

| Step | Graph nodes | Hypothesis on the edge `i₁ < i₂` | Level set | Why `i₁, i₂ ∈ V` | `|V| ≤ c³λ³` from |
|---|---|---|---|---|---|
| 1 | `1-band`, `1-VL-cardinality`, `1-consecutive`, `step1-ms-to-dm` | segment, or arc `L̃(i₁-1) = L̃(i₂) < min` (`L̃ = SL`); so `L̃(i₁) = L̃(i₂)+1` | integer level `m := ⌊(A(i₁)+3cλ)/√2⌋` for `S = coordL z` (lazy steps, `hstep` is a one-line lemma) | `i₁`: `min(S(i₁-1), S i₁) ≤ S i₁`. `i₂`: GoodEvent (1) at `i₁-1, i₁, i₂` with both couplings: `|√2 L_Z(i₂) - L̃(i₂)| ≤ 2ε`, so `A(i₂) ≤ A(i₁) + 4ε - √2 ≤ A(i₁) + 3cλ` | `V ⊆ {k : inf_{cell k}(B - B(i₁)) ≤ 7cλ}` by GoodEvent (1)+(2) (`|A - B| ≤ ε`, osc `≤ λ`), and `Cond3 (bl)` hypotheses (7.12): `inf_{[i₁,i₂]}(B - B i₁) ≥ -6cλ` (from `L̃ ≥ L̃(i₁)` on `[i₁,i₂-1]`, error `ε`, plus osc on non-integer `t`) and `|B i₂ - B i₁| ≤ 6cλ`. |
| 2 | `step2-dm-to-ms` | arc `A(i₁-1) = A(i₂) < min A`, i.e. `coordL z (i₁-1) = coordL z i₂ < min`, or segment | integer level for `S = SL` (`±1` walk): `m := ⌊L̃(i₁) + 3cλ⌋` | same, swapping the roles of `√2 Z` and `Z̃` | same via `Cond3`. |
| 3 | `step3-g-to-dm` | `matedCond bl' i₁ i₂`: `max(cellInf i₁, cellInf i₂) ≤ cellInf [i₁,i₂-1]` | level for `S = coordL z` as in step 1 | `i₁` trivial; `i₂`: `cellInf i₂ ≤ inf_{[i₁,i₂-1]} ≤ B(i₁)` and osc ⇒ `B(i₂) ≤ B(i₁) + λ`, then GoodEvent (1) | `Cond3` as in step 1; (7.12) from `inf_{[i₁,i₂-1]} ≥ cellInf i₁ ≥ B(i₁) - λ`. |
| 4 | `step4-dm-to-g` | DM arc `A(i₁-1) = A(i₂) < min A` (or segment) | real level `h := bl'(i₁) + 3cλ` for `cellInf bl'` (Brownian lemma) | `cellInf i₁ ≤ bl'(i₁)`; `cellInf i₂ ≤ B(i₂) ≤ A(i₂) + ε ≤ A(i₁) + ε ≤ B(i₁) + 2ε` | `{k : cellInf k - B(i₁) ≤ 3cλ}` is inside the `7cλ` set of `Cond3`. |

All four are bookkeeping with `≤` chains in `c ≥ 1`, `λ ≥ 1` (so `n ≥ 3`); they are independent of the Mullin construction **after** the adequacy lemma
(steps 1-3 are stated on `OpenMeandricVertex (coordL z) (coordR z)`, so they can be developed before `matedVertex_nonempty_hom_iff` lands;
only the final wiring uses `sdpE_matedVertex_eq_open`). The `√2`-lattice: only the integer-level formulation `⌊·⌋` is used; the lattice remark is inside §2.2.

### 2.4 Assembly (elaborated in `S2.lean`; only `compEvent_of_goodEvent` and steps 1-4 are `sorry` there)

```lean
theorem compEvent_of_goodEvent (hn : 3 ≤ n) (hc : 1 ≤ c) (h : GoodEvent n c z s bl br) : CompEvent n (c ^ 3) z s bl br
```
wiring (~100 lines): four applications of `sdpE_le_mul_of_adj` with `openEquiv.symm`, `openEquiv`, `crtEquiv.symm`, `crtEquiv`
(equivs `MatedVertex xs 0 n ≃ OpenMeandricVertex SL SR 0 n`, `≃ MatedCRTVertex L R 0 n`, elaborated), then `two_sided_of_stretch` twice with
`(c³)⁻¹ ((log n)³)⁻¹ = (c³ (log n)³)⁻¹` (`mul_inv`).

```lean
obtain ⟨b₀, b₁, hb₀, Ω, hΩ, P, Z, S, L, R, hcoup, hkmt⟩ := DirectedUST.Infrastructure.KMT.exists_kmt_coupling
refine ⟨Ω, hΩ, P, Z, S, L, R, hcoup, fun p hp => ?_⟩
obtain ⟨c₀, hc₀, hgood⟩ := lemma_7_3 b₀ b₁ hb₀ p hp
set c := max c₀ 1;  refine ⟨c ^ 3, by positivity, ?_⟩
refine (Asymptotics.IsBigO.of_bound 1 ?_).trans (hgood P Z S L R hcoup hkmt c (le_max_left _ _))
filter_upwards [eventually_ge_atTop 3] with n hn; haveI := hcoup.prob n
rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg, one_mul]
exact measureReal_mono fun ω hω hg => hω (compEvent_of_goodEvent hn hc1 hg)
```
(**this block compiles in the probe**; it proves the frozen `prop_7_2` statement verbatim given `compEvent_of_goodEvent`.) The coupling is independent of `p`
(order of quantifiers is respected: `c` depends on `p` through `c₀(p)` only). Graph: `coupling-existence`, `kmt-application`, `coupling-glue` are all discharged by K15;
`apply-lemma-7.3` is the block above; `deterministic-comparison`, `path-substitution` = §2.2-2.3.

## 3. Prop 7.1

### 3.1 Statement shape and reduction

Frozen `prop_7_1` quantifies over `ω : ℕ → Step` (law `walkLaw`) through `prefixList ω n`. Plan: prove deterministic lemmas for arbitrary `xs`, a tail bound for the walk law
(§3.4), and assemble (statement elaborated in `S3.lean` with the final three lines `sorry`: `{¬(a ∧ b)} ⊆ {2k < maxTriDeg}` for `n ≥ 2` with `D = 2k ≤ C log n`, then `IsBigO.of_bound 2`).

### 3.2 First inequality (deterministic): `uOf`, one arrow

```lean
def uOf (xs) (a : MatedVertex xs 0 xs.length) : MullinVertex xs := MullinVertex.u xs ⟨a.val, Nat.lt_succ_of_le a.le_hi⟩
theorem uOf_adj (xs) (a b : MatedVertex xs 0 xs.length) (h : Nonempty (a ⟶ b)) : sdpE (uOf xs a) (uOf xs b) ≤ 1
theorem sdpE_u_le (xs) (a b) : sdpE (uOf xs a) (uOf xs b) ≤ sdpE a b          -- sdpE_le_of_adj
```
Proof of `uOf_adj` (graph: `first-inequality`, `case-red`, `case-blue`, `case-green`, `edge-projection`): by the arrow criterion of §2.1 we know each dual arrow comes from red (`a`, `b` with
`u_{b-1}=u_a`, `u_{a-1}=u_b`, red dart `u_{b-1} → u_b ∈ orientation` since `b ≤ n`; tree dart outside `ba`), blue (black dart crossing the blue edge, in `E` because its contour position
precedes that of `alp`), or green (`b = a+1`: `u_a = u_{b-1}`, then red dart or `u_a = u_b`). This is the converse direction of the `tpair` lemmas of INF-B3 (time pair `(b-1,b)` for red/yellow, `(min,max)` of
the two blue/purple births for black); **it should be done together with INF-B3/`tpair` (same orientation/contour facts), not separately**: one shared module `Orientation/TimePairs`
exporting `tpair_iff_dualArrow` (an oriented red/black dart with `tpair = (a,b)`, `0 < a`, iff a dual arrow `a* → b*`; for `a = 0`, `b = 1`). Verified by A2 (no counterexample). Size M (shared with INF-B3).

### 3.3 Second inequality: Results A and B and the chain bound

```lean
def triVerts (xs) (j) : List ℕ                                 -- tails of the three darts of Δ_j
def triDeg   (xs) (v) : ℕ := #{j ∈ [1,n] | v ∈ triVerts xs j}
def maxTriDeg (xs) : ℕ := sup over red v of triDeg                -- red vertices only
theorem result_A_path (xs v) (hv : ∃ t, (u xs t).val = v) (a b : MatedVertex ..) (hab : a.val ≤ b.val)
    (ha : v ∈ triVerts xs a.val) (hb : v ∈ triVerts xs b.val) : sdpE a b + 1 ≤ triDeg xs v
   -- from  result_A : consecutive incident triangles N < N' (no incident triangle strictly between) have an arrow
theorem geodesic_time_chain (xs) (hn : xs ≠ []) :        -- the ONLY interface to Lemma 2.13
  ∃ (k : ℕ) (a b : ℕ → ℕ), (k : ℕ∞) = sdp (u xs 0) (u xs (Fin.last _)) ∧ b 0 = 0 ∧ a (k+1) = xs.length ∧
    (∀ j ≤ k, b j ≤ a (j+1)) ∧ (∀ j, 1 ≤ j → j ≤ k → a j < b j ∧ b j ≤ xs.length) ∧
    (∀ j ≤ k, u at b j = u at a (j+1)) ∧
    (∀ j, 1 ≤ j → j ≤ k → 0 < a j → ∀ x y, x.val = a j → y.val = b j → Nonempty (x ⟶ y)) ∧
    (∀ j, 1 ≤ j → j ≤ k → a j = 0 → j = 1 ∧ b 1 = 1)
theorem sdpE_first_last_le (xs) (hn) (D) (hD : maxTriDeg xs ≤ D) (a b) (ha : a.val = 1) (hb : b.val = xs.length) :
    sdpE a b ≤ D * (sdpE (u 0) (u last) + 1)                      -- = (D-1)(k+1)+k ≤ D(k+1)
```
`geodesic_time_chain` = `lemma_2_13` (INF-design Appendix C: for a simple directed path from `u_0` to `u_n` with endpoints in `VL`, `((pathDarts p).map tpair).IsChain (·.2 ≤ ·.1)` and `tpair.1 < tpair.2 ≤ n`)
applied to a geodesic (exists: clockwise boundary arc; simple since geodesic), plus Result B (red dart: `tpair = (b-1,b)`, black: dual arrow, `a = 0 ⇒ j = 1, b = 1`) from `tpair_iff_dualArrow`.
**Requirements on the Lemma 2.13 packet:** `u_0 ∈ VL` (clause `v = 0`) and `u_n ∈ VL` (top of `lst` has head `u_n`, or `lst = []`) must be proven there (this clause is the "exact `V̄` clause" left open in INF-design §4); state it for `sdp`-geodesics. This is the **only** use of topology in §7.
Result A (graph `result-A`, `neighbouring-triangles`) is the S5 re-derivation (E-step: next triangle at `v` is the one consuming the same red edge; W-pop/yellow: no later triangle) and uses only `t_{0,n}`
(`N' ≤ n`), i.e. degrees in `t_{0,n}`. Sizes: Results A/B ≈ M (1.2k, needs the stack invariant of §2.1: darts of `lst` ↔ times), chain bound S (≈ 400) given `geodesic_time_chain`.

### 3.4 Degree bound: the AUTO-9 route (choose it; GHS20 route rejected)

**Choice.** AUTO-9 route (in-project, `[Che17]`-free, no bi-infinite triangulation), sharpened as follows (verified by A5):
(i) `triDeg xs v ≤ 2·#{t ≤ n : u_t = v}` for red `v` (every triangle `Δ_j` has red vertices only among `u_{j-1}, u_j`; local from `pushL/popL/pushR/popR`);
(ii) `u_a = u_b ⇒ L(a) = L(b) ∧ L ≥ L(a) on [a,b]` (stack-depth invariant). Hence `maxTriDeg xs ≤ 2·max_{t₀ ≤ n} visits xs t₀` with
`visits xs t₀ = #{t ∈ [t₀,n] : L(t) = L(t₀), min_{[t₀,t]} L ≥ L(t₀)}` — a function of the increments after `t₀` only (it uses the *first* time `t₀` with `u_{t₀} = v`, so no creation-time bookkeeping and no "popped/yellow" case split).
```lean
theorem u_eq_level (xs) (hab : a ≤ b) (hb : b ≤ xs.length) (h : uIdx xs a = uIdx xs b) :
    Lpos xs a = Lpos xs b ∧ ∀ r, a ≤ r → r ≤ b → Lpos xs a ≤ Lpos xs r
theorem triDeg_le_two_visits (xs v) (hv : vred[v]? = some true) : triDeg xs v ≤ 2 * #{t ≤ n | uIdx xs t = v}
theorem visits_tail (n t₀ k) : walkLaw.real {ω | k+1 ≤ visits (prefixList ω n) t₀} ≤ (3/4)^k
theorem maxTriDeg_tail (n k) : walkLaw.real {ω | 2*k < maxTriDeg (prefixList ω n)} ≤ (n+1) * (3/4)^k
theorem tail_constants (p) (hp : 0 ≤ p) : ∃ C > 0, ∀ n ≥ 2, ∀ k, k = ⌈(p+1) log n / log (4/3)⌉₊ →
    ((2*k : ℕ) : ℝ) ≤ C * log n ∧ (n+1) * (3/4)^k ≤ 2 * n^(-p)
```
`visits_tail`: shift by `t₀` (`measurePreserving_shiftN`, deterministic time, no strong Markov) reduces to the fresh walk; apply `iterTime`/`iIndepFun_block` of `Infrastructure/Walk/StrongMarkov.lean`
to the stopping time "next time at level 0 or first time below 0": each block is a *non-exit* block with probability `≤ 3/4` (the first step `W` has probability `1/4` and exits), so `k` consecutive non-exit blocks have probability `≤ (3/4)^k`
(independence of blocks, `identDistrib_block`); `visits ≥ k+1` forces `k` of them. The union over `t₀ ∈ [0,n]` gives `(n+1)(3/4)^k` (and no recurrence is used). Constants: `C = 2(p+1)/log(4/3) + 3`, `k = ⌈(p+1) log n/log(4/3)⌉₊`, `(n+1)(3/4)^k ≤ (n+1) n^{-(p+1)} ≤ 2n^{-p}`; finishing `c_pd := C`, `D := 2k ≤ C log n` (n ≥ 2), as in the S5-P4 repair (which is `P[D_n > 2k+2] ≤ (n+1)(3/4)^k`; the version above removes the `+2`).
Why not GHS20: its Lemma 3.4 rests on [Che17, Lemma 6] (external), is about the bi-infinite triangulation (not constructed here), and footnote 7's "submap" claim is false (S5-B.9). Graph: the node `#degree-bound` is reached by the AUTO-9 alternative route (the GHS20 route stays as an unchosen alternative).
Sizes: (i), (ii) M (≈ 900, on the stack invariant of §2.1: `uIdx` and `Lpos` along `step`), `visits_tail`/`maxTriDeg_tail`/constants S-M (≈ 600).

## 4. What Thms 1.10 and 1.12 will need exported

* **From Prop 7.1 / 7.2:** the anchors themselves, plus *finite-walk forms* (`uniformWalk n` instead of `walkLaw`): `walkLaw.map (prefixFn n) = uniformWalk n` (check it is available in `Lemma210/Measure.lean`; otherwise add), since the coupling's `Z n` has law `uniformWalk n`.
  Thm 1.12 needs, for the coupling's `Z`, **both** frozen anchors on the same probability space: `prop_7_1` is stated for `walkLaw`; the transfer to the coupling uses only the law of `Z n`.
* **Window lemma** (Thm 1.12 (7.25), S5-P5): all arrows increase `val`, so `sdpE` between `a < b` in `G_{lo,hi}`, `IMS_{lo,hi}`, `t*_{lo,hi}` equals `sdpE` in any window `[lo', hi'] ⊇ [a, b]` — and `G_{i,j}` depends on `(L,R)|[i,j]` only
  (shift invariance by `matedCond` on cells). Put in the Stretch file (S ≈ 350): `sdpE_crt_window`, `sdpE_open_window`, `sdpE_mated_window`.
* **Dyck and meandric systems (Thm 1.10, S5-Q6):** `arcDiagramOfWalk` (the (7.7) arcs of a ±1 word that is a Dyck path) and the bijection `Dyck_{2n} ≃ ArcDiagram n`; `MeandricSystem n ≃ (Dyck × Dyck)` identifying
  `MeandricPoint M` with `OpenMeandricVertex SL SR 0 (2n)` (`val = pt + 1`) preserving arrows (so `sdpE` agree); counting (`|ArcDiagram n| = catalan n`, `uniformMeandricSystem` = push-forward of the uniform measure on `Dyck × Dyck`);
  `P[both Dyck] = (C_n/4^n)² ≥ c̄ n^{-3}` and the conditioning step `P[bad | Dyck²] ≤ P[bad]/P[Dyck²]`. A4 confirms the frozen `ArcDiagram` is Catalan for `n ≤ 3`. Size M (≈ 1k); independent of §7.1-7.2.
* **Prop 7.2 at size `2n`:** Thm 1.10 uses `CompEvent (2n)` on the sign pair `S` only (Dyck is an event on `S`); the `=O[atTop]` form gives constants `C, N` valid for all `m ≥ N`, which is what the block union bound needs (S5-P5).
* **Brownian side of Thm 1.12:** `G_{0,n}` of a *given* a.s.-continuous version is not a measurable function of finitely many coordinates; the law transfer between the coupling's `(L n, R n)` (Brownian on `[0,n]`) and the `IsTwoSidedPlanarBM` of the theorem
  should go through the canonical space `ContPath` of K3 (`exists_wiener`) with the `sdpE`-events shown to be (outer-measure) comparable; to be designed with the Thm 1.12 packet. Flag as the main open design item for Thm 1.12.

## 5. Packet plan

Files: `Infrastructure/Mated/{Stretch,LevelSet,Adequacy,Window,Dyck}.lean`, `Internal/Prop72/{Steps13,Step4,Assembly}.lean`, `Internal/Prop71/{Arrow,ResultA,Chain,Degree,Assembly}.lean`.
All new names live under `DirectedUST.Mated` / `DirectedUST.Internal` (check `uOf`, `triDeg`, `coordL`, `visits` against existing names before landing; the probes used none that clash with the grep of `DirectedUST/`, but re-check).

| Packet | Content | Size | Depends on | Owner |
|---|---|---|---|---|
| **MT1** `Mated/Stretch` + `Window` | `sdpE_eq_of_adj_iff`, `sdpE_le_mul_of_adj`, `sdpE_le_of_adj`, `two_sided_of_stretch`, `openEquiv`, `crtEquiv`, window lemmas | S 450 | Frozen | A |
| **MT2** `Mated/LevelSet` | integer + Brownian level-set lemmas (primed copies), `hstep` lemmas for `coordL`, `signWalk` | S 450 | MT1 | A |
| **MT3** `Mated/Adequacy` | stack/time invariant on `ofWalk`; `matedVertex_nonempty_hom_iff`, `matedEquivOpen`, `sdpE_matedVertex_eq_open` | M 1500-2500 | Procedure/{WF,Stacks}, `lemma_2_3` | B |
| **P72a** `Prop72/Steps13` | steps 1, 2, 3 from `GoodEvent` on `OpenMeandricVertex (coordL z) (coordR z)` | M 1200 | MT1, MT2 | A |
| **P72b** `Prop72/Step4` + `Assembly` | step 4, `compEvent_of_goodEvent`, `prop_7_2` (statement and block above) | S-M 900 | P72a, MT3 | A |
| **P71a** `Prop71/Arrow` | `tpair_iff_dualArrow` (shared with INF-B3), `uOf_adj`, `sdpE_u_le` (Prop 7.1 (a)) | M 1500 | MT3, Orientation/TimePairs (INF-B3) | B |
| **P71b** `Prop71/ResultA` | `triVerts`, `triDeg`, Result A (neighbours, path form), `u_eq_level`, `triDeg_le_two_visits` | M 1500 | MT3 | B |
| **P71c** `Prop71/Chain` | `geodesic_time_chain` (from `lemma_2_13` + Result B), `sdpE_first_last_le` | S-M 700 | P71a, P71b, **TOPO `lemma_2_13`** | B |
| **P71d** `Prop71/Degree` + `Assembly` | `visits_tail`, `maxTriDeg_tail`, `tail_constants`, `prop_7_1` | M 1000 | StrongMarkov/IIDShift, P71b | A |
| **MT4** `Mated/Dyck` (export) | Dyck ≃ ArcDiagram, `MS_n ≅ IMS_{0,2n}`, counting, conditioning | M 1000 | Frozen | A or free |

Total: Prop 7.2 side ≈ 4.5k (MT1-3, P72), Prop 7.1 side ≈ 4.7k (MT3, P71), exports ≈ 1.5k. Compared with `carriers.md` Q9 (`Mated.lean` 1 000 lines): that estimate covered only (7.4)-(7.6); the full §7 is ≈ 3× larger.

**Two-worker schedule.** A: MT1, MT2, P72a, P71d (all independent of the Mullin invariants), P72b once MT3 lands, MT4. B: MT3 first (the critical path of both propositions), then P71b, P71a (coordinate with INF-B3), P71c.
Prop 7.2 completes without any topology; Prop 7.1(a) needs only `tpair_iff_dualArrow`; Prop 7.1(b) is gated on `lemma_2_13` (TOPO, rated "high").
`KMT`/`lemma_7_3` are sealed; nothing else is gated.

## 6. Risks (riskiest first)

1. **`lemma_2_13` gate** (TOPO/INF-B4, ≈ 1.8k, high): P71c cannot land earlier; if it slips, Prop 7.1(b) and with it Thms 1.10/1.12 lower bounds slip, while Prop 7.2 and 7.1(a) are unaffected. Mitigation: schedule INF-B3/B4 before P71c; keep `geodesic_time_chain` as the single interface (no `tpair` in §7 statements).
2. **P71a, the dual-arrow ⇒ oriented-dart direction** (needs contour positions of the two darts of a blue edge and the "first visit" characterization of orientation); overlaps INF-B3; risk is duplicated effort or mismatch of `tpair` conventions. Mitigation: one shared module, written once, by the INF-B3 owner (A2 evaluates the target on all walks n ≤ 6).
3. **MT3 stack-time invariant** (the heart of (7.4)-(7.6)); `ofWalk_lst_inv` gives colours only, not times. Moderate: induction over the four step types with `step_facts`; size uncertainty ×2.
4. **P71b `u_eq_level`** (stack-depth bookkeeping across `pushL/popL` and the yellow arc) and Result A case analysis (E-step vs W-pop/yellow); moderate.
5. **Thm 1.12 law transfer** for `G` (outside this section's packets): a.s.-continuous versions and outer measures; flagged in §4.
6. Bookkeeping risk in steps 1-4 (many `≤`-chains with `c/10`, `log n`): low but long; every inequality is linear after fixing `c ≥ 1`, `log n ≥ 1`.
7. `maxTriDeg_tail` strong Markov wiring: low-moderate; the library (`iterTime`, `iIndepFun_block`, `identDistrib_block`) already exists.

## 7. Open questions

* **Q-D5-1 (scheduling/ownership):** who writes `Orientation/TimePairs` (INF-B3)? P71a and P71c need `tpair_iff_dualArrow` and `lemma_2_13` with `u_0, u_n ∈ VL`. Suggest the TOPO design owns them and §7 consumes the exact statements above.
* **Q-D5-2:** should `prop_7_1` be proven first on `uniformWalk n` (finite) and pushed forward? (Simplifies the degree packet: no `infinitePi`; costs one lemma `walkLaw.map (prefixFn n) = uniformWalk n`, which I did not locate; `Lemma210/Measure.lean` has `uniformWalk_apply`.)
* **Q-D5-3:** S5-P4's constants in AUTO-9 (`2V+2`) may be replaced by the sharper `2·visits` (this document); an ERRATA note (not an author decision) would record it.
* **Q-D5-4:** the Brownian law-transfer design for Thm 1.12 (§4, last bullet) is not covered by D5; needs its own short design (probably with the Thm 1.12 provider).
