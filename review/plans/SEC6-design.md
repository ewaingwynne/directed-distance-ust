# SEC6 design: Theorems 6.1, 6.2, 6.4 (brief D8; Sonnet design spike, 2026-11-26)

Statements below elaborate in `.lake/probes/D8/S.lean` (sorry only there; probes deleted at the end). Numerics:
`.lake/probes/D8/check{A,D}.py` on `tools/ref` (results in §1.4).

## 1. Frozen-definition reconnaissance

**No defect found.** Findings:
1. `thm_6_1`: `∃ c₃ c₄ >0, ∀ n ≥ 2, ∀ C>0`, event `∃ i ≤ j : Fin (len+1)`, `u_i = MullinVertex.u (prefixList ω n) i`, `len = n` by `prefixList_length`. Constants before n, C as printed; `log n > 0` because n ≥ 2.
2. `thm_6_2`: `ustWalkLaw n = uniformOn {w : Fin (2n) → Step | IsQuadrantExcursion w}`; vertices = `MullinVertex (List.ofFn w)` (red ids + 0). It is the **uniform-walk-of-length-2n law conditioned on `E_n`** (paper (6.23)); no relation to Thm 6.1 beyond that. **Thm 6.2 cannot be derived from the frozen `thm_6_1`**: that statement has only `c₃ exp(-c₄ C^{3/4})`, and conditioning costs `n³`; one needs the intermediate (6.16)/(6.22) form with `(log n)^{3/2}` (internal lemma `sec6_tail_prefix` below).
3. `thm_6_4`: `lowerVertices`/`upperVertices` are lists of ids = V(m), V̄(m) (x¹ plus tails/heads of lowerLeft/lowerRight resp. upperLeft/upperRight; lowerLeft = `baSeg.take vidx`, upperLeft = `drop`; `vidx = -min L` (Lemma 2.3, `Stacks.lean:394`); cut marks of Thm 6.1 are `vidx = arcLen ∧ ebar = none` i.e. `eIdx = 0`). Conjunction of (1),(2) as one event with common A(δ), N(δ): equivalent to paper (each with δ/2).
4. Numerics (all pass): (a) excursion counts n ≤ 5 = C_n C_{n+1} (2,10,70,588,5544); n³P[E_n] = .125,.3125,.461,.574,.661; (b) on every excursion `u_0 = u_{2n}`, every vertex is some `u_i`, all pairs reachable, `max_{all pairs} sdp ≤ max_i sdp(u_i,u_{2n}) + max_j sdp(u_0,u_j)` (so Thm 6.2 reduces to i ≤ j pairs at threshold/2); (c) bookkeeping `|{sdp(u_0,u_k) ≥ T}| ≤ (k+1)²·|{... ∧ k∈S}|` for all T, all 4^k walks, k ≤ 7; (d) the deterministic Thm 6.4(1) inequality of §2.3 (508 vertex checks over 120 random walks, n=15,40,90, 0 violations). S5 verified (6.9) and submap monotonicity.
5. Source repairs already known (S5, handled as SOURCE_GAP): Case A/B definition (S5-P2), `T ≥ n` (S5-P3), constants (S5-T2), gap (6.30) (maximal Hoeffding; needs the Doob/Concentration style bound), (6.42) (`-min L ≥ c√n` w.h.p.).

## 2. Lemma chain

Notation: `X = busemannFn` (measurable, a.s. `IsBusemann`, `Internal/Thm15`); every X in the frozen theorems is a.s. equal to it (`ae_eq_busemannFn`). `Lemma219CI` (StageCI.lean) is needed exactly where Thm 1.7(1) or 1.8 is consumed; those steps are stated `_of_CI`; when `lemma_2_19` seals, `CI := fun ℓ r s => (lemma_2_19 ℓ r s).2`.

### 2.1 Thm 6.1 (packets S6-A, B, C, D)
* **B1 class counting** (eq 6.2–6.7, pure finite counting, no CI). With `A` a set of walks of length k invariant under `UnmarkedIso` and `B` = {vIdx = arcLen ∧ eIdx = 0}: the map A → A∩B sending a walk to the unique walk of its class with cut marks (`Lemma210/Marks.exists_unique_walk_with_marks`, `isUnmarkedIso_symm/trans`, `class_ncard`) has fibres of size `(arcLen+1)(halfCount+1) ≤ (k+1)²` (arcLen, halfCount ≤ k by `Stacks` Lemma 2.3 counts). Hence `|A| ≤ (k+1)²|A∩B|`. Needs:
  * `sdp_class_invariant`: `sdpE (u_0)(u_k)` is constant on `UnmarkedIso` classes, via `isGeo12_iff_dist'` (LG7, vertex correspondence landed) + `isGeo12_map_iff` (TransportGeo) + `tailM_c1/endM`; uses sealed `lemma_2_10` (1) only through `Transport` (`orient_iso_invariant`).
  * `cut_iff_srm`: `B ⟺ k ∈ S` (`vidx = -min L`, `arcLen - vidx = L(k) - min L`, `eIdx`, `IsCriticalAt` ⟺ `IsSimultaneousRunningMin` = `isCriticalAt_iff`).
  * `P[k ∈ S] ≥ 1/(k+2)`: sealed `prop_3_5` internals (`Internal/Prop35/Ballot`), AUTO-5 (state the quantitative lemma; check it is exported).
  Result `E_k_le`: `P[E_k] ≤ (k+1)²(k+2)·P[E_k ∩ S]`.
* **B2 eq (6.9)** `sdpE(u_0,u_k) = ofReal(-X(L k))` on `k ∈ S`: `busemannFn_eq_cut` (ShiftLeft:49) at `T = k`, `sdp_stage_eq` (Thm15/Busemann), `x_{L(k)} = u_k` by `u_eq_level`. (probe `sec6_eq69`.)
* **B3 eq (6.10)–(6.13)**: Hoeffding (Mathlib `measure_sum_ge_le_of_iIndepFun`/sub-Gaussian; i.i.d. steps of L in [-1,1]) for `L(k) ≤ -C̃^{3/8}√k`; for the rest `-X(L k) ≤ max_{0≤j≤m} S_j`, `m = ⌈C̃^{3/8}√k⌉`, `S_j = Σ_{i<j} D_i`, `D_i = X(-i) - X(-i-1)`. Consumes `concentration_max_partialSum_exists K` (Infrastructure/LimitTheory/Concentration, landed, I9) with: independence `thm_1_7_1_of_CI`, identical law `thm_1_7_2` (second conjunct) pushed along `i ↦ -i`, mean 0 + tail ≤ K x^{-3/2} (x ≥ 1) from `thm_1_8_of_CI` ((1.9) ⇒ bound for large x, trivial for small), `D ≤ 1` from `thm_1_7_4`. Constants: λ = 2^{-2/3} C̃^{3/4}. **CI needed here.**
* **B4 (6.14)** `sec6_fixed_k`: `P[E_k] ≤ c k³ exp(-c' C̃^{3/4})`.
* **B5 submap monotone + stationarity** (6.15)–(6.16): `sdp_{prefix n}(u_i,u_j) ≤ sdp_{(prefix j).drop i}(u_0,u_{j-i})`: `TimeModel.path_up` (window `[i,j]`) composed with prefix monotonicity (`stageFunctor`, `sdp_stageEmb_le`, `arr_prefix_mono`); law of `(prefixList ω j).drop i` = law of `prefixList ω (j-i)` (`prefixList_drop`, `IIDShift`). Union over ≤ (n+1)² pairs gives `sec6_tail_prefix` (c n⁵ e^{-c' C̃^{3/4}}).
* **B6 constants** (`thm:6.1#constants-all-n`): C̃ = C(log n)²; case split on `c' C^{3/4}(log n)^{3/2}` vs `a·log n`; yields `thm_6_1` and the generic lemma `absorb_poly`: from `P ≤ c n^p exp(-c' C^{3/4}(log n)^{3/2})` get `P ≤ c₃ exp(-c₄ C^{3/4})` (reused by 6.2). Provider `Internal/Anchors/Thm_6_1.lean` consumes `thm_1_7_1_of_CI` hence **`thm_6_1_of_CI`**; sealing after `lemma_2_19`.

### 2.2 Thm 6.2 (packet S6-E; no CI beyond B-chain)
* `ust_count_lower` (I10): `c n^{-3} ≤ (uniformWalk (2n))(IsQuadrantExcursion)` (probe `sec6_excursion_lower`). Only a polynomial bound is consumed; exponent −4 is also fine since `absorb_poly` takes any p. Route: quadrant excursions ⊇ shuffles of two Dyck words (L-steps, R-steps; Mathlib `DyckWord`, `card = catalan`), `C(2n,2k)C_kC_{n-k}`; with `C_m ≥ 4^m/((2m+1)(m+1))` gives ≥ 16^n/(8(n+1)^4); Stirling not needed. (Exact count C_nC_{n+1} is not needed.)
* `ust_reduction`: `(ustWalkLaw n)(A) ≤ (uniformWalk (2n))(A)/P[E_n]` (`uniformOn_apply`/ncard); on excursions `u_0 = u_{2n}` (simultaneous running min at 2n: `IsSimultaneousRunningMin`, `u_eq_level`), every `MullinVertex` is `u_i` (surjectivity of `uIdx`: **new lemma**, red vertex ⇒ created at an E or yellow W step, `uIdx` = that time), concatenation `sdp(u_i,u_j) ≤ sdp(u_i,u_{2n}) + sdp(u_0,u_j)` (path append in `Quiver.Path`), halve threshold.
* Apply `sec6_tail_prefix` at length 2n with threshold C n^{1/3}(log n)²/2, then `absorb_poly`. Needs `walkLaw.map (prefix) = uniformWalk` (exists, AUTO-20(iii)).
* `thm_6_2` is unconditional only if B3 is; since B3 uses CI, it is `thm_6_2_of_CI`.

### 2.3 Thm 6.4 (packets S6-F … S6-J)
Deterministic core (verified numerically): fix ω, n, a critical time `T ≥ n` (all x_k, x^n_κ in range), `X^n := busemannFn (shiftN n ω)`, σ's the arc lengths of `m_{0,n}` (`σ_0 = -min L`, `σ^R_0`, `σ_n = L(n)-min L`, `σ^R_n`). For every `v ∈ lowerVertices` (an `x_k`, `-σ_0 ≤ k ≤ σ^R_0`) there is `w ∈ upperVertices` with
`sdp_{m_{0,n}}(v,w) ≤ X(k) - X^n(κ) + X^n(-σ_n-1) - X(-σ_0-1)`, `κ ∈ [-σ_n, σ^R_n]`  (probe `sec6_64_key`).
Proof: take a geodesic γ from `x_k` to `u_T` in `m_{0,T}` (simple); `lemma_2_13` (landed general form; Lemma 3.11 = increasing time pairs + window rule, no infinite geodesics): its first dart with `b > n`: (A) `a ≥ n` (red, or black with `a>n`): tail `u_a` is a future-minimum vertex, in `upperVertices` (**converse of `upperVertices_timeTarget`**, new, packet S6-G) and `= x^n_{-i}`; the rest of γ lies in `E_{n,T}` so `d_T(u_a,u_T) = d_{n,T}(u_a,u_T) = X^n(-i)+d_{n,T}(u_n,u_T)`; (B) black with `a ≤ n < b`: tail in `upperVertices` (unmatched N, blue edge), head `x^n_κ`, same formula with an extra −1. Normalising term: `d_{0,T}(u_0,u_T) - d_{n,T}(u_n,u_T) = X^n(-σ_n-1) - X(-σ_0-1)` (eq 6.35) from `sdp_shift_prefix`/`sdp_uVtx_drop` at the strict record low τ_{σ+1} > n (NewClosed holds at record lows) applied to ω and `shiftN n ω`. Distance comparisons use `busemannFn_eq_cut` for both walks and `sdp_stage_eq`; `T−n` critical for the shifted walk.
Probabilistic part: with `sup_{|j| ≤ a√n+1}|X(j)|` and `|X^n|` ≤ M n^{1/3} (same law by shift invariance and measurability) and `σ ≤ a√n` w.h.p. (maximal Hoeffding, fills gap (6.30)), (1) holds with A = 4M. Tightness consumes `thm_1_6_of_CI` (J1 convergence in law; the sup over `[-a,a]` is a continuity functional of the limit if it has no fixed-time jumps: from `IsStrictStableUpwardLevyLaw` stationary increments + mean-zero, or use the portmanteau on closed sets with a slightly larger window, which avoids continuity points: `limsup P[sup_{[-a,a]}|path| ≥ M] ≤ P[sup_{[-a-1,a+1]}|Y| ≥ M]` is not valid for J1 in general, so prove "no fixed-time jump" via `HeavyTail/LocalContinuity.ae_continuousAt_of_increments`; this lemma is the entry point to check first).
(2): `sdp_{m_{0,n}}(x_0,x_{-j}) ≥ -X(-j)` for `j ≤ σ_0` by the triangle inequality through `u_T` (`sdp_stageEmb_le`; no geodesics); `x_{-j} ∈ lowerVertices` by `StageBoundary` (`xStage w (-i) = headM ba[i-1]`). Then `max_{j ≤ σ_0} -X(-j) ≥ c n^{1/3}` w.h.p.: (i) `σ_0 ≥ a√n` w.h.p. (FCLT of simple walk / reflection principle: new, S6-H, gap (6.42)); (ii) `P[min_{[0,1]}Y < -c] → 1` as c ↓ 0 for the limit `Y` (0 regular for (−∞,0)): `q := P[Y_1<0] > 0` from mean 0 + nondegenerate; self-similarity of the process from independent stationary increments; `P[min_{[0,t]} Y<0] = q` for all t; the limit event is a germ event, 0–1 law (Kolmogorov 0–1 for the independent dyadic path blocks), so q = 1; (iii) portmanteau on the open set `{min_{[0,1]} < -c}`. **This is the analytic risk** (S6-I). Needs `thm_1_6_of_CI` via the right half-line; the process `X(-·)` is the `negHalf` component of `wholeLineGlueZero`.
Joint: δ/2 each, `A = max`, `N = max`.

## 3. Packets (S<500, M<3000; files `Internal/Section6/…`, reusable under `Infrastructure/…`)
| id | content | size | deps | files |
|---|---|---|---|---|
| S6-A | class counting B1, `sdp_class_invariant`, `cut_iff_srm`, `k∈S` bound | M ~1100 | sealed 2.10, 2.7, 3.5; LG7 | `Section6/Classes.lean`, `Cut.lean` |
| S6-B | eq (6.9) + submap monotone + stationarity (B2, B5) | M ~900 | TimeModel, Thm15 | `Section6/Busemann69.lean`, `Submap.lean` |
| S6-C | B3/B4 (CI): Hoeffding + Concentration consumption, fixed-k, union bound, `absorb_poly` | M ~1000 | A, B; `thm_1_7_1_of_CI`, `thm_1_8_of_CI` | `Section6/Tail.lean`, `Infrastructure/LimitTheory/Absorb.lean` |
| S6-D | provider `thm_6_1_of_CI` | S ~150 | A–C | |
| S6-E | Thm 6.2: Dyck-shuffle lower bound, uniformOn reduction, vertex surjectivity, concatenation | M ~1300 | C | `Section6/Ust.lean`, `Infrastructure/Walk/QuadrantCount.lean` |
| S6-F | 6.4(1) deterministic core | M ~2500 (riskiest planar) | `lemma_2_13`, S4 shift lemmas, G | `Section6/Core.lean`, `ExitDart.lean` |
| S6-G | converse dictionary `TimeTarget ⇒ upperVertices`, `lowerVertices ⊆ {x_k}` range | M ~800 | stack invariants (IncreasingDict) | `Orientation/UpperConverse.lean` |
| S6-H | maximal Hoeffding for σ, `σ_0 ≥ a√n` w.h.p. | M ~700 | | `Infrastructure/Walk/RunningMin.lean` |
| S6-I | Lévy regularity of 0 + portmanteau lower bound | M ~1800 (risk) | `thm_1_6_of_CI`, HeavyTail | `Infrastructure/LimitTheory/LevyRegular.lean` |
| S6-J | tightness of `sup|X|` + assembly of `thm_6_4_of_CI`, providers | M ~1200 | F, H, I | `Section6/Thm64.lean` |
Parallelism (two workers): worker 1: A → B → C → D → E; worker 2: G → F → H → I → J (F and I are independent after G). Estimated total ~12k lines.

## 4. Risks (riskiest first)
1. S6-F (exit-dart bookkeeping, first dart with `b>n`, window membership, `NewClosed` at record low > n, vertex identifications `x^n_κ` between maps); fallback Fable after one Sonnet failure.
2. S6-I (regularity of 0 for the stable limit; process-level self-similarity and 0–1 law from the `IsStrictStableUpwardLevyLaw` package) and the tightness functional (fixed-time continuity). Fallback: discrete argument on i.i.d. D_i (Sparre-Andersen style) avoiding the limit process.
3. S6-G converse dictionary (numerically true, "sets agree" in `IncreasingDict` docstring; stack invariants available).
4. S6-A class invariance of sdp (transport through `isGeo12_iff_dist'`; moderate).
5. CI dependence: every theorem here is `_of_CI` until `lemma_2_19` seals; sealing only changes the providers.

## 5. Open questions
* None need author rulings (no frozen defect). Confirm AUTO: Thm 6.1 intermediate lemma `sec6_tail_prefix` (non-frozen) is the shared route for 6.2 (log-factor strength).
* Is `P[k∈S] ≥ 1/(k+2)` exported by `Internal/Prop35` in quantitative form (else add 100 lines)?
* Non-vacuity: no new `Prop` packages are proposed.
