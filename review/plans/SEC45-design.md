# SEC45-design: §4–§5 and the Thm 1.6 provider — Thm 1.7 (1), (2), Thm 1.8, Thm 1.6 (D6)

Author: D6 design agent (Sonnet). Date 2026-11-21. Nothing in `DirectedUST/` was touched; probes lived in `.lake/probes/D6/`
(deleted at the end; the elaborated statements are reproduced verbatim in Appendices A–E, the oracle experiments in Appendix F).
Sources read: `CLAUDE.md`, `ERRATA.md`, `STATUS.md`, `review/source-audit/{S3,S4}.md`, `review/plans/{FCLT,TOPO,INF,COMB}-design.md`, `review/M0-dlqg1-api.md`,
`source/paper.txt` L440-520, L1296-1372, L2220-3093 (§4) and the S4 audit for §5, the frozen anchors/definitions, `tools/ref/{busemann,geodesic,exponent}.py`.

## 0. Verdict

1. **No defect in the four frozen statements or their definitions** (Section 3). Global-review Q2 (`def:4.1#Pj-determined-by-map`) is **moot on the chosen route** and its substitute
   (PM-L/PM-R below) holds on the oracle (12 669 samples, 372 repeated keys, 0 conflicts). No author item.
2. **The §3–§4 planar machinery on infinite maps can be bypassed** (39 of the 170 remaining nodes: Def 3.7, Cors 3.8–3.10, Lemma 3.11, Def 4.1, Lemmas 4.2–4.3,
   and the sub-map nodes of Prop 4.4). Everything in Thm 1.7 (1), (2) and Lemma 5.1 is read off **finite stage maps at cut times** plus four *pathwise shift identities*
   about the canonical `busemannFn` (SI-L, SI-R, PM-L, PM-R; Section 2.3). All four were evaluated on random walks against `tools/ref/busemann.py` (0 mismatches in 4 816 shift comparisons, 12 669 prefix-determinism samples, 2 637 one-step comparisons).
   The left pair is topology-free (it is the time-pair/dart dictionary: darts with `b > τ_k` leave no new vertex); the right pair needs exactly **Lemma 2.13 in apex form with a purple start
   (TOPO TP6b)** plus the landed `no_cw_cycle`. This re-route keeps all four statements and the ABI (AUTO candidate **AUTO-21**).
3. **Walk-level "excursion functional" shortcut: not available for independence**, as the paper says; but the *distance additivity over excursions* (4.26) holds as a walk-level identity
   (1 224/1 224 checks) and is what makes the σ-algebras `F_m` decreasing and tail trivial. What is gained: no geodesic maps of infinite maps, no Def 4.1, no Lemma 4.3 gluing identities.
4. **The probabilistic skeleton of Prop 4.4 is already fully available from DLQG1** (`integral_mul_eq_mul_integral_of_backward_factorization`, `iid_sequence_hs_zero_one`,
   `iIndepFun_of_indepFun_int_cuts`, `iIndepFun_int_of_two_sides`; all small closures, all already built). The AUTO-6 induction (S3-P1) is *one line* with `iIndepFun_of_indepFun_int_cuts`;
   the assembly of `thm_1_7_1` from the cut statement is **proved in probe S1**, the passage from conditional factorization to pattern independence is **proved in probe S3**, and the generic step
   `P ⊥ (U,V) ∧ U ⊥ V ⇒ (P,U) ⊥ V` is **proved in probe G1**.
5. **Planar content actually needed**: (a) Lemma 2.19 (anchor, own provider, no design yet) and its cut-map internals; (b) one new bridge **CM** "cut locality" (stage distances to `x_{-i}`, `x_j` equal those
   computed in the encoding walk of `m^L`, `m^R`; oracle: 1 107 324 stage walks with `n ≤ 12` function-of check, 7 698 with `n ≤ 8` equality check, 0 mismatches); (c) Lemma 2.13 apex form, purple start, for the right shifts and
   for Lemma 5.1 (cases `e1`, `e2`).
6. **Thm 1.8** splits cleanly: a *pure analytic core* `analytic_core` (hypotheses `AnalyticData f g`: pmfs, support `f = 0` on `x > 1`, exponential lower tail of `g`, the recursion (5.13), finite means, `g(y) > 0`
   for some `y ≤ -2`) which can start **now** on a second worker, and four probabilistic inputs (Lemma 5.1, Lemma 5.2, Lemma 5.3, Lemma 5.5) that need sealed Thm 1.7.
   `tauberian_above_one` (DLQG1 `PaperProofs.AppendixA`, already built) applies verbatim; the common constant is `a(c₂) = −(ν/Γ(1−ν))/cos(πν/2) · Im c₂`, linear in `Im c₂`, so `w_G = w̄_F` gives the same `c` for free.
   Durrett 3.3.18 is `contDiff_charFun` in Mathlib (no new proof). The Lemma 5.3 SLLN with infinite mean is handled by truncation (Mathlib `strong_law_ae`).
7. **Thm 1.6 provider is ~80 lines** and elaborates against the real frozen definitions and the real `heavyTail_twoSided_fclt_scalingPath_of_increments` (probe F8; the only `sorry`s are three stand-ins for the DRAFT anchors 1.7.1, 1.7.2, 1.8).
8. **Packet plan**: 17 packets, ≈ 25k lines (S/M as in Section 4), plus prerequisites outside this design: TOPO TP5/TP6a/TP6b (≈ 3.8k) and **Lemma 2.19/2.16 provider (no design exists; ≈ 5k; recommend a design spike D7 now)**.
   Biggest risks: CM (cut locality on the frozen cut maps), TP6b/SI-R, the `F_m` conditional-expectation bookkeeping, Lemma 2.19 itself.

## 1. Remaining-closure analysis

Method: `DEPGRAPH.md` parsed (475 nodes, `EDGE:` lines); closures of `thm:1.7.1` (204), `thm:1.7.2` (144), `thm:1.8` (276), `thm:1.6` (284) reproduced; closure of the ten
sealed roots (`prop:2.7`, `lem:2.10`, `prop:3.5`, `thm:1.5`, `lem:2.18`, `lem:2.18.restricted`, `thm:1.7.3`, `thm:1.7.4`, `prop:7.2`, `lem:7.3`) = 169 nodes subtracted.
Remaining: **101** (1.7.1), **46** (1.7.2), **162** (1.8), **170** (1.6); union **170** (1.6 ⊇ 1.8 ⊇ 1.7.1 ∪ 1.7.2 as graph closures).

| group | nodes | content | planar input? |
|---|---|---|---|
| G1 geodesics | 29 | Def 2.14/2.15 (+general leftmost), Lemma 2.16, Def 3.7, Cors 3.8–3.10, Lemma 3.11 | Def 2.14/2.15, Lemma 2.16 (11 nodes): **yes, Lemma 2.19 provider**; Def 3.7 … Lemma 3.11 (18): **re-routed away** (not needed on the chosen route) |
| G2 Def 4.1, Lemmas 4.2/4.3, time pairs | 21 | `eq:4.3`, time pairs, window rule, Lemma 2.21 (5 landed), Def 4.1 (6), Lemma 4.2 (4), Lemma 4.3 (6) | 5 landed; 16 re-routed to SI/PM (SI-R/PM-R need TP6b) |
| G3 Lemma 2.19 | 13 | Φ, gluing, product formula | yes (own provider; anchor `lemma_2_19`) |
| G4 Lemmas 4.5–4.7, Prop 4.4 | 31 | Boltzmann conditional law, `F_m`, Hewitt–Savage, backward martingale | **no** (walk-level + cut-map consumption): packets CUT, L45, STG, P44 |
| G5 Thm 1.7 (1), (2) | 11 | assembly | no |
| G6 §5 / Thm 1.8 | 57 | Lemmas 5.1–5.5, (5.1)–(5.30), Tauberian | Lemma 5.1 cases `e1`, `e2`: **TP6b** (time-pair chain); rest none |
| G7 Thm 1.6 | 8 | provider | no |

Per-node dispositions (L219 = Lemma 2.19 provider prerequisite; RR = re-routed, discharged by the stage-level statements; LAND = already landed; packet ids from Section 4) are in **Appendix G**.
Counts: L219 24, RR 39, LAND 5, A3 13, A4 5, A4/ST 3, C1 5, C2 11, A2/B3 9, P52 6, P53 7, P55/AN1 5, AN1 19, AN2 12, E1 7.

**Caveat for the orchestrator (checked by reverse edges).** The RR nodes `def:3.7`, `cor:3.8`, `cor:3.9`, `cor:3.10`, `lem:3.11` are **also consumed directly by §6** (`thm:6.4#shifted-busemann`, `#first-exit-dart`,
`#case-A/B`, `eq:6.9`, `eq:6.34`, `eq:6.35`, `eq:6.44`). The re-route is local to `thm_1_6/1_7_1/1_7_2/1_8`; the §6 design (not yet written) must either reuse the same stage-level shift identities (they are the finite
analogue of its `shifted-busemann` nodes) or schedule the infinite-geodesic route. `lem:2.13` is in 12 closures (all but Prop 2.7-line roots), `lem:2.16`/`lem:2.19` in 9.

Walk-level dictionary vs planar topology (the question of the brief, item 1):
* **Dictionary only** (as Thm 1.7 (3), (4), AUTO-19 (i)): SI-L, PM-L, Lemma 5.1 cases `n1`, `n2`, excursion additivity (4.26), `F_m` decreasing and tail trivial, Lemma 4.5, all of §5 beyond Lemma 5.1, Thm 1.6 provider.
* **Needs Lemma 2.13 (TP6b) + no_cw_cycle**: SI-R, PM-R, Lemma 5.1 cases `e1` (the right vertex `x_1`), `e2`.
* **Needs the Lemma 2.19 cut-map theory**: CM and `stage_condIndep` (finite stage maps only; no infinite topology).

## 2. Lemma chains

All names below are the real Lean names where they exist (checked in the probes). `busemannFn`, `isBusemann_unique`, `isBusemann_busemannFn`, `sdp_stage_eq`, `busemannFn_eq_stage`, `srmTime`, `exc`,
`iIndepFun_exc`, `strongMarkov_inter`, `shiftN`, `prob_inter_shiftN`, `ae_srm_infinite`, `ae_xVertex_isSome`, `lemma_2_21`, `tpairSet_eq`, `window_tpairSet`, `no_cw_cycle`, `isCW_of_left_face_ext` are landed.

### 2.1 Reduction to the canonical `busemannFn` (AUTO-8 shape) — **proved in probe S1**
`ae_eq_busemannFn : (∀ᵐ ω, IsBusemann ω (X ω)) → ∀ᵐ ω, X ω = busemannFn ω`, from `isBusemann_unique` (needs `ae_srm_infinite`, `ae_xVertex_isSome`, `isBusemann_busemannFn`).
`thm_1_7_1_of_cutIndep` (proved): from `cutIndep_busemannFn k : IndepFun (fun ω (j : {j // j ≤ k}) => incr (busemannFn ω) j) (fun ω (j : {j // k+1 ≤ j}) => incr (busemannFn ω) j) walkLaw` for every `k : ℤ`,
via DLQG1 `iIndepFun_of_indepFun_int_cuts` and `iIndepFun.congr`. The frozen `hX : Measurable X` is not used (as for 1.7 (3), (4)). The same reduction gives `thm_1_7_2` and `thm_1_8` for general `X` from the
`busemannFn` statements (`IdentDistrib.congr`, `integral_congr_ae`, `Asymptotics` congruence). `incr X j := X j - X (j-1)`.

### 2.2 The walk model and the dart classification at a time `c`
The quiver `Quiver (FutureVertex ω)` is generated by the dictionary: arrows ↔ `tpairSet` (red dart `(j-1,j)` of every E/W step, black dart `(a,b)` of every matched N/S pair), with tail/head `u_{a-1}`/`u_b` (landed
`tpair_tail_head`), and `u_a = u_b ⇔ L(a) = L(b) ∧ L ≥ L(a) on [a,b]` (landed as `u_eq_level`/`level_eq_u` in `Internal/Prop71/Level.lean`; **recommend moving `Prop71/{Vertex,Level}` to `Infrastructure/Mullin/Infinite/`** so that §4 packets
do not import a draft-anchor helper namespace). Consequences (packet TM, Appendix F evidence):
* classes of times `≥ c` under `~` coincide with the classes of the shifted walk (the criterion only looks at `[a,b]`); an old class and a new class merge only through the **red arc** `ba(m_{0,c})`;
* at `c = τ_k` the red arc is the single vertex `x_{-k}` (a new yellow vertex), so `V_old ∩ V_new = {x_{-k}}`, **every dart with tail in a new class has `b > c` and lies in the shifted quiver**, and the old→new arrows are the red dart `(c-1,c)` and the black darts `(a,b)`, `a < c < b`, whose heads are `x'_1,…,x'_h` (`h = R(c) − min R`), never new→old;
* at `c = η_k` there are no crossing black darts (`R(c)` is a running minimum), old and new quivers share exactly the red arc `r_0,…,r_m = u_c`, and the old darts at merged vertices are the forward boundary darts and old interior darts;
* at a cut time `c` (critical) `arrow_leave`/`arrow_enter` (landed) say the old and new parts meet only in `u_c`.
Distances at the cut: `sdp_diff_at_cut` (landed) and the excursion additivity (4.26): `d(u_0,u_{T_j}) = Σ_{i≤j} d(u_{T_{i-1}},u_{T_i})` with the `i`-th term a function of `exc i` (checked on 1 224 walks, 0 failures).

### 2.3 Shift identities (the replacement of Lemmas 4.2, 4.3, Cors 3.8–3.10, Lemma 3.11, Def 4.1)
Statements (Appendix B, probe S2, elaborated): with `D' = incr (busemannFn (shiftN n ω))`,
* **SI-L** (`busemannFn_shift_left k`): `hitTimeL ω k = some n → ∀ i, incr (busemannFn ω) (-k-i) = D' (-i)`. *Proof (no topology):* new vertices have only shifted darts as out-darts (2.2); `sdp` between new vertices is the shifted `sdp`; `x_{-k-i} = x'_{-i}` (`τ'_i = τ_{k+i} − τ_k`). ≈ 600 lines on TM.
* **SI-R** (`busemannFn_shift_right k`, `k ≥ 1`): `incr (busemannFn ω) (k+i) = D' i` for `i ≥ 1`. *Proof:* at stage `T` critical for `ω` and `ω'`, for the vertex `v = u_n`, `n = η_{k+i}` (the apex of `m_{0,n}`), a shortest path to `u_T` has first dart outside `E_{0,n}`
  (otherwise `PC = p[v→z] ∪ ba[z→v]` is a simple directed cycle containing a `ba` dart: `isCW_of_left_face_ext` + `no_cw_cycle`), and then **Lemma 2.13 apex form** (`lowerVertices` start, `upperVertices = {u_T}`) gives `b_j ≤ a_{j+1}`, so all later darts are outside `E_{0,n} ⊇ E_{0,η_k}`;
  hence the distance in `E_{0,T}` equals the distance in the window `E_{η_k,T}` (AUTO-4, `window_tpairSet`), i.e. the shifted one. Passing to `∞` is `sdp_diff_at_cut` + `incr_eq_stageInc`. ≈ 1.2k on TP6b.
* **PM-L** (`busemannFn_prefix_left k`): for `j > −k` the increment is `Ψ (prefix_{τ_k}) (D'_{i+1})_{i≥0} j` with `Ψ w · j` measurable. *Proof (no topology):* old→new arrows are crossing darts only, so
  `d(v,w) = min_e [ d_old(v, tail e) + 1 + d'(head e, w) ]` exactly; `d'(x'_i,w) − d'(x'_0,w) = B'(i)`.
* **PM-R** (`busemannFn_prefix_right k`): for `j ≤ k` the increment is `Ψ (prefix_{η_k}) (D'_{-i})_{i≥0} j`. *Proof:* by the chain lemma every simple path from a lower vertex of `m_{0,T}` to `u_T` is "old darts then new darts"; the hand-over vertex is a merged
  (red arc) vertex `z` and `d_{new}(z,u_T) − d_{new}(x'_0,u_T) = B'(−q)`; so `d_ω(v,u_T) = min_z [d_{old}(v,z) + d'(z,u_T)]`, no Bellman alternation.
  **This settles global-review Q2 in the shifted-map reading** (the left increments are determined by the prefix and the left data of the shifted walk).
Oracle evidence (Appendix F): SI-L 2 414 and SI-R 2 402 shifted comparisons, 0 mismatches; PM-L 2 319 + 2 078 + 2 084 samples (103 repeated keys), PM-R 3 239 + 2 949 samples (269 repeated keys), 0 conflicts
(with the index shift `x_j = x'_{j − r + h}` for the right vertices beyond the prefix, `h` = number of open N steps at `τ_k`).
Negative finding (kept so nobody tries it): *the right shift does not preserve distances from the left red-arc vertices* (differences in 34 of 382 trials), and "the old part only contributes the reverse boundary darts" is false (4/1574 failures), so PM-R must go through the chain lemma, not through a boundary-dart model.

### 2.4 Proposition 4.4 core (cut at `0`): `cutIndep_zero` — all pieces elaborated (probes S2, S3)
Definitions (S2): `tauE`, `kIdx m ω = sSup {k | srmTime k ω < tauE ω m}` (= `k_m`), `stageTime m ω = T_{k_m}`, `stageDist m ω = SDP(u_0,u_{T_{k_m}})`, `Fsig m = comap (shift at T_{k_{m+1}}, Z(T), stageDist) ` (= `F_{m+1}` of (4.18); index shift because `k_0` is undefined), `Hset ℓ m` (= `H_ℓ`, (4.12)).
Steps:
1. `Fsig_le`, **`Fsig_antitone`** (packet CUT): `Z|[T_{k_{m+1}},∞)` is a function of `Z|[T_{k_m},∞)` ((4.21)) and `SDP(u_0,u_{T_{k_{m+1}}}) = SDP(u_0,u_{T_{k_m}}) + SDP(u_{T_{k_m}},u_{T_{k_{m+1}}})` with the second term determined by the shifted walk (Lemma 3.2 + `sdp_diff_at_cut`; no vertex of `m_{0,T_{k_m}}` is revisited).
2. **`Fsig_trivial`** (CUT): DLQG1 `iid_sequence_hs_zero_one` applied to `exc j` (landed, i.i.d.). Lean-friendly form of the permutation argument (S3-P5): for `E ∈ ⋂ F_m` put `A* := {x ∈ V | ∀ σ finite perm, flatten (x∘σ) ∈ E}` (countable intersection, measurable, exactly permutation invariant);
   the paper's (4.24)–(4.27) show `E ∩ {k_m ≥ k}` is unchanged under permutations of the first `k` excursions, and `ae_flatten_exc` identifies `E` with the preimage of `A*` a.e. (`k_m ↑ ∞` a.s.).
3. **`lemma_4_5_factor`** (L45): `walkLaw {prefix = w ∧ shift ∈ E ∩ Hset ℓ m} = 4^{-|w|} · walkLaw (E ∩ Hset ℓ m)` for `w` with `IsA ℓ r w`, `ℓ < m`. This is `prob_inter_shiftN` (deterministic time, as the paper stresses) plus the deterministic identification `{stageTime m = |w| ∧ prefix = w} = {prefix = w ∧ shift ∈ Hset ℓ m}`. Consequence `(4.17)`: the conditional law of the prefix given `(shift, Z(T))` is `4^{-|w|}`-proportional on `A_{ℓ,r}`, i.e. `boltzmannLaw ℓ r`.
4. **`stage_condIndep`** (STG, from the *sealed* `lemma_2_19 ℓ r s` and CM): the blocks `(stageInc w (-i))_{i<s'}` and `(stageInc w (i+1))_{i<s'}` are conditionally independent under `boltzmannLaw ℓ r` given `|P| = s`, for `s' ≤ min ℓ r`. Here `stageInc` is defined on lists (`xStage`, `dStage`, `lHit`, `rHit`).
5. **`incr_eq_stageInc`** (STG): a.s., for every `m` and `−ℓ_m < j ≤ r_m`, `incr (busemannFn ω) j = stageInc (prefixList ω (stageTime m ω)) j` (from `busemannFn_eq_stage` and `sdp_stage_eq` at the critical stage).
6. **`hfac`** (L45): `μ[X·Y | F_m]·1_{E_m} =ᵐ μ[X|F_m] μ[Y|F_m]·1_{E_m}` for the indicator patterns `X = 1{blockL s = u}`, `Y = 1{blockR s = v}` and `E_m = {s ≤ ℓ_m ∧ s ≤ r_m}`: `μ[h(prefix) | F_m] = Θ_h(ℓ_m,r_m,s_m)` by `ae_eq_condExp_of_forall_setIntegral_eq` on the generating rectangles of `(shift, s)` and item 3; then item 4 + `incr_eq_stageInc`.
7. **`block_pattern_indep`** — **proved in probe S3** from `integral_mul_eq_mul_integral_of_backward_factorization` given `Fsig_le`, `Fsig_antitone`, `Fsig_trivial`, `Em_meas`, `Em_tendsto`, `hfac`.
   `Em_meas : MeasurableSet[Fsig m] (Em s m)` and `Em_tendsto : walkLaw (Em s m) → 1` (CUT; `k_m ↑ ∞`, `L(T_{k_m}), R(T_{k_m}) → −∞` a.s.).
8. From `block_pattern_indep` for all `s` to `cutIndep_zero` (C1): `σ(D_j, j ≤ 0) = ⨆_s σ(blockL s)` is directed, `indep_iSup_of_directed_le` twice.
No Boltzmann map, Def 4.1 or planar region of an *infinite* map appears.

### 2.5 `cutIndep_busemannFn k` for all `k` and Thm 1.7 (1)
* `k = 0`: 2.4. `k ≥ 1` (cut `j ≤ k | j ≥ k+1`): shift at `n = η_k` (`isCoordStoppingTime_hitTimeR`, a.s. finite). SI-R: the right family is `D'_{≥1}(θ_nω)`; PM-R: the left family is `Ψ(prefix, D'_{≤0})`.
  `strongMarkov_inter` gives `prefix ⊥ θ_nω`; `cutIndep_zero` for the walk `θ_nω` (same law) gives `D'_{≤0} ⊥ D'_{≥1}`; the generic probe **`indepFun_prod_left_of_indep`** (G1, proved) concludes `(prefix, D'_{≤0}) ⊥ D'_{≥1}`. `k ≤ −1`: same with `τ_{|k|}`, SI-L, PM-L.
* Thm 1.7 (1): `thm_1_7_1_of_cutIndep` (proved, S1).

### 2.6 Thm 1.7 (2) (`thm_1_7_2`)
`D_k(ω) = D_1(θ_{η_{k-1}}ω)` for `k ≥ 1` (SI-R with `i = 1`; `k = 1` trivial) and `D_k(ω) = D_0(θ_{τ_{-k}}ω)` for `k ≤ 0` (SI-L with `i = 0`). Strong Markov at `η_{k-1}`, `τ_{-k}` (a.s. finite, `ae_hit`): `walkLaw.map (shiftN n) = walkLaw` on `{τ = n}`, hence
`IdentDistrib`. ≈ 400 lines on SI-L/SI-R (included in packet T17).

### 2.7 Thm 1.8
Statements elaborated in probe S4 (Appendix D). Chain:
1. **`lemma_5_1`** (packets SL for `n1`, `n2`; L51 for `e1`, `e2`): the four pathwise relations (5.3)–(5.6) of `busemannFn ω` and `busemannFn (shiftN 1 ω)`, **re-checked here on 2 637 random walks, 0 mismatches** (S4 had 25 596).
   `n1` is SI-L/PM-L at `τ_1 = 1`; `n2` is the identity `Q(ω) = Q(θ_1ω)` (an unmatched S step creates no dart); `e1`/`e2` are `Q(ω) = Q(θ_1ω) + e` with `e = (0,1)` (resp. `(1,b)`), the extra dart, and "geodesics from `x_{±1}` avoid `e`" is the chain lemma (`e` has the smallest `a`, so it can only be a first dart, and its tail is `x_0`).
   Distances, not geodesics, are used (S4-P3: loops when `x^1_0 = x^1_1`).
2. **`lemma_5_2`**: `Rec513 fpm gpm`, the recursion (5.13) (transcription checked against `exponent.rhs_513`). Needs: `busemannFn (shiftN 1 ·)` has the law of `busemannFn` (`measurePreserving_shiftN`); `ω 0` is independent of `shiftN 1 ω` and uniform; independence and stationarity of the increments of `B¹` (= sealed `thm_1_7_1`, `thm_1_7_2` transported along the measure preserving shift; **no a.s.-Busemann hypothesis for `B¹` is needed because the statement is about laws of the fixed measurable function `busemannFn`**); finite sums over `ℤ`.
3. **`fpm_gpm_mean`** (Lemma 5.3, packet FM): `E|D_0| < ∞`, `E|D_1| < ∞`. Left: `D_{-k}` i.i.d. (SI-L + strong Markov), `≤ 1`; if `E D_0⁻ = ∞`, truncation `D^{(M)} = max(D,-M)` and `strong_law_ae` give `limsup (1/k) Σ D ≤ E D^{(M)} → −∞`, while `B(0) − B(−k_n) ≥ 0` along the infinitely many boundary cut vertices (Lemma 3.2 + `exists_admissible`). Right: `E D_1⁻ < ∞` by Thm 1.7 (3); if `E D_1⁺ = ∞` the same truncation gives `B(k)/k → +∞` while `B(k_n) − B(0) ≤ 0` at the special times `T_n` (S4-P1): `k`-th excursion ends at a strict new minimum of `R` relative to its start, i.i.d. with probability `≥ 1/4`, second Borel–Cantelli (`iIndepSet_exc_singleton`, `ae_frequently_exc_singleton` landed).
4. **`gpm_deep`** (Lemma 5.5 probabilistic input, packet L55): `∃ y ≤ −2, 0 < gpm y`, from `lemma_5_1` case `n1` iterated `k` times and `P[first k steps = n1] = 4^{-k}` (independence of the first `k` steps and `shiftN k ω`, `prob_inter_shiftN`).
5. **`analytic_core`** (packets AN1, AN2; statement elaborated): `AnalyticData f g ⇒ means 0 ∧ ∃ c > 0, both tails ~ c x^{-3/2}`.
   AN1: `F(t) = Σ f(x) e^{itx}`, `G(s)`, the generating-function identity (5.14) (absolute convergence), the two specialisations and `R`, Taylor expansion of `R` via `contDiff_charFun` (Durrett = Mathlib), `r_1 = r_2 = 0` (Lemma 5.4), `r_3 > 0` from `g_deep` and `r_1 + 6 r_3 = Σ_{y≤−1} g(y)(y − y³) ≥ 0` (S4 corollary), branch selection (S4-P2: `|F| ≤ 1` gives `Re w_F < 0`).
   AN2: expansions of the characteristic functions of `X = (B(−1)+1).toNat` and `Y = (B(1)).toNat` in the exact form of DLQG1 `tauberian_above_one` (ν = 1/2, `c₁ = 1` resp. `−E[B(1)1{B(1) ≤ −1}] > 0`; needs `E[B(1)²1{B(1) ≤ −1}] < ∞` from the exponential tail), apply it (signature checked in probe T1), the same constant because `a(c₂)` is linear in `Im c₂` and `w_G = w̄_F`, real-`x` transfer by ceilings (`tails_of_pmf`, statement elaborated).
6. **Assembly** (`thm_1_8_busemannFn`, statement elaborated; packet T18): `AnalyticData fpm gpm` (non-vacuity lemma, rule 3) from items 2–4, `thm_1_7_3` (sealed), `thm_1_7_4` (sealed, gives `f = 0` on `x > 1`).

### 2.8 Thm 1.6 provider (packet F8) — **elaborated and proved in probe F8**
`heavyTail_twoSided_fclt_scalingPath_of_increments walkLaw (fun k ω => ((X ω k − X ω (k−1) : ℤ) : ℝ)) X …` with `hind` from `thm_1_7_1` (`iIndepFun.comp` along `Int.cast`), `hidPos/hidNeg` from `thm_1_7_2` (`IdentDistrib.comp`, the rewrite `X ω (1−1) = X ω 0`),
means/integrability/tails from `thm_1_8`, `hlowPos` from `thm_1_7_3`, `hupNeg` from `thm_1_7_4` at `k = 0`, `hX0` from `IsBusemann`, `hmeas` from `hX`. The probe compiles against the real frozen definitions; only the three DRAFT anchors are stand-ins (`S_thm_1_7_1`, `S_thm_1_7_2`, `S_thm_1_8`).
The provider module imports the three anchors only after they are sealed (rule 4).

## 3. Frozen-definition and statement check

Compared with the source (`paper.txt` L454-505) and evaluated where checkable:
* `thm_1_7_1`: mutual independence of the ℤ-indexed family (AUTO-6). Consistent. `thm_1_7_2`: for `k ≥ 1` / `k ≤ 0` against `D_1` / `D_0`. Consistent (the `k = 1` and `k = 0` cases are tautologies).
* `thm_1_8`: both means, one common `c`, tails `P[X(1)−X(0) ≥ x]` and `P[X(0)−X(−1) ≤ −x]` with `x` real, `=o[atTop]`. Consistent with (1.8), (1.9) and with S4-Q2. Non-strict tails vs DLQG1's strict `R < X`: ceilings, `tails_of_pmf`.
* `thm_1_6`: `scalingPath` uses `k+1` so the scale is positive, left-limit reversal in `wholeLineGlueZero` (AUTO-13), `IsStrictStableUpwardLevyLaw (3/2)` includes mean zero. The probe F8 shows the frozen conclusion is exactly the conclusion of the generic FCLT. Consistent.
* `IsBusemann`/`xVertex`/`hitTimeL/R`/`FutureVertex`: consistent with the stage statements actually used (`busemannFn_eq_stage`, SI, PM were checked against `busemann.py`, whose `Prefix` is validated dart-by-dart against `mullin.py`).
* `lemma_2_19` (consumed, frozen): its conditioning event `(leftmostGeodesic w).map List.length = some s` is the right one for `|P| = s`; when the event has probability `0` both sides of `stage_condIndep` are `0`, so no side condition is needed. `IsA ℓ r` has no bound `ℓ < m`; `lemma_4_5_factor` carries `ℓ < m` as in (4.8).
* `geodesicCutMaps`: for `m^R` the marks are `c1 = p1`, `vidx = |P|`, so `m^R ∈ A_{s,r}`-type walk; **CM is stated with this reading and verified by the oracle** (`f3(m^R)`, `Prefix.x(j)`, `0 ≤ j ≤ r`).
* **Global-review Q2** (`def:4.1#Pj-determined-by-map`): *not needed*; PM-L/PM-R are its walk-level substitute and are proved by distance bookkeeping at the cut, not by a statement about the geodesics. If an auditor insists on the literal statement: `P_j ⊂ M^{k,L}` and `P_j` is a geodesic of the whole map, hence of the submap; its leftmost property survives because it is the boundary arc of the larger union (argument for the audit, not used).
* Source proof gaps already known (S3-P1/P5/P6/P7, S4-P1/P2/P3/P4) all have an explicit repair in 2.4–2.7. **No frozen statement needs an author ruling.**

## 4. Packet plan

Sizes: S < 500, M < 3000 lines (estimates are Lean lines with proofs). Files are new, under `DirectedUST/Infrastructure/Mullin/Infinite/` (source-independent), `Internal/Section4/`, `Internal/Section5/`, `Internal/Thm18/`, providers in `Internal/Anchors/`. Hard rules apply; conditional helpers get `_of_…` names; the only Prop package is `AnalyticData` with non-vacuity in T18.

| id | content | files | est. | size | deps | risk |
|---|---|---|---|---|---|---|
| **TM** | time model: `Quiver FutureVertex` read through `tpairSet`, class criterion (`u_eq_level`), dart classification at `c ∈ {τ_k, η_k, cut times, 1}`, sub-quiver lemmas, `sdp` transfer for forward-closed sub-quivers | `Infinite/{TimeModel,DartSplit}.lean` | 2.0k | M | landed (TimePairs, Window, Level, CutPaths) | medium |
| **SL** | SI-L, PM-L, `lemma_5_1` cases `n1`, `n2`; strong-Markov plumbing for `hitTimeL` | `Section4/{ShiftLeft,PrefixLeft}.lean` | 1.6k | M | TM | medium |
| **CUT** | `kIdx`, `stageTime`, `stageDist`, `Fsig`, `Fsig_le/antitone`, excursion additivity (4.26), `Fsig_trivial` (HS), `Em_meas`, `Em_tendsto`, `k_m ↑ ∞` | `Section4/{Stages,Additivity,Tail}.lean` | 2.2k | M | TM; Lemma 3.4 landed; DLQG1 `IIDHewittSavage` | medium |
| **L45** | `lemma_4_5_factor`, condExp identification, `hfac` (conditional on the Prop `StageCondIndep`, distinct name `hfac_of_stageCondIndep`) | `Section4/{Cylinders,CondExp}.lean` | 1.8k | M | CUT | medium |
| **CM** | `cut_locality` for the frozen `geodesicCutMaps` (left `x_{-i}`, right `x_j`): separation of left/right vertex classes, first-hit + shortcut along `P` | `Section4/CutLocality.lean` | 2.5k | M | **Lemma 2.19/2.16 provider exports (SEP-LR, vertex correspondence)**, TP12 (landed) | **high** |
| **STG** | `incr_eq_stageInc`, `stage_condIndep` from sealed `lemma_2_19` + CM, `StageCondIndep` instance | `Section4/Stage.lean` | 1.0k | M | CM, CUT, **`lemma_2_19` sealed** | medium |
| **SR** | SI-R, PM-R (OE-apex via `no_cw_cycle` + `lemma_2_13_apex`) | `Section4/{ShiftRight,PrefixRight}.lean` | 2.2k | M | TM, **TP6b** | **high** |
| **P44** | `block_pattern_indep` (S3 verbatim), `cutIndep_zero`, passage `s → ∞` | `Section4/CutZero.lean` | 0.9k | M | CUT, L45, STG | low-medium |
| **T17** | `cutIndep_busemannFn k`, generic `indepFun_prod_left_of_indep` (G1 verbatim), strong Markov at `hitTimeL/R`, `thm_1_7_1`, `thm_1_7_2`, two providers | `Section4/{CutAll,Stationary}.lean`, `Anchors/Thm_1_7_{1,2}.lean` | 1.3k | M | SL, SR, P44 | medium |
| **L51** | Lemma 5.1 cases `e1`, `e2` (extra dart `e`, chain lemma) | `Section5/StepRelations.lean` | 1.5k | M | TM, **TP6b**, SL | high |
| **L52** | `lemma_5_2` (recursion (5.13)) | `Section5/Recursion.lean` | 1.4k | M | L51, T17 | medium |
| **FM** | `fpm_gpm_mean` (Lemma 5.3: truncated SLLN, special times) | `Section5/FiniteMean.lean` | 1.8k | M | T17, Lemma 3.4, `thm_1_7_3` sealed | medium |
| **L55** | `gpm_deep` | `Section5/Deep.lean` | 0.5k | S/M | L51, T17 | low |
| **AN1** | `AnalyticData`, generating functions, (5.14), `R`, Lemma 5.4, `r_3 > 0`, branch selection | `Thm18/{GenFun,Quadratic,Expansion}.lean` | 2.2k | M | Mathlib only (**can start now**) | medium |
| **AN2** | char-fn expansions of `X`, `Y`, `tauberian_above_one`, same constant, `tails_of_pmf`, `analytic_core` | `Thm18/{Tauberian,Transfer}.lean` | 1.8k | M | AN1, DLQG1 `PaperProofs.AppendixA.TauberianAboveOne` (built) | medium |
| **T18** | `AnalyticData fpm gpm` (non-vacuity), `thm_1_8_busemannFn`, general `X`, provider | `Thm18/Assembly.lean`, `Anchors/Thm_1_8.lean` | 0.5k | M | AN2, L52, FM, L55 | low |
| **F8** | Thm 1.6 provider (probe F8 verbatim) | `Anchors/Thm_1_6.lean` | 0.15k | S | T17, T18, `heavyTail_twoSided_fclt_scalingPath_of_increments` | low |

Total ≈ 25.4k lines. **Prerequisites outside this design (must be scheduled):** TP5 (interface (S)), TP6a, **TP6b** (TOPO packets, ≈ 3.8k); **Lemma 2.19/2.16 provider ≈ 5k with no design yet (recommend design spike D7 immediately; it should export SEP-LR and the vertex correspondence that CM needs)**.

Two-worker schedule (never more than two), alongside the Tier B packets:
* **Phase 1.** W-top (topology): TP5 → TP6a → TP6b. W-walk: TM → SL → CUT. (AN1 is the filler for whichever worker waits.)
* **Phase 2.** W-top: SR (after TP6b), then L51. W-walk: L45 → AN1 → AN2.
* **Phase 3.** After the Lemma 2.19 provider seals: CM → STG (W-top), P44 → T17 (W-walk). Then L52, FM, L55 (parallel), T18, F8.
Critical path: TP6b → SR/L51 and L219 → CM → STG → P44 → T17 → (L52, FM) → T18 → F8.

Risks, riskiest first:
1. **CM / STG** (cut locality on the frozen cut maps). Depends on the not-yet-designed Lemma 2.19 provider; the definitions (`floodFaces`, `sigOn`, `vidx`) are low-level; separation (left-only/right-only vertices never adjacent off `P`) is combinatorially clear but unproved in Lean. Mitigation: D7 spike must export it; first spike inside CM: `#eval`-check CM for all walks `≤ 7` on the frozen definitions before proving; fallback: prove only the weaker "function of" statement (what `stage_condIndep` actually needs), which already holds on 1.1M walks.
2. **SR / L51 (TP6b)**. Fallback if TP6b slips: a walk-level proof of "old darts are not used by shortest paths from apex-type starts" via the red-arc forward-dart structure (negative evidence: not a pure boundary-dart model); otherwise Thm 1.7 (1), (2), Lemma 5.1 wait. One Fable attempt on TP6b is already allowed by AUTO-19 (v).
3. **Lemma 2.19 itself** (outside).
4. **L45 conditional-expectation bookkeeping** (σ-algebra generated by `(shift at a random time, Z(T), stageDist)`): prove `μ[h|F_m] =ᵐ Θ` on generating rectangles; keep everything on `ℕ → Step` with `shiftN`. Medium.
5. **TM** (vertex ids vs time classes; `FutureVertex.val` is a red-vertex index, not a creation time); medium; the landed `u_eq_level`, `uIdx` and `tpair_tail_head` make it bookkeeping.
6. **FM / AN1 / AN2**: long but standard (tsums over `ℤ`, `o`-expansions at `𝓝[≠] 0`); the exact hypothesis shapes of `tauberian_above_one` are in probe T1.

## 5. Open questions
1. **AUTO-21 (for the orchestrator).** Approve the re-route: Thm 1.7 (1), (2), Lemma 5.1 through stage-level shift identities (SI-L/R, PM-L/R) instead of Def 3.7 / Cors 3.8–3.10 / Lemma 3.11 / Def 4.1 / Lemmas 4.2–4.3 (39 graph nodes, dispositions in Appendix G). Statements unchanged. Note that §6 still consumes some of those nodes.
2. Relocate `Internal/Prop71/{Vertex,Level}.lean` (u-vertex/level dictionary) to `Infrastructure/Mullin/Infinite/` (consumed by TM; avoids importing a draft-anchor helper namespace).
3. Commission design spike **D7: Lemma 2.19 / 2.16 provider + the CM exports** now (it is on the critical path of Thm 1.7 (1) and nothing else designs it; TOPO §5.1 lists the transfer lemma TR, ≈ 500, which D7 should schedule).
4. Does the §6 design want the same stage-level shift identities for `thm:6.4#shifted-busemann`? If yes, SL/SR should export them with §6-friendly statements (they are already stated for the canonical `busemannFn`).
5. `AnalyticData` as a Prop package: non-vacuity is delivered by T18 (the real `fpm`, `gpm`); no toy instance is provided. Acceptable under rule 3?

## Appendix F. Oracle experiments (all in `.lake/probes/D6/`, deleted afterwards; `tools/ref` untouched; commands `python3 -I X.py`)

Commands and results (CPU only; `df -h ~` before: 13 G free, nothing built):
* `si.py` (SI-L and SI-R: shifted walk `w[τ_k:]` / `w[η_k:]`, `k = 1,2,3`, common cut time, `D_{-k-i}` vs `D'_{-i}` for `i ≤ 2`, `D_{k+i}` vs `D'_i` for `i = 1,2`; 3 000 walks of length 1 500): **L 2 414, R 2 402 comparisons, 0 mismatches**.
* `pm.py` (PM-L: key `(prefix, D'_1,…,D'_{H+h})`, `h` = open N steps at `τ_k`, value `(D_j)_{−k<j≤2..3}`; PM-R: key `(prefix, D'_0,…,D'_{H-1})`, value `(D_j)_{−1≤j≤k}`): L `k=2` 2 319 samples/90 repeated, `k=3` 2 078/9 and 2 084/4; R `k=2` 3 239/229, `k=3` 2 949/40; **0 conflicts**. With too small `H` conflicts appear in the deepest index only (dependence on `D'_{−i}`, `i` large), as predicted.
* `dd.py` (distances to `u_T` of all vertices of the shifted walk in `Q(ω)` vs `Q(ω')`): `τ_2` shift 0/192 trials differ; `η_2` shift 15/198 differ, all in left red-arc vertices; right vertices `x'_0,…,x'_4` never differ (382 trials). `g2.py`: the model "shifted quiver + forward boundary darts" misses 4/1574 cases.
* `cm.py 12` (function-of check: left block of stage increments is a function of `(ℓ, s, key(m^L))`, right block of `(r, s, key(m^R))`): **1 107 324 stage walks (`n ≤ 12`, `ℓ,r ≤ 3`), 12 012 left keys, 1 000 805 right keys, 0 conflicts** (6 min 55 s). `cm2.py 8` (equality `d_w(x_{−i},u) = d_a(x_{−i}(a),u(a))` for `a = f3(m^L)`, `0 ≤ i ≤ ℓ`, and `d_w(x_j,u) = d_b(x_j(b),u(b))` for `b = f3(m^R)`, `0 ≤ j ≤ r`): **7 698 walks, 0 mismatches** (2 122 skipped: `ℓ = 0`, where the left map is the point map).
* `add.py` (excursion additivity (4.26) at the first 4 cut times): **1 224 walks, 0 failures**.
* `l51.py` (the four relations of Lemma 5.1, as stated in `lemma_5_1`): **2 637 walks, 0 mismatches** (counts per first step 641 / 627 / 685 / 684).
* Lean probes (`lake env lean .lake/probes/D6/X.lean`): `S1` (reduction, assembly of `thm_1_7_1`: proved, one `sorry` = `cutIndep_busemannFn`), `S2` (all statements of 2.3–2.4, `sorry` bodies only), `S3` (`block_pattern_indep` proved, `sorry` only in the five hypotheses stated as lemmas), `S4` (§5 statements), `F8` (provider: proved modulo the three stand-ins), `G1` (generic independence step: proved), `T1` (`tauberian_above_one` signature).

## Appendix A. Probe S1 (verbatim, elaborates; `sorry` only in `cutIndep_busemannFn`)

```lean
import DirectedUST.Internal.Thm15.Measurable
import DirectedUST.Internal.Thm15.Busemann
import DirectedUST.Internal.Thm15.Hit
import DirectedUST.Internal.Prop35.Infinite
import DirectedUST.Internal.Section3.Lemma34
import DirectedUST.Frozen.Probability.InstIsProbabilityMeasureWalkLaw
import DirectedDistances.Probability.CutIndependence
import DirectedDistances.Probability.IndependenceTwoSided

open MeasureTheory ProbabilityTheory Filter
namespace DirectedUST
open DirectedUST.Internal DirectedUST.Infrastructure.Walk

/-- the increment of an integer function -/
def incr (X : ℤ → ℤ) (j : ℤ) : ℤ := X j - X (j - 1)

/-- (R1) every measurable a.s.-Busemann version equals `busemannFn` a.s. (uses `isBusemann_unique`). -/
theorem ae_eq_busemannFn (X : (ℕ → Step) → ℤ → ℤ)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) : ∀ᵐ ω ∂walkLaw, X ω = busemannFn ω := by
  filter_upwards [hB, Prop35.ae_srm_infinite, ae_xVertex_isSome] with ω h hS hx
  exact isBusemann_unique ω hS hx h (isBusemann_busemannFn ω hS hx)

/-- (R2a) cut independence for the canonical Busemann function, the content of Prop 4.4 + Lemmas 4.2-4.7. -/
theorem cutIndep_busemannFn (k : ℤ) :
    IndepFun (fun ω (j : {j : ℤ // j ≤ k}) => incr (busemannFn ω) j)
      (fun ω (j : {j : ℤ // k + 1 ≤ j}) => incr (busemannFn ω) j) walkLaw := sorry

/-- (R2b) the assembly of `thm_1_7_1` (AUTO-6 step supplied by DLQG1's `iIndepFun_of_indepFun_int_cuts`). -/
theorem thm_1_7_1_of_cutIndep (X : (ℕ → Step) → ℤ → ℤ)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    iIndepFun (fun (k : ℤ) (ω : ℕ → Step) => X ω k - X ω (k - 1)) walkLaw := by
  have h0 : iIndepFun (fun (k : ℤ) (ω : ℕ → Step) => incr (busemannFn ω) k) walkLaw :=
    DirectedDistances.Probability.iIndepFun_of_indepFun_int_cuts (fun k => cutIndep_busemannFn k)
  have hae := ae_eq_busemannFn X hB
  refine h0.congr (fun k => ?_)
  filter_upwards [hae] with ω h
  simp [incr, h]
```

## Appendix B. Probe S2 (verbatim, elaborates; `sorry` bodies: shift identities, `cutIndep_zero`, `Fsig_*`, `lemma_4_5_factor`, `cut_locality`, `incr_eq_stageInc`, `stage_condIndep`)

```lean
import DirectedUST.Internal.Thm15.Measurable
import DirectedUST.Internal.Section3.Lemma34
import DirectedUST.Frozen.Boltzmann.BoltzmannLaw
import DirectedUST.Frozen.Boltzmann.IsA
import DirectedUST.Frozen.Geodesic.GeodesicCutMaps
import DirectedUST.Frozen.Geodesic.LeftGeodesicMap
import DirectedUST.Frozen.Geodesic.RightGeodesicMap
import DirectedUST.Frozen.Geodesic.LeftmostGeodesic
import DirectedUST.Frozen.MullinMap.MMap_encodingWalk
import DirectedUST.Frozen.MullinMap.MullinVertex_dist
import DirectedUST.Frozen.Probability.InstIsProbabilityMeasureWalkLaw
import DirectedUST.Frozen.Boltzmann.InstMeasurableSpaceListStep

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace DirectedUST
open DirectedUST.Internal DirectedUST.Infrastructure.Walk

def incr (X : ℤ → ℤ) (j : ℤ) : ℤ := X j - X (j - 1)

/-! ### (S) shift identities at the stopping times `τ_k`, `η_k` -/

/-- SI-L: left of the cut `x_{-k}`, the increments are those of the shifted walk (no topology). -/
theorem busemannFn_shift_left (k : ℕ) :
    ∀ᵐ ω ∂walkLaw, ∀ n, hitTimeL ω k = some n → ∀ i : ℕ,
      incr (busemannFn ω) (-(k : ℤ) - i) = incr (busemannFn (shiftN n ω)) (-(i : ℤ)) := sorry

/-- SI-R: right of the cut `x_k`, `k ≥ 1`, the increments `k + i`, `i ≥ 1`, are those of the shifted walk
(needs the time-pair chain lemma `lemma_2_13_apex` for starts in `lowerVertices`). -/
theorem busemannFn_shift_right (k : ℕ) (hk : 1 ≤ k) :
    ∀ᵐ ω ∂walkLaw, ∀ n, hitTimeR ω k = some n → ∀ i : ℕ, 1 ≤ i →
      incr (busemannFn ω) ((k : ℤ) + i) = incr (busemannFn (shiftN n ω)) (i : ℤ) := sorry

/-- PM-L: the increments `j > -k` are a function of the prefix `Z|[0,τ_k]` and of the right increments
`(D'_i)_{i ≥ 1}` of the shifted walk (no topology; crossing darts of `E_{0,∞}` go old → new only). -/
theorem busemannFn_prefix_left (k : ℕ) :
    ∃ Ψ : List Step → (ℕ → ℤ) → ℤ → ℤ, (∀ w j, Measurable fun s => Ψ w s j) ∧
      ∀ᵐ ω ∂walkLaw, ∀ n, hitTimeL ω k = some n → ∀ j : ℤ, -(k : ℤ) < j →
        incr (busemannFn ω) j =
          Ψ (prefixList ω n) (fun i => incr (busemannFn (shiftN n ω)) ((i : ℤ) + 1)) j := sorry

/-- PM-R: the increments `j ≤ k` are a function of the prefix `Z|[0,η_k]` and of the left increments
`(D'_{-i})_{i ≥ 0}` of the shifted walk (settles global-review Q2 in the shifted-map reading). -/
theorem busemannFn_prefix_right (k : ℕ) (hk : 1 ≤ k) :
    ∃ Ψ : List Step → (ℕ → ℤ) → ℤ → ℤ, (∀ w j, Measurable fun s => Ψ w s j) ∧
      ∀ᵐ ω ∂walkLaw, ∀ n, hitTimeR ω k = some n → ∀ j : ℤ, j ≤ (k : ℤ) →
        incr (busemannFn ω) j =
          Ψ (prefixList ω n) (fun i => incr (busemannFn (shiftN n ω)) (-(i : ℤ))) j := sorry

/-! ### cut at 0: Proposition 4.4 -/

theorem cutIndep_zero :
    IndepFun (fun ω (j : {j : ℤ // j ≤ 0}) => incr (busemannFn ω) j)
      (fun ω (j : {j : ℤ // 1 ≤ j}) => incr (busemannFn ω) j) walkLaw := sorry

/-! ### stage objects -/

/-- `τ_m` as an extended natural number. -/
noncomputable def tauE (ω : ℕ → Step) (m : ℕ) : ℕ∞ := (hitTimeL ω m).elim ⊤ (fun n => (n : ℕ∞))

/-- `k_m = max {k : T_k < τ_m}` (4.6). -/
noncomputable def kIdx (m : ℕ) (ω : ℕ → Step) : ℕ := sSup {k : ℕ | srmTime k ω < tauE ω m}

/-- the cut time `T_{k_m}` -/
noncomputable def stageTime (m : ℕ) (ω : ℕ → Step) : ℕ := (srmTime (kIdx m ω) ω).toNat

/-- `SDP(u_0, u_{T_{k_m}})` -/
noncomputable def stageDist (m : ℕ) (ω : ℕ → Step) : ℕ :=
  (MullinVertex.dist (prefixList ω (stageTime m ω)) 0
    (MullinTriangulation.ofWalk (prefixList ω (stageTime m ω))).u).getD 0

/-- `F_m = σ(Z|[T_{k_m},∞), SDP(u_0,u_{T_{k_m}}))` (4.18); the future is the shifted increment sequence, the
position `Z(T_{k_m})` is `walkAt ω (stageTime m ω)` and is a function of the prefix, hence also included. -/
noncomputable def Fsig (m : ℕ) : MeasurableSpace (ℕ → Step) :=
  MeasurableSpace.comap
    (fun ω => (shiftN (stageTime (m + 1) ω) ω, walkAt ω (stageTime (m + 1) ω), stageDist (m + 1) ω))
    inferInstance

theorem Fsig_le (m : ℕ) : Fsig m ≤ (inferInstance : MeasurableSpace (ℕ → Step)) := sorry
theorem Fsig_antitone : Antitone Fsig := sorry
theorem Fsig_trivial (s : Set (ℕ → Step)) (hs : MeasurableSet[⨅ m, Fsig m] s) : walkLaw s = 0 ∨ walkLaw s = 1 := sorry

/-- the event `H_ℓ` (4.12) -/
def Hset (ℓ m : ℕ) : Set (ℕ → Step) :=
  {q | ∀ j : ℕ, 1 ≤ j → (j : ℕ∞) < tauE q (m - ℓ) → ¬ IsSimultaneousRunningMin q j}

/-- (4.14) -/
theorem lemma_4_5_factor (m ℓ r : ℕ) (hℓ : ℓ < m) (w : List Step) (hw : IsA ℓ r w) {E : Set (ℕ → Step)}
    (hE : MeasurableSet E) :
    walkLaw {ω | prefixList ω w.length = w ∧ shiftN w.length ω ∈ E ∩ Hset ℓ m} =
      (4⁻¹ : ℝ≥0∞) ^ w.length * walkLaw (E ∩ Hset ℓ m) := sorry

/-! ### finite stage maps and cut locality -/

/-- first time `n ≤ |w|` with `L(n) = -i` (junk value `0` if none) -/
def lHit (w : List Step) (i : ℕ) : ℕ :=
  ((List.range (w.length + 1)).filter fun n => decide (((walkPos (w.take n)).getLastD (0, 0)).1 = -(i : ℤ))).headD 0
def rHit (w : List Step) (j : ℕ) : ℕ :=
  ((List.range (w.length + 1)).filter fun n => decide (((walkPos (w.take n)).getLastD (0, 0)).2 = -(j : ℤ))).headD 0

/-- the vertex `x_k` of the finite map of `w` -/
noncomputable def xStage (w : List Step) (k : ℤ) : ℕ :=
  if k ≤ 0 then (MullinTriangulation.ofWalk (w.take (lHit w k.natAbs))).u
  else (MullinTriangulation.ofWalk (w.take (rHit w k.natAbs))).u

noncomputable def dStage (w : List Step) (a : ℕ) : ℕ :=
  (MullinVertex.dist w a (MullinTriangulation.ofWalk w).u).getD 0

/-- stage increments `D_j(w) = d(x_j,u) - d(x_{j-1},u)` -/
noncomputable def stageInc (w : List Step) (j : ℤ) : ℤ := (dStage w (xStage w j) : ℤ) - dStage w (xStage w (j - 1))

/-- CM: cut locality of the stage distances (oracle: 7698 stage walks with `n ≤ 8`, 0 mismatches). -/
theorem cut_locality (ℓ r : ℕ) (w : List Step) (hw : IsA ℓ r w) :
    (∀ i : ℕ, i ≤ ℓ → dStage w (xStage w (-(i : ℤ))) =
        dStage (leftGeodesicMap w).encodingWalk (xStage (leftGeodesicMap w).encodingWalk (-(i : ℤ)))) ∧
    (∀ j : ℕ, j ≤ r → dStage w (xStage w j) =
        dStage (rightGeodesicMap w).encodingWalk (xStage (rightGeodesicMap w).encodingWalk j)) := sorry

/-- stage reduction of the infinite increments. -/
theorem incr_eq_stageInc : ∀ᵐ ω ∂walkLaw, ∀ m : ℕ, ∀ j : ℤ,
    -((-(walkAt ω (stageTime m ω)).1 : ℤ)) < j → j ≤ -(walkAt ω (stageTime m ω)).2 →
      incr (busemannFn ω) j = stageInc (prefixList ω (stageTime m ω)) j := sorry

/-- the two blocks of stage increments are conditionally independent given `|P| = s` (Lemma 2.19 + CM). -/
theorem stage_condIndep (ℓ r s s' : ℕ) (hl : s' ≤ ℓ) (hr : s' ≤ r) (u v : Fin s' → ℤ) :
    (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
        {w | (fun i : Fin s' => stageInc w (-(i : ℤ))) = u ∧ (fun i : Fin s' => stageInc w ((i : ℤ) + 1)) = v} =
      (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
        {w | (fun i : Fin s' => stageInc w (-(i : ℤ))) = u} *
      (boltzmannLaw ℓ r)[| {w | (leftmostGeodesic w).map List.length = some s}]
        {w | (fun i : Fin s' => stageInc w ((i : ℤ) + 1)) = v} := sorry
end DirectedUST
```

## Appendix C. Probe S3 (verbatim; `block_pattern_indep` proved from DLQG1 `integral_mul_eq_mul_integral_of_backward_factorization`)

```lean
import DirectedUST.Internal.Thm15.Measurable
import DirectedUST.Frozen.Probability.InstIsProbabilityMeasureWalkLaw
import DirectedDistances.Probability.BackwardIndependenceAssembly
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace DirectedUST
open DirectedUST.Internal DirectedUST.Infrastructure.Walk

def incr (X : ℤ → ℤ) (j : ℤ) : ℤ := X j - X (j - 1)
noncomputable def Fsig (m : ℕ) : MeasurableSpace (ℕ → Step) := sorry
theorem Fsig_le (m : ℕ) : Fsig m ≤ (inferInstance : MeasurableSpace (ℕ → Step)) := sorry
theorem Fsig_antitone : Antitone Fsig := sorry
theorem Fsig_trivial (s : Set (ℕ → Step)) (hs : MeasurableSet[⨅ m, Fsig m] s) : walkLaw s = 0 ∨ walkLaw s = 1 := sorry
noncomputable def ellStage (m : ℕ) (ω : ℕ → Step) : ℕ := sorry
noncomputable def rStage (m : ℕ) (ω : ℕ → Step) : ℕ := sorry
def Em (s m : ℕ) : Set (ℕ → Step) := {ω | s ≤ ellStage m ω ∧ s ≤ rStage m ω}
theorem Em_meas (s m : ℕ) : MeasurableSet[Fsig m] (Em s m) := sorry
theorem Em_tendsto (s : ℕ) : Tendsto (fun m => walkLaw (Em s m)) atTop (𝓝 1) := sorry

noncomputable def blockL (s : ℕ) (ω : ℕ → Step) : Fin s → ℤ := fun i => incr (busemannFn ω) (-(i : ℤ))
noncomputable def blockR (s : ℕ) (ω : ℕ → Step) : Fin s → ℤ := fun i => incr (busemannFn ω) ((i : ℤ) + 1)

theorem measurable_blockL (s : ℕ) : Measurable (blockL s) := by
  refine Measurable.of_eval fun i => ?_
  have h1 : Measurable fun ω : ℕ → Step => busemannFn ω (-(i : ℤ)) := (measurable_pi_apply _).comp measurable_busemannFn
  have h2 : Measurable fun ω : ℕ → Step => busemannFn ω (-(i : ℤ) - 1) := (measurable_pi_apply _).comp measurable_busemannFn
  exact h1.sub h2
theorem measurable_blockR (s : ℕ) : Measurable (blockR s) := by
  refine Measurable.of_eval fun i => ?_
  have h1 : Measurable fun ω : ℕ → Step => busemannFn ω ((i : ℤ) + 1) := (measurable_pi_apply _).comp measurable_busemannFn
  have h2 : Measurable fun ω : ℕ → Step => busemannFn ω ((i : ℤ) + 1 - 1) := (measurable_pi_apply _).comp measurable_busemannFn
  exact h1.sub h2

/-- conditional factorization on `E_m` (Lemmas 4.5, 4.6 and `stage_condIndep`) -/
theorem hfac (s : ℕ) (u v : Fin s → ℤ) (m : ℕ) :
    walkLaw[({ω | blockL s ω = u}.indicator (1 : (ℕ → Step) → ℝ)) * ({ω | blockR s ω = v}.indicator 1) | Fsig m] *
        (Em s m).indicator 1 =ᵐ[walkLaw]
      walkLaw[{ω | blockL s ω = u}.indicator (1 : (ℕ → Step) → ℝ) | Fsig m] *
        walkLaw[{ω | blockR s ω = v}.indicator (1 : (ℕ → Step) → ℝ) | Fsig m] * (Em s m).indicator 1 := sorry

theorem block_pattern_indep (s : ℕ) (u v : Fin s → ℤ) :
    walkLaw ({ω | blockL s ω = u} ∩ {ω | blockR s ω = v}) =
      walkLaw {ω | blockL s ω = u} * walkLaw {ω | blockR s ω = v} := by
  have hu : MeasurableSet {ω | blockL s ω = u} := (measurable_blockL s) (measurableSet_singleton u)
  have hv : MeasurableSet {ω | blockR s ω = v} := (measurable_blockR s) (measurableSet_singleton v)
  have hX : MemLp ({ω | blockL s ω = u}.indicator (1 : (ℕ → Step) → ℝ)) ∞ walkLaw :=
    (memLp_top_of_bound (measurable_const.indicator hu).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by by_cases h : ω ∈ {ω | blockL s ω = u} <;> simp [h]))
  have hY : MemLp ({ω | blockR s ω = v}.indicator (1 : (ℕ → Step) → ℝ)) ∞ walkLaw :=
    (memLp_top_of_bound (measurable_const.indicator hv).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by by_cases h : ω ∈ {ω | blockR s ω = v} <;> simp [h]))
  have key := DirectedDistances.Probability.integral_mul_eq_mul_integral_of_backward_factorization walkLaw Fsig
    Fsig_le Fsig_antitone Fsig_trivial (Em s) (Em_meas s) (Em_tendsto s) _ _ hX hY (hfac s u v)
  have e1 : ({ω | blockL s ω = u}.indicator (1 : (ℕ → Step) → ℝ)) * ({ω | blockR s ω = v}.indicator 1) =
      ({ω | blockL s ω = u} ∩ {ω | blockR s ω = v}).indicator 1 := by
    funext ω
    by_cases h1 : ω ∈ {ω | blockL s ω = u} <;> by_cases h2 : ω ∈ {ω | blockR s ω = v} <;> simp [Set.indicator, h1, h2]
  have e2 : (fun ω => {ω | blockL s ω = u}.indicator (1 : (ℕ → Step) → ℝ) ω * {ω | blockR s ω = v}.indicator (1 : (ℕ → Step) → ℝ) ω) =
      ({ω | blockL s ω = u} ∩ {ω | blockR s ω = v}).indicator 1 := e1
  rw [e2] at key
  simp only [integral_indicator_one (hu.inter hv), integral_indicator_one hu, integral_indicator_one hv] at key
  simp only [Measure.real] at key
  rw [← ENNReal.toReal_mul] at key
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 key
end DirectedUST
```

## Appendix D. Probe S4 (verbatim, §5 statements) and T1 (Tauberian signature)

```lean
import DirectedUST.Internal.Thm15.Measurable
import DirectedUST.Frozen.Probability.InstIsProbabilityMeasureWalkLaw
open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal Topology
namespace DirectedUST
open DirectedUST.Internal DirectedUST.Infrastructure.Walk

/-- Lemma 5.1 (5.3)-(5.6), pathwise on the canonical Busemann function and its one-step shift
(oracle: 2637 + 25596 walks, 0 mismatches). -/
theorem lemma_5_1 : ∀ᵐ ω ∂walkLaw,
    (ω 0 = Step.n1 → busemannFn ω (-1) = -1 ∧ busemannFn ω 1 = busemannFn (shiftN 1 ω) 1 - 1) ∧
    (ω 0 = Step.n2 → busemannFn ω (-1) = busemannFn (shiftN 1 ω) (-1) ∧ busemannFn ω 1 = 0) ∧
    (ω 0 = Step.e1 → busemannFn ω (-1) = busemannFn (shiftN 1 ω) (-2) - min (busemannFn (shiftN 1 ω) (-1)) 1 ∧
      busemannFn ω 1 = busemannFn (shiftN 1 ω) 1 - min (busemannFn (shiftN 1 ω) (-1)) 1) ∧
    (ω 0 = Step.e2 → busemannFn ω (-1) =
        busemannFn (shiftN 1 ω) (-1) - min (busemannFn (shiftN 1 ω) 1 + 1) 0 ∧
      busemannFn ω 1 = busemannFn (shiftN 1 ω) 2 - min (busemannFn (shiftN 1 ω) 1 + 1) 0) := sorry

/-- the pmfs `f(x) = P[B(0) - B(-1) = x]`, `g(y) = P[B(1) - B(0) = y]` (5.1). -/
noncomputable def fpm (x : ℤ) : ℝ := walkLaw.real {ω | busemannFn ω 0 - busemannFn ω (-1) = x}
noncomputable def gpm (y : ℤ) : ℝ := walkLaw.real {ω | busemannFn ω 1 - busemannFn ω 0 = y}

/-- the recursion (5.13) in the form to be proved from Lemma 5.1 and Thm 1.7 (1), (2), (4). -/
def Rec513 (f g : ℤ → ℝ) : Prop := ∀ x y : ℤ,
  4 * f x * g y = (if x = 1 then g (y + 1) else 0) + (if y = 0 then f x else 0) +
    f x * (f 0 * g y + f 1 * g (y - 1)) +
    g (y + 1) * ∑' z : ℤ, (if z ≤ -1 then f z * f (x - z - 1) else 0) +
    g (y + 1) * ∑' z : ℤ, (if z ≤ -1 then g z * f (x - z - 1) else 0) +
    f x * ∑' z : ℤ, (if 0 ≤ z then g z * g (y - z) else 0)

theorem lemma_5_2 : Rec513 fpm gpm := sorry

/-- the hypotheses of the analytic core (everything the proof of Thm 1.8 uses about `f`, `g`). -/
structure AnalyticData (f g : ℤ → ℝ) : Prop where
  f_nonneg : ∀ x, 0 ≤ f x
  g_nonneg : ∀ y, 0 ≤ g y
  f_sum : HasSum f 1
  g_sum : HasSum g 1
  f_supp : ∀ x, 1 < x → f x = 0
  g_low : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∑' y : ℤ, (if y ≤ -(n : ℤ) then g y else 0) ≤ Real.exp (-(c * n))
  recursion : Rec513 f g
  f_mean : Summable fun x : ℤ => |(x : ℝ)| * f x
  g_mean : Summable fun y : ℤ => |(y : ℝ)| * g y
  g_deep : ∃ y : ℤ, y ≤ -2 ∧ 0 < g y

/-- analytic core of Theorem 1.8: means zero and the two `3/2` tails with one common constant. -/
theorem analytic_core {f g : ℤ → ℝ} (h : AnalyticData f g) :
    (∑' x : ℤ, (x : ℝ) * f x = 0 ∧ ∑' y : ℤ, (y : ℝ) * g y = 0) ∧
    ∃ c : ℝ, 0 < c ∧
      ((fun x : ℝ => (∑' y : ℤ, if x ≤ (y : ℝ) then g y else 0) - c * x ^ (-(3 / 2 : ℝ)))
        =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) ∧
      ((fun x : ℝ => (∑' z : ℤ, if (z : ℝ) ≤ -x then f z else 0) - c * x ^ (-(3 / 2 : ℝ)))
        =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) := sorry

/-- Lemma 5.5, probabilistic input: `P[B(1) ≤ -2] > 0`, from `lemma_5_1` iterated. -/
theorem gpm_deep : ∃ y : ℤ, y ≤ -2 ∧ 0 < gpm y := sorry

/-- Lemma 5.3: finite first absolute moments. -/
theorem fpm_gpm_mean : Summable (fun x : ℤ => |(x : ℝ)| * fpm x) ∧ Summable (fun y : ℤ => |(y : ℝ)| * gpm y) := sorry
/-- transfer of the real-`x` tails of the frozen statement to the pmfs. -/
theorem tails_of_pmf (x : ℝ) :
    walkLaw.real {ω | x ≤ ((busemannFn ω 1 - busemannFn ω 0 : ℤ) : ℝ)} = (∑' y : ℤ, if x ≤ (y : ℝ) then gpm y else 0) ∧
    walkLaw.real {ω | ((busemannFn ω 0 - busemannFn ω (-1) : ℤ) : ℝ) ≤ -x} =
      (∑' z : ℤ, if (z : ℝ) ≤ -x then fpm z else 0) := sorry

/-- the assembly of the provider of `thm_1_8` for the canonical version (the frozen statement for a general `X`
follows from `ae_eq_busemannFn`). -/
theorem thm_1_8_busemannFn :
    (Integrable (fun ω => ((busemannFn ω 1 - busemannFn ω 0 : ℤ) : ℝ)) walkLaw ∧
      ∫ ω, ((busemannFn ω 1 - busemannFn ω 0 : ℤ) : ℝ) ∂walkLaw = 0) ∧
    (Integrable (fun ω => ((busemannFn ω 0 - busemannFn ω (-1) : ℤ) : ℝ)) walkLaw ∧
      ∫ ω, ((busemannFn ω 0 - busemannFn ω (-1) : ℤ) : ℝ) ∂walkLaw = 0) ∧
    ∃ c : ℝ, 0 < c ∧
      ((fun x : ℝ => walkLaw.real {ω | x ≤ ((busemannFn ω 1 - busemannFn ω 0 : ℤ) : ℝ)} - c * x ^ (-(3 / 2 : ℝ)))
          =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) ∧
      ((fun x : ℝ => walkLaw.real {ω | ((busemannFn ω 0 - busemannFn ω (-1) : ℤ) : ℝ) ≤ -x} - c * x ^ (-(3 / 2 : ℝ)))
          =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) := sorry
end DirectedUST
```

`tauberian_above_one` (probe T1, `DirectedDistances.PaperProofs.AppendixA`): `∀ Ω [MeasurableSpace Ω] μ [IsProbabilityMeasure μ] (X : Ω → ℕ), Measurable X → ∀ c₁, 0 < c₁ → ∀ c₂ : ℂ, c₂.im ≠ 0 → ∀ ν, 0 < ν → ν < 1 →
(fun t => ∫ exp(t i)^X − 1 − c₁ i t − (if 0 < t then c₂ else conj c₂) |t|^(1+ν)) =o[𝓝[≠] 0] (fun t => |t|^(1+ν)) → c₂.im < 0 ∧ 0 < a ∧ (fun R => μ.real {ω | R < X ω} − a R^(−ν−1)) =o[atTop] (fun R => R^(−ν−1))`,
`a = −(ν/Γ(1−ν))/cos(πν/2) · c₂.im`.

## Appendix E. Probes F8 (Thm 1.6 provider) and G1 (generic independence step), verbatim

```lean
import DirectedUST.Frozen.Anchors.Thm_1_7_3
import DirectedUST.Frozen.Anchors.Thm_1_7_4
import DirectedUST.Frozen.Probability.IsStrictStableUpwardLevyLaw
import DirectedUST.Frozen.Probability.ScalingPath
import DirectedUST.Frozen.Probability.InstIsProbabilityMeasureWalkLaw
import DirectedUST.Infrastructure.LimitTheory.HeavyTail.TwoSided

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal NNReal Topology
namespace DirectedUST

-- stand-ins for the three DRAFT anchors (statements verbatim)
theorem S_thm_1_7_1 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    iIndepFun (fun (k : ℤ) (ω : ℕ → Step) => X ω k - X ω (k - 1)) walkLaw := sorry
theorem S_thm_1_7_2 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    (∀ k : ℤ, 1 ≤ k →
      IdentDistrib (fun ω => X ω k - X ω (k - 1)) (fun ω => X ω 1 - X ω 0) walkLaw walkLaw) ∧
    (∀ k : ℤ, k ≤ 0 →
      IdentDistrib (fun ω => X ω k - X ω (k - 1)) (fun ω => X ω 0 - X ω (-1)) walkLaw walkLaw) := sorry
theorem S_thm_1_8 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    (Integrable (fun ω => ((X ω 1 - X ω 0 : ℤ) : ℝ)) walkLaw ∧ ∫ ω, ((X ω 1 - X ω 0 : ℤ) : ℝ) ∂walkLaw = 0) ∧
    (Integrable (fun ω => ((X ω 0 - X ω (-1) : ℤ) : ℝ)) walkLaw ∧
      ∫ ω, ((X ω 0 - X ω (-1) : ℤ) : ℝ) ∂walkLaw = 0) ∧
    ∃ c : ℝ, 0 < c ∧
      ((fun x : ℝ => walkLaw.real {ω | x ≤ ((X ω 1 - X ω 0 : ℤ) : ℝ)} - c * x ^ (-(3 / 2 : ℝ)))
          =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) ∧
      ((fun x : ℝ => walkLaw.real {ω | ((X ω 0 - X ω (-1) : ℤ) : ℝ) ≤ -x} - c * x ^ (-(3 / 2 : ℝ)))
          =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) := sorry

theorem P_thm_1_6 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    ∃ μ : ProbabilityMeasure DirectedDistances.Probability.CadlagLocalZero,
      IsStrictStableUpwardLevyLaw (3 / 2) (μ : Measure DirectedDistances.Probability.CadlagLocalZero) ∧
      TendstoInDistribution (fun (k : ℕ) (ω : ℕ → Step) => scalingPath (X ω) k) atTop
        DirectedDistances.Probability.wholeLineGlueZero (fun _ => walkLaw)
        ((μ : Measure DirectedDistances.Probability.CadlagLocalZero).prod
          (μ : Measure DirectedDistances.Probability.CadlagLocalZero)) := by
  obtain ⟨⟨hi1, hm1⟩, ⟨hi0, hm0⟩, c, hc, ht1, ht0⟩ := S_thm_1_8 X hX hB
  obtain ⟨h12, h02⟩ := S_thm_1_7_2 X hX hB
  obtain ⟨c₁, hc₁, hlow⟩ := thm_1_7_3 X hX hB
  have hup : ∀ᵐ ω ∂walkLaw, ((X ω 0 - X ω (-1) : ℤ) : ℝ) ≤ 1 := by
    filter_upwards [thm_1_7_4 X hX hB] with ω h
    have := h 0 le_rfl
    have h' : X ω 0 - X ω (0 - 1) ≤ 1 := this
    simpa using (by exact_mod_cast h' : ((X ω 0 - X ω (0 - 1) : ℤ) : ℝ) ≤ 1)
  have hX0 : ∀ᵐ ω ∂walkLaw, X ω 0 = 0 := by
    filter_upwards [hB] with ω h using h.1
  have e1 : ∀ ω : ℕ → Step, X ω (1 - 1) = X ω 0 := fun ω => by simp
  have e0 : ∀ ω : ℕ → Step, X ω (0 - 1) = X ω (-1) := fun ω => by simp
  have hmeas : ∀ k : ℤ, Measurable (fun ω : ℕ → Step => ((X ω k - X ω (k - 1) : ℤ) : ℝ)) := fun k => by
    have hk : Measurable fun ω : ℕ → Step => X ω k := (measurable_pi_apply k).comp hX
    have hk1 : Measurable fun ω : ℕ → Step => X ω (k - 1) := (measurable_pi_apply (k - 1)).comp hX
    exact measurable_from_top.comp (hk.sub hk1)
  have hcast : Measurable (fun z : ℤ => (z : ℝ)) := measurable_from_top
  refine DirectedUST.Infrastructure.HeavyTail.heavyTail_twoSided_fclt_scalingPath_of_increments
    walkLaw (fun k ω => ((X ω k - X ω (k - 1) : ℤ) : ℝ)) X (fun k ω => rfl) hX0 hmeas
    ((S_thm_1_7_1 X hX hB).comp (fun _ (z : ℤ) => (z : ℝ)) (fun _ => hcast)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ c hc ?_ ?_
  · intro k hk
    have h : (fun ω : ℕ → Step => ((X ω 1 - X ω (1 - 1) : ℤ) : ℝ)) = fun ω => ((X ω 1 - X ω 0 : ℤ) : ℝ) := by
      funext ω; rw [e1]
    show IdentDistrib _ (fun ω : ℕ → Step => ((X ω 1 - X ω (1 - 1) : ℤ) : ℝ)) _ _
    rw [h]; exact (h12 k hk).comp hcast
  · intro k hk
    have h : (fun ω : ℕ → Step => ((X ω 0 - X ω (0 - 1) : ℤ) : ℝ)) = fun ω => ((X ω 0 - X ω (-1) : ℤ) : ℝ) := by
      funext ω; rw [e0]
    show IdentDistrib _ (fun ω : ℕ → Step => ((X ω 0 - X ω (0 - 1) : ℤ) : ℝ)) _ _
    rw [h]; exact (h02 k hk).comp hcast
  · simpa [e1] using hi1
  · simpa [e1] using hm1
  · simpa [e0] using hi0
  · simpa [e0] using hm0
  · refine ⟨c₁, hc₁, fun x hx => ?_⟩
    simpa [e1] using hlow x hx
  · simpa [e0] using hup
  · simpa [e1] using ht1
  · simpa [e0] using ht0
end DirectedUST
```

```lean
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
open MeasureTheory ProbabilityTheory
variable {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- generic step of the cut independence at a stopping time: `P ⊥ (U,V)` and `U ⊥ V` give `(P,U) ⊥ V`. -/
theorem indepFun_prod_left_of_indep {P : Ω → α} {U : Ω → β} {V : Ω → γ}
    (hP : Measurable P) (hU : Measurable U) (hV : Measurable V)
    (h1 : IndepFun P (fun ω => (U ω, V ω)) μ) (h2 : IndepFun U V μ) :
    IndepFun (fun ω => (P ω, U ω)) V μ := by
  have hPU : IndepFun P U μ := h1.comp measurable_id measurable_fst
  rw [indepFun_iff_map_prod_eq_prod_map_map (hP.prodMk hU).aemeasurable hV.aemeasurable]
  rw [indepFun_iff_map_prod_eq_prod_map_map hP.aemeasurable (hU.prodMk hV).aemeasurable] at h1
  rw [indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable] at h2
  rw [indepFun_iff_map_prod_eq_prod_map_map hP.aemeasurable hU.aemeasurable] at hPU
  have e : (fun ω => ((P ω, U ω), V ω)) = MeasurableEquiv.prodAssoc.symm ∘ (fun ω => (P ω, (U ω, V ω))) := rfl
  rw [e, ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable ((hP.prodMk (hU.prodMk hV)))]
  rw [h1, h2, hPU]
  have : IsProbabilityMeasure (μ.map P) := ⟨by rw [Measure.map_apply hP MeasurableSet.univ]; simp⟩
  have : IsProbabilityMeasure (μ.map U) := ⟨by rw [Measure.map_apply hU MeasurableSet.univ]; simp⟩
  have : IsProbabilityMeasure (μ.map V) := ⟨by rw [Measure.map_apply hV MeasurableSet.univ]; simp⟩
  exact (measurePreserving_prodAssoc (μ.map P) (μ.map U) (μ.map V)).symm.map_eq
```

## Appendix G. Per-node dispositions of the 170 remaining nodes

Codes: **L219** Lemma 2.19 / 2.16 provider (prerequisite, outside); **RR** re-routed (discharged by the stage-level shift identities, AUTO-21 candidate; still consumed by §6); **LAND** landed Lean;
packet ids as in Section 4 (`A2/B3` = SL + L51, `A4/ST` = L45 + STG, `C1` = P44, `C2` = T17, `AN1/AN2/E1` = AN1, AN2/T18, F8; `A3` = CUT, `A4` = L45). Prefixes shortened (`l` = lem, `d` = def, `c` = cor, thm → bare).

- **L219** (24): d2.14, d2.14#boundary-arc-directed, d2.14#leftmost-general, d2.15, d2.15#left-right-sets, d2.19.sets, dgeodesicCutMaps, dleftmostGeodesic, l2.16, l2.16#TL-connected, l2.16#reduction, l2.19, l2.19#Phi-image-in-product, l2.19#Phi-orientation-left, l2.19#Phi-orientation-right, l2.19#Phi-well-defined, l2.19#bijection, l2.19#gluing, l2.19#inverse-membership, l2.19#inverse-orientation, l2.19#nontrivial-setup, l2.19#product-formula, l2.19#size-identity, l2.19#trivial-case
- **RR** (39): c3.10, c3.10#busemann-length-difference, c3.10#coalescence, c3.8, c3.8#geodesics-nested, c3.8#infinite-geodesic, c3.9, c3.9#containment, c3.9#leftmost-identification, c3.9#visits-once, d3.7, d3.7#leftmost-well-defined, d4.1, d4.1#Pj-determined-by-map, d4.1#edge-conventions, d4.1#interface-sets, d4.1#noncrossing-geodesics, d4.1#remarks, l3.11, l3.11#apply-2.13, l3.11#chain-limit, l3.11#first-exit, l3.11#m1-witness, l3.11#vertex-membership, l4.2, l4.2#P-minus-k, l4.2#P-plus-k, l4.2#leftmost-in-submap, l4.3, l4.3#cross-edges, l4.3#law-claim, l4.3#map-decomposition, l4.3#orientation-on-Pk, l4.3#shifted-geodesic-maps, l4.6#identify-finite-maps, l4.6#restriction-well-defined, prop:4.4#exhaustion-s, prop:4.4#sub-maps, prop:4.4#submap-determined
- **LAND** (5): dtime-pair#infinite, dtime-pair#window-rule, eq:4.3, eq:4.3#active-edge-times, l2.21
- **A3** (13): eq:4.18, eq:4.6, ext:backward-martingale, ext:hewitt-savage, l4.7, l4.7#decreasing, l4.7#iid-excursions, l4.7#limit-event-cap, l4.7#permutation-invariance-F, l4.7#permutation-invariance-event, l4.7#sdp-additivity, l4.7#sdp-sum, l4.7#shift-recursion
- **A4** (5): l4.5, l4.5#conditional-law, l4.5#factorization, l4.5#mullin-restriction, l4.5#setup
- **A4/ST** (3): l4.6, l4.6#P0-prefix, l4.6#conditional-law-given-Fm
- **C1** (5): prop:4.4, prop:4.4#cond-indep-on-Em, prop:4.4#event-Em, prop:4.4#independence-at-s, prop:4.4#limit-m
- **C2** (11): 1.7.1, 1.7.1#cut-independence, 1.7.1#induction-mutual, 1.7.1#joint-independence-at-stopping-times, 1.7.1#measurability, 1.7.1#proof, 1.7.1#strong-markov-split, 1.7.2, 1.7.2#equal-laws, 1.7.2#increment-determined, 1.7.2#proof
- **A2/B3** (9): l5.1, l5.1#case-1, l5.1#case-2, l5.1#case-3, l5.1#case-4, l5.1#distance-identity, l5.1#geodesics-persist, l5.1#mullin-step, l5.1#shifted-busemann
- **P52** (6): l5.2, l5.2#fourth-term, l5.2#marginals, l5.2#same-law-identity, l5.2#support, l5.2#third-term
- **P53** (7): l5.3, l5.3#left-cut-vertices, l5.3#left-nonneg, l5.3#left-slln, l5.3#right-nonpos, l5.3#right-slln, l5.3#special-times
- **P55/AN1** (5): l5.5, l5.5#g-vanish, l5.5#iterated-case-1, l5.5#markov-bound, l5.5#taylor-coefficients
- **AN1** (19): eq:5.1, eq:5.19, eq:5.2, eq:5.20, eq:5.20#smooth, eq:5.21, eq:5.23, eq:5.25, eq:5.26, eq:5.27, eq:5.28, eq:5.29, eq:5.30, ext:durrett-chf, ext:slln, ext:whitt-fclt, l5.4, l5.4#differentiable, l5.4#second-order
- **AN2** (12): ext:bg25-tauberian, 1.8, 1.8#R-expansion, 1.8#apply-tauberian, 1.8#branch-selection, 1.8#mean-zero, 1.8#proof, 1.8#real-x-transfer, 1.8#rv-expansions, 1.8#same-constant, 1.8#wG-minus, 1.8#wG-minus-negative
- **E1** (7): dIsStrictStableUpwardLevyLaw, dscalingPath, 1.6, 1.6#joint-gluing, 1.6#negative-half, 1.6#positive-half, 1.6#proof

Nodes of the closure of `thm:1.6` that are definitions already frozen/sealed by definition (`def:IsStrictStableUpwardLevyLaw`, `def:scalingPath`, `def:geodesicCutMaps`, `def:leftmostGeodesic`) need no Lean beyond the frozen declaration; they are listed for completeness.
