# Rulings and errata

Author rulings `R*`, orchestrator auto-approvals `AUTO-*` (retroactive veto), and source errata.

## Rulings

Author answered Q1–Q3 of PLAN.md §11 on 2026-11-20, choosing the recommended option each time.

- **R1 (Q1, map definitions).** Walk-built. The FUIST map (Def 1.4) is the FUI Mullin map of a
  one-sided simple random walk with its half edges deleted (§2.7, L1879-1905). The directed UST map
  with n edges is the Mullin construction (Thm 2.2) of a uniform quadrant excursion of length 2n.
  Mullin triangulations and maps are built literally as planar combinatorial maps. Prop 2.7 is
  formalized as injectivity of the construction plus "the contour exploration recovers the walk".
  The Benjamini–Schramm identification [She16, Che17] and surjectivity onto abstract ST maps are
  cited, not formalized (reported as coverage gaps in RESULTS.md).
- **R2 (Q2, KMT).** Prove the 1-D KMT theorem for the simple ±1 walk in-project, together with
  planar Brownian motion, its strong Markov property and the reflection principle. Prop 7.2 and
  Thms 1.10/1.12 are unconditional. No EXTERNAL inputs in this project.
- **R3 (Q3, disk).** Delete the rebuildable `.lake/build` folders of the five finished projects
  (skew-brownian-semiclassical, meander-sublinear-crossings, higher-dim-confluence, complex-sle,
  higher-dim-strong-confluence). Sources, git history and shared Mathlib builds stay untouched.
- **R0 (standing instructions, 2026-11-20).** No `sorry` in the final code; at most two Sonnet
  subagents at once; audits by Sonnet; Fable only for especially hard code; follow the
  lean-orchestrator and build-proof-dependency-graph skills; reuse of DLQG1 allowed; batch approvals
  and auto-approve obvious decisions (policy in CLAUDE.md "Approvals").

- **R4 (2026-11-21, statement surface).** The author approved the statement surface of
  `review/approvals/M1-M2.md` (candidate `.lake/probes/surface3/Surface.lean`, sha256
  `6d330d8d8563f79393b09f8175a0b618c0b46da12ca7d70753823f8d4dc4a329`; 171 definitions, 21 theorem anchors) with the
  default on every question: Q1 Thm 1.6 uses the process-level predicate `IsStrictStableUpwardLevyLaw`; Q2 both
  `lemma_2_18` and `lemma_2_18_restricted` are frozen; Q3 `lemma_7_3` is a standalone anchor in the strong form
  (∃ c₀(p, b₀, b₁), ∀ couplings, ∀ c ≥ c₀); Q4 approve. All AUTO rulings listed in the packet §2 stand (no veto).

## AUTO approvals

- **AUTO-1 (2026-11-20, D1 OQ1).** Prop 2.7 is formalized in full for intrinsic Mullin maps (Def 2.5 on
  dart structures, with the S1-P2 repair "the arc ∂M(C¹,C²) is a simple path"): f1, f2, f3 are
  bijections, including surjectivity f2∘f1∘f3 = id up to isomorphism. Reason: this is Prop 2.7 as
  printed, and the proofs of Lemmas 2.10 (first claim), 2.16 and 2.19 need it
  (`review/plans/carriers.md` §4, route (b)). R1 excluded only abstract ST maps (Def 1.1 up to
  isomorphism) and the local limit; those stay out. Lemma 2.19 is stated on the encoding walks
  f3(m^L), f3(m^R) (canonical representatives); the exact declaration goes to the statement packet.
  Def 2.1's loop-freeness is a lemma, not an anchor (OQ4).
- **AUTO-2 (2026-11-20, S1-P1).** Thm 2.2(3): the root edge "unique directed edge incident to f with f on
  its left and terminal vertex u" is not unique when u is a cut vertex (smallest walk EWEW; 29,196 of
  62,843 excursions with n ≤ 6). Read: the root dart is the one at the corner C¹ = C² that contains λ₀.
  No anchor depends on the root (Thm 6.2 maximizes over all vertex pairs).
- **AUTO-3 (2026-11-20, S1-P2 / D1A-8).** Def 2.5(3) is read with "the clockwise arc ∂M(C¹, C²) is a simple
  path". Without it the intrinsic definition admits non-images of f2 (S1 example), and Prop 2.7 fails.
- **AUTO-4 (2026-11-20, S2-F2 / D1A-6).** §2.7 window rule (L1930-1950, prelim.tex L575): a directed edge
  e_(a,b) of E_{0,∞} lies in E_{c,d} iff c ≤ a < b ≤ d for red edges and c < a < b ≤ d for black edges
  (same for E_{c,∞}). Lemma 2.21 and every use in §§3–4 are unaffected (S3).
- **AUTO-5 (2026-11-20, S3).** Prop 3.5 is proved without [DW15]: conditionally on the set of horizontal
  steps, L and R are independent simple walks, so P[n ∈ S] = E[p(K) p(n−K)] ≥ 1/(n+2) with
  p(k) = P[simple walk of k steps stays ≥ 0] ≥ 1/√(2(k+1)). Statement unchanged.
- **AUTO-6 (2026-11-20, S3-P1).** Thm 1.7(1) "the increments are independent" is read as mutual
  independence of the ℤ-indexed family; the paper's cut-independence argument gives it after a short
  induction, which the formalization supplies.
- **AUTO-7 (2026-11-20, carriers.md Rev 2 OQ6/OQ7).** Def 4.1 (infinite left/right geodesic maps) is
  defined on the common refinement of t_{0,∞} and M̄_{0,∞} (the planar regions of the paper rendered
  combinatorially; the half-edge time rule is a lemma). Lemma 2.12(b) for C¹ = C² is read as "every dart
  of the reversed boundary tour, half edges excluded, is oriented" (S2-Q5; contains the empty reading).
- **AUTO-8 (2026-11-20, orchestrator; D2 §3.1).** "The Busemann function" in Thms 1.6–1.8 is formalized
  as: for every measurable `X : (ℕ → Step) → ℤ → ℤ` with `∀ᵐ ω, IsBusemann ω (X ω)`, the property holds.
  Thm 1.5 asserts a.s. existence and uniqueness and the existence of such a measurable version. By
  uniqueness this is equivalent to the paper's statements; it avoids defining the Busemann function by
  choice before Thm 1.5 is proved (lean-orchestrator, "Admit definitions by their mathematics").
- **AUTO-9 (2026-11-20, S5).** The degree bound used in Prop 7.1 ((7.2), [GHS20, Lemma 3.4], footnote 7)
  is proved in-project for degrees in t_{0,n} only, which is all the proof consumes: the number of
  triangles at a red vertex is ≤ 2V + 2 with V dominated by a geometric(1/4) variable, so
  P[max degree > 2k + 2] ≤ (n + 1)(3/4)^k. Footnote 7's claim that t_{0,n} is a submap of t_{−n,n} is
  not used. Statement of Prop 7.1 unchanged.
- **AUTO-10 (2026-11-20, S5 / D2 §3.10 / KMT-design §9; revised 2026-11-21).** Lemma 7.3, condition (7.13):
  the count runs over j ∈ [i₁, i₂] with j ≥ 1, i.e. over the unit cells [j−1, j] inside [0, n]. For i₁ ≥ 1
  this is the literal count (j = i₁ included). For i₁ = 0 the literal j = 0 cell [−1, 0] lies outside
  [0, n], while the paper states that E^n depends only on Z|[0,n] (L4545), so the paper's own meaning
  excludes it. [GHS20, Lemma 2.2] controls the cells strictly inside [i₁, i₂]; the j = i₁ cell is absorbed
  by a one-cell slack in the proof. Proof repairs in §§6–7 that do not
  change statements (Thm 6.4(1) case split, §7.3 union bound uniform in block length, (7.25) shift) are
  recorded in `review/source-audit/S5.md` and handled in the graph as SOURCE_GAP steps.

- **AUTO-11 (2026-11-20, KMT-design).** KMT route: Chatterjee (2012, Stein's method) for the simple walk,
  with the walk sampled from the Brownian path by a conditional kernel, subject to the go/no-go spike K-S1;
  fallback: dyadic construction with Tusnády-type quantile coupling. Brownian motion by Lévy–Ciesielski.

- **AUTO-12 (2026-11-21, F0a review).** Frozen-surface scope: Prop 4.4 and the objects only it needs
  (Def 3.7 leftmost infinite geodesics, Def 4.1 infinite left/right geodesic maps, their finite sub-maps) are
  graph nodes, not anchors; their Lean forms are designed when proved, audited, and mapped in RESULTS.md.
  Reason: no main-theorem statement depends on them, they are the least validated carriers, and freezing them
  would put the whole surface at risk. Thm 1.7(1) stays frozen. "Leftmost directed geodesic" (Def 2.14) is
  frozen in its literal form (clockwise boundary arc of the union of geodesics); the greedy-leftmost
  description is a lemma. Public index arguments are typed (`Fin`) wherever the source index is bounded, so
  no out-of-range default is observable through a frozen definition.

- **AUTO-13 (2026-11-21, AU-M1-surface-B B-2).** Thm 1.6: the negative-time half of the limit process is read
  through DLQG1's `wholeLineGlueZero`, i.e. `X(−·)|[0,∞)` is the càdlàg version `s ↦ X((−s)−)` (left limits),
  the same convention DLQG1 records for [BG25, Thm 1.6]. For a càdlàg process the printed `X(−·)` is not
  càdlàg; the left-limit version is the only càdlàg reading and has the same finite-dimensional laws at
  continuity points.

- **AUTO-14 (2026-11-21, H0 FCLT design `review/plans/FCLT-design.md`).** Infrastructure route for the heavy-tailed
  FCLT behind Thm 1.6 (no frozen statement changes): (i) the generic theorem G1 takes the **tail** hypotheses that the
  sealed Thms 1.7, 1.8 expose (not characteristic-function expansions), with one common constant for both halves, and is
  proved through a same-constant pair theorem; (ii) the generic content of DLQG1 modules whose import closure is far above
  the build budget (`Recursive.BusemannPositiveHalfLaw` 396 modules, `Recursive.BusemannWindowLimitContinuity` 386,
  `Probability.StableProcessPathSupport` 1226) is **re-proved in-project** (own proofs, not copied code; about 1.4k lines);
  everything with a small closure (63 modules) is imported; (iii) location `DirectedUST/Infrastructure/LimitTheory/HeavyTail/`;
  (iv) the `x < ·` vs `x ≤ ·` tail mismatch with DLQG1's `exists_powerTailBound` is handled by a sandwich inside the tail
  lemma; (v) whether to prove the closed form of `tailKappa` (Fresnel) is decided after packet F2.
- **AUTO-15 (2026-11-21, global graph review Q1, Q3).** (i) The general leftmost directed geodesic of Def 2.14 (between any
  two boundary vertices, used by Cors 3.8–3.10 for the pairs (x_k, u_{T_m})) is an ordinary graph definition node
  `def:2.14#leftmost-general`, not a new frozen anchor: no frozen statement mentions it, so it is a provider-level definition;
  the frozen `leftmostGeodesic` (the x¹→x² Mullin instance) stays as is, and the provider must prove the two agree there.
  (ii) The meandric-system statements (7.32), (7.33) keep the "verbatim proof" template edges to `thm:1.12#upper-bound` /
  `#lower-bound` (safe for topology; the provider proves them as instances of one generic lemma).
- **Open (for the next author packet if the proof does not close): global review Q2.** Def 4.1 / proof of Thm 1.7(1): the
  source says P_j, j ≤ k, are infinite directed paths in the map (M^{k,L}, E^{k,L}) and uses Cor 3.10; it does not show that
  P_j for j < k − 1 is determined by that map (Lemma 4.2 gives it for the shifted maps at τ_k, η_k). Recorded as SOURCE_GAP
  `def:4.1#Pj-determined-by-map`; the proof owner tries the shifted-map reading first.
- **AUTO-16 (2026-11-21, P2).** Re-route keeping the statement: the Lean proof of Prop 3.5 replaces the graph's
  strong-Markov route (`lem:3.4`, `#strong-markov-excursions`, `#stopping-time`, `def:3.3#T-k`, `ext:strong-markov-walk`) by the
  Markov property at deterministic times (`prob_inter_shiftN`) and the renewal equation u_n = Σ_m f_m w(n−m) with F = P[T₁ < ∞];
  the ballot route (AUTO-5) is kept. Lemma 3.4 itself (T_k stopping times, i.i.d. excursions) is still needed by later
  results and is proved when its consumers are scheduled.
- **AUTO-17 (2026-11-21, C0 combinatorial design `review/plans/COMB-design.md`).** Route for Prop 2.7 / Lemma 2.10 (no frozen
  change; C0 found no defect in the frozen Mullin definitions: all walks of length ≤ 7 and every abstract rotation system with ≤ 5
  darts checked): (i) conjunct 2 of Prop 2.7 by **reconstruction from the contour** (dual tree ⇒ nested matching ⇒ the encoding
  walk determines the map) instead of peeling; (ii) OQ1: packets may build the three DLQG1 modules
  `PlanarMap.CombinatorialMapEulerBound` and its imports (1 483 lines; same practice as M0/H0 dependency builds); (iii) OQ2:
  `Infrastructure/Mullin/` files import frozen *definition* modules (sealed by definition) — allowed; (iv) OQ3: the transport API
  is shaped for reuse by the Lemma 2.19 cut maps. Packets C1-A … L2 (design §5, ~24k lines); the design's procedure packets
  P1–P4 are called PR1–PR4 in briefs.
- **AUTO-18 (2026-11-21, D3 infinite-maps design `review/plans/INF-design.md`).** No defect in the frozen infinite-side definitions
  (`FutureVertex`, its quiver, `xVertex`, `hitTimeL/R`, `IsBusemann`, `orientation`, `MullinVertex.dist`; all walks ≤ 7, random walks vs the
  Python oracles). Routes (statements unchanged): (i) Thm 1.5 (Tier A, ~5.8k lines, packets INF-A1…A8) needs no planar topology; the
  geodesic/topological lemmas 2.11–2.13, 2.16, 2.21, Def 3.7, Cors 3.8–3.10, Lemma 3.11 (Tier B, ~10k) are designed separately before
  Thm 1.7; (ii) the SOURCE_GAP node `eq:2.27#almost-sure` (existence of all x_k) is proved from Lemma 3.4 + the second Borel–Cantelli
  lemma; (iii) Lemma 3.2 uses the corrected invariant `CutInv` (the naive "new right-stack endpoints lie in {u_n} ∪ new" is false:
  those darts end at blue vertices); (iv) the Prop 2.7 packets keep `contour m_{j+1} = contour m_j ++ [d]` and `toData_baSeg` under
  stable names (consumed by INF-A3/A4).
- **AUTO-19 (2026-11-21, D4 Tier B design `review/plans/TOPO-design.md`).** No defect in the frozen orientation/topology definitions (all
  21 844 walks of length ≤ 7 dumped from Lean and checked independently: Jordan, Lemmas 2.11, 2.12 (n ≤ 5), 2.13, the AUTO-4 window).
  Routes (statements unchanged): (i) Thm 1.7 (3), (4) by the explicit time-pair dictionary of `E_{0,n}` (red darts = E/W steps, black darts
  = matched N/S pairs) instead of Lemma 2.12's ccw arc (graph nodes `thm:1.7.3#green-edge-chain`, `#edges-oriented`,
  `sec4#boundary-arcs-directed`, `thm:1.7.4#proof` discharged by `exists_arrow_xneg` / `exists_path_x0_x1`); (ii) `E_{c,d}` is defined as
  `orientation ((xs.take d).drop c)` with the time-label identification, and AUTO-4 applies to exactly this object; (iii) Lemma 2.13 first
  in the apex-ending form both consumers need (general form only if an audit or consumer requires it); (iv) the combinatorial Jordan
  lemma by a parity potential on the dual tree (no Euler/genus argument); (v) Fable fallback allowed for the Lemma 2.13 apex packet after a
  failed Sonnet attempt. Non-frozen documentation errors noted: carriers.md's "new darts at u_a only when the red arc is empty" is
  false as printed; INF-design's `VL` is only half of V(m).
- **AUTO-20 (2026-11-21, D5 §7 design `review/plans/SEC7-design.md`).** No defect in the frozen §7 definitions (dualEdge pairs = literal
  (7.6) for all walks n ≤ 7; the frozen discrete mated map is literally an open meandric system; arc criterion = stack matching n ≤ 10).
  Routes (statements unchanged): (i) Prop 7.1's degree bound by AUTO-9 **sharpened**: `triDeg v ≤ 2·#{t ≤ n : u_t = v}` for red v, so
  `maxTriDeg ≤ 2·max visits` with geometric tail (n+1)(3/4)^k (replaces S5-P4's `2V+2`; the GHS20 route is rejected — it needs [Che17]
  and the inaccurate footnote 7); (ii) Prop 7.2 steps (1)–(3) are one integer level-set lemma on the open meandric system, step (4) its
  Brownian twin; (iii) Prop 7.1 is proved on `uniformWalk n` and pushed forward (`walkLaw.map (prefix n) = uniformWalk n` proved as a
  lemma); (iv) the time-pair module `Orientation/TimePairs` (TOPO TP4) is shared with Prop 7.1 (a), (b); Prop 7.1 (b) needs `lemma_2_13`
  (TOPO TP6a). The Brownian law transfer for Thm 1.12 gets its own design later.
- **AUTO-21 (2026-11-21, D6 §4–§5 design `review/plans/SEC45-design.md`).** No inconsistency in the frozen statements of Thms 1.6,
  1.7 (1), (2), 1.8 or their definitions. Routes (statements unchanged): (i) for Thms 1.7 (1), (2), 1.8, 1.6 the nodes Def 3.7, Cors 3.8–3.10,
  Lemma 3.11, Def 4.1, Lemmas 4.2–4.3 and the infinite-map sub-map nodes are bypassed by four pathwise shift identities on `busemannFn`
  (SI-L, PM-L topology-free; SI-R, PM-R via `no_cw_cycle` + Lemma 2.13 apex with purple start); §6 still consumes some of those nodes and
  decides separately (it may reuse the stage-level shift identities); global-review Q2 is not needed on this route; (ii) Thm 1.8 splits into
  an analytic core over a `Prop` package `AnalyticData` (non-vacuity for the real objects is the named lemma proved in the assembly packet
  T18) and probabilistic inputs (Lemmas 5.1, 5.2, 5.3, 5.5); DLQG1 `tauberian_above_one` applies as is; (iii) non-provider `Internal/` helper
  modules (e.g. `Internal/Prop71/{Vertex,Level}`) may be imported by other packets (not relocated); (iv) a design spike for the Lemma 2.19 /
  2.16 provider (cut maps) is commissioned now (D7), exporting the separation of left/right classes and the vertex correspondence CM needs.
- **AUTO-22 (2026-11-21, D7 Lemma 2.19 design `review/plans/L219-design.md`).** No defect in the frozen geodesic/cut-map definitions (all
  3 437 walks of `A_{ℓ,r}` of length ≤ 7 and 440 random ones of length 8–12: literal leftmost arc = greedy directed geodesic; both cut maps
  `IsMullin`; orientation = restricted orientation; (2.25); Φ injective with image `Proj_L × Proj_R`; an abstract glue tested on 2 691
  rectangle pairs). Route: 19 packets LG1–LG19 (~28k lines; earlier estimates of 5–9k omitted adequacy, Jordan for the non-simple curve
  `ba ∪ P`, and the orbit counting; nothing frozen can be weakened — the glue is unavoidable). Decisions: (i) the internal class predicates
  `IsLeftClass`/`IsRightClass` (packet LG2) get a fresh Sonnet statement audit against paper L1682–1704 when they land; (ii) the §4 packet CM
  starts as soon as LG12 (SEP-LR, vertex correspondence) lands.
- **AUTO-23 (2026-11-21, S4D).** The internal (non-frozen) stage definitions of the Prop 4.4 proof (`kIdx`, `Fsig` in
  `Internal/Section4/Stages.lean`) are redefined on the null set `{τ_{m+1} = ⊤}` so that the junk value is consistent across `m` (e.g.
  `kIdx m := kIdx (m−1)` there, or a fixed default stage datum); with the design's definitions `Fsig_antitone` is false on that null set.
  No frozen statement is affected.

- **AUTO-24 (2026-11-26, D8).** §6 route: Thms 6.1 and 6.2 share the internal (non-frozen) intermediate bound `sec6_tail_prefix`
  (`P[max_{i≤j≤n} sdp(u_i,u_j) ≥ C̃ n^{1/3}] ≤ c n⁵ exp(−c' C̃^{3/4})`, paper (6.16)/(6.22)) and the generic `absorb_poly`; the frozen `thm_6_2`
  is not derived from the frozen `thm_6_1` (conditioning on the excursion event costs a polynomial factor). Thm 6.4 (1) via a deterministic
  inequality from `lemma_2_13` (no infinite geodesics); (2) via the regularity of 0 for the stable limit (SEC6-design §2.3). Route choice
  only; no frozen statement is affected.

- **AUTO-25 (2026-11-26, D9).** Thm 1.12's frozen event (over `MatedCRTVertex` of an arbitrary a.s.-continuous version) need not be
  measurable; `P.real` of it is the outer measure, and the proof bounds exactly that (stronger than for any measurable modification).
  Statement unchanged. The three source gaps of §7.3 found by D9 are repaired in the proof without changing any statement: (7.25) the
  `O_m` one-window bound is not uniform in small `m` (windows of length ≤ `T_n` are empty a.s.; longer ones have `m > n^{1/3}`); (7.32)
  replacing `n` by `2n` breaks the threshold (one-window bounds use the exponent `31/4`, `23/3 < 31/4 < 8`); (7.27) Thm 6.4 (2) gives a
  vertex, turned into the index pair `(1, t)` via `v = u_t` and `sdp(u_0, u_1) ≤ 1` (T110-design §2).

- **AUTO-26 (2026-11-26, D9).** Thms 1.10/1.12 are built as conditional helpers `thm_1_10_of_scales`, `thm_1_12_of_scales` with the
  hypotheses `Thm61Stmt`, `Thm64Stmt` (the exact types of the frozen `thm_6_1`, `thm_6_4`; satisfiability = the sealed anchors), so
  T1–T11 run in parallel with §6; the providers wait for the seals. Shared lemmas have one owner: `exists_u_eq`, `sdpE_u_zero_one`
  (packet T2, `Internal/Prop71/USurj.lean`, consumed by S6-E); the names `IsDyckSign`, `DyckSign` are reserved for T9.

## Source errata

- **E1 (S2-F1, D1A-1; author item in the M1–M2 packet).** Lemma 2.18 (L1603-1640) is false for ℓ ≥ 1:
  conditionally on E_{ℓ,r}, the map is Boltzmann(ℓ, r) restricted to walks with no earlier simultaneous
  running minimum, and C_{ℓ,r} ≠ 4 P[E_{ℓ,r}] (C₁,₀ ≈ 0.419 vs 4P[E₁,₀] ≈ 0.053). The identity holds for
  ℓ = 0. Lemma 4.5 does not use Lemma 2.18 (it derives the free law (2.18) directly), so the main line is
  intact; the only other use is well-definedness of Def 2.17, which follows from the walk representation
  C_{ℓ,r} = Σ_n 4^{-n} #{walks of length n ending at their simultaneous running minimum (−ℓ, −r)} < ∞.
- E2 = AUTO-2, E3 = AUTO-3, E4 = AUTO-4 (local errata with one unambiguous fix).
