# Status ledger

## 2026-12-17 — Lean formalization of [arXiv:2609.22514v2](https://arxiv.org/abs/2609.22514v2)

The repository now targets the 7 December 2026 revision. Of the 43 labeled theorem, proposition,
lemma and corollary statements, 42 are unchanged. Only Lemma 2.18 changed.

- [`e66330a`](https://github.com/ewaingwynne/directed-distance-ust/commit/e66330a67f2b1b16bb6314447f0aebaa3ba0975e)
  pinned the v2 PDF, TeX sources and transcript with SHA-256 checksums, updated the
  [paper-to-Lean table](RESULTS.md) and documented the [changes from v1](review/source-audit/arxiv-v2.md).
- [`3bd0721`](https://github.com/ewaingwynne/directed-distance-ust/commit/3bd07211bc3fe75d94399eb231a6bfa70e2fd45d)
  added [`DirectedUST.lemma_2_18_v2`](DirectedUST/ArxivV2/Lemma_2_18.lean), which proves
  `boltzC ℓ r < ⊤` for all `ℓ r : ℕ`. It extracts finiteness from the sealed theorem
  `DirectedUST.lemma_2_18`. Lean uses disjoint walk events, while v2 uses walk enumeration.
  V2 resolves erratum E1 by dropping the v1 conditional-law claim and mass identity.
  All 21 frozen anchors remain unchanged.

**Verification.** Lean 4.36.0-rc2 built the revised lemma and its dependencies. The proof checker
returned `PROVED` with no external assumptions and only `propext`, `Classical.choice` and `Quot.sound`.
The original theorem’s type hash matched the manifest. The dependency graph and quick checks
passed. The frozen-anchor checker used a temporary Windows path adjustment. No full rebuild was run.

## November 2026 — original v1 progress snapshot

Phase: M4+ (proof campaign). M0 closed 2026-11-20; M1+M2 closed 2026-11-21 (statement surface frozen, R4); M3 closed
2026-11-21 (dependency graph published, tag `depgraph-v1`).

DRAFT_ANCHORS: 21 (DirectedUST/Frozen/Anchors/*.lean: prop_2_7, lemma_2_10, lemma_2_18, lemma_2_18_restricted,
  lemma_2_19, prop_3_5, thm_1_5, thm_1_6, thm_1_7_1..4, thm_1_8, thm_1_10, thm_1_12, thm_6_1, thm_6_2, thm_6_4, prop_7_1,
  prop_7_2, lemma_7_3)
UNREGISTERED_SORRIES: 0
DRAFT_IMPORT_VIOLATIONS: 0
SEALED_THIS_TURN: 12 theorems (lemma_7_3 AU-P1 PROVED; prop_3_5 AU-P2 PROVED; prop_2_7 AU-P3 PROVED; lemma_2_10 AU-P4 PROVED; thm_1_5 AU-P5 PROVED; lemma_2_18, lemma_2_18_restricted AU-P6 PROVED; thm_1_7_3, thm_1_7_4, prop_7_2 AU-P7 PROVED; prop_7_1, thm_1_7_2 AU-P8 PROVED; 2026-11-21) (171 definition anchors registered SEALED-by-definition at the freeze)

## Done
- 2026-11-20: source pinned (PDF, pdftotext transcript, arXiv TeX, GHS20 TeX); private repo created;
  PLAN.md, CLAUDE.md drafted; DLQG1 API survey `review/M0-dlqg1-api.md` (Sonnet, read-only).
- 2026-11-20: author accepted Q1–Q3 defaults (ERRATA R0–R3). R3 executed: deleted `.lake/build` of
  the five finished projects (disk 4 → 15 GB free).
- 2026-11-20 **M0 closed**: Lake module project (v4.36.0-rc2, Mathlib 9d581dff hard-linked from
  ~/meander-sublinear-crossings), DLQG1 Lake git dep @5c4602b; UNION-B closure (20 top modules,
  6955 jobs incl. Mathlib) built in 24 s, 189 MB; smoke import OK; tools copied (meander module
  versions + seal.py) and renamed; `tools/check.sh --quick` passes. Build log `.lake/logs/`.

## M1 (running)
- S1 source audit §§1–2.3 DONE (`review/source-audit/S1.md`): T3 P2 Q6 F0. P1 Thm 2.2(3) root dart not unique
  (repair: dart at corner C¹=C² containing λ₀); P2 Def 2.5(3) needs 'arc is simple'. Reference model
  `tools/ref/mullin.py` self-test PASSES (Prop 2.7 f3∘f2∘f1=id on all walks ≤ 8; literal Def 2.9 = time pairs).
- S2 source audit §§2.4–2.7 DONE (`review/source-audit/S2.md`): T5 P6 Q7 **F2**. **S2-F1 Lemma 2.18 FALSE for ℓ ≥ 1**
  (law given E_{ℓ,r} = Boltzmann restricted to walks without earlier simultaneous running min; Lemma 2.19 fails for
  the restricted law) → author item, impact on §4 checked by S3. S2-F2 time-pair window rule off by one for black
  edges (Lemma 2.21 unaffected). Lemma 2.19 TRUE for the free law (2.18): exhaustive ℓ≤4, r≤2, size ≤ 11.
  `tools/ref/geodesic.py` selftest passes.
- S3 source audit §§3–4 DONE (`review/source-audit/S3.md`): T6 P7 Q5 F0. Lemma 4.5 gives the FREE Boltzmann law
  directly (never uses Lemma 2.18) → main line intact; S2-F2 never triggered in §§3–4; Thm 1.7(1) mutual independence
  needs a 3-line induction (S3-P1); Prop 3.5 via P[n∈S] ≥ 1/(n+2) (no DW15); S3-P3 sub-map vertices identified only
  through time pairs. `tools/ref/busemann.py` selftest passes.
- D2 statement design DONE (`review/plans/statements.md`, all statements elaborated on carrier stubs). Orchestrator
  correction pending: `busemann` by choice before Thm 1.5 is proved violates the skill order → restate Thms 1.6–1.8 for
  every measurable version X with ∀ᵐ ω, IsBusemann ω (X ω), and add a measurable-version existence clause to Thm 1.5.
  Author items from D2: Thm 1.6 Lévy predicate, Lemma 2.18 replacement, Lemma 7.3 reading.
- S5 source audit §§6–7 DONE (`review/source-audit/S5.md`): T4 P5 Q7 F0. R2 1-D KMT suffices for both couplings in
  (7.9); [GHS20, Lemma 3.4] replaced by an in-project geometric degree bound in t_{0,n} (P[D_n > 2k+2] ≤ (n+1)(3/4)^k);
  [GM21a, Lemma 5.4] stated and proof route given; Thm 6.4(1) case split incomplete (repair: Case A := e ∈ O_{n,∞});
  Lemma 7.3 off-by-one in the cell count; §7.3 union bound needs uniformity in block length. `tools/ref/mated.py` passes.
- S4 source audit §5 DONE (`review/source-audit/S4.md`): T3 P4 Q4 F0. DLQG1 `tauberian_above_one` hypotheses met
  exactly for X = B(−1)+1 and Y = B(1)·1{B(1) ≥ 0} (ν = 1/2); shared c₂ is what the proof gives (w_G = conj w_F).
  P1 Lemma 5.3 strict-new-minimum cut times need the i.i.d. excursion argument; P2 root choice after (F−1)² = −RF;
  P3 Lemma 5.1 via common cut times + time pairs; P4 Durrett 3.3.18 in-project (~150 lines). `tools/ref/exponent.py`.
  **All five source slices audited: F total 2 (S2-F1 Lemma 2.18, S2-F2 window rule), both handled.**
- K0 design DONE (`review/plans/KMT-design.md`): Lévy–Ciesielski BM; KMT via Chatterjee 2012 (Stein) + kernel sampling;
  ~31k lines (K1–K16); hardest K11 (invariant measure, Krylov–Bogolyubov). AUTO-11 route (b) subject to K-S1.
- K-S1 spike DONE, **GO** for KMT route (b): `Infrastructure/KMT/{KrylovBogolyubov,SubGaussian,FellerChain}.lean`
  (612 lines, sorry-free, standard axioms verified by orchestrator): Krylov–Bogolyubov for Feller kernels
  (`exists_isInvariant_of_isTight_cesaro`), Gaussian chain invariant measure with sub-Gaussian bound (rank-one KM2b).
  Remaining KM2b: e → 0 limit, ~1–1.5k lines (K11 shrinks; no Fable expected).
- K1 DONE (`Infrastructure/Brownian/{Schauder,SchauderCovariance,GaussianMax}.lean`, 549 lines, verified): Schauder
  functions, covariance identity s·t + Σ s_{n,k}s_{n,k} = covPartial → min, Gaussian maxima, a.s. uniform convergence.
  Process note: worker briefly had a `sorry` draft in a tracked path (fixed before landing) — keep the probes-only rule
  prominent in briefs.
- K2 DONE (`Brownian/{GaussianLimit,LevyCiesielski}.lean`, 473 lines, verified): `lcProcess_isBrownianRealOn` —
  projective-family laws on [0,1], every path continuous, measurable; `hasLaw_of_ae_tendsto` (Gaussian limits).
- K3 DONE (`Brownian/{Wiener,Planar}.lean`, 458 lines, verified): `isBrownianReal_wB` on ℝ≥0 (all paths continuous),
  `exists_wiener` on the subtype `ContPath` (design form false: continuity is not product-measurable),
  `IsTwoSidedPlanarBM` (shape of statements.md §2.3), `exists_twoSidedPlanarBM(_continuous)` = non-vacuity for Thm 1.12.
- K47 DONE (`Brownian/{Rotation,Oscillation}.lean`, 432 lines, verified): `isBrownianReal_rotate`, `bm_oscillation_tail`
  (4 exp(−x²/8), via grid Doob `maximal_ineq` + weak Markov).
- K56 DONE (`Brownian/{Stopping,StrongMarkov}.lean`, 648 lines, verified): `hitLE`, `hitLEFrom`, stopping-time lemmas,
  dyadic approximation, `strongMarkov_increment` (+ `_ae`, `_inter_ne_top`). 
- K8 DONE (`Brownian/{BadCell,Cond3}.lean`, 786 lines, verified): `bm_bad_cell`, `Cond3`, `cond3_prob` (design
  statements verbatim; union over n events). **Brownian layer K1–K8 complete (~3.9k lines); full gate incl. joint
  import passes (16 modules).** Next front C: KMT layer K9–K15.
- Chatterjee arXiv:0711.0501v3 pinned at `source/secondary/chatterjee-arxiv-0711.0501v3/` (SHA256SUMS updated).
- K10 DONE (`KMT/SteinKernel.lean`, 760 lines, verified): Chatterjee Lemma 2.3 for positive continuous densities
  (IBP identity, uniqueness a.e., converse `hasLaw_steinLaw`), non-vacuity via the Gaussian density.
- K11 DONE (`KMT/Stationary{Taylor,Moments,Step,Measure}.lean`, 1496 lines, verified): Chatterjee Lemma 2.1 rank-one,
  full C² test class (`exists_stationary_lemma21(_plane)`).
- K12 DONE (`KMT/{Deviation,SteinCouplingDensity,SteinSmoothing,SteinCoupling}.lean`, 1518 lines, verified): Lemma 2.2
  (rank one) and **`stein_coupling` = Chatterjee Thm 1.2 verbatim from the design**.
- K9 DONE (`KMT/{Rademacher,GaussianTrick,TusnadyTop,PermMoment,TusnadyCond}.lean`, 1961 lines, verified): Lemmas
  3.3–3.5, `tusnady_top` (Thm 3.1), `tusnady_cond` (Thm 3.2, c = 420, θ₀ = 1/1000), design statements verbatim.
  Next KMT: K13 (Thm 4.1 bridge coupling), K14 (Lemma 5.1, `kmt_1d`), K15 (planar, `exists_kmt_coupling`).
- F0a DONE: `.lake/probes/surface/Carriers.lean` (176 decls, 1334 lines, sorry-free; 0 oracle disagreements on S1–S10 +
  D1 batteries; report `review/plans/surface-carriers.md`). Unvalidated Def 3.7/4.1/Prop 4.4 objects → AUTO-12 (graph nodes).
- F0b DONE: `.lake/probes/surface2/Surface.lean` (report `review/plans/surface-statements.md`). Orchestrator edit: the
  meaning-carrying `IsBrownianRealOn`, `IsTwoSidedPlanarBM`, `Cond3` copied verbatim into the probe (to be frozen;
  Brownian modules refactored onto the frozen copies after the freeze), Infrastructure imports removed → 192 decls
  (171 defs, 21 anchors), sha256 eb674f2b…ee2f, elaborates with exactly 21 `sorry` warnings.
- AU-M1-surface-A DONE (`review/audits/AU-M1-surface-A.md`): 5/7 anchors PASS, 0 BLOCKER, 0 EXCESS; MAJOR A-1 prop_2_7
  lacks iso-invariance of f3 (one conjunct), MAJOR A-2 `geodesicCutMaps` junk on non-geodesic P (lemma_2_19 fails on
  closure); 0 oracle mismatches on 21,887 walks.
- F0c DONE: revision 2 `surface3/Surface.lean` sha256 6a425024…ab48 (report `review/plans/surface-rev2.md`): A-1, A-2,
  B-1, A-7 applied; 21 sorry warnings; 0 oracle disagreements (S2 21,847; cut maps 2,593); DEPS regenerated; freeze dry
  run passes (orchestrator re-verified).
- AU-M1-surface-C DONE (`review/audits/AU-M1-surface-C.md`): REVISION_2_VERDICT PASS; C-1 docstring reworded by the
  orchestrator (docstring only); C-2 `exists_isCouplingSeq` and C-3 iso-invariance are proof obligations (graph).
- **Packet `review/approvals/M1-M2.md` sent to the author** for candidate sha256 6d330d8d…4a329 (171 defs, 21 anchors).
  AU-M1-surface-B DONE (`review/audits/AU-M1-surface-B.md`): 12/14 anchors PASS, 0 BLOCKER/MAJOR; B-1 MINOR
  `IsCouplingSeq.hLR` independence over all t → restrict to t ≤ n (fails prop_7_2/lemma_7_3 until fixed); B-2 record
  left-limit reversal as AUTO; B-7 non-vacuity of uniform laws (nonempty supports) as companions.
- Queue: S4 (§5); F0b probability definitions + all theorem statements (AUTO-8 Busemann form); AU-M1-surface review
  (two fresh Sonnet reviewers); packet `review/approvals/M1-M2.md`
- D1 carrier design DONE (`review/plans/carriers.md`, 1151 lines, Appendix A elaborates): append-only dart
  structure for t_n, literal Def 2.4/2.9, contour as σ̂/α̂ orbit; Lemma 2.19 via intrinsic Mullin-map theory
  (route b) → AUTO-1. Est. M4 ≈ 27k lines, M5 ≈ 12–17k.
- D1-A design audit DONE (`review/audits/D1A.md`): SOUND-WITH-GAPS; Lean = Python oracle on all 21,845 walks ≤ 7;
  cut maps valid Mullin maps + Φ bijection for n ≤ 9. 1 BLOCKER (= S2-F1), 5 MAJOR (right map excludes ba∖P;
  Def 4.1 needs triangulation data; m_{0,∞} decomposition at time a; Def 3.7 predicate; size-0 maps / canonical v̄).
- D1 revision 2 DONE (carriers.md Rev 2): all D1A §5 corrections addressed, Appendix A self-contained and
  elaborating; cut maps 0 failures on 9,109 walks; window rule corrected. AUTO-7 (Def 4.1 on refinement; 2.12(b)).
- Queue: S2 (§§2.4–2.7), S3 (§§3–4), S4 (§5), S5 (§§6–7 + GHS20 lemmas), D1 audit (fresh Sonnet),
  D2 statement-shape design (probability spaces, Thms 1.5–1.12, 6.x), anchor probes, surface review.

## M2 (closed 2026-11-21)
- Author approved the surface (R4, defaults on Q1–Q4). Frozen from the approved bytes (sha256 6d330d8d…4a329) with
  `tools/freeze_from_probe.py`: 192 files in `DirectedUST/Frozen/` (171 definitions, 21 theorems `by sorry`) + 21
  quarantined empty providers in `DirectedUST/Internal/Anchors/`. Manifest `frozen-anchor-manifest.json` (192 anchors:
  171 SEALED definitions, 21 DRAFT_SORRY) via `tools/manifest_add.py` with spec from `tools/packet/make_manifest_spec.py`.
- Fixes during the freeze: the dependency probe now includes theorem/instance values (Prop-valued instances were missing
  imports); checker amended to admit `inductive` definition anchors (R4).
- Brownian infrastructure refactored onto the frozen `IsTwoSidedPlanarBM`, `IsBrownianRealOn`, `Cond3` (local copies
  removed; `exists_twoSidedPlanarBM` now proves the frozen predicate).
- Full gate `tools/check.sh` passes: build, joint import, module headers, FROZEN-ANCHOR GUARD OK, ABI OK (192), externals
  closure, forbidden constructs.

## M3 dependency graph (started 2026-11-21)
- Setup: `graph/EXTRACTION_SPEC.md` (frozen), `graph/INVENTORY.md` (445 items, `tools/make_inventory.py`), `graph/anchor-table.md`
  (54 graph anchors: 21 roots + 33 source-facing definitions, `tools/make_anchor_table.py`), `graph/EXTRACTOR_BRIEF.md`,
  `graph/DEPGRAPH.header.md`. 7 slices A–G (A §1+§2.1–2.3, B §2.4–2.7, C §3, D §4, E §5, F §6, G §7+GHS20).
- Extraction DONE for all slices A (75 nodes), B (58), C (49), D (65), E (56), F (77), G (86). `tools/graph_refs.py` checks cross-packet
  references (def:3.3 → def:simultaneousRunningMinTimes normalized in D). Merged: DEPGRAPH.md 466 nodes / 1272 edges / 19 external leaves / 8 routes; DEPGRAPH_COVERAGE.md 616 items. Orchestrator
  fixes: `tools/graph_fix.py` (locator/field normalization), cycle def:fui-mullin-map ↔ def:FutureVertex resolved (R1 direction),
  two reachability edges, `graph/packets/slice-X.md` (11 coverage items). Linter passes every gate except --require-reviewed.
  Slice reviews A–G (fresh Sonnet each) applied and marked; global root-closure review (`graph/reviews/global.review.md`,
  reviewer-global/sonnet: 9 roots failed on one defect — instance-scoped `leftmostGeodesic` used for general boundary pairs —
  fixed by the new node `def:2.14#leftmost-general`; 14 fixes) and a fresh verifier (`graph/reviews/global-verify.review.md`,
  verifier-global/sonnet: all 21 roots PASS after 7 more fixes). The new node is entered by the central writer (EXTRACTOR
  orchestrator; NOTE records that reviewer-global proposed it and verifier-global reviewed it), so the linter's
  global-reviewer-freshness rule holds. AUTO-15 (Q1, Q3); Q2 (P_j determined by the map) open, SOURCE_GAP.
  **M3 CLOSED — strict gate passes** (`--require-reviewed --require-complete-coverage --require-initial-lean-status
  --require-all-reachable --check`): 475 nodes, 1462 edges, 21 roots (closure = all 475), 39 dependency leaves,
  19 external leaves, 0 assumption leaves, 8 alternative routes, 98 SOURCE_GAP nodes, 619 coverage items (158 EXCLUDED),
  review queue 0, manifest sha256 e12060a8…
- K13 DONE (`KMT/{Glue,BridgeGaussian,PinnedWalk,BridgeAux,BridgeCoupling}.lean`, 2224 lines, verified; Sonnet, no Fable):
  gluing lemma, `IsBridgeLaw`, `bridge_coupling` = Chatterjee Thm 4.1 (C = 6, K = 8c, λ₀ = min(θ₀/2, 1/(24c))).
- K14 DONE (`KMT/{Skeleton,OneDim,OneDimKernel}.lean`, 1023 lines, verified): `chatterjee_lemma_5_1`, **`kmt_1d`** and
  `kmt_1d_kernel` (skeleton-input kernel, arbitrary Brownian carrier; `_contPath`, `_wiener` non-vacuity). 1-D KMT complete.
- K15 DONE (`KMT/{PlanarStep,PlanarGlue,Planar}.lean`, 698 lines, verified, full gate passes): **`exists_kmt_coupling`** for the
  frozen `IsCouplingSeq ∧ KMTMoment` (non-vacuity of prop_7_2 / lemma_7_3). **Front C infrastructure complete** (Brownian K1–K8,
  KMT K-S1, K9–K15; ~14k lines, all Sonnet). Remaining front C: the provider of `lemma_7_3` (after graph publication).
- H0 design spike for the heavy-tailed FCLT of Thm 1.6 — DONE (`review/plans/FCLT-design.md`, AUTO-14): G1 in 14 packets
  F1–F8 (~9.9k lines); F1–F7 off-frontier (source-independent limit theory, no draft anchor needed), F8 = Thm 1.6 provider.
- HT1 (FCLT packets F1 + F7a) — LANDED: `Infrastructure/LimitTheory/HeavyTail/{Basic,Decomposition,Slutsky}.lean` (602 lines;
  `dist_scalingPathR_glue_le`, `measurable_scalingPathR`, `tendstoInDistribution_of_dist_le`; standard axioms).
- HT2 (FCLT packet F2, the risk packet) — LANDED: `HeavyTail/{ImproperIntegral,TailBounds,TailExpansion}.lean` (889 lines;
  `tailKappa_im_pos`, `powerTailBound_of_tails`, `charFun_expansion_of_tails`; standard axioms). Closed form of κ: ~300 lines (Q3).
- HT3 (FCLT packet F3) — LANDED: `HeavyTail/{WindowTight,WindowLimit}.lean` (872 lines; `halfWindow_tight`, `halfWindow_fdd`,
  `halfWindow_tendsto_pair(_of_tails)` with stochastic continuity at every t < T and the partition char. function at all times;
  `WindowFdd` package, non-vacuity `halfWindow_limit`; standard axioms).
- HT4 (FCLT packets F4 + F6b) — LANDED: `HeavyTail/{LocalEval,WindowRestrict,Cutoff,LevyFields}.lean` (802 lines; own re-proofs of
  the DLQG1 cutoff/restriction calculus per AUTO-14 (Billingsley Thm 16.2 `continuousAt_restrictWindow`, `cutoffFactor`,
  `measurable_of_measurable_finiteCutoffWindows`); `levy_of_stablePartitionChar` = 4 of the 7 fields of the frozen predicate).
- HT5 (FCLT packets F5 + F6e + pair form) — LANDED: 9 files `HeavyTail/{DampedRestrict,HalfPathWindow,LocalZero,CutoffGlue,
  HalfLineRealization,HalfPathFdd,HalfPathPartition,LocalContinuity,HalfLinePair}.lean` (1461 lines; `halfLine_local_fclt`,
  `halfLine_local_pair_of_tails` (one ν on CadlagLocal for both halves, partition char. fn at all times), F6e transfer).
- HT6 (FCLT packets F6a + F6d) — LANDED: `HeavyTail/{JumpClosed,JumpMass,PartitionJumps}.lean` (531 lines; `halfLine_fclt_pair_levy`:
  one μ for both halves with `LevyFieldsNoMean μ` = all frozen fields except meanZero; `LevyFieldsNoMean.toLaw`). Design's
  `isClosed_jumpLowerBound` with `t ≤ T` is false (counterexample −1_{[T+1/m,∞)}); proved with `t < T`, conclusion unaffected.
- HT7 (FCLT packets F6c + F7b + F7c) — LANDED: `HeavyTail/{UnifIntegrable,MeanZero,Glue,TwoSided}.lean` (1038 lines).
  **G1 `heavyTail_twoSided_fclt` PROVED** (design statement verbatim) + `scalingPath` corollaries
  (`heavyTail_twoSided_fclt_scalingPath_of_increments` = provider shape for Thm 1.6). Generic heavy-tailed FCLT complete:
  `Infrastructure/LimitTheory/HeavyTail/` 31 files, 6.2k lines (design estimate 9.9k), all Sonnet, standard axioms.
- M4+ campaign started: ready frontier (no theorem-anchor deps) = lemma_7_3, prop_3_5, prop_2_7.
- P1 **lemma_7_3 SEALED** (provider `Internal/Anchors/Lemma_7_3.lean` + `Internal/Lemma73/{Extension,Cond1,Cond2,Cond3}.lean`,
  665 lines; c₀ = max(c₃, 1, 10(b₁+p)/b₀); bridge `extB`: IsBrownianRealOn n extended by an independent Wiener path). Full gate
  passes: ABI OK (192), EXTERNALS OK (status PROVED, standard axioms). Fresh Sonnet audit `review/audits/AU-P1-lemma-7-3.md`:
  **STATUS: PROVED** (binder table EXCESS 0, inhabitation via `exists_kmt_coupling`, seal = proof body only). Graph node
  `lem:7.3` PROVED (the graph keeps LEAN_STATUS NOT_STARTED, as published; Lean status lives in this ledger and RESULTS.md).
- P2 **prop_3_5 SEALED** (provider `Internal/Anchors/Prop_3_5.lean` + `Internal/Prop35/{Basic,Ballot,Reversal,Renewal1,Renewal2,
  Infinite}.lean` + `Infrastructure/Walk/IIDShift.lean`, ~970 lines; AUTO-5 ballot route, renewal via deterministic-time Markov,
  AUTO-16). Full gate passes (EXTERNALS OK, 2 sealed theorems). Audit `review/audits/AU-P2-prop-3-5.md`: **STATUS: PROVED**.
- W1 **Lemma 3.4 PROVED** (internal, graph nodes lem:3.4, #stopping-time, #strong-markov-excursions, #shift-invariance,
  def:3.3#T-k): `Internal/Section3/Lemma34.lean` (`lemma_3_4`, `srmTime`, `exc`, i.i.d. excursions under walkLaw) on the generic
  `Infrastructure/Walk/StrongMarkov.lean` (`strongMarkov_inter`, `iIndepFun_block`), 766 lines; imports the sealed prop_3_5.
- W2 Thm 6.1 concentration lemma PROVED (S5-P1 repair of [GM21a, Lemma 5.4]; nodes thm:6.1#mgf-bound, #doob-optimise,
  #concentration-lemma): `Infrastructure/LimitTheory/Concentration.lean` (526 lines; c_a = e^{2+6K}, c_b = 1, θ = m^{-2/3}).
- C0 combinatorial design — DONE (`review/plans/COMB-design.md`, AUTO-17): no frozen-definition defect; 14 packets ~24k lines
  (generic layer C1-A..C3-B ≈ 13.6k, procedure PR1–PR4 ≈ 8.8k, providers A1, L1, L2 ≈ 2k). Started: CM1 = C1-A (orbit adequacy),
  CM2 = C3-A + abstract spike of C3-B (reconstruction).
- CM1 (C1-A) — LANDED: `Infrastructure/Mullin/Generic/{Orbit,OrbCount}.lean` (731 lines; `PermOn.toPerm`, `orbCount_eq_cycCount`,
  orbit-count delta lemmas for the procedure steps; reuses DLQG1 `PlanarMap.PermutationSplice/SplitCount`, built per AUTO-17(ii)).
- CM2 (C3-A partial + C3-B abstract spike) — LANDED: `Generic/{WordMatching,ReconstructPairs,ReconstructAbstract}.lean` (1669 lines).
  **Reconstruction closes**: `iso_of_encodingWalk_eq_of_props` (conditional helper) needs, per map, contour nodup/coverage/end
  (→ C2-B), the four non-crossing facts (→ C2-C) and two facts not in the design: `ba` and half edges occur along the contour in
  `ba` / reversed `halves` order (→ C2-C; checked on all walks ≤ 6). Greedy matching existence not built (not needed by C3-B).
- CM3 (C2-A + C2-B) — LANDED: `Generic/{Tree,TreeGraph,EulerBridge,ContourCycle}.lean` (1227 lines): T spanning tree,
  `treeReach_iff`, cstep is one cycle (doubled map + DLQG1 Euler bound), `contour_nodup`, `mem_contour_iff`, `contour_length`,
  `contour_hend` = reconstruction hypotheses hnd/hmem/hend.
- PR1 (design P1) — LANDED: `Infrastructure/Mullin/Procedure/{WF,PushWF,PopWF,Lookup,Stacks}.lean` (2867 lines): `WF` invariant,
  `step_wf`, `ofWalk_wf`, lookup specs (no junk defaults; `nextFrom` within 3 rotations), **Lemma 2.3** (`lemma_2_3`), dictionary
  parts vidx/c2/dom. Left to PR2: dictionary `baSeg = lst.reverse.map inl`, `halves = rst.map …` (needs the surgery lemma).
- CM4 (C2-C + C3-B) — LANDED: `Generic/{Faces,WalkBridge,OuterFace,DualTree,TreeContour,BaOrder,HalfOrder,Reconstruct}.lean`
  (1889 lines). **`iso_of_encodingWalk_eq` PROVED unconditionally** (intrinsic Mullin maps with equal encoding walks are isomorphic
  = the substance of Prop 2.7 conjunct 2, node `prop:2.7#surjectivity`). Design's `ntpair_no_unmatched`/`tpair_no_unmatched` are
  false (754 counterexamples each, e.g. `e1 e2 n1`); corrected to `ntpair_no_half`/`tpair_no_ba`. CM2's helper
  `iso_of_encodingWalk_eq_of_props` has unsatisfiable hypotheses → dead code, remove at M12.
- CM5 (C1-B) — LANDED: `Generic/{Laws,Transport}.lean` (644 lines): `encodingWalk_iso_invariant` (Prop 2.7 conj 3),
  `orient_iso_invariant` (Lemma 2.10 (1)), `arcLen_halfCount_unmarkedIso`, `eIdx_iso`, MMap-level versions; generic `Transport` API.
- PR2 (design P2) — LANDED: `Procedure/Surgery{Chain,Basic,PushL,PopR,PushR,PopL,Step,Dict}.lean` (3168 lines): the six one-step
  surgery lemmas (`pushL_toData`, `pushR_toData`, `popL_toData`, `popR_toData`, `step_cases`), dictionary `ofWalk_baSeg`.
  Open: `halves` dictionary (≈1k lines, face-path invariant) and orbit-count deltas → PR3/PR4.
- PR3 (design P3) — LANDED: 13 files `Procedure/{RotLaws,Chains,Redirect,FaceInv,StepInv,Bridge,Base,Induct,TreeReach,Arcs,Boundary,
  IsMullin,Size}.lean` (2424 lines): **`mullinMap_isMullin`, `mullinMap_size`** (all 14 conjuncts; empty walk included; nodes
  `prop:2.7#image-is-mullin`, `claim:mullin-*`), `ofWalk_halves` dictionary, face-path invariant `ofWalk_faceInv`.
- D3 infinite maps / §3 design — DONE (`review/plans/INF-design.md`, AUTO-18): Thm 1.5 Tier A = INF-A1…A8 (~5.8k), Tier B (geodesics,
  Lemmas 2.11–2.13, 2.16, 2.21, Def 3.7, Cors 3.8–3.10, Lemma 3.11) ~10k, separate design before Thm 1.7. Started: IA1 = INF-A1 + A2.
- IA1 (INF-A1 + A2) — LANDED: `Infrastructure/Mullin/Infinite/{Prefix,CutInv,CutVertex}.lean` (1217 lines): prefix stability,
  `isCriticalAt_iff` ((3.1) = simultaneous running minimum), `CutInv`/`cutInv_append`, **Lemma 3.2** arrow form `lemma_3_2_arrow`,
  `arr_ends`. Appendix-D clause `alp_old` needed `1 ≤ j` (j = 0 false via the junk value `tris[0]!`; harmless).
- IA2 (INF-A3 + A6) — LANDED: `Internal/Thm15/Hit.lean` (`ae_hit`, `ae_xVertex_isSome`: Lemma 3.4 + second Borel–Cantelli;
  the liminf half of (2.27)) and `Infinite/CutPaths.lean` (845 lines; `reachable_cut`, `xVertex_neg_eq_uVert`, `exists_admissible`).
- IA3 (INF-A7 part 1) — LANDED: `Infrastructure/Walk/StoppedMeasurable.lean`, `Internal/Thm15/Measurable.lean` (348 lines):
  `measurable_stopped`, `m1`, `busemannFn`, **`measurable_busemannFn`**, `exists_good_of_infinite`.
- PR4 — LANDED: `Procedure/{Contour,EncodingWalk}.lean` (`contour_ofWalk_append` = stable name for INF-A4, `mullinMap_encodingWalk`),
  `Internal/Prop27/Assembly.lean`. **prop_2_7 SEALED** (provider `Internal/Anchors/Prop_2_7.lean`); full gate passes (EXTERNALS OK,
  3 sealed theorems). Combinatorial core for Prop 2.7: ≈15.8k lines (design estimate 24k), all Sonnet. Audit
  `review/audits/AU-P3-prop-2-7.md`: **STATUS: PROVED** (EXCESS 0; conj 2 over arbitrary `D : Type`).
- IA4 (INF-A5 + A7 part 2) — LANDED: `Internal/Thm15/Core.lean` (383 lines): `lemma_3_2` (path form), `exists_isBusemann`,
  `isBusemann_unique` (unconditional), conditional `sdp_stage_eq_of_mono`, `isBusemann_busemannFn_of_mono` (hyps `hmono` =
  `arr_prefix_mono` and `hrestr` = later-stage arrows between old vertices are stage-n arrows, at critical n) → IA5.
- IA5 (INF-A4) — LANDED: `Infinite/{Monotone,MonotoneCritical}.lean` (511 lines): `orientation_prefix_mono`, `tailM/headM_prefix_stable`,
  `arr_prefix_mono`, `arr_restrict_critical` (discharge both hypotheses of the Core helpers). Window inclusion E_{c,d} ⊆ E_{0,d}
  not done (no frozen window-orientation definition; Tier B / §4).
- LM1 **lemma_2_10 SEALED** (provider `Internal/Anchors/Lemma_2_10.lean` + `Internal/Lemma210/{Marks,Measure}.lean`, 402 lines;
  imports the sealed prop_2_7). Audit `review/audits/AU-P4-lemma-2-10.md`: **STATUS: PROVED**.
- TH15 **thm_1_5 SEALED** (provider `Internal/Anchors/Thm_1_5.lean` + `Internal/Thm15/{Hit,Measurable,Core,Busemann}.lean` on
  `Infrastructure/Mullin/Infinite/*`; Tier A ≈ 3.9k lines). Full gate passes: EXTERNALS OK (5 sealed theorems). Audit
  `review/audits/AU-P5-thm-1-5.md`: **STATUS: PROVED**.
- BZ1 **lemma_2_18, lemma_2_18_restricted SEALED** (providers + `Internal/Lemma218/{Basic,Tau,Core,Finite}.lean`, 832 lines; walk-only
  proof: E_{ℓ,r} = disjoint union of cylinders of first-passage walks ++ [n1]; C_{ℓ,r} ≤ 4^{ℓ+1}; Lemma 2.8 not needed by the frozen
  statements). Full gate passes: EXTERNALS OK (7 sealed theorems). Audit `review/audits/AU-P6-lemma-2-18.md`: **both PROVED**.
- D4 Tier B design — DONE (`review/plans/TOPO-design.md`, AUTO-19): ~11.8k lines. W1 track TH1 → TP4 → TH2 → TH3 → TH4 seals
  Thm 1.7 (3), (4) without topology (~4.8k); W2 track TP1 (Jordan) → TP2 (2.11) → TP3 (2.12) → TP5 (S) → TP6a/b (2.13).
- D5 §7 design — DONE (`review/plans/SEC7-design.md`, AUTO-20): Prop 7.2 ≈ 4.5k (topology-free), Prop 7.1 ≈ 4.7k ((b) needs Lemma 2.13),
  exports ≈ 1.5k; packets MT1–MT4, P72a/b, P71a–d.
- T17A **thm_1_7_4 SEALED** (`Internal/Thm17/{PathBound,LChain,GeomTail}.lean`, 334 lines; arrow x_k → x_{k−1} from `arrow_xVertex_neg`);
  `walkLaw_rMinCount` (≤ (3/4)^m), conditional `exp_tail_of_pathBound` for Thm 1.7 (3). Full gate: EXTERNALS OK (8 sealed). Audit
  AU-P7 pending. Note for TH3: `rMinCount` is `ncard` (0 on infinite sets) — derive a.s. finiteness of `rMinTimes`.
- M7A (§7 MT1 + MT2 + P72a) — LANDED: `Infrastructure/Mated/{Stretch,Window,LevelSet}.lean`, `Internal/Prop72/{LevelCore,Steps13}.lean`
  (1264 lines): window lemmas, integer and Brownian level-set lemmas, steps (1)–(3) of Prop 7.2 (in the open meandric system;
  composed with MT3 adequacy in P72b).
- M7B (MT3) — LANDED: `Infrastructure/Mated/Adequacy{Stack,Tri,Inv,Step,Main,}.lean` (1362 lines): (7.4)–(7.6) for `ofWalk xs`
  (`adqDset_ofWalk`), `matedVertex_nonempty_hom_iff`, `sdpE_matedVertex_eq_open` (need `hi ≤ |xs|`; false beyond the walk, lemma
  `matedVertex_hom_iff_fails_beyond`).
- M7C **prop_7_2 SEALED** (`Internal/Prop72/{Step4,Assembly}.lean` + provider; `compEvent_of_goodEvent` with constant c³; coupling from
  `exists_kmt_coupling`, good event from the sealed `lemma_7_3`). Full gate: EXTERNALS OK (9 sealed). Audit pending (batched).
- T17B **thm_1_7_3 SEALED**: `Infrastructure/Mullin/Orientation/{Step,TimePairs,Endpoints,Window}.lean` (2084 lines: `mem_orientation_snoc`,
  dictionary `tpairSet_eq`, `tpair_*`, `window_tpairSet` (AUTO-4), **Lemma 2.21** `lemma_2_21`, `tpair_tail/head`), `Internal/Thm17/RChain.lean`
  (`exists_path_x0_x1`, `ae_busemann_right_increment`) + provider. Full gate: EXTERNALS OK (10 sealed). (`RChain` uses `import all` of
  `Thm17.GeomTail` for non-exposed defs.)
- AU-P7 batch audit (`review/audits/AU-P7-batch.md`): thm_1_7_3, thm_1_7_4, prop_7_2 **all PROVED** (EXCESS 0; hypotheses inhabited by
  the thm_1_5 measurable Busemann function).
- M7D (P71b + P71d) — LANDED: `Internal/Prop71/{Tail,Vertex,Level,TriVerts,ResultA,Degree}.lean` (1326 lines): `u_eq_level`,
  `triVerts_red_iff`, `triDeg_le_two_visits`, Result A (`result_A`, `result_A_path`), `visits_tail`, `maxTriDeg_tail`, `tail_constants`.
- M7E (P71a) — LANDED: `Orientation/DualArrow.lean` (`tpair_iff_dualArrow`, corrected: design's iff false both ways), `Internal/Prop71/
  Arrow.lean` (`uOf_adj`, **Prop 7.1 (a)** `sdpE_u_le`). Remaining for prop_7_1: P71c chain bound (needs Lemma 2.13) + assembly.
- TP12 (TP1 + TP2) — LANDED: `Orientation/{Cycle,TreeCut,Potential,Fan,Jordan,NoCwCycle}.lean` (1190 lines): combinatorial Jordan lemma
  (`jordan_disjoint`, `jordan_cover`, parity potential on the dual tree, no Euler/genus), **Lemma 2.11** `no_cw_cycle`,
  `isCW_of_left_face_ext`; generic over `MData` (reusable for the Lemma 2.19 cut maps).
- TP35 (TP3 + TP5) — LANDED: `Orientation/{Characterize,Interface}.lean` (701 lines): **Lemma 2.12** (`orient_isOrientationL212`,
  `orient_unique`), interface lemma (S) `interface_tail`, `interface_tail_upper` (checked on 222 626 darts first).
- TP6a (Lemma 2.13 apex) — Sonnet spike only, no Lean (`review/plans/TP6a-spike.md`): design §3.4's cycle Γ is not simple (≈45%), inside case
  fails for purple starts (needs the (2.17) closure → TP6b), new crossing-case claim (Z) validated. **Fable fallback TP6a-F** (AUTO-19 (v))
  launched on the yellow-start apex form.
- TP6a-F (Fable) — LANDED: `Orientation/{Increasing,IncreasingPath,IncreasingCut}.lean` (1115 lines): **Lemma 2.13** yellow-start apex form
  `lemma_2_13_apex_yellow`, general start-time form `lemma_2_13_of_startTime` (cut times and purple times), claim (Z)
  `lemma_2_13_open_of_startTime`, cut-time form `lemma_2_13_cut_of_startTime`, `geodesic_tpair_chain`. Walk-level proof (non-crossing of
  vertex-visit partitions), no planar topology. Layering note: imports `Internal/Prop71/Level` and `Internal/Thm15/Core` (non-provider
  helpers, AUTO-21 (iii)); revisit at M12. TP6b now = dictionaries only (purple starts ↔ `RecordLowR` times; `upperVertices` → `TimeTarget`).
- M7F **prop_7_1 SEALED** (`Internal/Prop71/Chain.lean`: `geodesic_time_chain`, `sdpE_first_last_le`; provider with c = C of
  `tail_constants`). Full gate: EXTERNALS OK (11 sealed). Audit pending.
- D7 Lemma 2.19 design — DONE (`review/plans/L219-design.md`, AUTO-22): 19 packets LG1–LG19 ≈28k lines; critical path LG1→LG3→LG4→LG12→LG13→
  LG14→LG16→LG17→LG19 (~13.6k).
- LG12 (LG1 + LG2) — LANDED: `Infrastructure/Mullin/Geodesic/{Restrict,Classes}.lean` (905 lines): restriction layer (`sigOn`, `restrict`,
  `restrict_closed`, `phi_restrict_freach`, bridges to the frozen `firstIn/sigOn/sigInvOn`), `DirPath`, `IsPath12`, `IsGeo12`, `ccwArc`,
  `IsLeftClass`, `IsRightClass` (non-vacuity on four explicit maps; design's `isRightClass_replicate` false for r > 0; counting identity
  behind Φ checked on 12 256 walks). Audit `review/audits/AU-LG2-classes.md`: **all predicates FAITHFUL** (713 class members on walks ≤ 6
  agree with an independent implementation; BFS on the frozen quiver = shortest `IsPath12`).
- LG36 (LG3 + LG6) — LANDED: `Geodesic/{Transfer,Orient}.lean` (`FReach` API, TR `isCW_transfer`, `restrict_orient_left/right` — the right form
  needs `hbaS`: S-darts on `ba(m)` edges are on P edges; false otherwise), `Internal/Lemma219/Dist.lean` (`dist_eq_some_iff`, layers,
  `geodesicArrows`, `isGeo12_iff_dist` under the vertex correspondence `SameVtx ↔ tailM equal` — still to prove, LG7/LG12).
- LG4 — LANDED: `Geodesic/{Lens,LensR}.lean` (1574 lines): Jordan for `ba ∪ P` by lens cycles: `left_of_P_not_R` (corrected hypothesis
  `PSimple`: design's distinct-tails form false, 744/749 counterexamples, smallest `WEW`; `pSimple_of_isGeo12`), `right_of_P_in_R_all`,
  (H1) `hext_left/right`, `freach_P_all`. Design's Z2-cycle decomposition not needed (induction along P + parity potential).
- LG7 — LANDED: `Internal/Lemma219/{Flood,Sets,Vertex}.lean` (1173 lines): `floodFaces_iff` (needs `WF`), `DL`/`DR` cover/inter/α-closure,
  `geodesicCutMaps_eq` (bridge to `restrict`), vertex correspondence `sameVtx_iff_tailM`, unconditional `isGeo12_iff_dist'`. Open for LG8/LG12:
  P has no half edges (adequacy), `vertex_corr_left/right` for the cut maps, `sep_lr`.
- LG8 — LANDED: `Internal/Lemma219/{Arc,ArcLens,ArcSector}.lean` (1917 lines): literal leftmost arc adequacy (A3):
  `leftmostGeodesic_some`, `_isGeo` (IsGeo12), `_mem` (P ⊆ G, no half edges), `_sector` (greedy + LM sector property), `_en`; lens-of-two-
  geodesics + Jordan. Checked on all 3 436 A-walks ≤ 7.
- LG12 — LANDED: `Internal/Lemma219/{Sector,Sep}.lean` (1315 lines): `vertex_corr_left/right`, **SEP-LR** `sep_lr`, sector structure
  `sig_glue` (Appendix A form false at the two corners x¹, x² — counterexample `[n1, n2]`; corrected with the two corner cases). CM may start.
- CM (partial) — LANDED `Section4/{CutLocalityCore,CutLocality}.lean` (426 lines): the shortcut argument (`cutLocality_left_reach`,
  `cutLocality_right_reach`, reachability within distance k is the same in m and in the cut-map arrow sets). `cut_locality` itself confirmed
  on all A-walks ≤ 8 but open: needs (1) `cut_isMullin` (LG13/LG14), (2) `cut_orient` (LG15), (3) a boundary-vertex lemma `xStage w (−i)`,
  `xStage w j` ↔ vertices of `ba` / the ccw arc (~1k, independent) → packet BV.
- LG5 — LANDED: `Generic/EulerConn.lean`, `Geodesic/EulerAdd.lean` (980 lines): `orbCount_sig_add_phi_le` (χ ≤ 2 with half edges, DLQG1),
  generic `euler_add`, `isMullin_euler_of_add` under the package `CutSplit` (non-vacuity `cutSplit_of_tree`; all fields checked on 8 746
  A-walks ≤ 8). Open for LG14: `CutSplit` for the real cut maps (face fields `fdich`, `remL`, `remR` need the R̂(I) argument), `RConn` of the pieces.
- BV — LANDED: `Section4/StageBoundary.lean` (696 lines): `xStage w (−i) = headM (ba[i−1])` (pairwise distinct), `xStage w j =
  tailM (lowerRight.reverse[j−1])`, for every walk (87 380 walks checked); CM obstruction (3) resolved.
- LG13 — LANDED: `Internal/Lemma219/Lemma216{Geom,Path,Count,Card,Conn,Tree,}.lean` (1712 lines): **Lemma 2.16** `lemma_2_16_left/right`
  (T^L, T^R spanning trees of the cut maps), `rConn_leftGeodesicMap/rightGeodesicMap`, `vertex_add_gen` (V + (n+1) = V_L + V_R under SEP-LR).
- LG9 — LANDED: `Geodesic/{GlueArcs,Glue}.lean` (1227 lines): `embR`, `glueSig`, `glue` (design verbatim, no fix needed; all 14 IsMullin
  conjuncts of the glue checked on 407 rectangle pairs), `glue_laws`, `glue_permOn_sig_of_classes`, `GlueGood`, per-dart equations `glueSig_*`.
- LG14 — LANDED: `Internal/Lemma219/CutMullin{Cut,Weak,Split,Sector,Pack,Gen,}.lean` (1438 lines): **`cut_isMullin`** (both geodesic cut maps
  are intrinsic Mullin, all 14 conjuncts), `IsCut.cutSplit` (CutSplit for any connected geodesic cut; single-orbit fields by the Euler bound),
  `restrict_boundary`, `sigOn_alp_qd_right`.
- LG1516 — LANDED: `Internal/Lemma219/{CutOrient,CutClasses}.lean` (823 lines): **`cut_orient` = conjunct 1 of lemma_2_19**,
  **`cut_size_add`** ((2.25)), `cut_right_isGeo12`, `cut_left_path_ge`. Open: `cut_mem_classes` — needs (1) a general lemma that the
  encoding walk of a Mullin map with vidx = |ba|, ē = none is in A_{|ba|, #halves} (~400–700), (2) transport of IsGeo12/ccwArc along
  isomorphisms (~200), (3) restSeg(m^L) = α̂P reversed and uniqueness of m^L's geodesic.
- LG10 — LANDED: `Geodesic/{GlueMullinArcs,GlueMullinVert,GlueMullinFace,GlueTree,GlueMullin}.lean` (2281 lines): **`glue_isMullin`** (the glue of
  an M^L and an M^R map is intrinsic Mullin; Euler by lower bounds + χ ≤ 2), `glue_counts`, `glue_baSeg`, `glue_restSeg`, `claim_A/B`,
  `noHalf_of_leftClass`.
- CM2 — LANDED: `Section4/{CutLocalityFinalGen,CutLocalityFinalLeft,CutLocalityFinalRight,StageBridge}.lean` (640 lines): **`cut_locality_left`**
  (unconditional), `cut_locality_of_halves_order` (right side under `hord : mR.halves = m.halves`, checked on 7 698 walks), `geoLen_iff_fdist`,
  `stageBlockL_eq_enc`, `stageBlockR_eq_enc_of_halves`. Open: `hord` (= restSeg(m^R) = restSeg(m), face geometry like CutClasses2).
- LG16b — LANDED: `Generic/{EncodingCounts,TransportGeo}.lean`, `Internal/Lemma219/CutClasses2{,b,c,d}.lean` (1473 lines): **`cut_mem_classes`**,
  `isA_encodingWalk` (boundary counts of any Mullin encoding walk), transport of geodesics along isomorphisms, `cut_left_geom`
  (ccwArc m^L = P, unique geodesic), `IsCut.sigOn_left_qd`.
- LG17 — LANDED: `Internal/Lemma219/{PhiInjGen,PhiInj}.lean` (627 lines): **`iso_of_cut_iso`**, **`phi_injective`** (injectivity of Φ;
  piecewise isomorphism, P identified as ccwArc m^L = ba m^R), `real_cut_all`.
- LG11 — LANDED: `Internal/Lemma219/RightHalves.lean`, `Internal/Section4/CutLocalityAll.lean`, `Geodesic/GlueCounts.lean` (444 lines):
  **`halves_rightGeodesicMap`** (= `hord`, every `w ∈ A`, via `IsCut.restSeg_right`: restSeg(m^R) = restSeg(m)), **`cut_locality_right`**, **`cut_locality`**
  (both sides, unconditional), **`glue_encodingWalk`** (IsA ℓ r of the glue, |g| + s = |a| + |b|). Not done: orientation of the glue restricted to L/R
  (route B = IsCut of the glue along Pd, which is LG18 step 1).
- STG — LANDED: `Internal/Section4/StageCI.lean` (131 lines): `Lemma219CI` (= the 2nd conjunct of the frozen lemma_2_19, ∀ ℓ r s),
  **`stageCondIndep_of_CI`**, **`thm_1_7_1_of_CI`** (frozen thm_1_7_1 verbatim modulo CI; route: pushforward of μ[|GeoLen d] under (encL, encR) = product
  on singletons, `Measure.ext_of_singleton`, `prod_prod`). Closing step once lemma_2_19 seals: `stageCondIndep_of_CI fun ℓ r s => (lemma_2_19 ℓ r s).2`.
- LG19 (part) — LANDED: `Internal/Lemma219/{AssemblyRect,AssemblyBoltz}.lean` (358 lines): generic `rect_identity`, `rect_cond_factor`,
  `cond_boltz_eq`, `boltzMass_ne_top`, `weight_split`, **`condIndep_trivial`** (s = 0: encL constant = point), **`condIndep_of_rectangle_of_surj`**
  (s ≥ 1, surjectivity as explicit hypothesis). Provider draft kept in the scratchpad (LG19_Provider_keep.lean); closes once `phi_surjective` lands.
- L52 — LANDED: `Internal/Section5/{RecursionLaws,Recursion}.lean` (511 lines): **`lemma_5_2_of_CI`** (`Rec513 fpm gpm`, only hypothesis CI;
  via `prob_inter_shiftN`, the four `lemma_5_1` cases, `identDistrib_incr_busemannFn_left/right`), CI-free `hasSum_fpm/gpm`, `fpm/gpm_nonneg`,
  `fpm_eq_zero_of_one_lt` (AnalyticData fields f_sum, g_sum, f/g_nonneg, f_supp).
- LG18 (step 1) — LANDED: `Geodesic/{GlueCutFace,GlueCutSig,GlueCutMullin}.lean`, `Internal/Lemma219/PhiSurjCut.lean` (1814 lines): **`glue_isCut`**
  (the glue is an `IsCut` along `Pg = (ccwArc mL).map inl`, `SL = inl mL.dom`, `SR = embR mR.dom`), **`glue_cut_left/right`** (unmarked isos of the
  generic cut maps of the glue with mL, mR; both Mullin), generic `Transport.isMullin`, `glue_P_orient`, `glue_isPath12`, `glue_pSimple`.
  Open: step 2 (literal leftmost geodesic of the glue walk = image of Pg), step 3 (transport of IsCut along iso; cut_glue), step 4 (phi_surjective).
- FM — LANDED: `Internal/Section5/{FiniteMeanProb,FiniteMeanGeo,FiniteMean}.lean` (510 lines): **`fpm_gpm_mean_of_CI`** (Lemma 5.3; truncated
  SLLN `summable_abs_mul_of_partial_sums_nonpos/nonneg`, special times = excursions `[n1]`/`[n2]` via `ae_frequently_exc_singleton`, sign at the critical stage).
- LG18c — LANDED: `Geodesic/CutTransport.lean`, `Internal/Lemma219/{PhiSurjCut2,PhiSurjAssembly}.lean` (521 lines): transport of `fc`, `RFaces`,
  `leftDartSet`/`rightDartSet`, `sigOn` along `Transport`; `IsCut.map`, `injCutL/R_unmarkedIso`; **`cut_glue_of_leftmost`**, **`phi_surjective_of_leftmost`**
  (only hypothesis: LG18b's `glue_leftmostGeodesic`, quantified over class pairs).
- T18 + F8 — LANDED: `Internal/Thm18/{Assembly,Thm16}.lean` (277 lines): **`analyticData_of_CI`** (non-vacuity of `AnalyticData` for the real
  fpm, gpm), `tails_of_pmf`, `thm_1_8_busemannFn_of_CI`, **`thm_1_8_of_CI`**, **`thm_1_6_of_CI`** (frozen statements verbatim modulo CI).
  Providers once lemma_2_19 seals: `thm_1_8_of_CI CI X hX hB`, `thm_1_6_of_CI CI X hX hB` with `CI := fun ℓ r s => (lemma_2_19 ℓ r s).2`.
- LG18b — LANDED: `Geodesic/GlueGeoSeg.lean`, `Internal/Lemma219/{PhiSurjGeo,PhiSurjGeoArc,PhiSurjGeoFirst,PhiSurjGeoLM}.lean` (1308 lines):
  `glue_path_bound`, `glue_isGeo12`, `glue_geo_mem` (geodesics of the glue lie in Pg ∪ SR), `leftmostGeodesic_of_arc` (converse of `leftmostGeodesic_en`),
  **`glue_leftmostGeodesic`**. `Internal/Lemma219/PhiSurj.lean`: **`cut_glue`**, **`phi_surjective`** (unconditional).
- **lemma_2_19 SEALED** (provider `Internal/Anchors/Lemma_2_19.lean`: `cut_orient`, `condIndep_trivial`, `condIndep_of_rectangle`).
- **thm_1_7_1, thm_1_8, thm_1_6 SEALED** (`Internal/Section4/StageCISealed.lean`: `lemma219CI` from the sealed lemma_2_19; providers
  `thm_1_7_1_of_CI`, `thm_1_8_of_CI`, `thm_1_6_of_CI` applied to it). AU-P9 (`review/audits/AU-P9-batch.md`): lemma_2_19, thm_1_7_1 **both PROVED** (F1 cosmetic: provider docstring
  template says "Quarantined while DRAFT_SORRY", as in all sealed providers). AU-P10 (`review/audits/AU-P10-batch.md`): thm_1_8, thm_1_6 **both PROVED**.
  16 of 21 theorem anchors sealed and audited; open: thm_6_1, thm_6_2, thm_6_4, thm_1_10, thm_1_12.
- S6-A — LANDED: `Internal/Section6/{Cut,Classes,ClassesSdp,CutProb}.lean` (518 lines): `sdp_class_invariant`, `cut_iff_srm` (k ≥ 1),
  `ncard_le_of_classInvariant` (|A| ≤ (k+1)²|A∩B|), **`E_k_le_strong`** (constant (k+1)², sharper than the design), `E_k_le`, **`sdp_event_le`**,
  `walkLaw_srm_ge'` (P[k∈S] ≥ 1/(k+2), from Prop35 `one_le_walkLaw_sufLE`).
- S6-B — LANDED: `Internal/Section6/{Busemann69,Submap}.lean` (205 lines): **`sec6_eq69_ae`**, `sdpE_prefix_u_le_sdpEnds_drop`,
  `walkLaw_map_prefixList_drop`.
- D9 Thms 1.10/1.12 design — DONE (`review/plans/T110-design.md`): no defect; AUTO-25 (outer-measure reading of Thm 1.12, three §7.3
  source-gap repairs), AUTO-26 (`_of_scales` helpers with `Thm61Stmt`/`Thm64Stmt`; shared-lemma owners); packets T1–T11 ≈ 9.75k lines
  (briefs T12, T3, T45, T67, T8, T9, T10, T11).
- S6-C — LANDED: `Infrastructure/LimitTheory/Absorb.lean`, `Internal/Section6/{TailHoeffding,TailIncr,TailFixed,TailPrefix}.lean` (585 lines):
  `absorb_poly`, `walkLaw_L_le_neg` (6.11), `sec6_max_partial_sum` (6.12), `sec6_fixed_k` (6.14), **`sec6_tail_prefix`** (n ≥ 1; c n⁵ e^{-c'C̃^{3/4}}).
- T12 — LANDED: `Internal/Prop71/USurj.lean` (**`exists_u_eq`**, **`sdpE_u_zero_one`**), `Infrastructure/Mated/Analytic.lean` (`union_windows_upper`,
  `block_lower`, `cond_bound`, `exp_neg_logpow_isBigO`, `chain_up/low_arith`), `Internal/Thm110/Scales.lean` (`Thm61Stmt`, `Thm64Stmt` = the frozen
  types (probe: `type_of%` rfl), `scaleUp_of_thm_6_1`, `scaleLow_of_thm_6_4`) — 630 lines.
- T3 — LANDED: `Internal/Thm110/Bridge.lean` (131 lines): `walkLaw_map_prefix`, `real_ofFn_event`, `sdp_G_le`, `sdp_IMS_le`.
- S6-DE — LANDED: `Infrastructure/Walk/{QuadrantCountShuffle,QuadrantCount}.lean` (Dyck shuffles, `excursion_count_lower`: 16^n ≤ 216 n⁵ #E_n),
  `Internal/Section6/{UstReduction,UstTail}.lean` (`ust_count_lower`, `ust_reduction`, `ust_tail_poly`), providers `Internal/Anchors/Thm_6_{1,2}.lean`.
  **thm_6_1, thm_6_2 SEALED** (18 of 21). AU-P11 (`review/audits/AU-P11-batch.md`): **both PROVED**.
- T45 — LANDED: `Internal/Thm112/{Countable,Transfer}.lean` (513 lines): `TIdx`, `TPath`, `infT`, `CRTVQ`, `crtUp`, `crtLow`, measurability,
  `sdpE_crt_eq_crtQ`; `FwdPair`, `BMPairOn`, `fwdPair_of_twoSided`, `FwdPair.on/shift`, **`map_pair_eq`**, **`measure_pair_eq`** (law transfer, outer measure),
  satisfiability `exists_fwdPair`, `exists_bmPairOn`.
- S6-G — LANDED: `Orientation/UpperConverse.lean`, `Internal/Section6/Range.lean` (349 lines): `timeTarget_iff_mem_upperVertices`,
  `mem_upperVertices_take_of_visit` (case A), `mem_upperVertices_take_of_blackPair` (case B), `mem_lowerVertices_iff_exists_xStage` (equality);
  checked on all 87 380 walks of length ≤ 8.
- T67 — LANDED: `Internal/Thm112/{Shift,Coupling}.lean` (694 lines): `sdpE_crt_shift(_nnreal)`, `FwdPair.indep_past_shift`, **`fwdPair_block_prob`**,
  `exists_crt_coupling_up/low`, **`crtUp_prob_le`**, **`crtLow_prob_le`** (constants uniform over Ω; `0 < δ` needed).
- S6-F — LANDED: `Internal/Section6/{ExitDart,Core}.lean` (809 lines): `core_list`, `exit_cases`, `sdp_drop_le_of_window`, `shift_good`,
  **`sec6_64_key`**, **`sec6_64_key_lower`** (deterministic Thm 6.4 (1) inequality, critical time chosen inside; 3104 numeric checks, 0 violations).
- T8 — LANDED: `Internal/Thm112/{AssemblyBase,AssemblyUpper,AssemblyLower,Assembly}.lean` (640 lines): **`thm_1_12_of_scales`** (frozen thm_1_12
  verbatim modulo Thm61Stmt, Thm64Stmt; probe: `type_of% @thm_1_12 := @thm_1_12_of_scales h61 h64` elaborates). Provider once thm_6_4 seals:
  `thm_1_12_of_scales thm_6_1 thm_6_4 P L R hB p hp`.
- S6-H — LANDED: `Infrastructure/Walk/{RunningMin,RunningMinWalk}.lean` (815 lines): maximal Hoeffding `walkLaw_exists_coordSum_ge`, gambler's-ruin
  lower bound, **`exists_arcs_le`** (all four arcs ≤ a√n w.p. ≥ 1−δ), **`exists_neg_walkMinL_ge`** (σ_0 ≥ a√n w.p. ≥ 1−ε, n ≥ a⁻⁴).
- T9 — LANDED: `Infrastructure/Walk/DyckSign.lean`, `Infrastructure/Mated/Dyck.lean` (752 lines): `IsDyckSign`, `dyckSignEquiv`, `card_dyckSign`,
  `catalan_ge`, `exists_arc_of_dyck`, **`arcOfDyck_bijective`**, `card_arcDiagram`.
- T10 — LANDED: `Internal/Thm110/{SignPi,Sign,SignMeandric,Window}.lean` (760 lines): `signMeasure`, `DyckPair`, `dyckPair_prob_lower`,
  **`uniformMeandricSystem_eq`**, `sdpE_meandric_eq_open`, `exists/forall_point_iff`, `measure_blocks`, `measure_window_up/low`, `measure_windows_low`.
- S6-I2 — LANDED: `Infrastructure/LimitTheory/{LevyRegular,LevyRegularStable,LevyRegularJ1}.lean`, `Internal/Section6/Lower.lean` (782 lines):
  `germ_prob_one` (germ 0–1 law), `levy_exists_neg_rational` (0 regular for (−∞,0)), `isOpen_exists_lt` (J1-open dip set), **`sec6_walk_lower_bound`**
  (∀ η ∃ ε m₀, P[∀ j ≤ m, −X(−j) < ε m^{2/3}] ≤ η). Uses `import all DirectedDistances.Probability.SkorokhodJ1WholeLineLocal` (as HeavyTail/Decomposition).
- T11 — LANDED: `Internal/Thm110/{AssemblyWindow,AssemblyBase,AssemblyUpper,AssemblyLower,Assembly}.lean` (734 lines): `ims_window_up/low`,
  **`thm_1_10_of_scales`** (frozen thm_1_10 verbatim modulo Thm61Stmt, Thm64Stmt; `type_of%` probe ok). Provider once thm_6_4 seals:
  `thm_1_10_of_scales thm_6_1 thm_6_4 p hp`.
- S6-I1 — LANDED: `Infrastructure/LimitTheory/{HeavyMaxL2,HeavyMaxTrunc,HeavyMax}.lean`, `Internal/Section6/Tight.lean` (967 lines): `kolmogorov_max`,
  `heavy_max_bound`, `heavy_max_exists` (generic 3/2-tail maximal inequality), **`busemann_tight`**, **`busemann_tight_shift`**.
- S6-J — LANDED: `Internal/Section6/Thm64.lean` (322 lines): `sec6_64_lower_far`, `sec6_64_upper_near`, `sec6_thm_6_4`; provider `Internal/Anchors/Thm_6_4.lean`.
- **thm_6_4, thm_1_10, thm_1_12 SEALED** (providers `thm_1_10_of_scales thm_6_1 thm_6_4`, `thm_1_12_of_scales thm_6_1 thm_6_4`).
  **ALL 21 THEOREM ANCHORS SEALED**, standard axioms only. AU-P12 (thm_6_4), AU-P13 (thm_1_10, thm_1_12): **all PROVED** —
  all 21 anchors audited PROVED.
- M12: layering fixed (11 modules that depended on Internal moved from `Infrastructure/` to `Internal/` with paths kept: `Internal/Mullin/{Geodesic,
  Infinite,Orientation}/…`, `Internal/Walk/RunningMin*`); dead-module check: all 571 modules are in the import closure of some anchor; full gate
  `tools/check.sh` PASSED (EXTERNALS OK, 21 sealed theorems); `RESULTS.md` (check_results OK), `README.md`. Fresh-clone build of `2b289ca` (packages hard-linked, all 571 project modules
  compiled from scratch): `Build completed successfully (19551 jobs)`, 2m17s wall / 25m CPU; `tools/check.sh` in the clone: ALL CHECKS PASSED, EXTERNALS OK
  (21 sealed theorems); `check_results.py`: RESULTS OK. Final report: `review/FINAL-REPORT.md`. **PROJECT COMPLETE.**
  Queue — §6 worker: S6-DE → S6-G → S6-F → S6-H → S6-I → S6-J; T worker: T3 → T45 → T67 → T8 → T9 → T10 → T11.
- D8 §6 design — DONE (`review/plans/SEC6-design.md`): no defect; 10 packets S6-A…S6-J ≈ 12k lines.
- S4A (TM + SL) — LANDED: `Infinite/{TimeModel,DartSplit}.lean`, `Internal/Section4/{ShiftLeft,PrefixLeft}.lean` (1802 lines): `NewClosed`,
  `sdp_uVtx_drop`, SI-L `busemannFn_shift_left`, PM-L `busemannFn_prefix_left` (exit formula checked on 9848 vertices),
  `ae_eq_busemannFn`, Lemma 5.1 cases `busemannFn_step_n1/n2`.
- S4B — LANDED: `Orientation/{IncreasingDict,IncreasingGeneral}.lean` (732 lines): dictionaries (purple starts = `RecordLowR` times;
  `upperVertices` ⊆ `TimeTarget`), **Lemma 2.13 general form** `lemma_2_13` (any `lowerVertices` start, any `upperVertices` end), cut-time
  forms incl. `x_k` for k ≥ 1; `Internal/Section4/ShiftRight.lean`: **SI-R** `busemannFn_shift_right` (no topology needed). PM-R not done
  (~900-line port of PM-L; plan in handoff) → S4C.
- S4C — LANDED: `Internal/Section4/PrefixRight{Split,Formula,Old,Value,}.lean` (876 lines): **PM-R** `busemannFn_prefix_right` (chain lemma
  `path_split_right`, min formula). All four shift identities SI-L, PM-L, SI-R, PM-R proved.
- S4D (CUT, partial) — LANDED `Internal/Section4/Stages.lean` (324 lines): `tauE`, `kIdx`, `stageTime`, `stageDist`, `Fsig`, `Hset`,
  `ellStage`, `rStage`, `Em`; `Fsig_le`, `Em_meas`, `Em_tendsto`. **`Fsig_antitone` false as stated** on a null set (junk `kIdx = 0` when
  `τ_{m+1} = ⊤`; counterexample `e1 n1 n1 n2^∞` vs `e2 n2 n1 n2^∞`) → junk fix (AUTO-23). Open: excursion additivity (needs a critical-time
  window transfer at weak simultaneous running minima), `Fsig_antitone`, `Fsig_trivial` → S4E.
- S4E — LANDED: `Section4/{Stages (AUTO-23 fix: kIdx keeps its value when τ_{m+1}=⊤), CutTransfer, Additivity, TailAnti, TailFlat, TailPerm,
  Tail}.lean` (1602 lines): critical-time window transfer `sdp_uVtx_drop_apex_srm`, `sdp_cut_transfer`, **excursion additivity (4.26)**
  `fdist_srmTime_eq_sum`, **`Fsig_antitone`**, **`Fsig_trivial`** (Hewitt–Savage on the excursions via DLQG1 `iid_sequence_hs_zero_one`). CUT done.
- S4F (L45) — LANDED: `Section4/{Cylinders,CondExpAlg,CondExpLaw,CondExp}.lean` (837 lines): `lemma_4_5_factor`, (4.17)
  `condExp_stagePref_indicator`, `hfac_of_stageCondIndep`, `block_pattern_indep_of_stageCondIndep`, with two named hypotheses
  `IncrEqStageInc` (→ next §4 packet) and `StageCondIndep` (conditioning on `fdist = d`; → STG from sealed lemma_2_19 + CM).
- S4G — **thm_1_7_2 SEALED** (`Section4/Stationary.lean`, `identDistrib_of_shift_stopped`); `IncrStage.lean` proves `incrEqStageInc`;
  `CutZero.lean`, `CutAll.lean`: `thm_1_7_1_of_stageCondIndep` (only hypothesis `StageCondIndep`). Full gate: EXTERNALS OK (12 sealed).
- AU-P8 (`review/audits/AU-P8-batch.md`): prop_7_1, thm_1_7_2 **both PROVED**. All 12 sealed theorems are now audited.
- AN1 — LANDED: `Internal/Thm18/{GenFun,Expansion,Quadratic}.lean` (1318 lines): `AnalyticData` (Prop package; non-vacuity in T18),
  `F_eq`, `G_eq` (the s=0, t=0 specialisations of (5.14)), `Rgen_taylor`, **Lemma 5.4** `lemma_5_4`, `six_r₃`, `r₃_pos`, branch selection,
  `F_expansion`, `G_expansion` (w_G = conj w_F), `negGen_expansion`.
- AN2 — LANDED: `Internal/Thm18/{Tauberian,Transfer}.lean` (387 lines): characteristic-function expansions of X, Y in the form of DLQG1
  `tauberian_above_one`, one constant `tauConst` for both tails, **`analytic_core`** (means 0, common c, both tails ~ c x^{-3/2}).
  `tails_of_pmf` (walkLaw ↔ pmf bookkeeping) left to T18.
- S5A — LANDED: `Internal/Section5/{StepRelations,Deep}.lean` (704 lines): **Lemma 5.1** `lemma_5_1` (all four cases; e1/e2 via the extra dart
  and Lemma 2.13), `fpm`, `gpm`, `gpm_deep` (= the `g_deep` field of `AnalyticData`).
- D6 §4–§5 design — DONE (`review/plans/SEC45-design.md`, AUTO-21): 17 packets ≈25.4k lines (TM, SL, CUT, L45, CM, STG, SR, P44, T17, L51, L52,
  FM, L55, AN1, AN2, T18, F8); prerequisites TP6a/b (Lemma 2.13) and the Lemma 2.19/2.16 provider (D7 design commissioned).
- 2026-11-26 (author request): **unused Lean code removed.** Exact closure of the 21 anchors computed from the compiled environment
  (`getUsedConstants` over types and values, from all Frozen declarations); 298 unused declaration ranges deleted (3 045 lines) plus 3 `example`s
  and the emptied module `Internal/Section4/CutLocalityAll.lean`; kept despite being off the closure: notation helpers, 16 small `@[simp]`/`@[ext]`
  lemmas (34 lines; simp may use rfl lemmas without a term reference) and 17 declarations the remaining code names (rfl lemmas in `simp only`, one
  instance). Full gate PASSED (EXTERNALS OK, 21 sealed theorems). Now 570 files, 108 865 lines (87 852 non-blank, non-comment).
