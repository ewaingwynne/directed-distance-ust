# AU-P2: audit of sealed anchor `DirectedUST.prop_3_5` (thm.prop_3_5.v1)

Auditor: fresh Sonnet. No files edited except this report; probes in `.lake/probes/AU-P2/` deleted.

## 1. Pin
- Manifest `thm.prop_3_5.v1`: kind theorem, state SEALED, path `DirectedUST/Frozen/Anchors/Prop_3_5.lean`, export `DirectedUST.prop_3_5`,
  source `paper.txt:L2053`, implementation `DirectedUST.Internal.Anchors.Prop_3_5` / `DirectedUST.Internal.prop_3_5`.
- `python3 -I tools/leanprobe.py abi DirectedUST.Frozen.Anchors.Prop_3_5 DirectedUST.prop_3_5` ->
  `abi_sha256 cb78ddbfa7178ea064f6546bc00a85f444fa4bdacb94d2c86c773970b6408935` = manifest value. MATCH.
- Definition bytes: `git log --oneline -- DirectedUST/Frozen/{Walk/Step,Walk/SimultaneousRunningMinTimes,Walk/InstMeasurableSpaceStep,Probability/WalkLaw}.lean`
  each show only `473c0c8` (the M2 freeze); same for `IsSimultaneousRunningMin`, `WalkAt`, `WalkPos`, `PrefixList`, `Step_vec`, `UniformStep`.
  Unchanged since the freeze, so bound to AU-M1-surface-A (D1, D11: `IsSimultaneousRunningMin`/`simultaneousRunningMinTimes` literal, PASS;
  Prop 3.5 exact-type check) and AU-M1-surface-B 3.2 (`walkLaw`, `walkAt`, `prefixList` BODY_MATCH OK). I additionally re-read all bodies (below).

## 2. Source reconstruction (paper.txt:L2030-2060; Def 3.3 and Prop 3.5)
Z = (L,R) the simple random walk on Z^2 from the origin. n in Z+ is a simultaneous running minimum time iff L(n) = min_{0<=j<=n} L(j) and
R(n) = min_{0<=j<=n} R(j). S is the set of these n; time 0 is NOT in S (n in Z+; T_0 := 0 is set separately). Prop 3.5: a.s. #S = infinity
(equivalently all T_k finite). No premises, no constants.

Lean: `theorem prop_3_5 : ∀ᵐ ω ∂walkLaw, (simultaneousRunningMinTimes ω).Infinite`.
- `walkLaw = Measure.infinitePi fun _ => uniformStep` on `ℕ → Step`; `uniformStep = uniformOn univ` on the 4-point type `Step` (e1,e2,n1,n2 with
  `Step.vec` = (1,0),(0,1),(-1,0),(0,-1)) with `⊤` sigma-algebra: the law of the increments of the SRW. OK.
- `walkAt Z n = (walkPos (prefixList Z n)).getLastD (0,0)`, `walkPos` = scanl from (0,0), `prefixList Z n = (range n).map Z`: W(n) = sum of first n
  increments, W(0) = 0. OK (also proved equal to the coordinate sums, `walkAt_eq_sum`).
- `IsSimultaneousRunningMin Z n := 1 ≤ n ∧ ∀ j ≤ n, W(n).1 ≤ W(j).1 ∧ W(n).2 ≤ W(j).2` = (3.2) with n >= 1: time 0 excluded, matching n in Z+.
- `Set.Infinite` of S = #S = infinity. Equivalent to the source's conclusion (all T_k finite iff S infinite).
DECLARATION_FIDELITY: PASS

## 3. Five-bin binder table
The statement has no explicit, implicit or instance binders (`theorem prop_3_5 : ∀ᵐ ω ∂walkLaw, ...`; `∀ᵐ` quantifies the sample point only).
Instances used in the type: `MeasurableSpace (ℕ → Step)` from `instMeasurableSpaceStep` (⊤) via `MeasurableSpace.pi` (TYPING).
| # | binder / input | bin | citation |
|---|---|---|---|
| 1 | sample point ω : ℕ → Step under walkLaw | SOURCE | Prop 3.5 "almost surely", Z the SRW (L2053) |
| 2 | `MeasurableSpace Step` instance (⊤) | TYPING | R4, AU-M1-surface-A D1 |
Counts: SOURCE 1, STANDING 0, TYPING 1, RULED 0, EXCESS 0. No hypothesis, gate, witness or Prop alias. EXCESS = 0. PASS.

## 4. Inhabitation / non-vacuity
Transient probe `.lake/probes/AU-P2/X.lean` (compiled with `lake env lean`, no errors on these lines):
- `example : ∀ᵐ ω ∂walkLaw, {n | 1 ≤ n ∧ ∀ j ≤ n, (walkAt ω n).1 ≤ (walkAt ω j).1 ∧ (walkAt ω n).2 ≤ (walkAt ω j).2}.Infinite := DirectedUST.prop_3_5` OK
  (the independently written type of Def 3.3 is accepted by the anchor term).
- `example : IsProbabilityMeasure walkLaw := inferInstance` OK; `IsProbabilityMeasure uniformStep := inferInstance` OK.
  So `∀ᵐ` is not vacuous (walkLaw ≠ 0).
- Conclusion not trivial/ill-formed: `1 ∉ simultaneousRunningMinTimes (fun _ => Step.e1)` (by `decide +kernel`), `1 ∈` and `2 ∈ ... (fun _ => Step.n1)`,
  `0 ∉ ... (fun _ => Step.n1)`: S is nonempty for some paths, empty-at-1 for others, and excludes 0. (A first draft of a longer probe contained
  `sorry` in a scratch lemma only for the all-n1 path; replaced by the three decidable checks, which pass.)
Verdict: INHABITATION: PASS

## 5. Seal
- `git diff d7c2a47 bb26f4a -- DirectedUST/Frozen/Anchors/Prop_3_5.lean`: the only hunk is `-  by sorry` / `+  by exact DirectedUST.Internal.prop_3_5`.
  The import `import DirectedUST.Internal.Anchors.Prop_3_5` is already present in the d7c2a47 baseline (it is not a seal-added change); prefix/suffix unchanged.
- `lake build DirectedUST.Frozen.Anchors.Prop_3_5` -> `Build completed successfully (6828 jobs)` (only a longLine linter warning on the docstring).
- `python3 -I tools/leanprobe.py axioms DirectedUST.Frozen.Anchors.Prop_3_5 DirectedUST.prop_3_5` ->
  `{"axioms": ["propext", "Classical.choice", "Quot.sound"], "nonstandard": []}`; `#print axioms` in the probe agrees.
SEAL: PASS
AXIOMS: PASS (standard three only, no sorryAx)

## 6. Provider sanity
Files read in full: `Internal/Anchors/Prop_3_5.lean` (30 lines), `Internal/Prop35/{Basic,Ballot,Reversal,Renewal1,Renewal2,Infinite}.lean` (Ballot's statements and
`Reversal` fully; Ballot proof bodies compiled, not re-derived), `Infrastructure/Walk/IIDShift.lean` (123 lines). Total 969 lines, all < 1500.
- grep for `sorry|admit|native_decide|axiom|opaque|unsafe|maxHeartbeats` across these files: no hits.
- Imports: provider imports only Mathlib, frozen Walk/Probability *definition* files and instance files (`Step`, `Step_vec`, `WalkPos`, `PrefixList`, `WalkAt`,
  `IsSimultaneousRunningMin`, `SimultaneousRunningMinTimes`, `InstFintypeStep`, measurable instances, `UniformStep`, `WalkLaw`, probability instances) and each
  other. No draft anchor, no other provider. `Internal.Anchors.Prop_3_5` is imported only by the anchor.
- No hypotheses assumed: `ae_exists_srm`, `ae_exists_srm_ge`, `ae_srm_infinite` are unconditional theorems; the only `def`s are events (`SufLE`, `firstSRM`,
  `zeroOrSRM`), numerics (`pS`, `pT`, `pB`, `UN`, `Q`, `G`, `Gz`, `binSum`) and `shiftN`, `DepsBelow`, `extendPrefix`, `prefixFn`. `DepsBelow m A` is a
  genuine definitional predicate on events (not a source-result package); each use is discharged by a proved lemma (`depsBelow_sufLE`, `depsBelow_srm`,
  `depsBelow_firstSRM`, `depsBelow_zeroOrSRM`), so no non-vacuity lemma is needed.
- Soundness of the argument: `prob_inter_shiftN` (deterministic-time Markov): for A depending on first m coordinates, A and θ_m⁻¹B are independent under
  infinitePi, using `iIndepFun_infinitePi`, `indep_iSup_of_disjoint` on disjoint index sets `Iio m`, `Ici m`, and `measurePreserving_shiftN` (proved via
  `Measure.eq_infinitePi`). Correct; the `DepsBelow ⇒ measurable` bridge is for finite α. Renewal: `srm_eq_iUnion` is the disjoint union over m in [1,n] of
  {T1=m} ∩ θ_m⁻¹{n-m=0 ∨ n-m ∈ S}, justified by `srm_add_iff` (n=m+k ∈ S given m ∈ S iff k ∈ S(θ_m Z), correct by the translation identity of
  `walkAt_shiftN_fst/snd`); so u_n = Σ f_m w(n-m), `pS_renewal`. Inequality `UN_le`: U_N ≤ (Σ_{i<N} f_{i+1})(1+U_N), via `inner_bound`, correct.
  Ballot bound `one_le_walkLaw_sufLE`: P[n ∈ S] ≥ 1/(n+2) (`walkLaw_sufLE`, `Q_zero_lower`, `pair_bound`), consistent with AUTO-5. Divergence of the
  harmonic series then forces F = P[T1<∞] = 1 (`ae_exists_srm`), and shift invariance gives infinitely many by induction (`Infinite.lean`).
  The route is AUTO-16 (renewal at deterministic times), keeping the statement; AUTO-5/AUTO-16 are consistent with the code.
- No smuggling: no dependency on Lemma 3.4, [DW15], or any anchor beyond definitions.
PROVIDER: PASS

## Findings
None blocking. Note only: the anchor's docstring line exceeds 100 characters (longLine linter warning, frozen file; cosmetic, no action).

STATUS: PROVED
