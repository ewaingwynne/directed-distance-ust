# AU-P13: audit of sealed anchors `thm_1_10` and `thm_1_12` (Sonnet auditor, fresh)

Skill: `lean-statement-audit`. Hard rules: `briefs/_hard_rules.md`. Seal commit `1117e4a`, baseline `473c0c8`.

## Pin (both)
- Manifest ids `thm.thm_1_10.v1`, `thm.thm_1_12.v1`: kind theorem, state SEALED, author-approved (R4), NOT_SPLIT, source `paper.txt:L571-580` / `L637-650`.
- `python3 -I tools/leanprobe.py abi ...` : thm_1_10 `2dd166e7...fdacea179d4`, thm_1_12 `93e0ff08...c6ad734a`; both equal the manifest `abi_sha256`.
- Recomputed sha256 of all 11 `definition_closure` files (ArcDiagram, MeandricSystem, MeandricPoint, InstQuiverMeandricPoint, InstMeasurableSpaceMeandricSystem, UniformMeandricSystem, SdpE, MatedCRTVertex, InstQuiverMatedCRTVertex, MatedCond, IsTwoSidedPlanarBM): all OK, so the AU-M1-surface-{A,B,C} audits bind. I also re-read each body (see below).
- Frozen-file diffs against `473c0c8` (`git diff 473c0c8 HEAD -- DirectedUST/Frozen/Anchors/Thm_1_{10,12}.lean`): exactly one line each, `by sorry` -> `by exact DirectedUST.Internal.thm_1_{10,12} ...`.

## Reconstruction (from `paper.txt:L556-650` and Defs 1.9, 1.11)
- Thm 1.10: for uniform meandric system MS_n, every p>0: `P[n^{1/3}(log n)^{-5} <= max_{1<=i<=j<=2n} SDP(i,j) <= n^{1/3}(log n)^8] = 1 - O_n(n^{-p})`. Lean: `P[bad] = O(n^{-p})`, bad = complement of (exists a<=b with sdp >= lower) and (forall a<=b, sdp <= upper). Max over i<=j >= L iff exists; max <= U iff forall. Correct; i=j gives sdp 0 and is harmless. Points `Fin (2n)` (0-indexed shift, order preserved). `ENNReal.ofReal` with `sdpE : ℝ≥0∞` (top for unreachable; always reachable for a<=b via segments).
- `MeandricSystem n = ArcDiagram n × ArcDiagram n`, ArcDiagram = fixed-point-free involution with no crossing (a<b<U a<U b): non-crossing perfect matching. Quiver: arrows a->b, a<b: segment (b=a+1), upper arc, lower arc (parallel arrows kept; irrelevant to sdp). `uniformMeandricSystem n = uniformOn univ` with MeasurableSpace = top: uniform law on a finite nonempty type. Matches Defs 1.9.
- Thm 1.12: for every probability space and a two-sided planar BM (L,R), induced map G_{0,n} on vertices 1..n (`MatedCRTVertex .. 0 n`: 0<val<=n), edge i<j iff (1.11) for L and/or R (`matedCond`: max(inf_{[i-1,i]},inf_{[j-1,j]}) <= inf_{[i,j-1]}, matches). `IsTwoSidedPlanarBM`: four one-sided paths are `IsBrownianReal` (law + a.s. continuity) and jointly independent: = independent bi-infinite BMs with L(0)=R(0)=0 (the time-0 value comes from `IsBrownianReal` on `t=0`). Same two-sided event as 1.10.
- AUTO-25 outer-measure reading: `P.real S = (outer measure of S).toReal`. `P^*(bad) = 1 - P_*(good)`, so `P^*(bad) = O(n^{-p})` is equivalent to `1 - P_*(good) = O(n^{-p})`; for any measurable version (or when the event is measurable) it equals the source quantity, and it is at least as strong as the source statement for every measurable modification. NOT weaker than the source. (The statement quantifies over all probability spaces and all versions, which is the source's generality.)
- Scope of constants: `O` is for fixed p (source: "for every p > 0", constant may depend on p), quantifier order `forall p, 0<p -> ... =O[atTop]` matches.

## Five-bin binder tables

### thm_1_10
| # | binder | bin | citation |
|---|---|---|---|
| 1 | `p : ℝ` | SOURCE | "for every p > 0" (L580) |
| 2 | `hp : 0 < p` | SOURCE | same |
SOURCE 2, STANDING 0, TYPING 0, RULED 0, EXCESS 0. (Definitions in the closure are literal, no hypotheses hidden; n is the bound variable of the O.)

### thm_1_12
| # | binder | bin | citation |
|---|---|---|---|
| 1 | `Ω : Type*` | TYPING | probability space carrier |
| 2 | `[MeasurableSpace Ω]` | TYPING | same |
| 3 | `P : Measure Ω` | SOURCE | the underlying probability space of (L,R) |
| 4 | `[IsProbabilityMeasure P]` | SOURCE | same (P is a probability) |
| 5 | `L R : ℝ → Ω → ℝ` | SOURCE | Def 1.11, Z=(L,R) |
| 6 | `hB.brownian` (4 IsBrownianReal: law + continuity) | SOURCE | Def 1.11 "Brownian motions" |
| 7 | `hB.indep` | SOURCE | Def 1.11 "independent" |
| 8 | `p : ℝ` | SOURCE | "for every p>0" (L650) |
| 9 | `hp : 0 < p` | SOURCE | same |
SOURCE 7, STANDING 0, TYPING 2, RULED 0 (AUTO-25 is a reading of `P.real`, not a binder), EXCESS 0.

## Inhabitation / consumption (transient `.lake/probes/AU-P13/X.lean`, deleted)
`cd P && lake env lean .lake/probes/AU-P13/X.lean`: all compiled with no errors:
- `example (p) (hp : 0 < p) : <independently typed Thm 1.10 statement> := DirectedUST.thm_1_10 p hp` OK.
- Unfolded bound at p=5: `∃ C, ∀ᶠ n in atTop, P[bad_n] <= C * n^(-5)` obtained from `(thm_1_10 5 _).bound` OK (non-vacuous: nontrivial event, real decay).
- Thm 1.12 applied at p general and p=3 to `exists_twoSidedPlanarBM` (`Infrastructure/Brownian/Planar.lean`, an explicit planar BM on `PlanarSpace`; its field `exists_twoSidedPlanarBM_continuous` gives continuous paths): `thm_1_12 P L R hB p hp` and `.bound` OK, so the hypotheses are satisfiable and the theorem is usable.
- `example : Thm110.Thm61Stmt := DirectedUST.thm_6_1` and `Thm64Stmt := thm_6_4` OK (the conditional helpers' hypotheses are discharged by the sealed anchors).

## Seal / axioms
- `lake build DirectedUST.Frozen.Anchors.Thm_1_10 DirectedUST.Frozen.Anchors.Thm_1_12`: Build completed successfully (only style long-line warnings).
- `python3 -I tools/leanprobe.py axioms ... DirectedUST.thm_1_10` -> `[propext, Classical.choice, Quot.sound]`, nonstandard `[]`; same for `DirectedUST.thm_1_12`. Also `#print axioms` on `Internal.thm_1_10`, `Internal.thm_1_12`, `thm_6_1`, `thm_6_4`: standard three only.

## Provider sanity
- `Internal/Anchors/Thm_{1_10,1_12}.lean` are `thm_1_10_of_scales thm_6_1 thm_6_4 ...` / `thm_1_12_of_scales thm_6_1 thm_6_4 P L R hB ...` with the same types as the frozen statements. Hypotheses `Thm61Stmt`/`Thm64Stmt` (`Internal/Thm110/Scales.lean`) are discharged by sealed `thm_6_1`, `thm_6_4` (probe above); both are SEALED in the manifest. All 21 theorem anchors SEALED.
- grep over `Internal/Thm110`, `Internal/Thm112`, `Infrastructure/Mated`, `Infrastructure/Walk/DyckSign.lean`, the two providers for `sorry|admit|native_decide|^axiom|unsafe|opaque|implemented_by|@[extern|maxHeartbeats|set_option`: no hits. Imports of frozen anchors in these trees: only `Prop_7_1`, `Prop_7_2` (SEALED) and `Thm_6_1`, `Thm_6_4` (SEALED); no draft anchor or draft provider.
- The only conditional helpers are `thm_1_10_of_scales`/`thm_1_12_of_scales` (and `ims_window_up/low`, `exists_crt_coupling_up/low`, `ims_upper/lower_prob`, `upper_prob`, `lower_prob`), whose extra premises are exactly `Thm61Stmt`/`Thm64Stmt`, discharged on the provider path; all other source proof steps (Dyck conditioning with exponent p+4, window bounds from the KMT coupling of Props 7.1/7.2, Brownian law transfer, union bounds) are proved. Skimmed `Thm110/Assembly.lean` (conditioning on Dyck pair prob >= ((2n+1)(n+1))^{-2}, bound 36 C n^{-p}) and `Thm112/Assembly.lean` (bad event inside upper-fail union lower-fail event; measure-monotone, no measurability needed, consistent with AUTO-25). Fine.
- Line counts all < 1500 (max 533).

## Findings
None blocking. Notes: (1) MatedCond uses `sInf` of an image, junk for unbounded paths, only on the null set of discontinuous paths; harmless for the outer-measure statement. (2) Frozen files have long-line style warnings only.

## Verdicts
### thm_1_10
DECLARATION_FIDELITY: PASS
BINDERS: SOURCE 2 / STANDING 0 / TYPING 0 / RULED 0 / EXCESS 0
INHABITATION: PASS
SEAL: PASS (proof-body-only)
AXIOMS: PASS (propext, Classical.choice, Quot.sound)
STATUS: PROVED

### thm_1_12
DECLARATION_FIDELITY: PASS (AUTO-25 outer-measure reading, not weaker than source)
BINDERS: SOURCE 7 / STANDING 0 / TYPING 2 / RULED 0 / EXCESS 0
INHABITATION: PASS
SEAL: PASS (proof-body-only)
AXIOMS: PASS (propext, Classical.choice, Quot.sound)
STATUS: PROVED
