# AU-P10 batch audit: sealed anchors `thm_1_8` and `thm_1_6` (fresh Sonnet auditor)

Seal commit 11543f0; baseline 473c0c8 (DRAFT_SORRY). Skill: lean-statement-audit.

## 1. Pin
- Manifest ids `thm.thm_1_8.v1` (paper.txt:L495-505), `thm.thm_1_6.v1` (L454-462); state SEALED; providers `DirectedUST.Internal.thm_1_8` / `thm_1_6`.
- `python3 -I tools/leanprobe.py abi ...`: thm_1_8 = 7de842db...c134, thm_1_6 = 261d2f26...6ef2: both equal the manifest `abi_sha256`.
- `definition_closure` hashes recomputed (68 files for 1.8, 79 for 1.6): 0 mismatches. `git diff 473c0c8 HEAD -- DirectedUST/Frozen` touches only the 16 anchor files (one proof line each), so IsBusemann, walkLaw, scalingPath, IsStrictStableUpwardLevyLaw, and the definition files are byte-identical to the M1-audited versions (AU-M1-surface-{A,B,C}); bound to those audits.
- (My ad-hoc recomputation of prefix/suffix hashes did not reproduce the manifest values because the splitting convention is the tool's; the baseline diff below covers it.)

## 2. Source reconstruction
Thm 1.8: both X(1)-X(0) and X(0)-X(-1) have mean 0; one c2>0 with P[X(1)-X(0) >= x] = c2 x^{-3/2}+o(x^{-3/2}) and P[X(0)-X(-1) <= -x] = c2 x^{-3/2}+o(x^{-3/2}).
Thm 1.6: k^{-2/3}X(floor(k.)) converges in law (local Skorokhod) to X with X|[0,inf) and X(-.)|[0,inf) iid strictly 3/2-stable mean zero Levy with upward jumps. Rulings: AUTO-8 (all measurable a.s.-Busemann X), AUTO-13 (left-limit reversal, wholeLineGlueZero), R4.
Lean thm_1_8: integrable + integral = 0 for both increments (cast to R); `exists c, 0 < c` before both tails (single constant); tails are `(fun x => walkLaw.real {...} - c*x^(-(3/2))) =o[atTop] (fun x => x^(-(3/2)))` with events `x <= X1-X0` and `X0-X(-1) <= -x`: exact match.
Lean thm_1_6: `exists mu`, `IsStrictStableUpwardLevyLaw (3/2) mu` (prob measure, independent and stationary increments, strict stability, nondegenerate, integrable mean 0, a.s. no negative jump), and `TendstoInDistribution (scalingPath (X w) k) atTop wholeLineGlueZero (fun _ => walkLaw) (mu.prod mu)`: i.e. the glued product law of two iid copies. scalingPath uses k+1 (positive scale; harmless for k to infinity). Exact match (nothing weaker: mean zero, upward jumps, independence of the two halves all present).

## 3. Five-bin table (both anchors have the same three binders)
| # | binder | bin | citation |
|---|---|---|---|
| 1 | `X : (N -> Step) -> Z -> Z` | TYPING | the Busemann function as a random function; AUTO-8 |
| 2 | `hX : Measurable X` | RULED | AUTO-8 (measurable version supplied by Thm 1.5.2) |
| 3 | `hB : forall^m w, IsBusemann w (X w)` | RULED | AUTO-8; IsBusemann = literal Thm 1.5 predicate (AU-M1-surface-B 3.1) |

Counts: SOURCE 0, STANDING 0, TYPING 1, RULED 2, EXCESS 0. No instance or hidden bundle binders (`IsProbabilityMeasure walkLaw` is a frozen instance). No EXCESS.
Order/scope: for thm_1_8 the quantifier `exists c` follows both mean claims and precedes both tails (single c, depends on X only via the statement); for thm_1_6 `exists mu` is uniform in nothing else.

## 4. Inhabitation (transient probe `.lake/probes/AU-P10/P.lean`, compiled with `lake env lean`, no errors; deleted)
- `obtain <X,hX,hB> := thm_1_5.2; exact <X,hX,hB, thm_1_8 X hX hB, thm_1_6 X hX hB>` against the independently typed conjunction: OK. Hypotheses are inhabited by the sealed Thm 1.5.
- Non-vacuity of c: from `thm_1_8` alone (using c>0 and the o-statement with eps = c/2) I derived `forall^f x in atTop, 0 < walkLaw.real {w | x <= X1-X0}`: the tail probability is eventually positive, so c is not forced by a trivially zero probability. Compiled.
- `#print axioms thm_1_8` in the probe: [propext, Classical.choice, Quot.sound].
INHABITATION: PASS (both).

## 5. Seal and axioms
- `git diff 473c0c8 HEAD -- Thm_1_8.lean Thm_1_6.lean`: exactly `-  by sorry` / `+  by exact DirectedUST.Internal.thm_{1_8,1_6} X hX hB`; nothing else.
- `lake build DirectedUST.Frozen.Anchors.Thm_1_8 DirectedUST.Frozen.Anchors.Thm_1_6`: Build completed successfully (only long-line style linter warnings).
- `tools/leanprobe.py axioms`: thm_1_8 and thm_1_6 both `["propext","Classical.choice","Quot.sound"]`, nonstandard [].

## 6. Provider sanity
- Providers `Internal/Anchors/Thm_1_{8,6}.lean` are 1-line assemblies `thm_1_8_of_CI lemma219CI X hX hB` / `thm_1_6_of_CI lemma219CI X hX hB`; `lemma219CI := fun l r s => (lemma_2_19 l r s).2` (StageCISealed, from the sealed Lemma 2.19). The only conditional hypothesis `Lemma219CI` is therefore discharged; `AnalyticData` is built inside `analyticData_of_CI` (Assembly.lean) from Lemmas 5.2, 5.3, 5.5 (`lemma_5_2_of_CI`, `fpm_gpm_mean_of_CI`, `gpm_deep`); not a hypothesis of the provider. Thm 1.6 consumes sealed `thm_1_7_2/3/4`, `thm_1_7_1_of_CI CI`, `thm_1_8_of_CI CI` and `heavyTail_twoSided_fclt_scalingPath_of_increments` with every argument supplied; tauberian_above_one (DLQG1 AppendixA) is applied in Thm18/Tauberian.lean at `Y_tauberian`/`X_tauberian`.
- Transitive import closure of both provider modules (421 DirectedUST modules): the only Frozen.Anchors modules are SEALED (Lemma_2_18, Lemma_2_19, Prop_2_7, Prop_3_5, Thm_1_7_2/3/4); no DRAFT_SORRY anchor imported; no other Internal.Anchors provider besides sealed ones.
- `grep` for `sorry`, `native_decide`, `maxHeartbeats` in Internal/Thm18, Internal/Section5, Section4/{StageCI,StageCISealed,Stationary,ShiftLeft}, Infrastructure/LimitTheory/HeavyTail: no hits. Axiom closure (above) confirms no sorryAx anywhere on the path.

## Verdicts
### DirectedUST.thm_1_8
DECLARATION_FIDELITY: PASS
FIVE_BIN: SOURCE 0 / STANDING 0 / TYPING 1 / RULED 2 / EXCESS 0
INHABITATION: PASS
SEAL: PASS (proof-body-only)
AXIOMS: PASS (propext, Classical.choice, Quot.sound)
STATUS: PROVED

### DirectedUST.thm_1_6
DECLARATION_FIDELITY: PASS
FIVE_BIN: SOURCE 0 / STANDING 0 / TYPING 1 / RULED 2 / EXCESS 0
INHABITATION: PASS
SEAL: PASS (proof-body-only)
AXIOMS: PASS (propext, Classical.choice, Quot.sound)
STATUS: PROVED

## Findings
None blocking. Notes: (i) the 1.6 statement relies on AUTO-13's left-limit convention through DLQG1 `wholeLineGlueZero` (already audited at M1); (ii) `scalingPath` uses scale k+1, which is immaterial for the limit; (iii) the Thm 1.6 provider consumes `thm_1_7_1_of_CI` rather than the sealed `thm_1_7_1` anchor, with the same discharged `Lemma219CI` (fine).
