# AU-P7 batch audit: `thm_1_7_3`, `thm_1_7_4`, `prop_7_2`

Auditor: fresh Sonnet, 2026-11-21. No file edited except this report; probes under `.lake/probes/AU-P7/` deleted.

## Common pinning (tasks 1, 4)

* `git diff 473c0c8 HEAD -- DirectedUST/Frozen/Anchors/{Thm_1_7_3,Thm_1_7_4,Prop_7_2}.lean`: one changed line each, `by sorry` -> `by exact DirectedUST.Internal.<name> ...` (proof body only, inside FROZEN_ANCHOR_PROOF markers; prefix/suffix untouched).
* ABI (`python3 -I tools/leanprobe.py abi DirectedUST.Frozen.Anchors.<M> DirectedUST.<decl>`) equals manifest `abi_sha256`:
  thm_1_7_3 `db54084e...c505`, thm_1_7_4 `7a3667ae...7607`, prop_7_2 `732b3b33...b0af`.
* Manifest `definition_closure` (68, 68, 80 files): SHA-256 recomputed, 0 mismatches. So the definitions (`IsBusemann`, `walkLaw`, `xVertex`, `hitTimeL/R`, `IsCouplingSeq`, `CompEvent`, `sdpE`, `MatedVertex`, `OpenMeandricVertex`, `MatedCRTVertex`, `signWalk`, `uniformSignPair`, `IsBrownianRealOn`, ...) are byte-identical to those audited in AU-M1-surface-{B,C} (DEFINITION_VERDICT PASS; the one FAIL on `IsCouplingSeq` field `hLR` was repaired and re-audited PASS in C rev. 2). I bound to those audits and re-read the bodies (below).
* Manifest states SEALED for all three and for `lemma_7_3`, `thm_1_5`, `prop_3_5` (consumed by providers); DRAFT_SORRY anchors are not in any closure (see externals).

## thm_1_7_3

Source (`paper.txt:L464-491`, Thm 1.7(3)): there is `c1 > 0` with `P[X(1)-X(0) <= -x] <= exp(-c1 x)` for all `x in R+`; "the Busemann function" read per AUTO-8 (every measurable a.s.-Busemann `X`).

Lean: `(X) (hX : Measurable X) (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) : ∃ c, 0 < c ∧ ∀ x, 0 ≤ x → walkLaw.real {ω | ↑(X ω 1 - X ω 0) ≤ -x} ≤ exp (-(c*x))`.

Five-bin table:

| binder | bin | citation |
|---|---|---|
| `X : (ℕ → Step) → ℤ → ℤ` | RULED | AUTO-8 (carrier of "the Busemann function") |
| `hX : Measurable X` | RULED | AUTO-8 (measurable version, Thm 1.5 second conjunct) |
| `hB : ∀ᵐ ω, IsBusemann ω (X ω)` | SOURCE | Thm 1.5 defining property (a.s., literal `IsBusemann`: `X 0 = 0` and (1.5) for all k,k', admissible sequences) |

Counts: SOURCE 1, STANDING 0, TYPING 0, RULED 2, EXCESS 0. No instance/implicit binders.

Quantifiers: `c` is after `X` and before `x`; `x : ℝ`, `0 ≤ x` (paper `R+`; `x = 0` is trivial since `exp 0 = 1`, so this is at least the paper's range). The law is fixed (`walkLaw`), so "c1 depends on the law" is satisfied; formally `c` may depend on `X`, which under AUTO-8 is the ruled reading (by a.s. uniqueness, Thm 1.5, all versions agree a.s.); in fact the provider's constant is `log(4/3)` independent of `X`. Increment `X(1)-X(0)` cast ℤ→ℝ, probability = `walkLaw.real` of a measurable set. DECLARATION_FIDELITY: PASS.

Inhabitation: transient probe (`T.lean`, compiled with `lake env lean`, no errors): `obtain ⟨X,hX,hB⟩ := DirectedUST.thm_1_5.2` followed by `DirectedUST.thm_1_7_3 X hX hB` and the exact-type `example` with body `DirectedUST.thm_1_7_3 X hX hB` both elaborate. So the hypotheses are satisfiable by the sealed Busemann function. 
SEAL: PASS (proof-body-only diff; `lake build DirectedUST.Frozen.Anchors.Thm_1_7_3` succeeded). 
AXIOMS: `["propext","Classical.choice","Quot.sound"]`. 
STATUS: PROVED

## thm_1_7_4

Source: Thm 1.7(4): `X(k)-X(k-1) <= 1` for all `k in Z<=0` (a.s., for the Busemann function).
Lean: `∀ᵐ ω ∂walkLaw, ∀ k : ℤ, k ≤ 0 → X ω k - X ω (k-1) ≤ 1` under the same binders (`X`, `hX` RULED AUTO-8; `hB` SOURCE). The a.s. quantifier is outermost over all `k` (the paper's "we have (1.7) for all k" is an a.s. event of the Busemann function; a.s. outside, `∀ k` inside, is the correct and stronger placement); `k ≤ 0` is `Z<=0`; orientation `X k - X (k-1)` as printed.
Counts: SOURCE 1, STANDING 0, TYPING 0, RULED 2, EXCESS 0. DECLARATION_FIDELITY: PASS.
Inhabitation: same probe, `DirectedUST.thm_1_7_4 X hX hB` with `X` from `thm_1_5` elaborates (joint with 1.7(3)).
SEAL: PASS; build succeeded. AXIOMS: `["propext","Classical.choice","Quot.sound"]`. STATUS: PROVED

## prop_7_2

Source (`paper.txt:L4506-4530`, Prop 7.2): a sequence of couplings (n in Z+) of `Z|[0,n]`, `Z~|[0,n]`, `B|[0,n]` such that for each `p>0` there is `c8(p)>0` such that with probability `1-O(n^{-p})` the bounds (7.8) hold for all `1<=i<j<=n` for IMS and mated-CRT map.

Lean binders: none (closed statement). Bins: all existential witnesses `Ω, P, Z, S, L, R` are conclusion data (not premises); SOURCE 0 premises, EXCESS 0. Expanded structure `IsCouplingSeq` (conclusion conjunct, not a hypothesis): `prob`, `hZ` (law `uniformWalk n`), `hS` (law `pi uniformSignPair`), `hL`, `hR` (`IsBrownianRealOn n`: fdd of BM at times <= n + a.s. continuity on [0,n]), `hLR` (independence of the two coordinates as paths on [0,n]); each is a coupling-marginal requirement of the source (Z simple walk on Z^2, Z~ two independent simple walks, B planar BM with independent coordinates), all verified by body reading; not an independent-product requirement.
Order of quantifiers: couplings (one sequence, independent of `p`) outside, then `∀ p>0, ∃ c>0` (c depends on p, the sequence does not: matches "sequence of couplings ... for each p there is c8(p)"). Event: `¬ CompEvent n c ...` with `CompEvent` = for all `a<b` in `MatedVertex (ofFn z) 0 n` (vertices `1..n`, so `1<=i<j<=n`, `lo_lt`/`le_hi`): `c⁻¹(log n)⁻³ sdpE a b <= sdpE(IMS ..) <= c (log n)³ sdpE a b` and the same for `toMatedCRT bl br`; in `ℝ≥0∞`, so unreachable (⊤) endpoints are compared correctly; this is (7.8) with `c8 = c`. `P[...] = 1 - O(n^{-p})` rendered `(P n).real {¬CompEvent} =O[atTop] n^{-p}` (R4 Q3 form; complement of the event, Landau symbol at atTop). The constants `b0,b1` of KMT are not exposed (existential inside coupling, as the source says "depend only on the law"). Mated map uses Brownian `bl, br` directly (identity covariance, matching the paper's `√2 Z` normalisation: `Z` = simple walk of covariance `1/2·I`). DECLARATION_FIDELITY: PASS.
Inhabitation: the `IsCouplingSeq` conjunct is part of the conclusion, so the statement is non-vacuous only if the coupling exists, and the proof supplies it (`exists_kmt_coupling`); probe `obtain ⟨Ω,..,h,hp⟩ := DirectedUST.prop_7_2` then uses `h.prob`, `h.hZ` and extracts `c` per `p`: elaborates. The exact-type `example` with body `DirectedUST.prop_7_2` elaborates.
SEAL: PASS; build succeeded. AXIOMS: `["propext","Classical.choice","Quot.sound"]`; `leanprobe externals`: status PROVED, externals [] (closure size 68070, so no DRAFT_SORRY anchor in the closure). STATUS: PROVED

## Provider sanity (task 5)

* Providers are one-line assemblies. `Internal.thm_1_7_3`: `exp_tail_of_pathBound X (by filter_upwards [hB, ae_busemann_right_increment] ...)`. The conditional helper `exp_tail_of_pathBound` (docstring "Conditional helper") has hypothesis `-(rMinCount-1) <= X 1 - X 0` a.s.; it is discharged by `ae_busemann_right_increment` (RChain: `exists_path_x0_x1` + `busemann_path_bound` + a.s. `xVertex` existence `ae_xVertex_isSome` + `Prop35.ae_srm_infinite`), all proved (axioms clean). `Internal.thm_1_7_4`: `ae_busemann_left_increment` via `exists_arrow_xneg` + `busemann_path_bound`, same discharge. `hX` is unused (fine). `walkLaw_rMinCount` gives `P[N>=m+1] <= (3/4)^m` by strong Markov; constant `log(4/3)`.
* `prop_7_2` provider: `exists_kmt_coupling` (coupling + KMT moment, `b0>0`), sealed `lemma_7_3` for the GoodEvent tail for `c >= c0`, then `compEvent_of_goodEvent` (n >= 3, c >= 1) gives `GoodEvent n c ⊆ CompEvent n (c^3)`; `c := (max c0 1)^3 > 0` and `IsBigO.of_bound 1` after `eventually_ge_atTop 3`. Constants and order match R4 Q3 / AUTO-20(ii).
* Grep over `Internal/Thm17`, `Internal/Prop72`, the three `Internal/Anchors/*.lean`, `Infrastructure/Mullin/Orientation`, `Infrastructure/Mated` for `sorry|admit|native_decide|implemented_by|@[extern|axiom|unsafe|opaque|set_option`: no hits; only `import all` in `Thm17/RChain.lean`.
* `import all DirectedUST.Internal.Thm17.GeomTail` (non-public import; used only to unfold `rMinTimes` in `mem_rMinTimes_iff`): benign, since it is a private import (not `public import`) of an internal provider-chain module that is itself sorry-free, so it neither re-exports nor weakens anything; the file is a `module` with the standard header.
* Imports of other anchors/providers in the three closures: only SEALED ones (`lemma_7_3`; `Internal.Prop35.*`, `Internal.Thm15.Hit` infrastructure of sealed `prop_3_5`, `thm_1_5`). No DRAFT_SORRY anchor or provider.
* File sizes: Thm17 files 256/271/40/38 lines, Prop72 files 72/261/328/258 (all < 1500).

## Findings

None blocking. Notes (non-defects): (N1) `c` is quantified after `X` in 1.7(3) (ruled by AUTO-8; actual constant is X-independent). (N2) `IsBusemann` imposes no condition at non-existent `x_k`; a.s. existence of all `x_k` is proved inside the provider (`ae_xVertex_isSome`), so no gap. (N3) Build run was a cached replay (modules already built at the seal commits); the three `lake build` runs ended `Build completed successfully (7424 jobs)`.

## Final verdicts
thm_1_7_3: DECLARATION_FIDELITY: PASS; SEAL: PASS; AXIOMS: PASS; STATUS: PROVED
thm_1_7_4: DECLARATION_FIDELITY: PASS; SEAL: PASS; AXIOMS: PASS; STATUS: PROVED
prop_7_2: DECLARATION_FIDELITY: PASS; SEAL: PASS; AXIOMS: PASS; STATUS: PROVED
