# AU-P9 batch audit: `lemma_2_19` (Lemma 2.19) and `thm_1_7_1` (Thm 1.7 (1))

Auditor: fresh Sonnet agent (wrote none of this code). Skill: `lean-statement-audit`. HEAD `696d252`; seal commits `e1a5ff0`, `11543f0`.

## Common checks (commands and output)

- `git diff 473c0c8 HEAD -- DirectedUST/Frozen/Anchors/Lemma_2_19.lean DirectedUST/Frozen/Anchors/Thm_1_7_1.lean`: exactly one hunk each, `by sorry` -> `by exact DirectedUST.Internal.lemma_2_19 ℓ r s` / `by exact DirectedUST.Internal.thm_1_7_1 X hX hB`. Prefix and suffix unchanged.
- Manifest: `thm.lemma_2_19.v1` and `thm.thm_1_7_1.v1`, kind theorem, state SEALED, approved Ewain Gwynne 2026-11-21, providers `DirectedUST.Internal.Anchors.{Lemma_2_19,Thm_1_7_1}` / `DirectedUST.Internal.{lemma_2_19,thm_1_7_1}`, empty `draft_allowlist`. Source ranges L1643-1680 and L464-491.
- Closure hashes (sha256 of every `definition_closure` file recomputed): 90 files (Lemma 2.19) and 68 files (Thm 1.7 (1)), 0 mismatches; `git diff 473c0c8 HEAD` on every closure file is empty. So the AU-M1-surface-{A,B,C} definition audits (leftmostGeodesic, cut maps, restricted orient, boltzmannLaw, IsA, encodingWalk, orient, IsBusemann, walkLaw) bind unchanged.
- ABI: `python3 -I tools/leanprobe.py abi DirectedUST.Frozen.Anchors.Lemma_2_19 DirectedUST.lemma_2_19` -> `0be44b19...fec1483` (= manifest); `... Thm_1_7_1 DirectedUST.thm_1_7_1` -> `cf3f1535...c690dd2c` (= manifest).
- `lake build DirectedUST.Frozen.Anchors.Lemma_2_19 DirectedUST.Frozen.Anchors.Thm_1_7_1`: `Build completed successfully (7622 jobs)` (only long-line style warnings).
- `leanprobe.py axioms`: both `["propext","Classical.choice","Quot.sound"]`, `nonstandard: []`, no `sorryAx`.
- Import closure (transient script over the 364 `DirectedUST` modules reachable from both anchors): contains no unsealed anchor (`thm_1_10, thm_1_12, thm_6_1, thm_6_2, thm_6_4`) or their providers. Direct anchor imports in the providers' chain (`Lemma_2_18, Prop_3_5, Prop_2_7, Lemma_2_19`) are all SEALED.
- grep for `sorry|admit|native_decide|implemented_by|maxHeartbeats|axiom|unsafe|opaque|@[extern` in `Internal/Lemma219`, `Internal/Section4`, `Infrastructure/Mullin/Geodesic`, the two provider anchors: no hits.

## Anchor 1: `DirectedUST.lemma_2_19`

Source reconstruction (L1643-1680, AUTO-1, AUTO-12, R4): for `ℓ,r ∈ ℤ≥0`, Boltzmann map `m(ℓ,r)`, `P` its leftmost directed geodesic, cut maps `(M^L,E^L)`, `(M^R,E^R)`: `M^L` determines `E^L`, `M^R` determines `E^R`, and the directed maps are conditionally independent given `|P|`. Under AUTO-1 maps are represented by encoding walks; "determines" is rendered as intrinsic orientation = restricted orientation (E^L, E^R of Def 2.15) for every `w ∈ A_{ℓ,r}`. Independence is rendered on atoms of the two (countable-valued) encoding walks, which is equivalent to independence of the countable-valued variables; `s` is universally quantified, including `s = 0` and null conditioning events (then `μ[|S] = 0`, both sides 0, true; `s > ℓ` also harmless).

Five-bin table (expanded; no project-owned Prop alias in the type; `IsA`, `boltzmannLaw` etc. are definitions audited at M1):

| # | binder / input | bin | cite |
|---|---|---|---|
| 1 | `ℓ r : ℕ` | SOURCE | `ℓ, r ∈ ℤ≥0` |
| 2 | `s : ℕ` | SOURCE | "given the length `|P|`" |
| 3 | `w : List Step`, `IsA ℓ r w` (conjunct 1) | SOURCE | support of Def 2.17 |
| 4 | `d` (dart) | TYPING | dart of the cut map |
| 5 | `a b : List Step` | SOURCE | values of the encoding walks (AUTO-1) |
| 6 | law `boltzmannLaw ℓ r` | SOURCE | Def 2.17 |
| 7 | conditioning event `(leftmostGeodesic w).map length = some s` | SOURCE | `|P| = s`, literal Def 2.14 (AUTO-12) |

Counts: SOURCE 6, STANDING 0, TYPING 1, RULED 0 (AUTO-1/12 govern the representation, no extra premise), EXCESS 0. No hypotheses beyond `ℓ r s`.

Inhabitation (transient probe, compiled, deleted): exact-type `example (ℓ r s) : <reconstructed type> := lemma_2_19 ℓ r s` elaborates; `(lemma_2_19 2 3 1).2 a b`, `(lemma_2_19 0 0 0).2 a b`, and `(lemma_2_19 0 0 0).1 [] (h : IsA 0 0 [])` elaborate (`IsA 0 0 []` proved by `simp [walkPos]`, so the orientation conjunct is applied to a concrete walk). AU-M1 E5 additionally records that `leftmostGeodesic` is `some` on all 987 short `IsA` walks.

Seal / provider sanity: provider `Internal/Anchors/Lemma_2_19.lean` = `cut_orient` (conjunct 1), `condIndep_trivial` (s = 0), `condIndep_of_rectangle_of_surj` with `phi_surjective` (s >= 1; injectivity, class membership, size additivity, Boltzmann weight factorization in `Lemma219/*`). The conditional helper `_of_surj` is discharged by `phi_surjective ℓ r s` inside `condIndep_of_rectangle`, with no residual premise (the provider has the closed frozen type and no sorryAx). Stale docstring (see finding F1).

```
DECLARATION_FIDELITY: PASS
DRAFT_ALLOWLIST: N/A (sealed)
INHABITATION: PASS
SEAL: PASS (proof-body-only diff vs 473c0c8; prefix/suffix/ABI/closure hashes match)
AXIOMS: PASS ([propext, Classical.choice, Quot.sound])
STATUS: PROVED
```

## Anchor 2: `DirectedUST.thm_1_7_1`

Source (L464-491; AUTO-6, AUTO-8, AUTO-21): the increments `{X(k) - X(k-1)}_{k∈ℤ}` of the Busemann function are independent (mutual independence of the whole ℤ-indexed family). AUTO-8: for every measurable `X` with `∀ᵐ ω, IsBusemann ω (X ω)` (thm_1_5 is the existence and uniqueness result, so this is equivalent to the paper).

| # | binder / input | bin | cite |
|---|---|---|---|
| 1 | `X : (ℕ → Step) → ℤ → ℤ` | TYPING (the object "Busemann function") | AUTO-8 |
| 2 | `hX : Measurable X` | RULED | AUTO-8 (measurable version supplied by thm_1_5) |
| 3 | `hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)` | RULED | AUTO-8 (a.s. Busemann = Thm 1.5 predicate) |
| 4 | conclusion `iIndepFun (fun k ω => X ω k - X ω (k-1)) walkLaw` over all `k : ℤ` | SOURCE | Thm 1.7 (1) |

Counts: SOURCE 1 (conclusion), STANDING 0, TYPING 1, RULED 2, EXCESS 0.
Check: conclusion is mutual independence of the full family indexed by ℤ under `walkLaw` (not pairwise, not finite sub-family); `IsBusemann` (X 0 = 0 plus the sdp-difference clause) is unchanged since freeze (hash) and is the Thm 1.5 predicate (AU-M1-B 1.3 PASS).

Inhabitation (transient probe, compiled): `obtain ⟨X, hX, hB⟩ := thm_1_5.2; exact ⟨X, thm_1_7_1 X hX hB⟩` gives `∃ X, iIndepFun ...` using the sealed `thm_1_5` measurable Busemann function; hypotheses are satisfiable for the real object.

Seal / provider sanity: provider `thm_1_7_1 := thm_1_7_1_of_CI lemma219CI X hX hB`; `lemma219CI : Lemma219CI := fun ℓ r s => (DirectedUST.lemma_2_19 ℓ r s).2` (StageCISealed), where `Lemma219CI` is textually the second conjunct of Lemma 2.19 (same atoms and conditioning). So the conditional helper `_of_CI` and `_of_stageCondIndep` are discharged by the sealed anchor; no other assumed hypothesis (axioms clean, `sorryAx` absent). Only sealed anchors on the import path.

```
DECLARATION_FIDELITY: PASS
DRAFT_ALLOWLIST: N/A (sealed)
INHABITATION: PASS
SEAL: PASS (proof-body-only diff vs 473c0c8; prefix/suffix/ABI/closure hashes match)
AXIOMS: PASS ([propext, Classical.choice, Quot.sound])
STATUS: PROVED
```

## Findings

- F1 (MINOR, cosmetic, no action needed for sealing): the module docstring of `DirectedUST/Internal/Anchors/Lemma_2_19.lean` still says "Quarantined while that anchor is `DRAFT_SORRY`"; the anchor is now sealed. No mathematical or statement issue found. No EXCESS binder, no hypothesis smuggling, no draft import.

Transient probe directory `.lake/probes/AU-P9/` deleted. No other file edited; nothing committed.
