# AU-P5: audit of sealed anchor `DirectedUST.thm_1_5` (Thm 1.5, Busemann function)

Auditor: fresh Sonnet. Skill: lean-statement-audit (sealed theorem).

## 1. Pin
- Manifest `thm.thm_1_5.v1`, kind theorem, state SEALED, path `DirectedUST/Frozen/Anchors/Thm_1_5.lean`, export `DirectedUST.thm_1_5`,
  provider `DirectedUST.Internal.Anchors.Thm_1_5` / `DirectedUST.Internal.thm_1_5`.
- `python3 -I tools/leanprobe.py abi DirectedUST.Frozen.Anchors.Thm_1_5 DirectedUST.thm_1_5` gave
  `abi_sha256 6fd2da89ff5cccf4cb22989cae34103c7eb665fc52a8d57bb96f97a632013565`, equal to the manifest value.
- Every file in the manifest `definition_closure` (74 files, including FutureVertex, its quiver, xVertex, HitTimeL/R, IsBusemann, WalkLaw)
  was re-hashed (sha256) and matches: the M1 audits (AU-M1-surface-A/B/C) bind unchanged.

## 2. Source reconstruction (paper.txt L436-445, footnote 3; AUTO-8, R4)
Paper: a.s. there is a unique X : Z -> Z with X(0)=0 such that for all k,k' and every sequence of distinct vertices w_j to which both x_k and x_k' are
joined by directed paths, X(k')-X(k) = SDP(x_k',w_j)-SDP(x_k,w_j) for all large j. AUTO-8: Thm 1.5 also asserts a measurable version X with
X(omega) a.s. Busemann (so later "the Busemann function" is unambiguous by uniqueness).
Lean `IsBusemann ω X`: `X 0 = 0 ∧ ∀ k k' a b, xVertex ω k = some a → xVertex ω k' = some b → ∀ w injective, (∀ j, sdp a (w j) ≠ ⊤ ∧ sdp b (w j) ≠ ⊤) → ∃ J, ∀ j ≥ J, X k' - X k = toNat(sdp b (w j)) - toNat(sdp a (w j))`.
Matches the source; `toNat` is harmless as sdp ≠ ⊤. A nonexistent x_k imposes no condition, but then X k is unconstrained, so `∃!` itself forces all
x_k to exist (this is the SOURCE_GAP `eq:2.27#almost-sure`, proved by the provider as `ae_xVertex_isSome`; AUTO-18 (ii)).
Non-vacuity of the w-quantifier: `exists_admissible` (Infrastructure/Mullin/Infinite/CutPaths.lean:825) gives, for a.e. omega and any a b, an injective
w with xVertex of w_i = some, and sdp a (w i), sdp b (w i) ≠ ⊤ for all i. `isBusemann_unique` consumes it (Core.lean:221).

## 3. Five-bin binder table
Statement: `thm_1_5 : (∀ᵐ ω ∂walkLaw, ∃! X, IsBusemann ω X) ∧ ∃ X : (ℕ → Step) → ℤ → ℤ, Measurable X ∧ ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)`.
No explicit, implicit or instance binders. Logical inputs appearing:

| Item | Bin | Citation |
|---|---|---|
| (no theorem binders) | n/a | `theorem thm_1_5 :` has none |
| `walkLaw` (law of the walk ω : ℕ → Step; product measure, audited in M1) | TYPING/STANDING | AU-M1-surface-*, hash unchanged |
| `IsBusemann` body premises (X 0 = 0, xVertex existence, injective w, reachability, eventual equality) | SOURCE | paper L436-445, fn 3 |
| `∃!` conjunct 1 (a.s.-quantified, inside `∀ᵐ`) | SOURCE | "almost surely ... unique" |
| `Measurable X` into `ℤ → ℤ` with the product sigma-algebra on target, product sigma-algebra on `ℕ → Step` | RULED | AUTO-8 / R4 |
| a.s. quantifier of conjunct 2 placed after the `∃ X` (one X for all omega) | RULED | AUTO-8 |

Counts: SOURCE 3, STANDING/TYPING 1, RULED 2, EXCESS 0. Quantifier placement: conjunct 1 is `∀ᵐ ω, ∃! X`, as in the paper; conjunct 2 has `∃ X`
before `∀ᵐ ω`, which is the stronger measurable-selection form, so it is not weaker than the paper. Uniqueness is as `∃!` over all functions `ℤ → ℤ`
(not up to a.e. or modulo anything). No hypotheses. EXCESS: none.

## 4. Semantic closure and inhabitation (transient probe, deleted)
Probe `.lake/probes/AU-P5/A.lean` (`import DirectedUST.Frozen.Anchors.Thm_1_5`) compiled with `lake env lean` with no errors:
- `example : <exact independently reconstructed type> := DirectedUST.thm_1_5` OK.
- Extraction: `obtain ⟨h1, X, hm, hX⟩ := thm_1_5` giving measurable X and `∀ᵐ ω, IsBusemann ω (X ω) ∧ ∀ Y, IsBusemann ω Y → Y = X ω` OK
  (uses conjunct 1's uniqueness, so IsBusemann is not trivially satisfiable by arbitrary Y).
- Uniqueness consumption: for measurable X, Y both a.s. Busemann, `∀ᵐ ω, X ω = Y ω` derived from `thm_1_5.1` via `ExistsUnique.unique` OK.
The uniqueness conjunct itself shows two different X cannot both be Busemann on a positive-probability set (and the provider proof of
`isBusemann_unique` is through `exists_admissible`, so non-vacuity of w is genuinely used).

## 5. Seal
- `git diff e94f1e1 18da145 -- DirectedUST/Frozen/Anchors/Thm_1_5.lean`: the only change is `by sorry` -> `by exact DirectedUST.Internal.thm_1_5`
  (the `import DirectedUST.Internal.Anchors.Thm_1_5` line was already present in the approved baseline at e94f1e1, identical prefix). PASS.
- `lake build DirectedUST.Frozen.Anchors.Thm_1_5`: Build completed successfully (7208 jobs).
- `python3 -I tools/leanprobe.py axioms ...`: `["propext","Classical.choice","Quot.sound"]`, nonstandard `[]`. Also `#print axioms` in probe identical.

## 6. Provider sanity
- Transitive import closure of `DirectedUST.Internal.Anchors.Thm_1_5` (162 DirectedUST modules, computed by script against the manifest): the only frozen
  anchor is `Prop_3_5` (SEALED) with its provider `Internal.Anchors.Prop_3_5`; no DRAFT_SORRY anchor or other anchor provider.
- grep for `sorry|axiom|native_decide|opaque|implemented_by|unsafe|maxHeartbeats` in `Internal/Thm15`, `Internal/Anchors/Thm_1_5.lean`,
  `Infrastructure/Mullin/Infinite`: no hits.
- Assembly: `prop_3_5` (infinitely many simultaneous running-min times a.s.) + `ae_xVertex_isSome` (proved in Hit.lean from independence/Borel-Cantelli,
  not assumed) -> `exists_isBusemann`, `isBusemann_unique`, `isBusemann_busemannFn`.
- Conditional helpers `sdp_stage_eq_of_mono` and `isBusemann_busemannFn_of_mono` (hypotheses hmono, hrestr) are discharged in `Thm15/Busemann.lean`
  by `arr_prefix_mono` and `arr_restrict_critical` (unconditional lemmas of Infrastructure/Mullin/Infinite/Monotone*.lean); `lemma_3_2`, `reachable_cut`
  are used for finiteness of stage distances.
- `busemannFn` (Measurable.lean:45) uses `Nat.find` (via `m1`) and `MullinVertex.dist`, with `getD 0`/`none => 0` fallbacks only off the a.s. set
  (and `.getD 0` is never hit: dist is finite by `reachable_cut`, shown in `isBusemann_busemannFn_of_mono`); no random choice. These fallbacks are in an internal
  helper, not in a frozen definition, and the Busemann property is proved on the a.s. set. Measurability: `measurable_busemannFn` proved via stopping-time /
  strong Markov infrastructure, not assumed.

## Verdicts
DECLARATION_FIDELITY: PASS
BINDER_TABLE: SOURCE 3, STANDING/TYPING 1, RULED 2, EXCESS 0
INHABITATION: PASS (exact-type example; extraction of measurable X with uniqueness)
SEAL: PASS (proof-body-only change from e94f1e1, builds)
AXIOMS: PASS (propext, Classical.choice, Quot.sound)
PROVIDER: PASS (only sealed prop_3_5 imported; conditional helpers discharged; no smuggling)
FINDINGS: none blocking. Note (informational): `IsBusemann` leaves X k unconstrained when x_k does not exist; the theorem's `∃!` closes this by forcing existence.
STATUS: PROVED
