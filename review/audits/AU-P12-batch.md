# AU-P12: audit of sealed anchor `thm_6_4`

Auditor: fresh Sonnet (wrote none of the code). Edited only this file; probes in `.lake/probes/AU-P12/` deleted. Nothing committed.

## 1. Pin
- `thm.thm_6_4.v1`, `DirectedUST/Frozen/Anchors/Thm_6_4.lean`, export `DirectedUST.thm_6_4`, theorem, state SEALED, provider `DirectedUST.Internal.thm_6_4` (module `DirectedUST.Internal.Anchors.Thm_6_4`), source `paper.txt:L3898-3910`, R4 approval.
- `python3 -I tools/leanprobe.py abi DirectedUST.Frozen.Anchors.Thm_6_4 DirectedUST.thm_6_4`: `259dafc8...19f9` = manifest `abi_sha256`.
- `python3 -I tools/check_frozen_anchors.py --root . --manifest frozen-anchor-manifest.json`: `FROZEN-ANCHOR GUARD OK`. Prefix hash (bytes up to the proof-body line) recomputed `2e5be211...` = manifest; suffix `311a91bb...` = manifest.
- `definition_closure`: sha256 of all 78 listed files recomputed from disk: 0 mismatches, so AU-M1-surface-A/B/C bind unchanged (`walkLaw`, `prefixList`, `MullinVertex`, `MullinVertex.u`, `sdpE`, `lowerVertices`, `upperVertices`, `ofWalk`).

## 2. Source reconstruction (TeX `Finite.tex` Thm "constant upper and lower bound Mullin map", authoritative; transcript lost the bars on V/V-bar)
For each δ in (0,1) there is A = A(δ) > 1 and N = N(δ) such that for all n >= N, with probability >= 1-δ for the directed uniform Mullin map of size n (walk Z|[0,n]): (1) for every u_i in LV(m) there is u_j in UV(m) with SDP(u_i,u_j) <= A n^{1/3}; (2) there is u_i in LV(m) with SDP(u_0,u_i) >= A^{-1} n^{1/3}. Joint A, N, one event (PLAN rule).
Lean: `∀ δ, 0<δ → δ<1 → ∃ A, 1<A ∧ ∃ N, ∀ n ≥ N, walkLaw.real {ω | ¬((1) ∧ (2))} ≤ δ`.
- Quantifier order (A, N after δ; N before n): matches. `1 < A`: matches.
- Complement event with probability <= δ is equivalent to probability >= 1-δ (and is the stronger outer-measure statement if the event were non-measurable; it is measurable in any case).
- Law `walkLaw` = infinitePi of uniform steps on `ℕ → Step`; map = `ofWalk (prefixList ω n)` (first n increments), AU-M1.
- (1): `v : MullinVertex` with `v.val ∈ lowerVertices` (LV; def: x^1 plus vertices on ∂_L, ∂_R lower; checked against source), witness `w` with `w.val ∈ upperVertices` (UV), `sdpE v w ≤ ofReal (A n^{1/3})`: direction v -> w, as in source SDP(u_i,u_j) with u_i in LV. OK.
- (2): `v` in lowerVertices with `ofReal (A⁻¹ n^{1/3}) ≤ sdpE (u 0) v`: direction u_0 -> v. OK. `sdpE` in ℝ≥0∞ with ⊤ for unreachable, correct for both inequalities.
- `n^{1/3}` is `(n:ℝ)^(1/3:ℝ)` (real rpow, `1/3` real division): correct.

## 3. Five-bin table
| binder | bin | citation |
|---|---|---|
| `δ : ℝ`, `0 < δ`, `δ < 1` | SOURCE | "δ ∈ (0,1)" |
| `A : ℝ` (existential), `1 < A` | SOURCE | "there exists A = A(δ) > 1" |
| `N : ℕ` (existential) | SOURCE | "n ≥ N(δ)" |
| `n : ℕ`, `N ≤ n` | SOURCE | "for each sufficiently large n ≥ N(δ)" |
| `ω : ℕ → Step` (set-builder variable) | TYPING | canonical space of the walk, R1/AUTO-12 |
| `v w : MullinVertex (prefixList ω n)` (bound) | TYPING | vertices u_i, u_j |
| membership in `lowerVertices` / `upperVertices` | SOURCE | LV(m), UV(m) of (1), (2) |
| instance binders | none | — |
Counts: SOURCE 6, STANDING 0, TYPING 2, RULED 0, EXCESS 0. No project Prop alias or bundle in the type (the closure is only definitions, audited at M1).

## 4. Inhabitation / consumption (transient probes, deleted)
- `example : <independently retyped statement> := DirectedUST.thm_6_4` elaborates (exact-type identity); `thm_6_4 (1/2) (by norm_num) (by norm_num)` elaborates and yields A, N at δ = 1/2.
- Non-triviality of the sets: `#eval` gives `lowerVertices = [0]`, `upperVertices = [0]` for `ofWalk []` and for `ofWalk [e1,e2,n1,n2]`; for `[e1]`: lower `[0]`, upper `[2,0]` with `vred = [true,false,true]`, so both sets are nonempty and contain red vertices (`u_0` is in LV).
- On `W4 = [e1,e2,n1,n2]` (kernel-checked `lowerVertices = [0]`, `(MullinVertex.u W4 0).val = 0`): proved `no2`: (2) FAILS for every threshold `t > 0` (every lower vertex is u_0, `sdp = 0`); and `yes1`: (1) HOLDS for every bound. At `n = 0` (empty walk) (1) and (2) both hold (all thresholds are `ofReal 0`). So neither (1), (2) nor the complement event is trivially true or false; the event `¬((1)∧(2))` is nonempty (contains `ω4` at n = 4, `prefixList ω4 4 = W4` by `decide`) and not everything. Axioms of these probes: `propext, Classical.choice, Quot.sound`.

## 5. Seal and axioms
- `git diff 473c0c8 HEAD` on the frozen file: only `by sorry` -> `by exact DirectedUST.Internal.thm_6_4` in the proof region; prefix/suffix hashes unchanged.
- `lake build DirectedUST.Frozen.Anchors.Thm_6_4`: "Build completed successfully (19310 jobs)" (style/linter warnings only; an intermediate run failed/missed oleans while other auditors rebuilt in parallel, a rerun succeeded).
- `python3 -I tools/leanprobe.py axioms DirectedUST.Frozen.Anchors.Thm_6_4 DirectedUST.thm_6_4`: `["propext","Classical.choice","Quot.sound"]`, `nonstandard: []`.

## 6. Provider sanity
- `Internal/Anchors/Thm_6_4.lean`: statement byte-identical to the frozen one; body `sec6_thm_6_4` (`Internal/Section6/Thm64.lean`, 323 lines). Route matches AUTO-24: (2) deterministically from `sec6_64_lower_far` (triangle inequality through `u_T` at a critical time, `sdp_stageEmb_le`) and the regularity bound `sec6_walk_lower_bound` (stable-limit regularity of 0); (1) from `sec6_64_upper_near` (deterministic inequality from the no-infinite-geodesic lemma via `sec6_64_key_lower`) with arc bounds `exists_arcs_le`, Busemann tightness `busemann_tight`, `busemann_tight_shift`. Five events each of probability <= δ/5, union bound. Every probabilistic ingredient is an unconditional existential (no hypothesis taken that the source proves); a.s. facts `prop_3_5`, `ae_xVertex_isSome` are used via `filter_upwards`.
- grep for `sorry|admit|axiom|native_decide|maxHeartbeats|implemented_by|@[extern|unsafe|opaque` over `Internal/Section6`, `Infrastructure/Mullin/Orientation/UpperConverse.lean`, `Infrastructure/Walk/RunningMin*`, `Infrastructure/LimitTheory/{HeavyMax*,LevyRegular*}`, the provider: no hits. Axiom closure of the anchor has no `sorryAx`.
- `LevyRegularJ1.lean` (94 lines): `import all DirectedDistances.Probability.SkorokhodJ1WholeLineLocal` is used only to unfold definitions (`wholeLineLocalJ1Distance`, `wholeLineLocalJ1Term`, `wholeLineJ1WindowDistance`, `j1WindowDist_nonneg`-level lemmas of the dependency) in a proof of openness; it states a public theorem about `WholeLineCadlag` and introduces no assumption. OK. (`import all` also appears in `HeavyTail/Decomposition.lean` and `Thm17/RChain.lean`, outside this task's closure scope.)
- Imports: `Internal/Section6` imports only sealed anchors (Thm_1_6, 1_7_1..4, 1_8); the manifest has no DRAFT_SORRY anchor left (171 definitions and 21 theorems all SEALED); no `Internal.Anchors.*` module imported from `Internal/Section6` or `Infrastructure`.

## Verdicts
```text
anchor: DirectedUST.thm_6_4 (thm.thm_6_4.v1)
DECLARATION_FIDELITY: PASS
FIVE_BIN: SOURCE 6, STANDING 0, TYPING 2, RULED 0, EXCESS 0
INHABITATION/CONSUMPTION: PASS
SEAL: PASS (proof-body-only diff vs 473c0c8; prefix/suffix/ABI/closure hashes match)
AXIOMS: PASS (propext, Classical.choice, Quot.sound)
PROVIDER_SANITY: PASS
STATUS: PROVED
```
Findings: none blocking. Cosmetic only: the frozen module docstring title line is truncated mid-sentence ("... such that for all "); frozen bytes, no semantic effect.
