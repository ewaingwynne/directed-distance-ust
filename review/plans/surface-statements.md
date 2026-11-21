# F0b: the complete statement surface (part 2: laws, premises, theorem anchors)

Brief `briefs/F0b-surface-statements.md`. Designs implemented: `review/plans/statements.md` (D2) with its corrections,
`review/plans/surface-carriers.md` (F0a), `review/plans/KMT-design.md` §§2.1-2.4, `ERRATA.md` (R0-R3, AUTO-1...AUTO-12, E1), and the
landed `DirectedUST.Infrastructure.Brownian.{Planar,Cond3,Wiener}`. Nothing here is frozen, tracked or proved: the deliverable is an
untracked candidate (one module, `.lake/probes/surface2/Surface.lean`) for a fresh audit and for the author's approval.

## 0. Files and commands

`P = ~/directed-distance-ust`, all under `P/.lake/probes/surface2/` (untracked, to be kept), after
`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"`:

| file | role |
|---|---|
| `Surface.lean` | the candidate: one `namespace DirectedUST`, 189 declarations (168 definitions incl. 13 instances, 12 structures, 3 inductives; 21 theorem anchors), 1459 lines. Imports Mathlib, DLQG1 (`DirectedDistances.DirectedPath.Extremal`, `Probability.WholeLineGlueLaw`, `Probability.SkorokhodFloorStep`) and the landed `DirectedUST.Infrastructure.Brownian.{Planar,Cond3}` |
| `CarriersTests.part.lean` | the tests (oracle batteries; test-only helpers `MullinTriangulation.v`, `MullinTriangulation.timePair`, `greedyLeftmostWith`) |
| `gen.sh` | `CarriersTest.lean = Surface.lean ++ CarriersTests.part.lean` (the tested bytes are exactly the candidate's; md5 of `Surface.lean` is `9c756190e222c11720068157fb08e9b5`) |
| `run_all.sh`, `check_oracle.py`, `check_format.py` | battery runner; oracle comparison (imports `tools/ref/*.py` read-only); format and hard-rule checker |
| `DEPS.txt`, `SPEC.json` | inputs of `tools/freeze_from_probe.py` (`--dry-run` accepted: 189 files in dependency order) |
| `Carriers.lean` | the full (unpruned) carrier copy with the F0b edits, kept as design material for later internal code |

No `lake build`, `lake clean`, `lake update` was run (the `Planar`, `Cond3` oleans already existed); nothing under `DirectedUST/`, `tools/`,
`tools/ref/`, `.lake/packages/`, `.lake/probes/surface/` or any tracked file was touched; no subagents. Everything is untracked
(`git status` clean).

Pipeline used (scratch scripts, deleted): `Carriers.lean`-edit + new probability carriers and anchors, assembled unpruned (243 declarations);
dependency printout (`#eval` over the environment, format `DEP <const> :: [<const>, …]`); closure from the 21 theorem anchors (189
declarations kept, 54 carrier declarations dropped, §2.2); recompiled; the dependency printout is regenerated on the pruned file and is
a fixed point (re-pruning removes nothing).

## 1. (a) The 21 theorem anchors

Common conventions (statements.md §1, §6.A): the walk lives on the canonical space `(ℕ → Step, walkLaw)`; failure probabilities are
stated as `μ.real {bad} ≤ …` or `=O[atTop]` of `μ.real {bad}` (outer measure: the strong form); laws on discrete spaces use `⊤`;
all directed maps are quivers (`sdp` is multiplicity-blind, D1A-10), distances are compared in `ℝ≥0∞` via `sdpE` so `⊤` is handled
correctly; every vertex index is typed (`Fin`, `MatedVertex xs lo hi`, `MatedCRTVertex`, `OpenMeandricVertex`, `MeandricPoint`),
so no out-of-range default is observable (AUTO-12). The exact statements are in §1.1.

| Lean name | source item (`paper.txt`) | what it encodes / readings and rulings |
|---|---|---|
| `prop_2_7` | Prop 2.7 (L1112-1134) | AUTO-1 full bijection: `∀ xs`, `mullinMap xs` is intrinsic (`IsMullin`, AUTO-3 simple `ba`), `size = |xs|`, `f₃∘f₂∘f₁ = id`; and every intrinsic `MMap D` (any dart type) has `|f₃ m| = size m` and `m ≅ f₂ f₁ f₃ m` (`MMap.Iso`, point map included). `f₁` is injective by the first part; surjectivity of `f₂` is the second part. Conjunct split would be an AUTO (no shared witness) but is not taken. |
| `lemma_2_10` | Lemma 2.10 (L1204-1220) | (1) an isomorphism of the unmarked data `(M̄,T,C¹,C²)` (`MData.IsUnmarkedIso`) maps `E_m` to `E_{m'}` (so `E` depends only on the unmarked data and not on `v̄, ē`); (2) conditionally on the unmarked isomorphism class of a walk `w₀` (a set of walks, no canonical key), the pair of mark indices `(vIdx, eIdx)` is uniform on `{0..|ba|} × {0..H}` (`|ba|+1` vertices, `H` half edges plus `∅`): exact value `1/((|ba|+1)(H+1))`, which gives uniformity of each mark and independence given `(M̄,T,C¹,C²)`. Uniform Mullin map of size `n` = image of `uniformWalk n` (Prop 2.7). Changed from D2: no `unmarkedKey` stub; point map has all indices `0`. |
| `lemma_2_18` | Lemma 2.18 (L1603-1640), E1 | default anchor, candidate (A)+(C) of statements.md §3.13: `0 < C_{ℓ,r} < ∞` for all `ℓ,r`; for `ℓ = 0` the printed statement (positive probability, `C_{0,r} = 4 P[E_{0,r}]`, conditional law of `Z|[0,τ-1]` given `E_{0,r}` is `boltzmannLaw 0 r`). The printed statement for `ℓ ≥ 1` is false (E1). `τ : ℕ∞` (`⊤` if none), `E_{ℓ,r}` via `∃ n, τ = n ∧ …`, the walk `Z|[0,τ-1]` read as the encoding walk of `m` (Prop 2.7). |
| `lemma_2_18_restricted` | Lemma 2.18 (L1603-1640), E1 | candidate (B): the true τ-statement for all `ℓ,r`: `P[E_{ℓ,r}] ≠ 0`, the conditional law of `Z|[0,τ-1]` is the Boltzmann law restricted to first-passage walks (`boltzmannLawFirst`), and `4 P[E_{ℓ,r}]` is the restricted total mass. Optional second anchor (unused downstream). |
| `lemma_2_19` | Lemma 2.19 (L1643-1680) | AUTO-1 form on encoding walks: for `w ∈ A_{ℓ,r}` (`IsA`) and the literal leftmost geodesic `P = leftmostGeodesic w` (clockwise boundary arc of the union of geodesics, AUTO-12): the intrinsic orientation of the cut maps (D1A-2 corrected Def 2.15) equals the restrictions `E^L`, `E^R` of `E_m` (`P` singly oriented on the right) — "`m^L` determines `E^L`, `m^R` determines `E^R`" — and the encoding walks of `m^L`, `m^R` are conditionally independent given `|P| = s` under `boltzmannLaw ℓ r`. `P` is quantified existentially (`leftmostGeodesic w = some P`), so the `none` case is not observable; the positivity hypothesis `P[|P|=s] > 0` is dropped (both sides vanish otherwise). |
| `prop_3_5` | Prop 3.5 (L2053) | `∀ᵐ ω ∂walkLaw`, `simultaneousRunningMinTimes ω` is infinite (Def 3.3, `1 ≤ n`). |
| `thm_1_5` | Thm 1.5 (L436-445), AUTO-8 | a.s. `∃! X : ℤ → ℤ, IsBusemann ω X` (sequences `w_j` quantified inside `IsBusemann`; `x_k : Option` so the a.s. uniqueness also forces all `x_k` to exist) **plus** `∃ X`, `Measurable X`, `∀ᵐ ω, IsBusemann ω (X ω)`. |
| `thm_1_6` | Thm 1.6 (L454-462), AUTO-8 | for every measurable a.s.-Busemann `X`: `∃ μ` (probability on `CadlagLocalZero`) with `IsStrictStableUpwardLevyLaw (3/2) μ` and convergence in law (Mathlib `TendstoInDistribution`, which carries the `AEMeasurable` fields) of `k ↦ scalingPath (X ·) k` (`k^{-2/3} X(⌊kt⌋)`, `k+1` in place of `k`) in the local J1 topology to `wholeLineGlueZero` of `μ ⊗ μ` (DLQG1: left-limit reversal of the second path). Author item: the Lévy predicate (§5). |
| `thm_1_7_1` | Thm 1.7(1) (L464-491), AUTO-6, AUTO-8 | `iIndepFun` of the ℤ-indexed increments `X ω k - X ω (k-1)` (mutual independence). |
| `thm_1_7_2` | Thm 1.7(2) | `IdentDistrib` of the increments for `k ≥ 1` with `k = 1`, and for `k ≤ 0` with `k = 0`. |
| `thm_1_7_3` | Thm 1.7(3) | `∃ c > 0, ∀ x ≥ 0, P[X(1) - X(0) ≤ -x] ≤ exp(-c x)` (`c` before `x`). |
| `thm_1_7_4` | Thm 1.7(4) | `∀ᵐ ω, ∀ k ≤ 0, X ω k - X ω (k-1) ≤ 1`. |
| `thm_1_8` | Thm 1.8 (L495-505), AUTO-8 | joint: both increments integrable with mean 0, and with ONE `c > 0` both tails `= c x^{-3/2} + o(x^{-3/2})` (`=o[atTop]`, `Real.rpow`). |
| `thm_1_10` | Thm 1.10 (L571-580) | `∀ p > 0`, failure probability of `n^{1/3}(log n)^{-5} ≤ max_{i≤j} sdp ≤ n^{1/3}(log n)^8` under `uniformMeandricSystem n` is `=O[atTop] n^{-p}`; vertices `MeandricPoint M` (`Fin (2n)`), `sdp` in the multigraph quiver (kinds: segment, upper arc, lower arc). |
| `thm_1_12` | Thm 1.12 (L637-650) | for every `(Ω,P,L,R)` with `IsTwoSidedPlanarBM L R P` (reused from the landed `Planar.lean`), same bound in the induced mated-CRT map `MatedCRTVertex (L · ω) (R · ω) 0 n` (Def 1.11 / (1.11) read literally with `sInf` over compact intervals). |
| `thm_6_1` | Thm 6.1 (L3626-3640) | `∃ c₃ c₄ > 0, ∀ n ≥ 2, ∀ C > 0`: `P[∃ i ≤ j ≤ n, sdp(u_i,u_j) ≥ C n^{1/3}(log n)²] ≤ c₃ exp(-c₄ C^{3/4})`, `u_i = MullinVertex.u xs ⟨i,_⟩` with `i : Fin (n+1)`. |
| `thm_6_2` | Thm 6.2 (L3809-3820), R1 | same for `ustWalkLaw n` (uniform quadrant excursions of length `2n`, `MullinVertex (List.ofFn w)`, all vertex pairs). |
| `thm_6_4` | Thm 6.4 (L3898-3910) | joint, one event `(1) ∧ (2)`, `∀ δ ∈ (0,1), ∃ A > 1, ∃ N, ∀ n ≥ N`, failure probability `≤ δ`; `V(m)`, `V̄(m)` as the vertex-id lists `lowerVertices`, `upperVertices` tested on `MullinVertex`; `u_0 = MullinVertex.u xs 0`. |
| `prop_7_1` | Prop 7.1 (L4242-4260) | `∀ p ≥ 0, ∃ c > 0`, one event of two clauses, `=O[atTop] n^{-p}`: `sdp_{DM_{0,n}}(i*,j*) ≥ sdp_{m_{0,n}}(u_i,u_j)` for `1 ≤ i < j ≤ n` (vertices `MatedVertex xs 0 n`, so `1 ≤ i ≤ n` is typed) and `sdp_{DM}(1*,n*) ≤ c log n (sdp(u_0,u_n)+1)`. |
| `prop_7_2` | Prop 7.2 (L4506-4530) | `∃` sequence of couplings (`IsCouplingSeq`: marginal laws of `Z`, `Z̃`, Brownian `L, R` on `[0,n]` via the landed `IsBrownianRealOn`, `L ⟂ R`, not necessarily a product) then `∀ p > 0, ∃ c > 0`, `CompEvent` fails with probability `=O[atTop] n^{-p}`; `CompEvent` is the two-sided comparison of `DM_{0,n}` with `IMS_{0,n}` (7.7) and with `G_{0,n}`. |
| `lemma_7_3` | Lemma 7.3 (L4579-4660) | standalone: `∀ b₀>0, b₁, p>0, ∃ c₀>0` (depending on `(p,b₀,b₁)` only) `∀` coupling sequences with `IsCouplingSeq ∧ KMTMoment b₀ b₁` (the paper's (7.8), in `lintegral` form) `∀ c ≥ c₀`, `¬GoodEvent` has probability `=O[atTop] n^{-p}`; condition (3) is `Infrastructure.Brownian.Cond3` as landed (count over cells inside `[0,n]`, AUTO-10), conditions (1),(2) with the Euclidean norm. |

### 1.1 Exact statements

**`prop_2_7`**

```lean
theorem prop_2_7 :
    (∀ xs : List Step, (mullinMap xs).IsMullin ∧ (mullinMap xs).size = xs.length ∧
      (mullinMap xs).encodingWalk = xs) ∧
    (∀ (D : Type) [DecidableEq D] (m : MMap D), m.IsMullin →
      m.encodingWalk.length = m.size ∧ MMap.Iso m (mullinMap m.encodingWalk))
```

**`lemma_2_10`**

```lean
theorem lemma_2_10 (n : ℕ) :
    (∀ (w w' : Fin n → Step) (m m' : MData MDart), mullinMap (List.ofFn w) = .proper m →
      mullinMap (List.ofFn w') = .proper m' → ∀ f : MDart → MDart, MData.IsUnmarkedIso f m m' →
        ∀ d ∈ m.dom, (d ∈ m.orient ↔ f d ∈ m'.orient)) ∧
    (∀ (w₀ : Fin n → Step) (i j : ℕ), i ≤ (mullinMap (List.ofFn w₀)).arcLen →
      j ≤ (mullinMap (List.ofFn w₀)).halfCount →
        (uniformWalk n)[| {w | (mullinMap (List.ofFn w)).UnmarkedIso (mullinMap (List.ofFn w₀))}]
            {w | (mullinMap (List.ofFn w)).vIdx = i ∧ (mullinMap (List.ofFn w)).eIdx = j} =
          ((((mullinMap (List.ofFn w₀)).arcLen + 1) * ((mullinMap (List.ofFn w₀)).halfCount + 1) : ℕ) : ℝ≥0∞)⁻¹)
```

**`lemma_2_18`**

```lean
theorem lemma_2_18 :
    (∀ ℓ r : ℕ, 0 < boltzC ℓ r ∧ boltzC ℓ r < ⊤) ∧
    (∀ r : ℕ, walkLaw (EEvent 0 r) ≠ 0 ∧ boltzC 0 r = 4 * walkLaw (EEvent 0 r) ∧
      (walkLaw[| EEvent 0 r]).map (fun ω => prefixList ω ((tauOf ω).toNat - 1)) = boltzmannLaw 0 r)
```

**`lemma_2_18_restricted`**

```lean
theorem lemma_2_18_restricted (ℓ r : ℕ) :
    walkLaw (EEvent ℓ r) ≠ 0 ∧
    (walkLaw[| EEvent ℓ r]).map (fun ω => prefixList ω ((tauOf ω).toNat - 1)) = boltzmannLawFirst ℓ r ∧
    4 * walkLaw (EEvent ℓ r) = ∑' w : List Step, firstPassageWeight ℓ r w
```

**`lemma_2_19`**

```lean
theorem lemma_2_19 (ℓ r s : ℕ) :
    (∀ w : List Step, IsA ℓ r w → ∀ P : List MDart, leftmostGeodesic w = some P →
      (∀ d, d ∈ (leftGeodesicMap w P).orient ↔ d ∈ leftRestrictedOrient w P) ∧
      (∀ d, d ∈ (rightGeodesicMap w P).orient ↔ d ∈ rightRestrictedOrient w P)) ∧
    (∀ a b : List Step,
      (boltzmannLaw ℓ r)[| {w | ∃ P, leftmostGeodesic w = some P ∧ P.length = s}]
          {w | ∃ P, leftmostGeodesic w = some P ∧ (leftGeodesicMap w P).encodingWalk = a ∧
            (rightGeodesicMap w P).encodingWalk = b} =
        (boltzmannLaw ℓ r)[| {w | ∃ P, leftmostGeodesic w = some P ∧ P.length = s}]
            {w | ∃ P, leftmostGeodesic w = some P ∧ (leftGeodesicMap w P).encodingWalk = a} *
          (boltzmannLaw ℓ r)[| {w | ∃ P, leftmostGeodesic w = some P ∧ P.length = s}]
            {w | ∃ P, leftmostGeodesic w = some P ∧ (rightGeodesicMap w P).encodingWalk = b})
```

**`prop_3_5`**

```lean
theorem prop_3_5 : ∀ᵐ ω ∂walkLaw, (simultaneousRunningMinTimes ω).Infinite
```

**`thm_1_5`**

```lean
theorem thm_1_5 :
    (∀ᵐ ω ∂walkLaw, ∃! X : ℤ → ℤ, IsBusemann ω X) ∧
    ∃ X : (ℕ → Step) → ℤ → ℤ, Measurable X ∧ ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)
```

**`thm_1_6`**

```lean
theorem thm_1_6 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    ∃ μ : ProbabilityMeasure DirectedDistances.Probability.CadlagLocalZero,
      IsStrictStableUpwardLevyLaw (3 / 2) (μ : Measure DirectedDistances.Probability.CadlagLocalZero) ∧
      TendstoInDistribution (fun (k : ℕ) (ω : ℕ → Step) => scalingPath (X ω) k) atTop
        DirectedDistances.Probability.wholeLineGlueZero (fun _ => walkLaw)
        ((μ : Measure DirectedDistances.Probability.CadlagLocalZero).prod
          (μ : Measure DirectedDistances.Probability.CadlagLocalZero))
```

**`thm_1_7_1`**

```lean
theorem thm_1_7_1 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    iIndepFun (fun (k : ℤ) (ω : ℕ → Step) => X ω k - X ω (k - 1)) walkLaw
```

**`thm_1_7_2`**

```lean
theorem thm_1_7_2 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    (∀ k : ℤ, 1 ≤ k →
      IdentDistrib (fun ω => X ω k - X ω (k - 1)) (fun ω => X ω 1 - X ω 0) walkLaw walkLaw) ∧
    (∀ k : ℤ, k ≤ 0 →
      IdentDistrib (fun ω => X ω k - X ω (k - 1)) (fun ω => X ω 0 - X ω (-1)) walkLaw walkLaw)
```

**`thm_1_7_3`**

```lean
theorem thm_1_7_3 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x → walkLaw.real {ω | ((X ω 1 - X ω 0 : ℤ) : ℝ) ≤ -x} ≤ Real.exp (-(c * x))
```

**`thm_1_7_4`**

```lean
theorem thm_1_7_4 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    ∀ᵐ ω ∂walkLaw, ∀ k : ℤ, k ≤ 0 → X ω k - X ω (k - 1) ≤ 1
```

**`thm_1_8`**

```lean
theorem thm_1_8 (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)) :
    (Integrable (fun ω => ((X ω 1 - X ω 0 : ℤ) : ℝ)) walkLaw ∧ ∫ ω, ((X ω 1 - X ω 0 : ℤ) : ℝ) ∂walkLaw = 0) ∧
    (Integrable (fun ω => ((X ω 0 - X ω (-1) : ℤ) : ℝ)) walkLaw ∧
      ∫ ω, ((X ω 0 - X ω (-1) : ℤ) : ℝ) ∂walkLaw = 0) ∧
    ∃ c : ℝ, 0 < c ∧
      ((fun x : ℝ => walkLaw.real {ω | x ≤ ((X ω 1 - X ω 0 : ℤ) : ℝ)} - c * x ^ (-(3 / 2 : ℝ)))
          =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) ∧
      ((fun x : ℝ => walkLaw.real {ω | ((X ω 0 - X ω (-1) : ℤ) : ℝ) ≤ -x} - c * x ^ (-(3 / 2 : ℝ)))
          =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
```

**`thm_1_10`**

```lean
theorem thm_1_10 (p : ℝ) (hp : 0 < p) :
    (fun n : ℕ => (uniformMeandricSystem n).real {M | ¬ (
        (∃ a b : MeandricPoint M, a.pt ≤ b.pt ∧
          ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5) ≤ sdpE a b) ∧
        (∀ a b : MeandricPoint M, a.pt ≤ b.pt →
          sdpE a b ≤ ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8)))})
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p)
```

**`thm_1_12`**

```lean
theorem thm_1_12 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L R : ℝ → Ω → ℝ) (hB : Infrastructure.Brownian.IsTwoSidedPlanarBM L R P) (p : ℝ) (hp : 0 < p) :
    (fun n : ℕ => P.real {ω | ¬ (
        (∃ a b : MatedCRTVertex (L · ω) (R · ω) 0 n, a.val ≤ b.val ∧
          ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) / (Real.log n) ^ 5) ≤ sdpE a b) ∧
        (∀ a b : MatedCRTVertex (L · ω) (R · ω) 0 n, a.val ≤ b.val →
          sdpE a b ≤ ENNReal.ofReal ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 8)))})
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p)
```

**`thm_6_1`**

```lean
theorem thm_6_1 : ∃ c₃ c₄ : ℝ, 0 < c₃ ∧ 0 < c₄ ∧ ∀ n : ℕ, 2 ≤ n → ∀ C : ℝ, 0 < C →
    walkLaw.real {ω | ∃ i j : Fin ((prefixList ω n).length + 1), i ≤ j ∧
        ENNReal.ofReal (C * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2) ≤
          sdpE (MullinVertex.u (prefixList ω n) i) (MullinVertex.u (prefixList ω n) j)} ≤
      c₃ * Real.exp (-(c₄ * C ^ (3 / 4 : ℝ)))
```

**`thm_6_2`**

```lean
theorem thm_6_2 : ∃ c₅ c₆ : ℝ, 0 < c₅ ∧ 0 < c₆ ∧ ∀ n : ℕ, 2 ≤ n → ∀ C : ℝ, 0 < C →
    (ustWalkLaw n).real {w | ∃ x y : MullinVertex (List.ofFn w),
        ENNReal.ofReal (C * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2) ≤ sdpE x y} ≤
      c₅ * Real.exp (-(c₆ * C ^ (3 / 4 : ℝ)))
```

**`thm_6_4`**

```lean
theorem thm_6_4 : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ A : ℝ, 1 < A ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    walkLaw.real {ω | ¬ (
      (∀ v : MullinVertex (prefixList ω n),
        v.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).lowerVertices →
          ∃ w : MullinVertex (prefixList ω n),
            w.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).upperVertices ∧
              sdpE v w ≤ ENNReal.ofReal (A * (n : ℝ) ^ (1 / 3 : ℝ))) ∧
      (∃ v : MullinVertex (prefixList ω n),
        v.val ∈ (MullinTriangulation.ofWalk (prefixList ω n)).lowerVertices ∧
          ENNReal.ofReal (A⁻¹ * (n : ℝ) ^ (1 / 3 : ℝ)) ≤ sdpE (MullinVertex.u (prefixList ω n) 0) v))} ≤ δ
```

**`prop_7_1`**

```lean
theorem prop_7_1 (p : ℝ) (hp : 0 ≤ p) : ∃ c : ℝ, 0 < c ∧
    (fun n : ℕ => walkLaw.real {ω | ¬ (
      (∀ a b : MatedVertex (prefixList ω n) 0 (prefixList ω n).length, a.val < b.val →
        sdpE (MullinVertex.u (prefixList ω n) ⟨a.val, Nat.lt_succ_of_le a.le_hi⟩)
            (MullinVertex.u (prefixList ω n) ⟨b.val, Nat.lt_succ_of_le b.le_hi⟩) ≤ sdpE a b) ∧
      (∀ a b : MatedVertex (prefixList ω n) 0 (prefixList ω n).length,
        a.val = 1 → b.val = (prefixList ω n).length →
          sdpE a b ≤ ENNReal.ofReal (c * Real.log n) *
            (sdpE (MullinVertex.u (prefixList ω n) 0)
              (MullinVertex.u (prefixList ω n) (Fin.last (prefixList ω n).length)) + 1)))})
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p)
```

**`prop_7_2`**

```lean
theorem prop_7_2 :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool) (L R : ∀ n, ℝ≥0 → Ω n → ℝ),
      IsCouplingSeq P Z S L R ∧
      ∀ p : ℝ, 0 < p → ∃ c : ℝ, 0 < c ∧
        (fun n : ℕ => (P n).real {ω | ¬ CompEvent n c (Z n ω) (S n ω) (L n · ω) (R n · ω)})
          =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p)
```

**`lemma_7_3`**

```lean
theorem lemma_7_3 (b₀ b₁ : ℝ) (hb₀ : 0 < b₀) (p : ℝ) (hp : 0 < p) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
      (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool) (L R : ∀ n, ℝ≥0 → Ω n → ℝ),
      IsCouplingSeq P Z S L R → KMTMoment P Z S L R b₀ b₁ →
      ∀ c : ℝ, c₀ ≤ c →
        (fun n : ℕ => (P n).real {ω | ¬ GoodEvent n c (Z n ω) (S n ω) (L n · ω) (R n · ω)})
          =O[atTop] fun n : ℕ => (n : ℝ) ^ (-p)
```

## 2. (b) The definition closure

### 2.1 Table (168 definitions, in dependency order = file order of `Surface.lean`)

"Source" is the `paper.txt` locator of the docstring; "meaning" is its first sentence. The F0a table
(`review/plans/surface-carriers.md` §2) has the longer departure notes for the F0a declarations; the new declarations are marked (new).

| # | name | kind | source | meaning |
|---|---|---|---|---|
| 1 | `Step` | inductive | L792-830 | A step of the Mullin walk: the four increments `(1,0)`, `(0,1)`, `(-1,0)`, `(0,-1)` of Definition 2.1, equation (2.2) |
| 2 | `Step.vec` | def | L792-830 | The increment of a step as a vector of `ℤ²` |
| 3 | `walkPos` | def | L792-830 | The positions `W(0), …, W(n)` of the walk with increments `xs`, started at the origin; the Mullin procedure only depends on the increments). |
| 4 | `prefixList` | def | L1817-1840 | The first `n` increments `W\|[0,n]` of an infinite walk, as a list. |
| 5 | `walkAt` | def | L1817-1840 | The position `W(n)` of the one-sided infinite walk with increments `Z 0, Z 1, …` (so that `W(j) - W(j-1)` is `Z (j-1)`), started at the origin. |
| 6 | `listWalkAt` | def | L792-830 | The position `W(j)` of the walk with increments `xs` (`W(j) = W(n)` for `j ≥ n = \|xs\|`), started at the origin. |
| 7 | `EdgeColor` | inductive | L880-895 | The colours of edges of a Mullin triangulation (Property (1),. |
| 8 | `TEdge` | structure | L792-860 | An edge of a Mullin triangulation: colour, tail vertex, head vertex and the step of the Mullin procedure at which it was created |
| 9 | `TTri` | structure | L792-860 | A triangle `Δ_j` of a Mullin triangulation: its three darts in the cyclic order of the face (interior on the left) and the step `j` at which it was ad |
| 10 | `MullinTriangulation` | structure | L792-940 | A finite Mullin triangulation `t_n` (Definition 2.1, as an append-only dart structure: the colour of each vertex (`true` = red; vertex `0` is `u_0`, v |
| 11 | `dartRev` | def | L792-860 | The reverse of a dart: `2k ↔ 2k+1` |
| 12 | `MullinTriangulation.init` | def | L797-800 | The triangulation `t_0`: one green edge `λ_0` from the red vertex `u_0` to the blue vertex `v_0`, which is the active edge (Definition 2.1,. |
| 13 | `MullinTriangulation.dtail` | def | L880-895 | The tail vertex of a dart |
| 14 | `MullinTriangulation.dhead` | def | L880-895 | The head vertex of a dart |
| 15 | `MullinTriangulation.dcol` | def | L880-895 | The colour of the edge carrying a dart |
| 16 | `MullinTriangulation.pushL` | def | L792-860 | Cases `(1,0)` and `(-1,0)`(ii) of Definition 2.1: add a red vertex `w`, an edge `u → w` of colour `c` (red or yellow) pushed on the left stack, and th |
| 17 | `MullinTriangulation.popL` | def | L792-860 | Case `(-1,0)`(i) of Definition 2.1: the preceding boundary edge `p` is red with endpoints `x`, `u`; add the green edge `x → v` closing a triangle and  |
| 18 | `MullinTriangulation.pushR` | def | L792-860 | Cases `(0,1)` and `(0,-1)`(ii) of Definition 2.1: add a blue vertex `w`, an edge `w → v` of colour `c` (blue or purple) pushed on the right stack, and |
| 19 | `MullinTriangulation.popR` | def | L792-860 | Case `(0,-1)`(i) of Definition 2.1: the following boundary edge `q` is blue with endpoints `y`, `v`; add the green edge `u → y` closing a triangle and |
| 20 | `MullinTriangulation.step` | def | L792-860 | One step `j` of the Mullin procedure (Definition 2.1,: the colour of the top of the relevant stack decides between pushing a new triangle and popping |
| 21 | `MullinTriangulation.ofWalk` | def | L792-860 | The Mullin triangulation `t_n` encoded by the walk with increments `xs` (`f₁` of Proposition 2.7; Definition 2.1): `t_0` followed by the steps `1, …,  |
| 22 | `MullinTriangulation.u` | def | L797-830 | The red endpoint `u_n` of the active edge `λ_n`. |
| 23 | `MullinTriangulation.lowerLeft` | def | L895-940 | The lower-left boundary `∂_{LL} t` (the yellow arc): the darts of the yellow edges on the boundary, clockwise from `u_0` (Property (2),. |
| 24 | `MullinTriangulation.upperRight` | def | L895-940 | The upper-right boundary `∂_{UR} t` (the blue arc): the darts of the blue edges on the boundary, clockwise from the active edge (Property (2),. |
| 25 | `MullinTriangulation.bdry` | def | L895-940 | The clockwise boundary cycle of the external face of `t` as a list of darts, starting at the starting edge `λ_0` (dart `1`): `λ_0`, the left arcs, the |
| 26 | `cycNext` | def | L895-940 | The successor of `d` in a cyclic list of darts (junk `0` if `d` is not in the list) |
| 27 | `MullinTriangulation.triOf` | def | L792-860 | The triangle containing a dart in its cyclic order, if any |
| 28 | `MullinTriangulation.phi` | def | L895-940 | The face permutation `φ`: the next dart around the face on the left (a triangle, or the external face whose boundary is `bdry`) |
| 29 | `MullinTriangulation.rotCW` | def | L895-940 | The vertex rotation: the next dart clockwise around the tail of `e`, `φ ∘ α` |
| 30 | `MDart` | abbrev | L985-1013 | The darts of the Mullin map `M̄` built from a Mullin triangulation (Definition 2.4,: `inl d` is a dart of a red or yellow edge of `t`, `inr j` is the  |
| 31 | `MullinTriangulation.isRY` | def | L985-1013 | Is the dart carried by a red or yellow edge (so that it is a dart of `T` in `M̄`)? Source:. |
| 32 | `TTri.darts` | def | L985-1013 | The darts of a triangle |
| 33 | `MullinTriangulation.ng` | def | L985-1013 | The non-green dart of a triangle (every triangle has exactly two green edges, Property (1)) |
| 34 | `MullinTriangulation.isBlueTri` | def | L985-1013 | Is the triangle blue or purple (its non-green edge has two blue vertices)? Source:. |
| 35 | `MullinTriangulation.tri` | def | L792-860 | The triangle `Δ_j` added at step `j ≥ 1` |
| 36 | `MullinTriangulation.redV` | def | L985-1013 | The unique red vertex of a triangle with a blue/purple edge |
| 37 | `MullinTriangulation.outD` | def | L985-1013 | The dart of a triangle leaving its red vertex (the dart whose rotation corner holds the half edge of a blue/purple triangle) |
| 38 | `MullinTriangulation.fuel` | def | L985-1013 | The recursion fuel for rotations: the number of darts of `t` plus a constant |
| 39 | `MullinTriangulation.nextFromAux` | def | L985-1013 | The next dart of `M̄` clockwise around the tail of the dart `e` of `t`, after `e`: green darts are skipped and a corner inside a blue/purple triangle  |
| 40 | `MullinTriangulation.nextFrom` | def | L985-1013 | `nextFromAux` with the fuel `fuel`: the first `M̄`-dart clockwise after the dart `e` of `t` |
| 41 | `MullinTriangulation.sig` | def | L985-1013 | The clockwise rotation `σ̂` of `M̄` (Definition 2.4) |
| 42 | `MullinTriangulation.alp` | def | L985-1013 | The edge involution `α̂` of `M̄`: red/yellow darts are reversed, the half edges of two blue/purple triangles sharing their blue/purple edge are paired |
| 43 | `MullinTriangulation.tailM` | def | L985-1013 | The vertex (red vertex of `t`) at the tail of a dart of `M̄` |
| 44 | `MullinTriangulation.headM` | def | L985-1013 | The vertex at the head of a dart of `M̄` (the tail of its reverse; for a half edge the tail) |
| 45 | `MullinTriangulation.inT` | def | L985-1013 | The spanning tree `T` of `M̄`: the red and yellow darts (yellow edges are red in `M̄`) |
| 46 | `MullinTriangulation.mdarts` | def | L985-1013 | All darts of `M̄`: the red and yellow darts of `t` and one half-edge dart per blue/purple triangle (Definition 2.4) |
| 47 | `MullinTriangulation.sigInv` | def | L985-1013 | The inverse `σ̂⁻¹` of the clockwise rotation (junk identity outside the darts of `M̄`) |
| 48 | `MullinTriangulation.startM` | def | L985-1013 | The corner `C¹` of the external face of `M̄` containing the starting edge `λ_0`, named by the dart following it clockwise (Definition 2.4,. |
| 49 | `MullinTriangulation.endM` | def | L985-1013 | The corner `C²` of the external face of `M̄` containing the active edge `λ_n`, named by the dart following it clockwise (Definition 2.4,. |
| 50 | `MullinTriangulation.vidx` | def | L985-1013 | The index along `ba` of the marked vertex `v̄`: the number of yellow edges of the arc `ba` (`v̄` is the common vertex of the yellow and red arcs; `x¹` |
| 51 | `MullinTriangulation.ebar` | def | L985-1013 | The marked half edge `ē`: the half edge of the last blue triangle incident to `∂t` when going clockwise from the active edge, i.e |
| 52 | `iterList` | def | — | The first `n` iterates `x, f x, …, f^{n-1} x` (computed in one pass); used for the bounded loops of the contour exploration, boundary arcs, orbits and |
| 53 | `MData` | structure | L985-1013 | The data of a Mullin map `(M̄, T, C¹, C², v̄, ē)` (Definition 2.4, in intrinsic form (Definition 2.5): a finite set `dom` of darts with the edge invol |
| 54 | `MMap` | inductive | L1579-1600 | A Mullin map: either the one-vertex map of size 0 (a Boltzmann sample for `ℓ = r = 0`, the left geodesic map when `x¹ = x²`; its encoding walk is empt |
| 55 | `MData.phi` | def | L1053-1065 | The face permutation `φ̂ = σ̂ ∘ α̂` (the next dart around the face on the left) |
| 56 | `MData.cstep` | def | L1053-1065 | One step of the contour exploration: from the state `x` (the next dart met going counterclockwise) visit the tree edge to its head if `x ∈ T`, otherwi |
| 57 | `MData.contour` | def | L1053-1065 | The contour exploration `η` of a Mullin map: the darts visited or crossed, in order, starting from the corner `C¹` and stopping when the next state is |
| 58 | `MData.baSeg` | def | L985-1013 | The clockwise boundary arc `ba` of `∂M̄` from the apex of `C¹` to the apex of `C²`, as the list of its darts (empty if `C¹ = C²`; Definition 2.4(3),. |
| 59 | `MData.restSeg` | def | L1066-1077 | The boundary segment of the external face clockwise from `C²` to `C¹` (the whole boundary cycle if `C¹ = C²`): the part of `∂M̄` that carries all the  |
| 60 | `MData.halves` | def | L1066-1077 | The half edges of `M̄` met when going clockwise from `C²` around the boundary, in order (the darts of `restSeg` fixed by `α̂`) |
| 61 | `MData.encodingWalk` | def | L1083-1100 | The encoding walk `f₃(m)` (Definition 2.6,; Proposition 2.7): the `j`-th step is read off the `j`-th visit or crossing of the contour exploration |
| 62 | `MData.size` | def | L1014-1020 | The size `s(m)` of a Mullin map: twice the number of edges plus the number of half edges minus the number of edges of `ba` (Definition 2.5,. |
| 63 | `MMap.size` | def | L1014-1020 | The size of a Mullin map (`0` for the point map) |
| 64 | `MMap.encodingWalk` | def | L1083-1100 | The encoding walk `f₃` of a Mullin map (empty for the point map; Definition 2.6) |
| 65 | `MData.orbit` | def | L1014-1020 | The orbit list of `f` through `x` (long enough to contain the whole orbit of a permutation of `dom`) |
| 66 | `MData.orbKey` | def | L1014-1020 | A canonical index of the orbit of `f` through `x`: the least position in `dom` of an element of the orbit |
| 67 | `MData.orbCount` | def | L1014-1020 | The number of orbits of `f` on `dom` |
| 68 | `MData.treeReach` | def | L1014-1020 | The darts of the vertices reachable from the vertex of `c1` through edges of the tree `T`: `dom.length` rounds of closure under `T`-edges |
| 69 | `MData.IsMullin` | def | L1014-1020 | The intrinsic definition of a Mullin map (Definition 2.5,, with the repair AUTO-3: `ba` is a simple path): `dom` has no repeated dart and is closed un |
| 70 | `MMap.IsMullin` | def | L1014-1020 | A Mullin map in the intrinsic sense: the point map, or proper data satisfying `MData.IsMullin` (Definition 2.5; D1A-7) |
| 71 | `MData.IsUnmarkedIso` | def | L1204 | `f` is an isomorphism of the unmarked data `(M̄, T, C¹, C²)` of two Mullin data: a bijection of the dart sets commuting with the rotation, the edge in |
| 72 | `MData.IsIso` | def | L1112-1134 | `f` is an isomorphism of Mullin data `m₁ → m₂`: an isomorphism of the unmarked data (`MData.IsUnmarkedIso`) preserving also the marked index and the m |
| 73 | `MData.Iso` | def | L1112-1134 | Two Mullin data are isomorphic. |
| 74 | `MMap.Iso` | def | L1112-1134 | Two Mullin maps are isomorphic: both are the point map, or both proper and isomorphic |
| 75 | `MMap.UnmarkedIso` | def | L1204 | Two Mullin maps have isomorphic unmarked data `(M̄, T, C¹, C²)`: both are the point map, or both proper with an isomorphism of the unmarked data (Lemm |
| 76 | `MMap.vIdx` | def | L1204 | The index of the marked vertex `v̄` along the arc `ba` of a Mullin map, `0 ≤ · ≤ \|ba\|` (`0` for the point map; Lemma 2.10,. |
| 77 | `MMap.eIdx` | def | L1204 | The index of the marked half edge `ē`: `0` if `ē` is empty (and for the point map), otherwise `1 +` its rank among the half edges met clockwise from ` |
| 78 | `MMap.arcLen` | def | L1204 | The number `\|ba\|` of edges of the arc `ba` of a Mullin map (`0` for the point map; the arc has `\|ba\| + 1` vertices; Lemma 2.10,. |
| 79 | `MMap.halfCount` | def | L1204 | The number of half edges of a Mullin map (`0` for the point map; Lemma 2.10,. |
| 80 | `MullinTriangulation.toData` | def | L985-1013 | The literal Mullin map of a nonempty Mullin triangulation as intrinsic data (Definition 2.4,: the darts `MullinTriangulation.mdarts`, `α̂`, `σ̂`, `σ̂⁻ |
| 81 | `mullinMap` | def | L985-1013 | The Mullin map `m_n = f₂(f₁(xs))` encoded by the walk with increments `xs` (Definitions 2.1, 2.4; Proposition 2.7): the point map for the empty walk |
| 82 | `MData.lowerLeft` | def | L1066-1077 | The lower-left boundary `∂_L m` of a Mullin map: the edges of `ba` before `v̄` (as darts, in order along `ba`;. |
| 83 | `MData.upperLeft` | def | L1066-1077 | The upper-left boundary `∂^L m`: the edges of `ba` after `v̄`. |
| 84 | `MData.upperRight` | def | L1066-1077 | The upper-right boundary `∂^R m`: the half edges visited up to and including `ē` when going clockwise from `C²` (none if `ē` is empty;. |
| 85 | `MData.lowerRight` | def | L1066-1077 | The lower-right boundary `∂_R m`: the half edges visited after `ē` (all of them if `ē` is empty;. |
| 86 | `MData.orient` | def | L1157-1204 | The orientation `E_m` of a Mullin map (Definition 2.9,, as the list of oriented darts: both darts of a tree edge outside `ba`; the dart of `ba` along  |
| 87 | `MMap.orient` | def | L1157-1204 | The orientation `E_m` of a Mullin map (`[]` for the point map; Definition 2.9,. |
| 88 | `orientation` | def | L1157-1204 | The oriented darts of the directed Mullin map `(m_n, E_{m_n})` encoded by the walk `xs` |
| 89 | `MullinVertex` | structure | L239-260 | The vertices of the Mullin map `m_n` encoded by `xs`: the red vertices of `t_n` (vertex `0 = u_0` is always red) |
| 90 | `instQuiverMullinVertex` | instance | L1157-1204 | The directed Mullin map `(m_n, E_{m_n})` (Definition 2.9) as a quiver on its vertices: one arrow for each oriented dart (doubly oriented edges give tw |
| 91 | `MullinVertex.u` | def | L797-830 | The vertex `u_t` of `m_n`, `0 ≤ t ≤ n`: the red endpoint of the `t`-th active edge `λ_t`; the index is a `Fin (n+1)`, so no out-of-range value is obse |
| 92 | `MullinTriangulation.lowerVertices` | def | L1278-1300 | The set `V(m)` of vertices (`LV` in the paper's notation `V(m)`,: `x¹` together with the vertices incident to an edge of `∂_L m` or a half edge of `∂_ |
| 93 | `MullinTriangulation.upperVertices` | def | L1278-1300 | The set `V̄(m)` of vertices (`UV` in the paper's notation `V̄(m)`,: `x²` together with the vertices incident to an edge of `∂^L m` or a half edge of ` |
| 94 | `MullinVertex.dist` | def | L239-260 | The directed distance `sdp` between two vertex ids of the directed Mullin map of `xs`, as a natural number, `none` if it is infinite (no directed path |
| 95 | `MullinTriangulation.firstIn` | def | L1450-1470 | The first dart of the list `S` met by `z, σ̂ z, σ̂² z, …` (the first element of `S` clockwise at or after `z` around its vertex) |
| 96 | `geodesicArrows` | def | L1450-1470 | The arrows of `E_m` lying on some directed geodesic from vertex `x` to vertex `y`, for a distance function `dist` (`none` = infinite; instantiated wit |
| 97 | `leftmostBoundaryArcWith` | def | L1450-1470 | The leftmost directed geodesic from `x¹ = u_0` to `x² = u_n` of the directed Mullin map of `xs`, for the distance function `dist`, in the literal form |
| 98 | `leftmostGeodesic` | def | L1450-1470 | The leftmost directed geodesic from `x¹` to `x²` of the directed Mullin map of `xs` (Definition 2.14), as its list of arrows |
| 99 | `MDart.key` | def | L1470-1530 | The key of a dart of `M̄` (an injective encoding into `ℕ`) |
| 100 | `MullinTriangulation.phiM` | def | L1470-1530 | The face permutation `φ̂ = σ̂ ∘ α̂` of `M̄` |
| 101 | `MullinTriangulation.faceId` | def | L1470-1530 | A canonical identifier of the face of `M̄` on the left of a dart: the least key in its `φ̂`-orbit |
| 102 | `MullinTriangulation.edgeId` | def | L1470-1530 | A canonical identifier of the edge or half edge of a dart of `M̄` |
| 103 | `MullinTriangulation.floodFaces` | def | L1470-1530 | The faces of `M̄` reachable from the face `start` by dual steps across full edges whose identifier is not in `blocked` (flood fill over the dual map;  |
| 104 | `MullinTriangulation.sigOn` | def | L1470-1530 | The restriction of the clockwise rotation to a set `S` of darts: the first dart of `S` clockwise after `z` (junk `z` if none) |
| 105 | `MullinTriangulation.sigInvOn` | def | L1470-1530 | The inverse of the restricted rotation on `S` (junk identity outside `S`) |
| 106 | `geodesicCutMaps` | def | L1470-1530 | The left and right geodesic maps `(m^L, m^R)` of the Mullin map of `xs` cut by the directed geodesic `P` from `x¹` to `x²` (given by its arrows), Defi |
| 107 | `leftGeodesicMap` | def | L1470-1530 | The left geodesic map `m^L` of the Mullin map of `xs` cut by the directed geodesic `P` from `x¹` to `x²` (Definition 2.15) |
| 108 | `rightGeodesicMap` | def | L1470-1530 | The right geodesic map `m^R` of the Mullin map of `xs` cut by the directed geodesic `P` from `x¹` to `x²` (Definition 2.15; `P` itself is singly orien |
| 109 | `IsA` | def | L1579-1600 | The weight support `A_{ℓ,r}`: walks ending at the simultaneous running minimum `(-ℓ,-r)`, i.e |
| 110 | `instMeasurableSpaceListStep` | instance | L1579-1600 | The measurable structure on lists of steps (all subsets are measurable) |
| 111 | `boltzWeight` | def | L1579-1600 | The Boltzmann weight `4^{-\|w\|}` of the encoding walk `w` of a Mullin map with `#∂_L = ℓ`, `#∂_R = r`, `#∂^L = #∂^R = 0` (Definition 2.17,; zero off `A |
| 112 | `boltzC` | def | L1579-1600 | The normalizing constant `C_{ℓ,r} = ∑_{w ∈ A_{ℓ,r}} 4^{-\|w\|}` of Definition 2.17 (the sum of the Boltzmann weights over all encoding walks; never thro |
| 113 | `boltzmannLaw` | def | L1579-1600 | The Boltzmann law of parameter `(ℓ,r)` on the encoding walks of Mullin maps (Definition 2.17,: the probability of `w` is `4^{-\|w\|} 1{w ∈ A_{ℓ,r}} / C_ |
| 114 | `hitTimeL` | def | L2380-2400 | The first time `n` with `L(n) = -k` of the infinite walk (`τ_k` of equation (4.1),, `none` if there is none. |
| 115 | `hitTimeR` | def | L2380-2400 | The first time `n` with `R(n) = -k` of the infinite walk (`η_k` of equation (4.1),, `none` if there is none. |
| 116 | `FutureVertex` | structure | L1879-1905 | A vertex of the FUI Mullin map `m_{0,∞}`: a red vertex id of some `t_{0,n}` (vertex `0 = u_0` is always red) |
| 117 | `instQuiverFutureVertex` | instance | L1880-1950 | The directed FUI Mullin map `(m_{0,∞}, E_{0,∞})` as a quiver: the orientation `E_{0,∞}` is the increasing union of the orientations `E_{0,n}` (stable  |
| 118 | `xVertex` | def | L378-416 | The vertex `x_k` of the directed FUI Mullin map as an element of `FutureVertex`, for `k ∈ ℤ` (`none` iff it does not exist, i.e |
| 119 | `IsSimultaneousRunningMin` | def | L2036-2050 | The time `n ≥ 1` is a simultaneous running minimum time of the walk: both coordinates of `W(n)` are at their running minima (Definition 3.3, equation  |
| 120 | `simultaneousRunningMinTimes` | def | L2036-2050 | The set `S` of simultaneous running minimum times (Definition 3.3,. |
| 121 | `MullinTriangulation.dualEdge` | def | L4187-4240, L4400-4425 | The triangles `Δ_a, Δ_b` (`a < b`) incident to the two darts of edge `k` of a Mullin triangulation, if both darts lie in a triangle (edge `k` is then  |
| 122 | `MatedVertex` | structure | L4187-4240, L4400-4425 | The vertices `i*` (`lo < i ≤ hi`) of the induced discrete mated map `t*_{lo,hi}` of the walk `xs`, `Universality.tex` Section 7.1): the triangles `Δ_i |
| 123 | `instQuiverMatedVertex` | instance | L4187-4240, L4400-4425 | The (directed) induced discrete mated map `t*_{lo,hi}` of the walk `xs`: a multigraph with one arrow `i* → j*` (`i < j`) for every edge of the dual cu |
| 124 | `ArcDiagram` | def | L556-575 | An arc diagram of size `n` (Definition 1.9,: a non-crossing perfect matching of `{1, …, 2n}`, here of `Fin (2n)`, as a fixed-point-free involution wit |
| 125 | `MeandricSystem` | def | L556-575 | A meandric system of size `n` (Definition 1.9): a pair of an upper and a lower arc diagram |
| 126 | `MeandricPoint` | structure | L556-575 | The points `1, …, 2n` of a meandric system, as the vertices of the planar map `MS_n` (Definition 1.9) |
| 127 | `instQuiverMeandricPoint` | instance | L556-575 | The directed meandric system `(MS_n, E_{MS_n})` (Definition 1.9, as a quiver on the points `{1, …, 2n}`: an arrow `a → b` with `a < b` for each of the |
| 128 | `IsMeandricArc` | def | L4455-4485 | The two points `i < j` of `ℤ` are joined by an arc of the infinite arc diagram of the walk `S : ℤ → ℤ` (equation (7.7), `Universality.tex` Section 7.1 |
| 129 | `OpenMeandricVertex` | structure | L4455-4485 | The vertices `lo < k ≤ hi` of the induced open meandric system `IMS_{lo,hi}` of the pair of walks `(SL, SR)`. |
| 130 | `instQuiverOpenMeandricVertex` | instance | L4455-4485 | The directed induced open meandric system `(IMS_{lo,hi}, E_{IMS_{lo,hi}})` of a pair `(SL, SR)` of two-sided walks (equation (7.7),: the subgraph of t |
| 131 | `instMeasurableSpaceStep` | instance | L792-830 | The measurable structure on `Step` (all subsets are measurable) |
| 132 | `instMeasurableSingletonClassStep` | instance | L792-830 | Every singleton of `Step` is measurable |
| 133 | `instFintypeStep` | instance | L792-830 | `Step` is a finite type (written by hand: `deriving Fintype` is unavailable in module files) |
| 134 | `uniformStep` | def | L792-830 | The uniform law on the four steps `(±1,0)`, `(0,±1)` of the simple random walk on `ℤ²`, `L1817-1840`). |
| 135 | `instIsProbabilityMeasureUniformStep` | instance | L792-830 | `uniformStep` is a probability measure |
| 136 | `walkLaw` | def | L1817-1840 | The law of the one-sided infinite simple random walk `Z = (L, R) : ℤ≥0 → ℤ²` started at `(0,0)`, as the law of its increments on the canonical space ` |
| 137 | `instIsProbabilityMeasureWalkLaw` | instance | L1817-1840 | `walkLaw` is a probability measure |
| 138 | `uniformWalk` | def | L1204-1220 | The law of the first `n` steps of a simple random walk on `ℤ²` as a measure on `Fin n → Step`: the uniform Mullin map of size `n` is the Mullin map of |
| 139 | `IsQuadrantExcursion` | def | L858-908 | Quadrant excursions of length `m`: walks of `m` steps that stay in the closed first quadrant and end at `(0,0)`. |
| 140 | `ustWalkLaw` | def | L858-908 | The law of the encoding walk of the directed UST map with `n` edges (ruling R1;, `L303`): the uniform law on the quadrant excursions of length `2n`. |
| 141 | `instMeasurableSpaceMeandricSystem` | instance | L556-575 | The measurable structure on meandric systems of a given size (all subsets are measurable) |
| 142 | `uniformMeandricSystem` | def | L556-575 | The uniform law on meandric systems of size `n` (Definition 1.9,: the uniform law on the pairs (upper, lower) of arc diagrams of size `n`. |
| 143 | `sdpE` | abbrev | L239-260 | The shortest directed distance `sdp` as an element of `ℝ≥0∞` (`⊤` for unreachable endpoints), so that real bounds compare correctly with infinite dist |
| 144 | `matedCond` | def | L598-615 | The edge condition (1.11) of the infinite `√2`-mated-CRT map for one Brownian coordinate `B` and two integer points `i, j`: `inf_{[i-1,i]} B ∨ inf_{[j |
| 145 | `MatedCRTVertex` | structure | L598-640 | The vertices `lo < k ≤ hi` of the induced `√2`-mated-CRT map `G_{lo,hi}` of a pair `(L, R)` of paths (Definition 1.11,. |
| 146 | `instQuiverMatedCRTVertex` | instance | L598-640 | The directed induced `√2`-mated-CRT map `(G_{lo,hi}, E_{G_{lo,hi}})` of a pair `(L, R)` of paths (Definition 1.11, as a quiver: an arrow `a → b` (`a < |
| 147 | `MatedVertex.toMatedCRT` | def | L4187-4240 | The vertex `i` of `G_{0,n}` corresponding to the vertex `i*` of the discrete mated map `t*_{0,n}` (the same integer; Section 7.1,. |
| 148 | `MatedVertex.toOpenMeandric` | def | L4455-4485 | The vertex `i` of `IMS_{0,n}` corresponding to the vertex `i*` of the discrete mated map `t*_{0,n}` (the same integer; Section 7.1,. |
| 149 | `signWalk` | def | L4455-4485 | The position at time `k ∈ ℤ` of the simple random walk on `ℤ` with steps `±1` given by `ε` (`+1` for `true`; empty sum, `0`, for `k ≤ 0`): the coordin |
| 150 | `uniformSignPair` | def | L4506-4530 | The uniform law on the four steps `(±1, ±1)` of the pair `Z̃` of independent simple random walks on `ℤ` (Proposition 7.2,. |
| 151 | `eucl` | def | L4579-4640 | The Euclidean distance on `ℝ²` (the norm `\|·\|` of equations (7.9)-(7.12),. |
| 152 | `IsCouplingSeq` | structure | L4506-4530 | A sequence of couplings of `Z\|[0,n]` (a simple random walk on `ℤ²`), `Z̃\|[0,n]` (a pair of independent simple random walks on `ℤ`) and `B\|[0,n]` (a pl |
| 153 | `KMTMoment` | def | L4579-4600 | The exponential-moment property (7.8) of a sequence of couplings: for the two walks `√2 Z` and `Z̃`, `E[exp(b₀ max_{j ≤ n} \|· (j) - B(j)\|)] ≤ C n^{b₁} |
| 154 | `CompEvent` | def | L4506-4530 | The event of Proposition 7.2 at level `n` and constant `c`: for all `1 ≤ i < j ≤ n`, `c⁻¹ (log n)⁻³ sdp_{DM_{0,n}}(i*, j*) ≤ sdp_{IMS_{0,n}}(i, j) ≤ c |
| 155 | `GoodEvent` | def | L4579-4660 | The good event `E^n(c)` of Lemma 7.3, conditions (7.9)-(7.13); [GHS20, Lemma 2.2]): (1) for every integer `j ≤ n`, `\|√2 Z(j) - B(j)\|` and `\|Z̃(j) - B( |
| 156 | `IsMinOver` | def | L1603-1640 | The condition `a = min_{0 ≤ j ≤ m} f j` on an integer sequence. |
| 157 | `IsTauCandidate` | def | L1603-1640 | The time `n ≥ 1` satisfies condition (2.20) of Lemma 2.18: `L(n) = min_{0≤j≤n-1} L(j) - 1` and `R(n) = min_{0≤j≤n} R(j)`. |
| 158 | `tauOf` | def | L1603-1640 | The time `τ` of Lemma 2.18: the smallest `n ∈ ℤ₊` satisfying (2.20), `⊤` if there is none. |
| 159 | `EEvent` | def | L1603-1640 | The event `E_{ℓ,r} = {τ < ∞, L(τ-1) = -ℓ, R(τ) = -r}` of equation (2.21). |
| 160 | `FirstPassage` | def | L1603-1640 | The walks `w` of length `n` that are the prefix `Z\|[0,τ-1]` of some walk with `τ = n + 1` on `E_{ℓ,r}` (first-passage walks, Lemma 2.18,. |
| 161 | `firstPassageWeight` | def | L1603-1640 | The weight `4^{-\|w\|}` of a first-passage walk, `0` otherwise (Lemma 2.18,. |
| 162 | `boltzmannLawFirst` | def | L1603-1640 | The Boltzmann law restricted to first-passage walks (the conditional law of Lemma 2.18 given `E_{ℓ,r}`,; it equals `boltzmannLaw ℓ r` for `ℓ = 0` only |
| 163 | `leftRestrictedOrient` | def | L1470-1530 | The orientation `E^L` of the left geodesic map cut by the directed geodesic `P`, as a set of darts of the left map: the restriction to the left map of |
| 164 | `rightRestrictedOrient` | def | L1470-1530 | The orientation `E^R` of the right geodesic map cut by the directed geodesic `P`, as a set of darts of the right map: the restriction to the right map |
| 165 | `IsBusemann` | def | L436-445 | The predicate of Theorem 1.5 on a function `X : ℤ → ℤ`: `X 0 = 0`, and for all `k, k' ∈ ℤ` and every sequence `(w_j)` of distinct vertices of `M_{0,∞} |
| 166 | `evalAt` | def | L454-462 | The value at time `t` of a cadlag path on `[0,∞)` (`0` is used for `t < 0`, so that this is a total function; only `t ≥ 0` is observed;. |
| 167 | `IsStrictStableUpwardLevyLaw` | structure | L454-462 | `μ` is the law, on cadlag paths `[0,∞) → ℝ` started at `0`, of a strictly `α`-stable mean zero Lévy process with only upward jumps (Theorem 1.6,: inde |
| 168 | `scalingPath` | def | L454-462 | The rescaled floor path `t ↦ k^{-2/3} X(⌊k t⌋)` of a function `X : ℤ → ℤ` as a cadlag path on `ℝ`, with `k` replaced by `k + 1` so that the scale is p |

New in F0b (not in F0a): `listWalkAt`, `MData.IsUnmarkedIso`, `MMap.UnmarkedIso`, `MMap.vIdx`, `MMap.eIdx`, `MMap.arcLen`, `MMap.halfCount`,
`MMap.orient`, and all of Part 2: `instMeasurableSpaceStep`, `instMeasurableSingletonClassStep`, `instFintypeStep`, `uniformStep`,
`walkLaw`, `uniformWalk`, `IsQuadrantExcursion`, `ustWalkLaw`, `instMeasurableSpaceMeandricSystem`, `uniformMeandricSystem`, `sdpE`,
`matedCond`, `MatedCRTVertex` (+ `instQuiverMatedCRTVertex`, `MatedVertex.toMatedCRT`, `MatedVertex.toOpenMeandric`), `signWalk`, `uniformSignPair`,
`eucl`, `IsCouplingSeq`, `KMTMoment`, `CompEvent`, `GoodEvent`, `IsMinOver`, `IsTauCandidate`, `tauOf`, `EEvent`, `FirstPassage`,
`firstPassageWeight`, `boltzmannLawFirst`, `leftRestrictedOrient`, `rightRestrictedOrient`, `IsBusemann`, `evalAt`,
`IsStrictStableUpwardLevyLaw`, `scalingPath`, and the proof-bearing instances `instIsProbabilityMeasureUniformStep`,
`instIsProbabilityMeasureWalkLaw` (these two are consumed by the statements as type-class arguments and are kept; they have complete
proofs, no `sorry`). Reused, not redefined: `Infrastructure.Brownian.{IsTwoSidedPlanarBM, Cond3, IsBrownianRealOn}` (landed, sorry-free).

### 2.2 Changes to F0a declarations

* `leftmostGeodesicWith` (greedy) is **dropped from the surface** (moved to the tests as `greedyLeftmostWith`, still compared with the greedy
  oracle). "The leftmost directed geodesic" is now the literal boundary arc: `leftmostBoundaryArcWith dist xs` (cleaned: `some []` when
  `u_0 = u_n`, the empty arc; F0a returned `none` there), `leftmostGeodesic xs := leftmostBoundaryArcWith (MullinVertex.dist xs) xs`.
  The oracle handler for S2 was changed accordingly (`B` is the empty string at `sdp = 0`).
* `MullinVertex.u xs (t : Fin (xs.length + 1))` (F0a: `t : ℕ`, junk `u_0` beyond `n`): index typed (AUTO-12).
* `MData.IsIso` is now `IsUnmarkedIso ∧ vidx ∧ ebar` (same meaning, one extra named conjunct; used by Lemma 2.10).
* Everything else is byte-identical to `Carriers.lean` of F0a except that the three `inductive`s are now accepted by the freeze tool.

### 2.3 Dropped declarations (54 of F0a's 176; each stays in `Carriers.lean` / `surface/Carriers.lean` as design material)

AUTO-12 (Def 3.7 / Def 4.1 / Prop 4.4 objects): `IsRotInf`, `IsAlpInf`, `rotIterInf`, `IsFirstInfFrom`, `InfDirectedPath`, `InfDirectedPath.IsGeodesic`,
`infGeodesicArrows`, `IsInfStartDart`, `IsLeftmostInfGeodesic`, `RDart`, `RDart.rev`, `futureTriBirth`, `futureRFace`, `futureYellowDart`,
`futurePurpleDart`, `RInBoundary`, `RInPath`, `RInI`, `RReach`, `MDart.toR`, `InLeftSet`, `InRightSet`, `InfGeodesicMap`, `leftInfGeodesicMap`,
`rightInfGeodesicMap`, `DMapClass`, `canonOrder`, `canonDMap`, `futureOrigin`, `leftmostInfGeodesic0`, `finiteSubMap`, `leftGeoSub`, `rightGeoSub`.
Not needed by any anchor: the Section 2.7 window machinery (`windowList`, `shiftWalk`, `shiftedMap`, `shiftedTriangulation`, `windowArrows`,
`futureWindowArrows`, `MullinTriangulation.timePair`: AUTO-4 is a lemma about time labels, no anchor mentions them; `timePair` stays in the tests),
Def 3.1 (`IsCriticalEdge`, `IsBoundaryCutVertex`), `xVertexId`, `yVertexId`, `simultaneousRunningMinTime` (`T_k`, only `S` is needed for Prop 3.5),
`futureMullinTriangulation`, `futureMullinMap`, `IsDirectedGeodesic`, `MullinVertex.pathDarts`, `leftmostGeodesicWith` (greedy),
the triangulation-level arcs `MullinTriangulation.upperLeft`, `.lowerRight`, `.v` (the map-level `MData.*` arcs are used), and `instFiniteArcDiagram`.

### 2.4 Remaining junk lookups (AUTO-12: "document each")

All are internal to the Mullin procedure on `MullinTriangulation.ofWalk xs` or to the iso/arc machinery; none is reachable from a public index.
Public indices are typed: `u_i` (`Fin (n+1)`), `MatedVertex`/`MatedCRTVertex`/`OpenMeandricVertex` (proof-carrying), `MeandricPoint` (`Fin (2n)`).

| where | lookup | why it is in range |
|---|---|---|
| `walkAt`, `listWalkAt`, `IsA`, `IsQuadrantExcursion` | `getLastD (0,0)` of `walkPos _` | `walkPos` is a `scanl`: never empty, default unobservable |
| `MullinTriangulation.dtail`, `dhead`, `dcol` | `s.edges[d/2]!` | called only on darts of the same triangulation (`d < 2·#edges`) |
| `MullinTriangulation.tri` | `s.tris[j-1]!` | called with `1 ≤ j ≤ #tris` |
| `cycNext` | `l[(findIdx + 1) % l.length]!` | `d ∈ l` (the boundary cycle contains its darts); `l` nonempty |
| `MullinTriangulation.ng`, `redV`, `outD` | `(find? …).getD 0` | every triangle has a non-green dart, a red vertex and a dart leaving it (Property (1)) |
| `MullinTriangulation.sigInv`, `sigOn`, `sigInvOn`, `firstIn`-based `getD z` | identity outside the domain / empty set | used on darts of the map; `S` nonempty at the call sites of the leftmost arc |
| `MData.encodingWalk`, `orient`, `MMap.eIdx`, `upperRight`, `lowerRight` | `List.idxOf` (length if absent) | guarded by membership (`ba.contains x`, `x` a half edge of `restSeg`, `ē ∈ halves` by `IsMullin`) |
| `MullinVertex.u` | `else ⟨0, _⟩` branch | `u_t` is a red vertex of `t_t` (lemma); the branch is never taken |
| `MData.contour`, `baSeg`, `restSeg`, `orbit`, `treeReach`, `MullinTriangulation.floodFaces`, `firstIn` | bounded iteration (`dom.length` rounds) | agrees with the paper's loops on Mullin data (tested n ≤ 8) |
| `geodesicCutMaps` | `(.point, mullinMap xs)` branch | only for `P = []` (`x¹ = x²`) or a non-geodesic `P`; Lemma 2.19 only applies it to `P = leftmostGeodesic w` |
| `MullinVertex.dist` | `none` for non-vertex ids | consulted only on ids of vertices of the same map |
| `tauOf` | `.toNat` of `⊤` in `lemma_2_18*` | only off `E_{ℓ,r}`, where the conditional measure is `0` |


## 3. (c) Non-vacuity map

For every anchor with a premise (hypothesis, parameter predicate, or a probability/uniform law that could be the zero measure):

| anchor | premise or law that could be vacuous | existing / planned theorem that makes it satisfiable |
|---|---|---|
| `thm_1_6`, `thm_1_7_1..4`, `thm_1_8` | `∃ X` measurable with `∀ᵐ ω, IsBusemann ω (X ω)` (AUTO-8): without it all five are vacuous, and the constant `0` is not such an `X` (Thm 1.7(3), 1.8 force nonzero increments) | `thm_1_5` itself (second conjunct); must precede Thms 1.6-1.8 in the graph. Thm 1.6's conclusion also asserts `∃ μ` nondegenerate (`nondegenerate`), so the zero process does not satisfy it |
| `thm_1_12` | `IsTwoSidedPlanarBM L R P` | landed: `Infrastructure.Brownian.exists_twoSidedPlanarBM` (and `_continuous`) in `Planar.lean`, sorry-free |
| `lemma_7_3` | `IsCouplingSeq ∧ KMTMoment b₀ b₁` | planned `exists_kmt_coupling` (KMT-design §2.3: `∃ b₀ b₁, 0 < b₀ ∧ ∃ coupling, IsCouplingSeq ∧ KMTMoment`; K-layer, K10/KMT work in progress); the statement of that lemma is already elaborated in KMT-design against the same names |
| `prop_7_2` | the coupling is the conclusion (`∃`), no premise; `IsCouplingSeq` is satisfiable only through the same `exists_kmt_coupling` + `lemma_7_3` | same |
| `thm_6_2` | `ustWalkLaw n = uniformOn {quadrant excursions}` is `0` if the set is empty | planned lemma `quadrantExcursion_nonempty` (`(e1 n1)`-type excursions; `C_n C_{n+1}` of them, S1) and the instance `IsProbabilityMeasure (ustWalkLaw n)` |
| `thm_1_10` | `uniformMeandricSystem n` is `0` if there is no meandric system | planned lemma: `Nonempty (ArcDiagram n)` (the matching `{2k,2k+1}`), hence `Nonempty (MeandricSystem n)`; instance `IsProbabilityMeasure (uniformMeandricSystem n)` |
| `lemma_2_18`, `lemma_2_18_restricted`, `lemma_2_19` | `boltzmannLaw ℓ r` is a probability measure iff `0 < C_{ℓ,r} < ∞` | `lemma_2_18` clause (A) (the anchor itself) gives exactly this; companion `boltzmannLaw_isProbabilityMeasure` (graph node) |
| `lemma_2_19` | `{w | ∃ P, leftmostGeodesic w = some P ∧ P.length = s}` null ⇒ conditioning is `0` and the identity is `0 = 0` | not a premise; for `s` with positive probability the content is real (D1A §3); `P` exists for every `w ∈ A_{ℓ,r}` (the boundary arc `ba` is a directed path): a lemma, tested on the 9 109 maps `1 ≤ ℓ ≤ 4, r ≤ 4, n ≤ 8` (every one has a literal leftmost geodesic and satisfies the orientation clause) |
| `lemma_2_10` | the set `{w | UnmarkedIso …}` has positive measure | contains `w₀` itself (`MMap.UnmarkedIso` is reflexive via `id`); tested (3 437 classes, `n ≤ 7`: each class has exactly `(|ba|+1)(H+1)` walks, every mark pair occurs once) |
| `prop_2_7`, `prop_3_5`, `thm_6_1`, `thm_6_4`, `prop_7_1` | none (walk law is `IsProbabilityMeasure walkLaw`, proved in the surface; `V(m), V̄(m)` nonempty: `u_0 ∈ V(m)`, `u_n ∈ V̄(m)`, S1) | `instIsProbabilityMeasureWalkLaw` (in the surface) |
| `prop_2_7` | `MMap.IsMullin` satisfiable on a dart type other than `MDart` | the second clause only restricts; satisfiable on `D = MDart` by clause 1 (all literal maps are `IsMullin`, tested `n ≤ 7`) |

## 4. (d) Validation outputs

All commands from `P`, after `export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"` (the harmless `getpwuid_r`/`could not canonicalize path`
warnings are filtered out).

**(1) The surface compiles.** `lake env lean .lake/probes/surface2/Surface.lean` prints exactly 21 messages
`warning: declaration uses `sorry`` (one per theorem anchor, at the lines of `prop_2_7`, `lemma_2_10`, `lemma_2_18`, `lemma_2_18_restricted`,
`lemma_2_19`, `prop_3_5`, `thm_1_5`, `thm_1_6`, `thm_1_7_1`, `thm_1_7_2`, `thm_1_7_3`, `thm_1_7_4`, `thm_1_8`, `thm_1_10`, `thm_1_12`, `thm_6_1`,
`thm_6_2`, `thm_6_4`, `prop_7_1`, `prop_7_2`, `lemma_7_3`) and nothing else (0 errors, 0 other warnings).
`python3 -I .lake/probes/surface2/check_format.py .lake/probes/surface2/Surface.lean`:

```
declarations: 189 {'inductive': 3, 'def': 138, 'structure': 12, 'abbrev': 2, 'instance': 13, 'theorem': 21} lines: 1459  sorry occurrences: 22
format check: ok
```
(22 = 21 anchors + the word in the module docstring; no other forbidden token: `admit`, `axiom`, `opaque`, `native_decide`, `implemented_by`,
`@[extern`, `unsafe`, `set_option`, `variable`; no line starts with `axiom`/`unsafe`; every theorem paragraph ends with `:= by` / `  sorry`.)
`python3 -I tools/freeze_from_probe.py .lake/probes/surface2/Surface.lean .lake/probes/surface2/DEPS.txt .lake/probes/surface2/SPEC.json --dry-run`
lists 189 files, no "depends on later declaration" error.

**(2) Oracle comparison.** `.lake/probes/surface2/gen.sh` (`CarriersTest.lean = Surface.lean ++ CarriersTests.part.lean`), then
`JOBS=18 ./run_all.sh S1 S3 S4 S5 S6 S2=0-5 S2=6 S2=7:{E,N,W,S} D1b=0-6 D1b=7 D1b=8:<XY> D1g=0-6 D1g=7 D1g=8:<XY> D1c=0-7 D1c=8:{E,N,W,S}
D1d=0-5 D1d=6 D1d=7:{E,N,W,S} D1h=0..7 D1i=0-5 D1i=6 D1i=7:{E,N,W,S} D1i=8:{E,N,W,S}` (`XY` = the 16 two-letter prefixes over `E,N,W,S`),
`cat out_*.txt > all.txt; python3 -I check_oracle.py all.txt`:

```
D1: compared 75, disagreements 0
S1: compared 21847, disagreements 0
S2: compared 21847, disagreements 0
S3: compared 72, disagreements 0
S4: compared 4, disagreements 0
S5: compared 21848, disagreements 0
S6: compared 6, disagreements 0
D1 cutBattery: checked 9109, failures 0
D1 f3rt: checked 87381, failures 0
D1 isMullinLit: checked 21845, failures 0
D1 isoSelf: checked 87381, failures 0
D1 lemma210marks: checked 3437, failures 0
D1 lemma219orient: checked 9109, failures 0
D1 size: checked 87381, failures 0
TOTAL disagreements: 0
```
(S1, S2, S4, S5, S6 are the brief's batteries; S3 is the `IsA` count. New or changed batteries: S1's `u=` field now goes through
`MullinVertex.u xs ⟨t,_⟩` (the `Fin` API, so the `else` branch of `u` would show as a disagreement); S2 compares the **literal** boundary
arc (`B=`) and builds the cut maps from it, the greedy `P=` is the test-only helper; `D1g` = Lemma 2.19 clause 1
(`orient (leftGeodesicMap w P)` and `orient (rightGeodesicMap w P)` equal `leftRestrictedOrient`, `rightRestrictedOrient` as sets, for the
9 109 walks of `A_{ℓ,r}`, `1 ≤ ℓ ≤ 4`, `r ≤ 4`, `n ≤ 8`; `P = []` is trivial); `D1h` = Lemma 2.10 (classes = walks with the same
`f₃` of the unmarked re-marked map; each class has `(|ba|+1)(H+1)` walks, all `(vIdx, eIdx)` pairs once, and the same orientation pattern
along the contour; `n ≤ 7`, 3 437 classes); `D1i` = Prop 2.7 clause 1 (`size = |w|`, `mullinMap w ≅ mullinMap (f₃ (mullinMap w))` by the executable `isoCheckB`).
Removed with their declarations: batteries S7-S10, `lemma23`, window and decomposition checks.) Not compared with an oracle:
every `sdp`-valued thing (the interpreter has no code for `sdp`; BFS stands in), `IsIso`/`UnmarkedIso` themselves (only executable twins),
`boltzC`/`boltzmannLaw`/`ustWalkLaw`/`walkLaw`, the Brownian and coupling carriers, `IsBusemann`, `IsStrictStableUpwardLevyLaw`: they
elaborate and are reviewed as statements.

**(3) Dependency printout.** `DEPS.txt` (544 lines, `DEP <const> :: [<const>, …]`, type and value of every definition, type and
(proof-carrying instances) value of every theorem-kind constant, produced by an `#eval` over `Lean.Environment` appended to a copy of the
surface; regenerated on the final bytes and compared: identical).

**(4) `SPEC.json`.** `header` (all `public import` lines of the probe: the freeze tool has one global header), `opens`, 189 `decls` in dependency
order with `kind`, proposed file `DirectedUST.Frozen.<Area>.<Name>` (Areas: `Walk`, `Triangulation`, `MullinMap`, `Geodesic`, `Boltzmann`,
`Future`, `MatedMeandric`, `Probability`, `Anchors`; dotted names become `_`; anchors `Anchors.Thm_1_7_1` etc.), and a title.

## 5. (e) Open questions

### 5.1 Obvious (recommendation and reason; AUTO candidates)

1. **Thms 1.6-1.8 quantifier shape (AUTO-8, literal).** `∀ X` measurable with `∀ᵐ ω, IsBusemann ω (X ω)` comes first, then `∃ μ` (Thm 1.6) / `∃ c`
   (Thm 1.7(3), 1.8). By a.s. uniqueness this is equivalent to `∃ c ∀ X`. Recommendation: keep (it is AUTO-8 verbatim); non-vacuity is `thm_1_5`.
2. **Proof-bearing instances in the surface.** `instIsProbabilityMeasureUniformStep`, `instIsProbabilityMeasureWalkLaw`, `instMeasurableSingletonClassStep`,
   `instFintypeStep`, `instMeasurableSpaceStep` are in the closure (the anchors' type-class arguments need them). They compile without `sorry`. Recommendation: accept
   as frozen definitions; they carry no mathematical content.
3. **Freeze-tool header is global.** `SPEC.json`'s `header` must contain every `public import` (Mathlib, DLQG1, and the two `DirectedUST.Infrastructure.Brownian`
   modules), so each of the 189 frozen files imports all of them. Recommendation: either accept (cost: heavier imports of the frozen definition files), or extend the
   tool with a per-declaration `imports` field (tools/ is outside this brief).
4. **`MData.vidx : ℕ` stays a field, not a `Fin`.** The bound `vidx ≤ |ba|` is part of `MData.IsMullin`; a `Fin` would be dependent on the data. All uses compare or `take`/`drop`
   with it (no lookup). Recommendation: accept.
5. **Lemma 2.19 over `Option`.** `leftmostGeodesic w : Option _` is handled by `∃ P, leftmostGeodesic w = some P ∧ …` (no junk value). That every `w ∈ A_{ℓ,r}` has `some` is a lemma (tested on 9 109 maps).
   Recommendation: accept.
6. **Lemma 2.10 without a canonical key.** The conditioning set is the unmarked isomorphism class of a given walk (`MMap.UnmarkedIso`), not a stub `unmarkedKey` (D2).
   Equivalent to the paper ("given `(M̄,T,C¹,C²)`"), no new carrier. Recommendation: accept.
7. **`G_{0,n}` as `MatedCRTVertex` with `Fin 2` arrows.** One arrow per satisfied condition of (1.11) (two edges when both hold, as the paper says), the segment `j = i+1` gives both arrows
   (the paper embeds one segment; `sdp` is multiplicity-blind, D1A-10). Recommendation: accept.
8. **`sInf` over compact intervals in `matedCond`.** For the a.s.-continuous Brownian paths it is the minimum; off that null event it is a junk value (`sInf` of an unbounded set is `0`) and
   only the outer measure `P.real` sees it. Recommendation: accept.
9. **`thm_6_4` / `prop_7_1` indices through vertex types.** `V(m)`, `V̄(m)` are vertex-id lists tested on `MullinVertex` (not time sets); `u_i ↔ i*` is matched through `a.val ≤ n`
   proofs of `MatedVertex`. Recommendation: accept.

### 5.2 Author decisions (expected)

1. **Thm 1.6 predicate.** `IsStrictStableUpwardLevyLaw (3/2) μ` is a new definition in the statement (process-level: independent and stationary increments, `X_t =d t^{2/3} X_1`
   as a marginal identity, nondegenerate, integrable with mean `0`, a.s. no negative jump), with `∃ μ` in the theorem (statements.md §6.B1). Alternatives: (a) DLQG1's partition
   characteristic function plus a separate upward-jumps clause (no Lévy process in the statement; needs an equivalence lemma), (b) process-level scaling
   `(c^{-1/α} X_{ct})_t =d X` instead of the marginal. Confirm also that `meanZero` (redundant but printed) stays and that `nondegenerate` is accepted as the meaning of "3/2-stable". The limit
   in law is stated through DLQG1's `wholeLineGlueZero` (left-limit negative-time convention, "helper toward Thm 1.6" in DLQG1).
2. **Lemma 2.18 anchor.** Default `lemma_2_18` = (A) `0 < C_{ℓ,r} < ∞` for all `ℓ,r` ∧ (C) the printed identity for `ℓ = 0` (E1); `lemma_2_18_restricted` = (B) the true statement for all `ℓ`
   (law given `E_{ℓ,r}` is the Boltzmann law restricted to first-passage walks; unused downstream). Both are in the probe; decide whether (B) is frozen as well or only (A)+(C). Also confirm that
   `boltzmannLaw` (Def 2.17 transported to encoding walks via `IsA`, `C_{ℓ,r} := Σ_{w ∈ A_{ℓ,r}} 4^{-|w|}`) is the frozen definition.
3. **Lemma 7.3 as a standalone anchor** with `∃ c₀ (depends on p, b₀, b₁ only) ∀ coupling sequences with IsCouplingSeq ∧ KMTMoment ∀ c ≥ c₀` (statements.md §6.B3); fallback `∃ c` for a given coupling.
   The count in condition (3) is `Cond3` as landed (cells `j ≥ 1` inside `[0,n]`, AUTO-10), and the norm in (1), (2) is Euclidean.
4. **Thm 6.4 joint reading** (one event, one `A(δ)`, one `N(δ)`; equivalent to the separate readings, statements.md §3.7) and **Thm 1.8 joint** (one `c₂`) — both obvious by D2, listed because they are
   the strongest readings.
5. **The leftmost geodesic of Lemma 2.19 is the literal boundary arc** (AUTO-12), with the greedy form a lemma; the orientation clause of Lemma 2.19 (`E^L`, `E^R` as restrictions, `P` singly
   oriented on the right) is the formulation of "`m^L` determines `E^L`, `m^R` determines `E^R`": D2's reading, now tested (D1g).

### 5.3 Items I could not fully settle (reported, not blocking)

* The Lévy predicate and the Thm 1.6 convergence statement elaborate, but their consistency with the DLQG1 `wholeLineGlueZero` conventions was not re-derived here (D2 checked it against
  `SkorokhodJ1WholeLineGlue`).
* `lemma_2_19`, `lemma_2_10`, `prop_2_7` quantify over the carriers' *executable* definitions (bounded loops, `idxOf`): the statements are exact for those definitions; their agreement with the paper's
  objects rests on the F0a validation plus the new batteries (`D1g`, `D1h`, `D1i`), not on proofs.
* The anchors were not type-checked for provability (all are `sorry`); no counterexample was found by the batteries, which only cover `n ≤ 7`/`8` and finitely many walks.
