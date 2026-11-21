# KMT-design: planar Brownian motion and the 1-D KMT coupling (front C, phase M10)

Status: design spike K0 (Sonnet), 2026-11-20. Inputs read: `CLAUDE.md`, `PLAN.md` §§5, 7, `ERRATA.md`
(R2, AUTO-9, AUTO-10), `review/source-audit/S5.md`, `review/plans/statements.md` §§2.3, 3.9, 3.10, 4.1,
`source/paper.txt` L4390-4693, GHS20 `lem-sg-map-event`/`lem-bm-bad-cell`, the Mathlib sources
(`9d581dff`, `Mathlib/Probability/`), and Chatterjee, *A new approach to strong embeddings*
(arXiv:0711.0501v3, PTRF 152 (2012)), read in full. Every statement in §2 was elaborated in transient probes
(`.lake/probes/K0/{Brownian,Lemma73,KMT}.lean`, `lake env lean`, only `sorry` warnings; probes deleted
afterwards). No numerics were run: nothing in the chosen route needs explicit constants.
Lawler-Limic and the original KMT papers were not available to me; remarks on them are from memory and marked
"(unverified)".

## 1. Summary and recommendation

* **What is consumed.** (i) Prop 7.2 needs, for each n, a coupling of the simple walks with ONE planar Brownian
  motion B and `E exp(b0 max_{j<=n} |.-B(j)|) = O(n^{b1})` for both `sqrt2 Z` and `Z~`. By the 45-degree rotation
  this is two independent copies of the 1-D theorem plus a gluing over a common B. (ii) Lemma 7.3 needs only:
  the marginal Brownian laws, Chebyshev on (7.9), a Gaussian oscillation tail, the weak Markov property at
  deterministic times and scaling (both already in Mathlib: `IsBrownianReal.shift`, `IsPreBrownianReal.indepFun_shift`,
  `IsBrownianReal.smul`), and ONE new strong Markov statement: independence of a fixed-lag Gaussian increment from
  `F_tau` at the stopping times `tau_k` of `lem-bm-bad-cell`. No reflection principle, no general strong Markov
  property; independence of L and R is used only inside the coupling. (iii) Thm 1.12 needs `IsTwoSidedPlanarBM`
  and its existence.
* **BM construction: Levy-Ciesielski** (continuity is built in). Mathlib has `IsBrownianReal`, `IsPreBrownianReal`
  with weak Markov/scaling/shift, `projectiveFamily`, Kolmogorov extension and the *predicate*
  `IsKolmogorovProcess`, but neither an existence theorem for BM nor the Kolmogorov-Chentsov theorem.
* **KMT route: (b) Chatterjee's Stein-method proof** (soft analysis, induction on n, no dyadic scheme, no explicit
  Stirling-type inequalities). Its only heavy new input is Chatterjee's abstract coupling Thm 1.2, whose proof
  needs a stationary measure of a Feller chain on R^2; Mathlib has Prokhorov (`isCompact_closure_of_isTightMeasureSet`)
  and a Krylov-Bogolyubov theorem only for deterministic maps (`Dynamics/Ergodic/EmpiricalMeasure.lean`), so the
  kernel version is built in-project. The route gives a per-n coupling `(S, Gaussian skeleton)` with
  `E exp(lam max|S_k - Z_k|) <= B n^B` (Chatterjee Lemma 5.1), which is exactly what Prop 7.2 consumes; his Thm 1.5
  (one coupling for all n) is not needed. The walk is then *sampled from the Brownian path* by a Markov kernel
  (`condKernel`), so that several walks (Z and Z~) are glued over one B and one Wiener measure serves every n.
* **Total size** (Lean lines): Brownian layer about 13k, KMT layer about 18-19k, about 31k, at the top of PLAN's
  15-30k. Largest risks: (1) K11, the stationary measure inside Thm 1.2 (L, Fable candidate); (2) K13, the gluing
  induction (M-L); (3) Levy-Ciesielski Gaussianity/covariance bookkeeping (M).
* **Go/no-go spike before scheduling the KMT layer:** K-S1 (stationary measure of the Feller chain
  `X' = (1-e)X + sqrt(2e A(X)) g` with sub-Gaussian bound, about 800 lines, one Sonnet attempt). If it fails the
  fallback is route (a) (see §3).

## 2. Exact statements (verbatim from the elaborated probes)

The probes are standalone (Mathlib imports only). The project carrier (`Step`, `uniformStep`, `uniformBB`,
`msPos`, `eucl`, `IsCouplingSeq`, `KMTMoment`) is copied from statements.md Appendix A, with `posZ` standing for
`walkL/walkR (stepSeq z)`; names are re-aligned with the final carrier at freeze.

### 2.1 Brownian layer (`Brownian.lean`)

```lean
/-! ## B1 Wiener measure (Lévy-Ciesielski) -/
theorem exists_wiener :
    ∃ μ : Measure (ℝ≥0 → ℝ), IsProbabilityMeasure μ ∧
      IsBrownianReal (fun (t : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω t) μ ∧ (∀ᵐ ω ∂μ, ω 0 = 0 ∧ Continuous ω) := sorry

/-! ## B2 two-sided planar BM (premise of Thm 1.12, as in statements.md §2.3) -/
structure IsTwoSidedPlanarBM {Ω : Type*} [MeasurableSpace Ω] (L R : ℝ → Ω → ℝ) (P : Measure Ω) : Prop where
  brownian : ∀ (c s : Bool), IsBrownianReal
    (fun (t : ℝ≥0) ω => (if c then L else R) (if s then (t : ℝ) else -(t : ℝ)) ω) P
  indep : iIndepFun (fun (i : Bool × Bool) ω (t : ℝ≥0) =>
    (if i.1 then L else R) (if i.2 then (t : ℝ) else -(t : ℝ)) ω) P

theorem exists_twoSidedPlanarBM :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (L R : ℝ → Ω → ℝ),
      IsTwoSidedPlanarBM L R P := sorry

/-- `IsBrownianReal` restricted to `[0,T]` (statements.md §3.9) -/
structure IsBrownianRealOn {Ω : Type*} [MeasurableSpace Ω] (T : ℝ≥0) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  hasLaw : ∀ I : Finset ℝ≥0, (∀ t ∈ I, t ≤ T) →
    HasLaw (fun ω => I.restrict (B · ω)) (BrownianReal.projectiveFamily I) P
  cont : ∀ᵐ ω ∂P, ContinuousOn (B · ω) {t | t ≤ T}

theorem IsBrownianReal.isBrownianRealOn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal B P) (T : ℝ≥0) : IsBrownianRealOn T B P where
  hasLaw I _ := h.hasLaw I
  cont := h.cont.mono fun _ hω => hω.continuousOn

/-! ## B3 rotation invariance of planar BM -/
theorem isBrownianReal_rotate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hY : IsBrownianReal Y P)
    (hXY : IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P) :
    IsBrownianReal (fun t ω => (X t ω + Y t ω) / Real.sqrt 2) P ∧
    IsBrownianReal (fun t ω => (X t ω - Y t ω) / Real.sqrt 2) P ∧
    IndepFun (fun ω t => (X t ω + Y t ω) / Real.sqrt 2) (fun ω t => (X t ω - Y t ω) / Real.sqrt 2) P := sorry

/-! ## B4 scaling, weak Markov: already in Mathlib -/
#check @IsBrownianReal.smul
#check @IsBrownianReal.shift
#check @IsPreBrownianReal.indepFun_shift

/-! ## B5 natural filtration, hitting time, strong Markov (one fixed-lag increment) -/
section SM
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- the natural filtration of a continuous process (needs `StronglyMeasurable (B t)`) -/
noncomputable def natFil (B : ℝ≥0 → Ω → ℝ) (hB : ∀ t, StronglyMeasurable (B t)) : Filtration ℝ≥0 ‹MeasurableSpace Ω› :=
  Filtration.natural B hB

/-- first time `t ≥ s` with `B t ≤ a` (`⊤` if none) -/
noncomputable def hitLE (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (s : ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  sInf {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, (u : WithTop ℝ≥0) = t ∧ s ≤ u ∧ B u ω ≤ a}

theorem isStoppingTime_hitLE {B : ℝ≥0 → Ω → ℝ} (hB : ∀ t, StronglyMeasurable (B t))
    (hc : ∀ ω, Continuous (B · ω)) (a : ℝ) (s : ℝ≥0) :
    IsStoppingTime (Filtration.natural B hB) (hitLE B a s) := sorry

/-- strong Markov, fixed-lag increment form -/
theorem strongMarkov_increment {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ t, StronglyMeasurable (B t)) (hc : ∀ ω, Continuous (B · ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (Filtration.natural B hm) τ)
    (hfin : ∀ ω, τ ω ≠ ⊤) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (s : ℝ≥0) {G : Set ℝ} (hG : MeasurableSet G) :
    P (A ∩ {ω | B ((τ ω).untopD 0 + s) ω - B ((τ ω).untopD 0) ω ∈ G}) = P A * gaussianReal 0 s G := sorry
end SM
```

Notes.
* `exists_wiener`: the Levy-Ciesielski output. For the two-sided planar motion use the carrier
  `Bool x Bool -> C_0` (paths with `omega 0 = 0` and continuous everywhere, as a subtype with the comap
  sigma-algebra), `Measure.pi` of Wiener laws, so `L(-0) = L(0)` holds pointwise and `indep` follows from
  independence of coordinates of a product measure.
* **`IsTwoSidedPlanarBM` (statements.md §2.3): no correction needed.** It implies `L 0 = R 0 = 0` a.s. (from
  `IsBrownianReal`), a.s. continuity on all of R (the two one-sided paths share the value `L 0`) and standard
  variance (Def 1.11; Prop 7.2's identity covariance after the factor sqrt 2 uses this). Recommended companion
  graph nodes (S): `IsTwoSidedPlanarBM.ae_continuous`, `.ae_zero`, used by Thm 1.12 to replace `sInf` of the image
  by a minimum. Since `P.real` of a possibly non-measurable event is an outer measure, the bad set is covered by a
  measurable set plus a null set.
* `IsBrownianRealOn` (statements.md §3.9) is implied by `IsBrownianReal` (the elaborated lemma has a proof in the
  probe), so one full-time Wiener motion serves every n.
* `strongMarkov_increment` is the weakest statement `lem-bm-bad-cell` consumes: for `A in F_tau` and fixed lag
  `s`, `P(A and B_{tau+s}-B_tau in G) = P(A) N(0,s)(G)`. Proof: `tau_m = ceil(2^m tau)/2^m` are countably valued
  stopping times decreasing to `tau`; `F_tau <= F_{tau_m}` (`IsStoppingTime.measurableSpace_mono`); on each value
  of `tau_m` Mathlib's `IsPreBrownianReal.indepFun_shift` gives independence of the shifted increment from the
  past; let `m -> infinity` with continuity of paths for bounded continuous test functions, then extend to measurable
  `G` by uniqueness of measures.

### 2.2 Lemma 7.3 inputs (`Lemma73.lean`)

```lean
variable {Ω : Type*} [MeasurableSpace Ω]

/-- first time `t ≥ s` with `B t ≤ a` (`⊤` if none) -/
noncomputable def hitLE (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (s : ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  sInf {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, (u : WithTop ℝ≥0) = t ∧ s ≤ u ∧ B u ω ≤ a}

/-- the cells `j ∈ (0, T_r]` whose unit interval `[j-1,j]` reaches height `c r` -/
def badCells (B : ℝ≥0 → Ω → ℝ) (c r : ℝ) (ω : Ω) : Set ℕ :=
  {j : ℕ | 1 ≤ j ∧ ((j : ℝ≥0) : WithTop ℝ≥0) ≤ hitLE B (-r) 0 ω ∧
     ∃ t : ℝ≥0, ((j : ℝ) - 1 ≤ t ∧ (t : ℝ) ≤ j) ∧ B t ω ≤ c * r}

/-- [GHS20, `lem-bm-bad-cell`] -/
theorem bm_bad_cell (c : ℝ) (hc : 0 < c) :
    ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ 0 < a₁ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ),
        IsBrownianReal B P → ∀ r s : ℝ, 1 ≤ r → 0 < s →
          P {ω | ((⌈s * r ^ 2⌉₊ : ℕ) : ℕ∞) < (badCells B c r ω).encard} ≤ ENNReal.ofReal (a₀ * Real.exp (-(a₁ * s))) := sorry

/-- Gaussian oscillation tail: (7.11) (reflection principle / Doob on `exp(λ B)`) -/
theorem bm_oscillation_tail :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ),
      IsBrownianReal B P → ∀ (u : ℝ≥0) (x : ℝ), 0 ≤ x →
        P {ω | ∃ s t : ℝ≥0, u ≤ s ∧ s ≤ u + 1 ∧ u ≤ t ∧ t ≤ u + 1 ∧ x < |B s ω - B t ω|}
          ≤ ENNReal.ofReal (4 * Real.exp (-(x ^ 2 / 8))) := sorry

/-- condition (3) of `E^n` for one coordinate -/
def Cond3 (n : ℕ) (c : ℝ) (b : ℝ≥0 → ℝ) : Prop :=
  ∀ i₁ i₂ : ℕ, i₁ < i₂ → i₂ ≤ n →
    (∀ t : ℝ≥0, (i₁ : ℝ) ≤ t → (t : ℝ) ≤ i₂ → -(6 * c * Real.log n) ≤ b t - b i₁) →
    |b i₂ - b i₁| ≤ 6 * c * Real.log n →
    (((Finset.Icc i₁ i₂).filter (fun j : ℕ => 1 ≤ j ∧
        sInf ((fun t : ℝ≥0 => b t - b i₁) '' {t | (j : ℝ) - 1 ≤ t ∧ (t : ℝ) ≤ j}) ≤ 7 * c * Real.log n)).card : ℝ)
      ≤ c ^ 3 * (Real.log n) ^ 3

/-- Brownian half of Lemma 7.3: conditions (2) and (3) fail with probability `O(n^{-p})` -/
theorem cond3_prob (p : ℝ) (hp : 0 < p) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, c₀ ≤ c → ∃ C : ℝ,
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ),
        IsBrownianReal B P → ∀ n : ℕ, 2 ≤ n → P.real {ω | ¬ Cond3 n c (B · ω)} ≤ C * (n : ℝ) ^ (-p) := sorry
```

Notes.
* `cond3_prob` is the Brownian half of Lemma 7.3 for one coordinate. GoodEvent (1) is Chebyshev on
  `KMTMoment` (`mul_meas_ge_le_lintegral`), (2) is `bm_oscillation_tail` plus a union bound over `i in [1,n]`
  (probability at most `4 n exp(-(log n)^2/8)`), (3) is `cond3_prob` for `L` and for `R` separately.
* **Cond3 and AUTO-10.** statements.md's `Cond3` counts `j in [i1,i2]` with `1 <= j`, so it includes `j = i1`
  when `i1 >= 1`. That cell `[i1-1,i1]` lies before `i1`, always satisfies the inf-condition, and is exactly the
  `k = i1` element of `V_L` that the consumer (7.15)-(7.17) counts. So `Cond3` as written is the right form for
  Prop 7.2; AUTO-10's wording ("j >= i1+1") describes the part controlled by the lemma. The proof must apply
  `bm_bad_cell` with a one-cell slack (`s r^2 = c^3 (log n)^3 - 1`, S5-T3) and with `r' = (13/2) c log n`,
  `c' = 14/13` instead of `r = 6c log n`, `c' = 7/6`: hypothesis (7.12) is the non-strict `inf >= -r`, while
  `T_{r'} > i2 - i1` needs strictness, which a slightly larger `r'` gives deterministically (no null set). Also
  `r' >= 1` needs `n >= 2` and `c >= c0`.
* The constant `c0` depends only on `p` (the decay is `n^{-a1 c/36}`, union over fewer than `n^2` pairs, monotone in
  `c`), so the stronger "for every `c >= c0`" reading (statements.md §3.10, §6.B3) is provable.

### 2.3 KMT (`KMT.lean`)

```lean
/-! ## uniform ±1 steps -/
noncomputable def uniformBool : Measure Bool := uniformOn (Set.univ : Set Bool)
instance : IsProbabilityMeasure uniformBool := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

def sgn (b : Bool) : ℤ := if b then 1 else -1
/-- `S_k` of the walk with steps `ε` -/
def walkSum {n : ℕ} (ε : Fin n → Bool) (k : ℕ) : ℤ := ∑ j : Fin n with j.val < k, sgn (ε j)

/-- a 1-D coupling at horizon `n` with exponential moment (7.9) -/
structure IsKMTCoupling1 (b₀ b₁ K : ℝ) (n : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ε : Ω → Fin n → Bool) (B : ℝ≥0 → Ω → ℝ) : Prop where
  prob : IsProbabilityMeasure P
  law : HasLaw ε (Measure.pi fun _ : Fin n => uniformBool) P
  bm : IsBrownianReal B P
  moment : ∫⁻ ω, ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1), |(walkSum (ε ω) j : ℝ) - B j ω|)) ∂P
    ≤ ENNReal.ofReal (K * (n : ℝ) ^ b₁)

/-- **1-D KMT for the simple walk** (measure form) -/
theorem kmt_1d : ∃ b₀ b₁ K : ℝ, 0 < b₀ ∧ 0 ≤ b₁ ∧ 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → Fin n → Bool) (B : ℝ≥0 → Ω → ℝ),
      IsKMTCoupling1 b₀ b₁ K n P ε B := sorry

/-- **1-D KMT, kernel form**: the walk is sampled from the Brownian path (used to glue several
walks over one common Brownian motion) -/
theorem kmt_1d_kernel : ∃ b₀ b₁ K : ℝ, 0 < b₀ ∧ 0 ≤ b₁ ∧ 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ (μ : Measure (ℝ≥0 → ℝ)) [IsProbabilityMeasure μ],
      IsBrownianReal (fun (t : ℝ≥0) (ω : ℝ≥0 → ℝ) => ω t) μ →
      ∃ κ : Kernel (ℝ≥0 → ℝ) (Fin n → Bool), IsMarkovKernel κ ∧
        (μ ⊗ₘ κ).snd = Measure.pi (fun _ : Fin n => uniformBool) ∧
        ∫⁻ q, ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
            |(walkSum q.2 j : ℝ) - q.1 j|)) ∂(μ ⊗ₘ κ) ≤ ENNReal.ofReal (K * (n : ℝ) ^ b₁) := sorry

/-! ## planar corollary (stand-ins for the project carrier: see statements.md Appendix A) -/
inductive Step | e1 | e2 | n1 | n2 deriving DecidableEq
instance : Fintype Step := ⟨{.e1, .e2, .n1, .n2}, by intro x; cases x <;> simp⟩
instance : MeasurableSpace Step := ⊤
noncomputable def uniformStep : Measure Step := uniformOn (Set.univ : Set Step)
instance : MeasurableSpace (Bool × Bool) := inferInstance
noncomputable def uniformBB : Measure (Bool × Bool) := uniformOn (Set.univ : Set (Bool × Bool))
def Step.vec : Step → ℤ × ℤ | .e1 => (1,0) | .e2 => (0,1) | .n1 => (-1,0) | .n2 => (0,-1)
def posZ {n : ℕ} (z : Fin n → Step) (k : ℕ) : ℤ × ℤ := ∑ j : Fin n with j.val < k, (z j).vec
def msPos {n : ℕ} (s : Fin n → Bool × Bool) (k : ℕ) : ℤ × ℤ :=
  (∑ j : Fin n with j.val < k, sgn (s j).1, ∑ j : Fin n with j.val < k, sgn (s j).2)
noncomputable def eucl (a b : ℝ × ℝ) : ℝ := Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2)

structure IsBrownianRealOn {Ω : Type*} [MeasurableSpace Ω] (T : ℝ≥0) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  hasLaw : ∀ I : Finset ℝ≥0, (∀ t ∈ I, t ≤ T) →
    HasLaw (fun ω => I.restrict (B · ω)) (BrownianReal.projectiveFamily I) P
  cont : ∀ᵐ ω ∂P, ContinuousOn (B · ω) {t | t ≤ T}

structure IsCouplingSeq {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool)
    (L R : ∀ n, ℝ≥0 → Ω n → ℝ) : Prop where
  prob : ∀ n, IsProbabilityMeasure (P n)
  hZ : ∀ n, HasLaw (Z n) (Measure.pi fun _ : Fin n => uniformStep) (P n)
  hS : ∀ n, HasLaw (S n) (Measure.pi fun _ : Fin n => uniformBB) (P n)
  hL : ∀ n : ℕ, IsBrownianRealOn (n : ℝ≥0) (L n) (P n)
  hR : ∀ n : ℕ, IsBrownianRealOn (n : ℝ≥0) (R n) (P n)
  hLR : ∀ n, IndepFun (fun ω t => L n t ω) (fun ω t => R n t ω) (P n)

def KMTMoment {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool)
    (L R : ∀ n, ℝ≥0 → Ω n → ℝ) (b₀ b₁ : ℝ) : Prop :=
  (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∫⁻ ω, ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
      eucl (Real.sqrt 2 * ((posZ (Z n ω) j).1 : ℝ), Real.sqrt 2 * ((posZ (Z n ω) j).2 : ℝ))
        (L n j ω, R n j ω))) ∂(P n) ≤ ENNReal.ofReal (C * (n : ℝ) ^ b₁)) ∧
  (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∫⁻ ω, ENNReal.ofReal (Real.exp (b₀ * ⨆ j : Fin (n + 1),
      eucl (((msPos (S n ω) j).1 : ℝ), ((msPos (S n ω) j).2 : ℝ)) (L n j ω, R n j ω))) ∂(P n)
        ≤ ENNReal.ofReal (C * (n : ℝ) ^ b₁))

/-- the planar statement consumed by Prop 7.2 / Lemma 7.3 (non-vacuity of `IsCouplingSeq ∧ KMTMoment`) -/
theorem exists_kmt_coupling : ∃ b₀ b₁ : ℝ, 0 < b₀ ∧
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (Z : ∀ n, Ω n → Fin n → Step) (S : ∀ n, Ω n → Fin n → Bool × Bool) (L R : ∀ n, ℝ≥0 → Ω n → ℝ),
      IsCouplingSeq P Z S L R ∧ KMTMoment P Z S L R b₀ b₁ := sorry

/-! ## Chatterjee route: statements of the lemma chain -/

/-- Stein coefficient: `E[W φ(W)] = E[T φ'(W)]` for Lipschitz `φ` -/
def IsSteinCoeff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W T : Ω → ℝ) : Prop :=
  ∀ (φ : ℝ → ℝ) (K : ℝ≥0), LipschitzWith K φ →
    ∫ ω, W ω * φ (W ω) ∂P = ∫ ω, T ω * deriv φ (W ω) ∂P

/-- Chatterjee Thm 1.2 -/
theorem stein_coupling {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W T : Ω → ℝ) (hW : Measurable W) (hT : Measurable T) (hW2 : MemLp W 2 P)
    (hW0 : ∫ ω, W ω ∂P = 0) (hTb : ∃ M : ℝ, ∀ ω, |T ω| ≤ M) (hS : IsSteinCoeff P W T)
    (σ : ℝ) (hσ : 0 < σ) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (W' Z : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ HasLaw W' (P.map W) P' ∧ HasLaw Z (gaussianReal 0 (σ ^ 2).toNNReal) P' ∧
      ∀ θ : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * |W' ω - Z ω|)) ∂P' ≤
        2 * ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * θ ^ 2 * (T ω - σ ^ 2) ^ 2 / σ ^ 2)) ∂P := sorry

/-- Chatterjee Thm 3.1: binomial vs `N(0,n)` -/
theorem tusnady_top : ∃ κ θ₀ : ℝ, 0 < θ₀ ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ε : Ω → Fin n → Bool) (Z : Ω → ℝ),
      IsProbabilityMeasure P ∧ HasLaw ε (Measure.pi fun _ : Fin n => uniformBool) P ∧
      HasLaw Z (gaussianReal 0 (n : ℝ≥0)) P ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (θ₀ * |(walkSum (ε ω) n : ℝ) - Z ω|)) ∂P ≤ ENNReal.ofReal κ := sorry

instance (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- Chatterjee Thm 3.2: conditional (hypergeometric) step; `a = S_n` is the pinned total -/
theorem tusnady_cond : ∃ c θ₀ : ℝ, 1 < c ∧ 0 < θ₀ ∧ ∀ (n : ℕ) (e : Fin n → Bool) (k : ℕ), 3 ≤ n → n ≤ 3 * k → 3 * k ≤ 2 * n →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (π : Ω → Equiv.Perm (Fin n)) (Z : Ω → ℝ),
      IsProbabilityMeasure P ∧ HasLaw π (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))) P ∧
      HasLaw Z (gaussianReal 0 (((k : ℝ) * (n - k) / n).toNNReal)) P ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * |(walkSum (fun j => e (π ω j)) k : ℝ) - (k : ℝ) * (walkSum e n) / n - Z ω|)) ∂P ≤
          ENNReal.ofReal (Real.exp (1 + c * θ ^ 2 * (walkSum e n : ℝ) ^ 2 / n)) := sorry
```

Notes.
* `kmt_1d`: horizon `n >= 1` (for `n = 0` the right side `K 0^{b1}` vanishes). Constants `b0, b1, K` come first and
  are universal (the law is the fixed simple walk).
* `kmt_1d_kernel` is what the planar construction consumes: the Wiener measure is fixed once and the walk is a Markov
  kernel image of the path (the kernel only reads the skeleton `(q 0, ..., q n)`).
* `exists_kmt_coupling` is the non-vacuity companion required by statements.md §6 for Lemma 7.3 and Prop 7.2.
* `stein_coupling`, `tusnady_top`, `tusnady_cond` are Chatterjee's Thm 1.2, Thm 3.1, Thm 3.2 (the load-bearing
  analytic lemmas, §4). Test class in the Stein identity: Lipschitz `phi` with `deriv phi` (Mathlib:
  `LipschitzWith.ae_differentiableAt`), as in his (2). In `tusnady_cond` the walk is `S_k` of a uniformly permuted
  fixed sign vector `e` (so `a = S_n` is pinned), `W_k = S_k - k S_n/n`.

### 2.4 Planar corollaries (S5, B.6)

Let `Rot (x,y) = ((x+y)/sqrt2, (x-y)/sqrt2)`, an isometric involution. For `Z=(L,R)` with steps in `{±e1,±e2}`
put `A = L+R`, `D = L-R`. The step bijection `e1 -> (+,+)`, `-e1 -> (-,-)`, `e2 -> (+,-)`, `-e2 -> (-,+)` makes `(A,D)`
a pair of independent simple walks, and `Rot(sqrt2 L, sqrt2 R) = (A, D)`. Construction of the n-th coupling,
`Omega_n = Path x Path x (Fin n -> Bool)^4`:
1. `beta1, beta2` independent Wiener paths (`mu x mu`); `B1 = (beta1+beta2)/sqrt2`, `B2 = (beta1-beta2)/sqrt2`
   (`isBrownianReal_rotate`; `B1, B2` independent standard BMs; `(beta1,beta2) = Rot (B1,B2)`).
2. `A ~ kappa_n(beta1)`, `D ~ kappa_n(beta2)`, `S1 ~ kappa_n(B1)`, `S2 ~ kappa_n(B2)`, conditionally independent given
   `(beta1,beta2)` (product of kernels). `Z n :=` step bijection of `(A,D)`, `S n := (S1,S2)`, `L n = B1`, `R n = B2`.
3. Marginal laws: `(beta1,A)` and `(beta2,D)` are independent, so `(A,D)` is two independent uniform sequences and
   `Z n` is uniform on `Step^n`; likewise `S n`. `hL, hR` from `IsBrownianReal.isBrownianRealOn`; `hLR` from rotation.
4. Moment (7.9): `eucl(sqrt2 Z(j), B(j)) = eucl((A,D)(j), (beta1,beta2)(j)) <= |A_j-beta1_j| + |D_j-beta2_j|`; the two
   couplings are independent, so `E exp(b0 M) = E exp(b0 M_1) E exp(b0 M_2) <= K^2 n^{2 b1}`; the same for `S`.
   `KMTMoment` holds with `(b0, 2 b1)`.
Hence `exists_kmt_coupling`; Prop 7.2 then follows from Lemma 7.3 and the deterministic comparison on `E^n`.

## 3. Route comparison for KMT

| | (a) dyadic + Tusnady quantile coupling (KMT 1975/76; Bretagnolle-Massart 1989; Lawler-Limic Ch. 7 (unverified)) | (b) Chatterjee 2012 (Stein) | (c) walk from BM |
|---|---|---|---|
| New mathematics | Tusnady lemma for Bin(n,1/2) vs Gaussian and its hypergeometric analogue (explicit-constant Stirling/ratio inequalities, quantile coupling with error `C(1+Z^2/n)`), dyadic bookkeeping | Stein-coefficient coupling (Thm 1.2: Markov chain stationary measure + limits), exchangeable-pair mgf bounds, induction on n with gluing | Skorokhod/Strassen embedding gives `n^{1/4}` only; insufficient (S5-Q4: a log n error is needed) |
| Mathlib support | `gaussianReal`, binomial PMF, `stirlingSeq` (limit `sqrt pi`, monotone; remainder only via `log_stirlingSeq_sdiff_hasSum`); no quantile coupling, no hypergeometric | `mgf_gaussianReal`, Prokhorov, Portmanteau, `condKernel`, Hoeffding `HasSubgaussianMGF`, `Measure.pi` | final packaging step only |
| Explicit-constant analysis | heavy (10-20 pages of delicate inequalities per lemma (unverified)) | none: constants are existential and `C log n` absorbs them | n/a |
| All n | `n = 2^m`, restrict (`N <= 2n`) | induction on every `n` (split `n/3 <= k <= 2n/3`) | n/a |
| Size | L-XL (16-24k), risk in inequalities | L-XL (17-24k), risk in two packets (K11, K13) | n/a |

**Choice: (b), packaged with (c).** (1) No explicit-constant analysis: every step is an inequality between
exponential moments, moment generating functions of Rademacher sums, or measure gluing, so goals are
structure-checkable by a Sonnet worker; (2) every ingredient is in Mathlib or classical soft analysis; (3) the induction
(Chatterjee §4) is about four pages on paper and avoids dyadic bookkeeping. Cost: Thm 1.2 needs a stationary-measure
argument. Fallback if K-S1 fails: route (a), where only symmetric `S_N` vs `N(0,N)` (Thm 3.1 in quantile form) and the
hypergeometric split are required.

## 4. Lemma-by-lemma plan, KMT layer (S < 500, M < 3000, L < 10000)

References are to arXiv:0711.0501v3.

* **KM1 Stein identities for smoothed Rademacher sums.** Lemma 3.3 (`E[X phi(X+Y)] = E[(1-XY) phi'(X+Y)]`, X Rademacher,
  Y uniform on [-1,1]; integration by parts, S); Thm 3.1 (Stein coefficient `T = n - S Y + (1-Y^2)/2` for `S+Y`;
  `(T-n)^2/n <= (2S^2+12)/n`; `E exp(4 theta^2 S^2/n) <= (1-16 theta^2)^{-1/2}` via a Gaussian trick and
  `cosh x <= exp(x^2)`; S-M); Lemma 3.4 (`E exp(theta W_k/sqrt k) <= exp(theta^2)` by the exchangeable pair
  `pi o (i j)`; S-M); Lemma 3.5 (`E exp(alpha S_k^2/k) <= exp(1 + 3 alpha S_n^2/(4n))`; S); Thm 3.2 (conditional version,
  Stein coefficient `(1/n) sum a_ij + (1-Y^2)/2`; M). Total **M (2500)**, with Thm 1.2 as the hypothesis `stein_coupling`
  (conditional helpers get distinct names, hard rule 3).
* **KM2 Abstract coupling, Thm 1.2.**
  * KM2a Lemma 2.3 (Stein kernel `h(x) = int_x^inf y rho(y) dy / rho(x)`, integration by parts for bounded Lipschitz phi,
    a.e. uniqueness, converse by the Stein ODE): **M (1800)**.
  * KM2b Lemma 2.1: for continuous bounded PSD `A: R^2 -> Mat_2`, a probability measure `mu` with
    `E exp<theta,X> <= exp(b|theta|^2)` and `E<X,grad f(X)> = E Tr(A(X) Hess f(X))`. Chatterjee uses Schauder-Tychonoff
    (absent in Mathlib, no Brouwer either). **Replacement:** for `e in (0,1)` the chain
    `X' = (1-e) X + sqrt(2 e A(X)) g` is Feller (`A` continuous, `CFC.continuousOn_sqrt`), preserves the sub-Gaussian bound
    (his one-line computation), so Cesaro averages of the laws of the iterates from 0 are tight; a Prokhorov limit is
    invariant (Feller) and keeps the bound (mgf is lsc under weak convergence); then `e -> 0` along a subsequence using the
    Taylor expansion (8)-(10) of his proof. Needs Krylov-Bogolyubov for kernels (about 600 lines), Feller (about 400), moment
    bounds (about 500), the `e -> 0` limit and truncation `f_a(x) = f(x) g(x/a)` (about 1500). **L (3000-4500), hardest packet.**
    In our uses `A = v v^T` has rank one (`v = (sqrt h(x1), sigma)`): the chain is a synchronous coupling of the Stein
    diffusion and an Ornstein-Uhlenbeck chain; a possible simplification, not needed.
  * KM2c Lemma 2.2 (`E (X_i-X_j)^{2k} <= (2k-1)^k E v_ij^k`, sum to `E exp(theta|X_i-X_j|)`; S-M 700) and assembly of
    Thm 1.2: positive-density case from KM2a+KM2b, then Gaussian smoothing `W + e Y` and the `e -> 0` limit by
    tightness/Prokhorov/lsc (laws on R^2, expectation of a nonnegative continuous function: no Skorokhod
    representation needed): **M (1500)**.
  Total KM2: **L (6500-9000)**.
* **KM3 Induction, Thm 4.1 (bridge coupling).** For `n >= 2` and every allowed value `a` of `S_n`, a probability measure
  `rho^n_a` on `(Fin(n+1) -> Z) x (Fin(n+1) -> R)` with marginals uniform on pinned walks and the Gaussian bridge
  (covariance `i(n-j)/n`), and `int exp(lam max_i |s_i - i a/n - z_i|) d rho <= exp(C log n + K lam^2 a^2/n)` for
  `lam in (0,lam0)`. Step: split at `k = floor(n/2)`, couple `S_k` to a Gaussian by Thm 3.2, glue the two sub-bridges
  from the induction hypothesis (conditionally independent given the middle value), `Y` has the bridge covariance (three
  cases), `max|W_i - Y_i| <= max{T_L,T_R} + T`, Cauchy-Schwarz, Lemma 3.5, constants (17). Formal design: no densities;
  laws and kernels with countable index (measurability is free), `Measure.bind`/`compProd`, explicit Gaussian gluing
  identities. **M-L (3000).**
* **KM4 Lemma 5.1, skeleton identification, kernel form.** Glue Thm 3.1 with KM3: `Y_i = Z_i + (i/n) Z` is Gaussian with
  covariance `i ^ j`, i.e. the law of `(B_0..B_n)` (`IsBrownianReal.hasLaw`, `covMatrix`), and
  `E exp(lam max|S_k - Y_k|) <= B exp(B log n)`. Then `Measure.condKernel` (finite second factor) gives `kmt_1d_kernel`
  and `kmt_1d`. **M (2500).**
* **KM5 Planar corollaries** (§2.4): **M (2200).**

Not needed from Chatterjee: Thm 1.3, Thm 1.5 and the doubly exponential patching, the general discussion.

## 5. Brownian motion layer

* **Levy-Ciesielski.** Schauder functions `s_{n,k}`; `B_t = sum xi_{n,k} s_{n,k}(t)` with `xi` i.i.d. N(0,1)
  (`Measure.infinitePi (fun _ => gaussianReal 0 1)`). Continuity: `|xi_{n,k}| <= sqrt(4 n log 2)` eventually a.s.
  (`measure_ge_le_exp_mul_mgf` + `mgf_gaussianReal` + `BorelCantelli`), `sup_t sum_k |xi_{n,k}| s_{n,k}(t) <= 2^{-n/2-1} max_k |xi_{n,k}|`
  (disjoint supports), so the series converges uniformly (`TendstoUniformly.continuous`). Covariance without completeness
  of the Haar system: let `I_m(s,t)` be the bilinear interpolation of `min` on the level-`m` grid; the partial-sum covariance
  equals `I_m` by induction (the level step is the algebraic identity `sum_k s_{m,k}(s) s_{m,k}(t) = I_{m+1} - I_m`) and
  `I_m -> min` uniformly. Gaussianity: finite vectors are a.s. limits of centered Gaussian vectors with converging
  covariances, hence Gaussian (characteristic functions; no closure lemma found in Mathlib, about 300 lines); then
  `IsGaussianProcess.isPreBrownianReal_of_covariance`. Extension to `R>=0`: independent copies on `[k,k+1]` glued by
  `B_{k+u} = B_k + W^{(k)}_u`, covariance by independence. **K1 (Schauder functions, bounds, interpolation identity) M 1500;
  K2 (construction on [0,1]) M 2200; K3 (gluing, Wiener measure, two-sided/planar existence) M 1500.**
  Kolmogorov-Chentsov alternative (Kolmogorov extension exists: `isProjectiveMeasureFamily_projectiveFamily`; chaining
  theorem about 2000 lines): comparable cost and no direct path continuity. Rejected.
* **Rotation invariance** (`isBrownianReal_rotate`): jointly Gaussian, `cov(B1_s,B1_t) = min(s,t)`, `cov(B1_s,B2_t) = 0`;
  independence of path-valued maps by `IsGaussianProcess.indepFun_of_covariance_eq_zero` (the lemma Mathlib uses for
  `indepFun_shift`). **K4, S-M 700.**
* **Strong Markov.** As in §2.1. Hitting times of closed sets by continuous paths are stopping times of the natural
  (not right-continuous) filtration (`{tau <= t}` is determined by the infimum over rational times in `[s,t]` plus `t`,
  using closedness), and `lem-bm-bad-cell` needs `tau_k = hitLE B (c r) (tau_{k-1} + r^2)` recursively, i.e. a start time
  that is itself a stopping time. **K5 (stopping times, `F_tau`, dyadic approximation) M 1800; K6 (`strongMarkov_increment`) M 1200.**
* **Reflection principle vs a cruder inequality.** Consumed: only `bm_oscillation_tail` (Gaussian tail
  `P(sup_{[u,u+1]}|B-B_u| > y) <= 4 exp(-y^2/2)` used at `y = (log n)/2` with a union bound; any super-polynomial decay
  suffices). Route: Mathlib's `MeasureTheory.maximal_ineq` (Doob, discrete time, nonnegative submartingale) for
  `exp(lam B_{k 2^{-m}})` with the filtration of increments, `mgf_gaussianReal`, then `m -> infinity` by continuity. The
  reflection principle itself is not needed. **K7 M 1100.**
* Scaling is `IsBrownianReal.smul`; weak Markov is `IsBrownianReal.shift` and `IsPreBrownianReal.indepFun_shift`.
  **`bm_bad_cell`** (scaling, geometric trials via `strongMarkov_increment` with `P(N(0,1) <= -(1+c)) > 0`: only the
  single Gaussian increment `B_{tau+r^2} - B_tau` is used, since `inf_{[tau,tau+r^2]} B <= B_{tau+r^2}`): in K8.

## 6. What Lemma 7.3 and Prop 7.2 consume, item by item

| Item | Consumed fact | Where proved |
|---|---|---|
| (7.9) | `KMTMoment b0 b1` (premise of the anchor) | `exists_kmt_coupling` for non-vacuity only |
| (7.10) | Chebyshev: `P(max > (C0/10) log n) <= e^{-b0 C0 log n/10} E e^{b0 max} = O(n^{b1 - b0 C0/10})`, `C0 >= 10(b1+p)/b0` | K16 (S) |
| (7.11) | `n P(osc_{[i-1,i]} B > log n) <= 4 n exp(-(log n)^2/8)` per coordinate | K7 + union bound (S) |
| (7.12)-(7.13) | for fixed `(i1,i2)`: `W = B_{i1+.} - B_{i1}` (weak Markov), `bm_bad_cell` with `r' = 6.5 c log n`, `c' = 14/13`, `s = c log n/36 - 1/r'^2`; union over fewer than `n^2` pairs; both coordinates | K8 |
| `T_r` vs hypothesis | `inf_{[0,m]} W >= -r` implies `T_{r'} > m` for `r' > r`, deterministic | K8 |
| Prop 7.2 comparison | deterministic on `GoodEvent` | combinatorics packet (M11), not front C |
| L and R | marginal laws only (Lemma 7.3); independence only in the coupling (`hLR`) | K15 |

Dropped relative to [GHS20]: item (iv) (multiplicities), the interval `[-n,n]`, the one-sided walk.

## 7. Packet plan

Owned files: `DirectedUST/Infrastructure/Brownian/*.lean` (K1-K8), `DirectedUST/Infrastructure/KMT/*.lean` (K9-K15);
K16 is a provider module outside this layer. Sizes in Lean lines. "F?" marks Fable candidates (only after a Sonnet
failure, one at a time).

| Packet | Content | Files | Size | Deps | Fable? |
|---|---|---|---|---|---|
| K1 | Schauder functions, sup bounds, interpolation covariance identity | `Brownian/Schauder.lean` | M 1500 | - | no |
| K2 | Levy-Ciesielski on `[0,1]`: continuity, Gaussianity, `IsBrownianReal` | `Brownian/LevyCiesielski.lean` | M 2200 | K1 | no (split in two briefs if needed) |
| K3 | gluing to `R>=0`; `exists_wiener`; two-sided/planar; `exists_twoSidedPlanarBM`; `isBrownianRealOn`; two-sided lemmas | `Brownian/Wiener.lean`, `Brownian/Planar.lean` | M 1500 | K2 | no |
| K4 | `isBrownianReal_rotate` | `Brownian/Rotation.lean` | S-M 700 | Mathlib only | no |
| K5 | natural filtration, `hitLE` stopping times, `F_tau`, dyadic approximation | `Brownian/Stopping.lean` | M 1800 | Mathlib | no |
| K6 | `strongMarkov_increment` | `Brownian/StrongMarkov.lean` | M 1200 | K5 | no |
| K7 | `bm_oscillation_tail` | `Brownian/Oscillation.lean` | M 1100 | - | no |
| K8 | `bm_bad_cell`, `cond3_prob` | `Brownian/BadCell.lean`, `Brownian/Cond3.lean` | M 3000 | K6, K7 | no |
| K9 | Lemmas 3.3-3.5, Thm 3.1/3.2 conditional on `stein_coupling` | `KMT/SteinRademacher.lean` | M 2500 | statement of K12 | no |
| K10 | Lemma 2.3 (Stein kernel) | `KMT/SteinKernel.lean` | M 1800 | - | no |
| K11 | Lemma 2.1 (kernel Krylov-Bogolyubov, Feller, `e -> 0`); spike K-S1 first | `KMT/KrylovBogolyubov.lean`, `KMT/StationaryMeasure.lean` | L 3000-4500 | - | **F? (hardest)** |
| K12 | Lemma 2.2 and Thm 1.2 assembly (`stein_coupling`) | `KMT/SteinCoupling.lean` | M 2200 | K10, K11 | only if K11 needed it |
| K13 | Thm 4.1 (bridge coupling, gluing) | `KMT/Glue.lean`, `KMT/BridgeCoupling.lean` | M-L 3000 | K9, K12 | F? (split into gluing lemma + estimate) |
| K14 | Lemma 5.1, skeleton identification, `kmt_1d`, `kmt_1d_kernel` | `KMT/OneDim.lean` | M 2500 | K3, K13 | no |
| K15 | planar corollaries, `exists_kmt_coupling` | `KMT/Planar.lean` | M 2200 | K4, K14 | no |
| K16 | Lemma 7.3 proof from K8, K7, Chebyshev and the moment premise | provider module | S-M 800 | K8, K15 | no |

Totals: K1-K8 about 12.8k, K9-K15 about 17.7-19.2k. Chains: K1-K3 (BM existence); K10-K12 then K13-K15 (KMT); K5-K8
independent of KMT; K4, K7, K9, K10 are free-standing. Two agents at a time, e.g. {K1..K3, K10 then K11} then {K5-K8, K9}.
Run K-S1 before K11.

## 8. Risks

1. **K11.** Krylov-Bogolyubov for kernels is not in Mathlib; Prokhorov is. Integrability in the `C^2_b` test-function
   extension and the second `e -> 0` limit need care. Mitigations: K-S1, rank-one structure, fallback route (a).
2. **K13 gluing.** Consistency of marginals under three-way gluing and the bridge covariance in three cases. Mitigation:
   a standalone `compProd` gluing lemma with discrete index; base case `n = 2` by independent coupling.
3. **Levy-Ciesielski Gaussianity** (limits of Gaussians): about 300 lines via characteristic functions.
4. **Stopping-time facts** for the natural filtration; only `hitLE` for the explicit `tau_k` is needed.
5. **Asymptotic forms:** prove `forall n >= 2` forms and convert once to `=O[atTop]` (S5-Q7).
6. **Names/ABI:** all existentials use `Type` (statements.md); `Cond3`, `eucl`, `IsBrownianRealOn`, `IsCouplingSeq`, `KMTMoment`,
   `msPos` are shared with statements.md and must be defined once (hard rule 12). New names `hitLE`, `badCells`,
   `IsKMTCoupling1`, `walkSum`, `uniformBool`, `sgn`, `IsSteinCoeff`, `isBrownianReal_rotate`, `exists_wiener`, `kmt_1d`,
   `kmt_1d_kernel`, `stein_coupling`, `tusnady_top`, `tusnady_cond` were not found in the surveyed Mathlib; re-check
   against the project and DLQG1 at freeze.

## 9. Open questions

* (obvious, AUTO candidate) Keep `Cond3` as in statements.md (it counts `j = i1`); the proof uses a one-cell slack;
  AUTO-10's wording describes the controlled part. One sentence in ERRATA would remove the ambiguity.
* (obvious) Prove the stronger "for every `c >= c0`" form of Lemma 7.3; no fallback `exists c` needed.
* (orchestrator) Approve route (b) subject to the K-S1 spike; PLAN §8's Fable candidate "dyadic KMT construction" becomes
  K11 and possibly K13.
* (orchestrator, optional) Wiener carrier `C_0` as a subtype for the planar existence (pointwise `L(-0) = L(0)`); no effect on
  frozen statements.
* (unverified) Remarks on Lawler-Limic Ch. 7 and the classical Tusnady lemma proofs are from memory; if route (a) becomes the
  fallback, a fresh reader must fetch Massart (2002), "Tusnady's lemma, 24 years later".
* The stand-in carrier in `KMT.lean` must be re-aligned with the final carrier names at freeze.

## 10. Hard rules

The hard rules of `briefs/_hard_rules.md` apply verbatim to every packet: no `sorry`, `admit`, custom axioms, `opaque`
placeholders, `native_decide`, `implemented_by`, `@[extern]`, unsafe code or heartbeat overrides in tracked files; every
file a `module` with `public section`; at most 1500 lines per file; no edits to frozen files, `PLAN.md`, `ERRATA.md`,
`STATUS.md`, `.lake/packages`; probes live in `.lake/probes/` and are deleted; report `#print axioms` for each new public
theorem; no subagents; check global names before defining them.
