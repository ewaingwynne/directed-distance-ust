# H0 — design of the heavy-tailed functional limit theorem behind Theorem 1.6

Status: design spike (no tracked code). All statements below were elaborated in transient probes
(`.lake/probes/H0/{S1,S2,S3,S4,T1}.lean`, deleted at the end); `sorry` bodies in the code blocks below are the probes' placeholders, not tracked code. Source: `paper.txt:L454-462`
(Thm 1.6), `L526-528` (proof from Thms 1.7, 1.8 via [Whi02]), `Exponent.tex` (§5). Rulings used: AUTO-8, AUTO-13, R4 Q1.

## 0. Summary and recommendation

1. **Generic theorem `heavyTail_twoSided_fclt` (G1).** For an independent two-sided real family `ξ : ℤ → Ω → ℝ`, identically
   distributed on `k ≥ 1` and on `k ≤ 0`, mean zero on both sides, with upper tail `P[ξ ≥ x] = c x^{-3/2} + o(x^{-3/2})`
   and exponential lower tail on the positive side, and `P[ξ(0) ≤ -x] = c x^{-3/2} + o(x^{-3/2})` with `ξ(0) ≤ 1` a.s. on
   the negative side (same `c` on both sides), the rescaled path `k^{-2/3} S(⌊k·⌋)` (`S = twoSidedWalk ξ`) converges in
   distribution in the local J1 topology to `(μ ⊗ μ).map wholeLineGlueZero` for some `μ` with
   `IsStrictStableUpwardLevyLaw (3/2) μ`. Elaborated verbatim in §2.1.
2. **Hypotheses: tails, not characteristic-function expansions (decision, §1).** The sealed Thms 1.7/1.8 only expose tails
   (1.6), (1.8), (1.9), mean zero, integrability and identical distribution. The expansions of F, G (§5, `Exponent.tex`: Lemmas "first and second parameter 0", "third parameter not 0", and the proof of Thm 1.8) are
   internal to the Thm 1.8 provider, carry a sign ambiguity `w_G = ± conj(w_F)` that §5 resolves only by the Tauberian step,
   and would not give the common constant of the two halves without that step. With tails, the common `c₂` of (1.8)/(1.9)
   is a hypothesis of G1 and the provider is ~60 lines (§2.2, compiles sorry-free modulo G1). The price is one generic
   Abelian lemma (tails => expansion, packet F2, the cheap direction of Prop 6.1); DLQG1 does not have it.
3. **Route.** Half-line FCLT proved *for two i.i.d. sequences with the same constant at once* (pair theorem, `halfLine_fclt_pair`):
   this gives `μ⁺ = μ⁻` without a uniqueness theorem on path space (the two window limits agree by fdd uniqueness on the
   windows, `measure_ext_of_fdd'`). Then glue (two independent halves, continuity of `wholeLineGlueZero`), and a
   deterministic perturbation bound `dist ≤ k^{-2/3} |ξ 0|` for the unavoidable one-index mismatch at the origin (§3.4).
4. **Size.** About 9-10k lines in 14 packets (S/M each; the whole is L). Provider ≈ 150 lines. Biggest unknowns: F2 (Abelian
   expansion with improper integrals), F4/F5 (in-project port of the half-line cutoff/projective machinery that DLQG1 keeps in
   a 396-module closure), F6d (upward jumps).
5. **DLQG1 imports.** 15 top modules, closure **63 modules / 19,294 lines**, all inside the already-built UNION-B-like set
   except `SkorokhodJ1LocalProjectiveLimit` and `SkewedStableHexpOfPos`, which I built (2.6 s, 6667 jobs). Not importable
   (closure >> 200): `Recursive.BusemannPositiveHalfLaw` (396 modules / 115k lines), `Probability.StableProcessPathSupport`
   (1226 / 410k). Their generic content must be re-proved in-project (§4.2) — **needs a ruling** (open question Q1).

## 1. Hypotheses: tails vs characteristic-function expansion

| | tails (recommended) | expansions (F, G of §5) |
|---|---|---|
| provided by sealed anchors | yes: `thm_1_7_3`, `thm_1_7_4`, `thm_1_8` verbatim | no: internal to the Thm 1.8 provider |
| common constant of the halves | hypothesis `c` (anchor `thm_1_8` has one `c`) | `w_G = ± conj(w_F)`; sign fixed only by Tauberian |
| consumed by DLQG1 | tightness needs `P[|X|>x] ≤ C x^{-3/2}` (from tails: `exists_powerTailBound`); fdd needs `hexp` (from tails: new Abelian lemma A1) | `hexp` directly; tightness bound still needs the tail (so Tauberian output anyway) |
| new work | A1 (≈1.2k lines) | coupling to Thm 1.8's provider internals |

Note that DLQG1's tightness theorem needs the *tail bound* even if the expansion is given, so the tail route is needed in
either case; the expansion route would only save A1 and only if the Thm 1.8 provider exports `hexp` with a fixed phase. Fallback
if A1 turns out harder than estimated: add a variant G1-exp taking `hexp` (same `κ`) for both halves plus the tail bounds,
and have the Thm 1.8 provider export the expansions.

Phase of κ. A1 produces the explicit constant `tailKappa c = -(I c) ∫₀^∞ (e^{iu} - 1) u^{-3/2} du`
(`Im(tailKappa c) = c ∫(1 - cos u) u^{-3/2} du > 0` is elementary, no Fresnel needed). Its closed form
`c √(2π) (1 + i)` (= DLQG1's `SpectrallyPositiveStableLaw (3/2) (c√(2π))`) would let one import
`spectrally_positive_stable_integrable_abs / _mean_eq_zero` (`Probability.StableNegativeMass`, 2 modules, 636 lines) instead of
proving the UI moment-transfer F6c (≈700 lines) but costs a Fresnel-type evaluation (≈300 lines). Optional, decide at F2.

## 2. Exact statements (verbatim, elaborated)

Common header of the probes (as in `P/.lake/probes/H0/S1.lean`, `S2.lean`; all carry `@[expose] public section`,
`noncomputable section`, `open MeasureTheory ProbabilityTheory Filter Asymptotics`, `open DirectedDistances.Probability`,
namespace `DirectedUST.H0` — final names below; the probe namespace is dropped in the real files).

Imports of the real generic file(s): `DirectedUST.Frozen.Probability.{IsStrictStableUpwardLevyLaw,ScalingPath,EvalAt}` (sealed
definitions) and the 15 DLQG1 modules of §4.1. No draft anchor is imported by the generic files; the provider imports the sealed
anchors `Thm_1_7_1..4`, `Thm_1_8` (only after they are SEALED, hard rule 4).

### 2.1 Generic theorem (G1)

```lean
/-- real-valued rescaled floor path -/
def scalingPathR (x : ℤ → ℝ) (k : ℕ) : WholeLineCadlag :=
  ⟨fun t => (((k + 1 : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) * x ⌊((k + 1 : ℕ) : ℝ) * t⌋,
    floorStep_isCadlag x _ ((k + 1 : ℕ) : ℝ) (by positivity)⟩

theorem scalingPath_eq (X : ℤ → ℤ) (k : ℕ) :
    scalingPath X k = scalingPathR (fun j => (X j : ℝ)) k := rfl
```
```lean
/-- G1: generic two-sided heavy-tailed FCLT. -/
theorem heavyTail_twoSided_fclt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ξ : ℤ → Ω → ℝ) (hmeas : ∀ k, Measurable (ξ k))
    (hind : iIndepFun ξ P)
    (hidPos : ∀ k : ℤ, 1 ≤ k → IdentDistrib (ξ k) (ξ 1) P P)
    (hidNeg : ∀ k : ℤ, k ≤ 0 → IdentDistrib (ξ k) (ξ 0) P P)
    (hintPos : Integrable (ξ 1) P) (hmeanPos : ∫ ω, ξ 1 ω ∂P = 0)
    (hintNeg : Integrable (ξ 0) P) (hmeanNeg : ∫ ω, ξ 0 ω ∂P = 0)
    (hlowPos : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x : ℝ, 0 ≤ x → P.real {ω | ξ 1 ω ≤ -x} ≤ Real.exp (-(c₁ * x)))
    (hupNeg : ∀ᵐ ω ∂P, ξ 0 ω ≤ 1)
    (c : ℝ) (hc : 0 < c)
    (htailPos : (fun x : ℝ => P.real {ω | x ≤ ξ 1 ω} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    (htailNeg : (fun x : ℝ => P.real {ω | ξ 0 ω ≤ -x} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) :
    ∃ μ : ProbabilityMeasure CadlagLocalZero,
      IsStrictStableUpwardLevyLaw (3 / 2) (μ : Measure CadlagLocalZero) ∧
      TendstoInDistribution (fun (k : ℕ) (ω : Ω) => scalingPathR (fun j => twoSidedWalk ξ j ω) k)
        atTop wholeLineGlueZero (fun _ => P)
        ((μ : Measure CadlagLocalZero).prod (μ : Measure CadlagLocalZero)) := by
  sorry
```

`scalingPath X k = scalingPathR (fun j => (X j : ℝ)) k` is `rfl` (needs `@[expose]`). Hypotheses are plain (no `Prop`
structure, so no non-vacuity obligation of rule 3 arises; non-vacuity of G1 is witnessed by the provider).

### 2.2 Provider shape for Thm 1.6 (AUTO-8)

The provider module is `DirectedUST/Internal/Anchors/Thm_1_6.lean`; once `thm_1_7_1..4`, `thm_1_8` are sealed its body is
`thm_1_6_of_generic X hX hB (thm_1_7_1 X hX hB) (thm_1_7_2 X hX hB) (thm_1_7_3 X hX hB) (thm_1_7_4 X hX hB) (thm_1_8 X hX hB)`.
Below, the five anchors' conclusions are taken as hypotheses (the probe cannot import draft anchors) and the proof is
complete except for the call to G1; it compiles (only G1 is `sorry`):

```lean
/-- AUTO-8 provider shape for Thm 1.6 from the sealed statements of Thms 1.7, 1.8. -/
theorem thm_1_6_of_generic (X : (ℕ → Step) → ℤ → ℤ) (hX : Measurable X)
    (hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω))
    (h171 : iIndepFun (fun (k : ℤ) (ω : ℕ → Step) => X ω k - X ω (k - 1)) walkLaw)
    (h172 : (∀ k : ℤ, 1 ≤ k →
      IdentDistrib (fun ω => X ω k - X ω (k - 1)) (fun ω => X ω 1 - X ω 0) walkLaw walkLaw) ∧
    (∀ k : ℤ, k ≤ 0 →
      IdentDistrib (fun ω => X ω k - X ω (k - 1)) (fun ω => X ω 0 - X ω (-1)) walkLaw walkLaw))
    (h173 : ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x → walkLaw.real {ω | ((X ω 1 - X ω 0 : ℤ) : ℝ) ≤ -x} ≤ Real.exp (-(c * x)))
    (h174 : ∀ᵐ ω ∂walkLaw, ∀ k : ℤ, k ≤ 0 → X ω k - X ω (k - 1) ≤ 1)
    (h18 : (Integrable (fun ω => ((X ω 1 - X ω 0 : ℤ) : ℝ)) walkLaw ∧ ∫ ω, ((X ω 1 - X ω 0 : ℤ) : ℝ) ∂walkLaw = 0) ∧
    (Integrable (fun ω => ((X ω 0 - X ω (-1) : ℤ) : ℝ)) walkLaw ∧
      ∫ ω, ((X ω 0 - X ω (-1) : ℤ) : ℝ) ∂walkLaw = 0) ∧
    ∃ c : ℝ, 0 < c ∧
      ((fun x : ℝ => walkLaw.real {ω | x ≤ ((X ω 1 - X ω 0 : ℤ) : ℝ)} - c * x ^ (-(3 / 2 : ℝ)))
          =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ))) ∧
      ((fun x : ℝ => walkLaw.real {ω | ((X ω 0 - X ω (-1) : ℤ) : ℝ) ≤ -x} - c * x ^ (-(3 / 2 : ℝ)))
          =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))) :
    ∃ μ : ProbabilityMeasure CadlagLocalZero,
      IsStrictStableUpwardLevyLaw (3 / 2) (μ : Measure CadlagLocalZero) ∧
      TendstoInDistribution (fun (k : ℕ) (ω : ℕ → Step) => scalingPath (X ω) k) atTop
        wholeLineGlueZero (fun _ => walkLaw)
        ((μ : Measure CadlagLocalZero).prod (μ : Measure CadlagLocalZero)) := by
```

```lean
  obtain ⟨⟨hi1, hm1⟩, ⟨hi0, hm0⟩, c, hc, ht1, ht0⟩ := h18
  obtain ⟨hpos, hneg⟩ := h172
  have hcast : Measurable (fun z : ℤ => (z : ℝ)) := measurable_of_countable _
  set ξ : ℤ → (ℕ → Step) → ℝ := fun k ω => ((X ω k - X ω (k - 1) : ℤ) : ℝ) with hξ
  have hmeasξ : ∀ k, Measurable (ξ k) := fun k =>
    hcast.comp (((measurable_pi_apply k).comp hX).sub ((measurable_pi_apply (k - 1)).comp hX))
  have hind : iIndepFun ξ walkLaw := h171.comp (fun _ => fun z : ℤ => (z : ℝ)) (fun _ => hcast)
  have hposR : ∀ k : ℤ, 1 ≤ k → IdentDistrib (ξ k) (ξ 1) walkLaw walkLaw := fun k hk => by
    have := (hpos k hk).comp hcast
    simpa [ξ, Function.comp_def] using this
  have hnegR : ∀ k : ℤ, k ≤ 0 → IdentDistrib (ξ k) (ξ 0) walkLaw walkLaw := fun k hk => by
    have := (hneg k hk).comp hcast
    simpa [ξ, Function.comp_def] using this
  have hup : ∀ᵐ ω ∂walkLaw, ξ 0 ω ≤ 1 := by
    filter_upwards [h174] with ω h
    have := h 0 le_rfl
    simp only [ξ]
    exact_mod_cast this
  obtain ⟨μ, hμ, hT⟩ := heavyTail_twoSided_fclt walkLaw ξ hmeasξ hind hposR hnegR hi1 hm1 hi0 hm0
    h173 hup c hc ht1 ht0
  refine ⟨μ, hμ, ?_⟩
  refine TendstoInDistribution.congr (fun k => ?_) (Filter.EventuallyEq.refl _ _) hT
  filter_upwards [hB] with ω hω
  rw [scalingPath_eq]
  congr 1
  funext j
  have := twoSidedWalk_telescope (fun k ω => ((X ω k : ℤ) : ℝ)) ω (by simp [hω.1]) j
  simpa [ξ] using this
```

with the telescoping lemma (proved, 35 lines, probe `S4.lean`):
```lean
theorem twoSidedWalk_telescope {Ω : Type*} (x : ℤ → Ω → ℝ) (ω : Ω) (h0 : x 0 ω = 0) (l : ℤ) :
    twoSidedWalk (fun k ω' => x k ω' - x (k - 1) ω') l ω = x l ω := by
  unfold twoSidedWalk
  split_ifs with hl
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hl
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have hs : Finset.Ioc (0 : ℤ) ((n + 1 : ℕ) : ℤ) = insert ((n + 1 : ℕ) : ℤ) (Finset.Ioc 0 (n : ℤ)) := by
        ext z; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hs, Finset.sum_insert (by simp)]
      rw [ih (by omega)]
      push_cast
      simp only [add_sub_cancel_right]
      ring
  · push Not at hl
    obtain ⟨n, hn⟩ : ∃ n : ℕ, l = -((n : ℤ) + 1) := ⟨(-l - 1).toNat, by omega⟩
    subst hn
    induction n with
    | zero =>
      have : Finset.Ioc (-(((0 : ℕ) : ℤ) + 1)) 0 = {0} := by ext z; simp only [Finset.mem_Ioc, Finset.mem_singleton]; push_cast; omega
      rw [this]; simp [h0]
    | succ n ih =>
      have hs : Finset.Ioc (-(((n + 1 : ℕ) : ℤ) + 1)) 0 = insert (-(((n + 1 : ℕ) : ℤ) + 1) + 1) (Finset.Ioc (-((n : ℤ) + 1)) 0) := by
        ext z; simp only [Finset.mem_Ioc, Finset.mem_insert]; push_cast; omega
      rw [hs, Finset.sum_insert (by simp)]
      have ih' := ih (by omega)
      push_cast at ih' ⊢
      have e1 : -((n : ℤ) + 1 + 1) + 1 = -((n : ℤ) + 1) := by ring
      have e2 : -((n : ℤ) + 1) - 1 = -((n : ℤ) + 1 + 1) := by ring
      rw [e1, e2]
      linarith
```

Size of the provider: ≈ 60 lines of proof + 40 of statement. Uses only: `iIndepFun.comp`, `IdentDistrib.comp`,
`TendstoInDistribution.congr`, `twoSidedWalk` (DLQG1).

## 3. Route

### 3.1 Dependency picture

```
tails (Thms 1.7, 1.8)
  |-- A2 powerTailBound_of_tails --> DLQG1 scaledPartialSumWindow_isTight_gt_one, heavyTail_maximal  (window tightness, UI bound)
  |-- A1 charFun_expansion_of_tails --> DLQG1 tendsto_skewStable_processVector_law  (fdd, explicit char. function)
window level (T > 0):  tight + fdd(on a co-countable S)  --tendsto_of_tight_of_fdd--> window laws -> nu_T ; nu_T unique (measure_ext_of_fdd')
local level:  cutoff vectors  M_N = nu_{N+2}.map(cutoffFactor N)  projective  --projectiveProbabilityOnInverseLimit--> nu on CadlagLocal
              tendsto_of_tendsto_finiteCutoffWindows  ==>  laws of halfPath converge to nu
limit properties of nu (all from the fdd formula + path properties)
two-sided: independence of halves, tendsto_prod_of_tendsto + continuous_wholeLineGlueZero, perturbation bound
```

### 3.2 Packets and statements

**F1 Basic (S, ≈450).** Defs `scalingPathR`, `halfPath`, `halfPathZero`, `tailKappa`, `psiKappa`, `StablePartitionChar`; càdlàg
proofs; `twoSidedWalk_telescope`; the decomposition lemma (F7). Elaborated:

```lean
/-- the half-line rescaled partial-sum path, in the local J1 carrier. -/
def halfPath {Ω : Type*} (ζ : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : CadlagLocal :=
  ⟨fun t => (((k + 1 : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) * partialSumZ ζ ω ⌊((k + 1 : ℕ) : ℝ) * (t : ℝ)⌋,
    sorry⟩

/-- the same, as an element of the zero-at-zero carrier. -/
def halfPathZero {Ω : Type*} (ζ : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : CadlagLocalZero :=
  ⟨halfPath ζ k ω, sorry⟩

/-- the explicit stable constant of a `c x^{-3/2}` upper tail. -/
def tailKappa (c : ℝ) : ℂ :=
  -(Complex.I * (c : ℂ)) * ∫ u in Set.Ioi (0 : ℝ), (Complex.exp (Complex.I * (u : ℂ)) - 1) * ((u : ℂ) ^ (-(3 / 2 : ℂ)))

/-- exponent of the strictly stable law with constant `κ`. -/
def psiKappa (κ : ℂ) (u : ℝ) : ℂ := (if 0 ≤ u then κ else star κ) * ((|u| ^ (3 / 2 : ℝ) : ℝ) : ℂ)

/-- partition characteristic function of the limit, with Lévy exponent `ψ_κ`. -/
def StablePartitionChar (κ : ℂ) (μ : Measure CadlagLocalZero) : Prop :=
  ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), 0 ≤ t 0 → Monotone t → ∀ u : Fin n → ℝ,
    ∫ x, Complex.exp (Complex.I * ((∑ j : Fin n, u j * (evalAt (t j.succ) x - evalAt (t j.castSucc) x) : ℝ) : ℂ)) ∂μ
      = ∏ j : Fin n, Complex.exp (-(((t j.succ - t j.castSucc : ℝ) : ℂ) * psiKappa κ (u j)))
```

**F2 TailExpansion (M, ≈1200; risk).** Abelian direction: with `E Y = 0`, `P[Y ≥ x] = c x^{-3/2} + o(x^{-3/2})` and exponential
lower tail, `charFun(Y)(t) = 1 - κ_±|t|^{3/2} + o(|t|^{3/2})` with `κ_+ = tailKappa c`, `κ_- = star κ_+`. Proof sketch:
`E e^{itY} - 1 = E[e^{itY} - 1 - itY]`; negative part is `O(t^2)` (exponential tail); positive part `= it ∫₀^∞ (e^{itx} - 1) P[Y>x] dx`
(Fubini), split at `M` and rescale `u = tx`. Needs the convergent improper integral
`∫₀^∞ (e^{iu} - 1) u^{-3/2} du`. A2 (`powerTailBound_of_tails`) is a thin wrapper over DLQG1 `exists_powerTailBound`
(sandwich `x < ·` vs `x ≤ ·`).

```lean
theorem charFun_expansion_of_tails {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : Measurable Y)
    (hint : Integrable Y P) (hmean : ∫ ω, Y ω ∂P = 0) (c : ℝ) (hc : 0 < c)
    (hup : (fun x : ℝ => P.real {ω | x ≤ Y ω} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    (hlow : ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧ ∀ x : ℝ, 0 ≤ x → P.real {ω | Y ω ≤ -x} ≤ C * Real.exp (-(c₁ * x))) :
    (fun t : ℝ => charFun (P.map Y) t -
        (1 - (if 0 ≤ t then tailKappa c else star (tailKappa c)) * ((|t| ^ (3 / 2 : ℝ) : ℝ) : ℂ)))
      =o[𝓝 0] fun t : ℝ => |t| ^ (3 / 2 : ℝ) := sorry

theorem tailKappa_im_pos (c : ℝ) (hc : 0 < c) : 0 < (tailKappa c).im := sorry

/-- power-tail bound from the asymptotic tail (feeds DLQG1 tightness and maximal inequality). -/
theorem powerTailBound_of_tails {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : Measurable Y) (c : ℝ)
    (hup : (fun x : ℝ => P.real {ω | x ≤ Y ω} - c * x ^ (-(3 / 2 : ℝ)))
      =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    (hlow : ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧ ∀ x : ℝ, 0 ≤ x → P.real {ω | Y ω ≤ -x} ≤ C * Real.exp (-(c₁ * x))) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → P.real {ω | x < |Y ω|} ≤ C * x ^ (-(3 / 2 : ℝ)) := sorry
```

**F3 WindowLimit (M, ≈1100).** Tightness and fdd by DLQG1 (both verified to typecheck against our hypotheses, probe `S3.lean`):

```lean
/-- B1a: tightness, from DLQG1 + A2. -/
theorem halfWindow_tight {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ζ : ℕ → Ω → ℝ) (c : ℝ) (hm : ∀ j, Measurable (ζ j)) (hi : iIndepFun ζ P)
    (hd : ∀ j, IdentDistrib (ζ j) (ζ 0) P P)
    (hint : Integrable (ζ 0) P) (hmean : ∫ ω, ζ 0 ω ∂P = 0)
    (hup : (fun x : ℝ => P.real {ω | x ≤ ζ 0 ω} - c * x ^ (-(3 / 2 : ℝ))) =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    (hlow : ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧ ∀ x : ℝ, 0 ≤ x → P.real {ω | ζ 0 ω ≤ -x} ≤ C * Real.exp (-(c₁ * x)))
    {T : ℝ} (hT : 0 < T) :
    IsTightMeasureSet (Set.range fun n : ℕ => P.map (scaledPartialSumWindow ζ (3 / 2) n hT)) := by
  obtain ⟨C, hC, htail⟩ := powerTailBound_of_tails P (ζ 0) (hm 0) c hup hlow
  exact scaledPartialSumWindow_isTight_gt_one P ζ hm hi hd (by norm_num) (by norm_num) hC htail hint hmean hT

/-- B1b: finite-dimensional convergence, from DLQG1 + A1. -/
theorem halfWindow_fdd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ζ : ℕ → Ω → ℝ) (c : ℝ) (hm : ∀ j, Measurable (ζ j)) (hi : iIndepFun ζ P)
    (hd : ∀ j, IdentDistrib (ζ j) (ζ 0) P P)
    (hexp : (fun t : ℝ => charFun (P.map (ζ 0)) t -
        (1 - (if 0 ≤ t then tailKappa c else star (tailKappa c)) * ((|t| ^ (3 / 2 : ℝ) : ℝ) : ℂ)))
      =o[𝓝 0] fun t : ℝ => |t| ^ (3 / 2 : ℝ))
    {k : ℕ} {t : ℕ → ℝ} (ht0 : 0 ≤ t 0) (hmono : Monotone t) :
    ∃ μlim : ProbabilityMeasure (EuclideanSpace ℝ (Fin k)), True := by
  obtain ⟨μ, _, _⟩ := tendsto_skewStable_processVector_law (P := P) hi hd hm (κp := tailKappa c)
    (κm := star (tailKappa c)) (ν := 3 / 2) (by norm_num) hexp (k := k) (t := t) ht0 hmono
  exact ⟨μ, trivial⟩
```

and the pair theorem on windows (compactness + `tendsto_of_tight_of_fdd` pattern of `sdp_window_tendsto_exists`, plus
`measure_ext_of_fdd'` to identify the limits of the two sequences; also a stochastic-continuity lemma: the window limit has
no fixed discontinuities at any time `t`, from `x(t) - x(s) =d x(t-s) -> 0`):

```lean
/-- window laws converge; the limit depends only on the constant `c` (pairwise statement). -/
theorem halfWindow_tendsto_pair {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (ζ₁ : ℕ → Ω₁ → ℝ) (ζ₂ : ℕ → Ω₂ → ℝ) (c : ℝ) (hc : 0 < c)
    (hm₁ : ∀ j, Measurable (ζ₁ j)) (hi₁ : iIndepFun ζ₁ P₁) (hd₁ : ∀ j, IdentDistrib (ζ₁ j) (ζ₁ 0) P₁ P₁)
    (hexp₁ : (fun t : ℝ => charFun (P₁.map (ζ₁ 0)) t -
        (1 - (if 0 ≤ t then tailKappa c else star (tailKappa c)) * ((|t| ^ (3 / 2 : ℝ) : ℝ) : ℂ)))
      =o[𝓝 0] fun t : ℝ => |t| ^ (3 / 2 : ℝ))
    (hm₂ : ∀ j, Measurable (ζ₂ j)) (hi₂ : iIndepFun ζ₂ P₂) (hd₂ : ∀ j, IdentDistrib (ζ₂ j) (ζ₂ 0) P₂ P₂)
    (hexp₂ : (fun t : ℝ => charFun (P₂.map (ζ₂ 0)) t -
        (1 - (if 0 ≤ t then tailKappa c else star (tailKappa c)) * ((|t| ^ (3 / 2 : ℝ) : ℝ) : ℂ)))
      =o[𝓝 0] fun t : ℝ => |t| ^ (3 / 2 : ℝ))
    (htight₁ : ∀ {T : ℝ} (hT : 0 < T), IsTightMeasureSet (Set.range fun n : ℕ =>
      P₁.map (scaledPartialSumWindow ζ₁ (3 / 2) n hT)))
    (htight₂ : ∀ {T : ℝ} (hT : 0 < T), IsTightMeasureSet (Set.range fun n : ℕ =>
      P₂.map (scaledPartialSumWindow ζ₂ (3 / 2) n hT)))
    {T : ℝ} (hT : 0 < T) :
    ∃ ν : ProbabilityMeasure (J1WindowD T hT),
      TendstoInDistribution (fun (n : ℕ) (ω : Ω₁) => scaledPartialSumWindow ζ₁ (3 / 2) n hT ω) atTop
        (id : J1WindowD T hT → J1WindowD T hT) (fun _ => P₁) (ν : Measure (J1WindowD T hT)) ∧
      TendstoInDistribution (fun (n : ℕ) (ω : Ω₂) => scaledPartialSumWindow ζ₂ (3 / 2) n hT ω) atTop
        (id : J1WindowD T hT → J1WindowD T hT) (fun _ => P₂) (ν : Measure (J1WindowD T hT)) := sorry
```

**F4 CutoffCalculus (M, ≈700).** In-project port (re-proof) of: `cutoffJ1Window` continuity (Billingsley cutoff product),
`restrictJ1Window` continuity at paths continuous at the right endpoint, `positiveHalfCutoffFactor` and its measurability.
DLQG1 has these only in `Recursive.BusemannPositiveHalfLaw` / `BusemannWindowLimitContinuity` (396 / 386 modules).

**F5 HalfLineRealization (M, ≈1300).** Cutoff marginals `L N` from the window limits (`ν_{N+2}.map(cutoffFactor N)`),
projectivity (uniqueness of weak limits), `projectiveProbabilityOnInverseLimit` and gluing of a window trajectory into a
càdlàg path (≈250 lines in DLQG1), `halfPath` measurable into the Borel σ-algebra of `CadlagLocal`
(`measurable_of_measurable_finiteCutoffWindows`), convergence via `tendsto_of_tendsto_finiteCutoffWindows`:

```lean
/-- F5: half-line realization on the local carrier, with the cutoff marginals pinned. -/
theorem halfLine_local_fclt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ζ : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (ζ j))
    (L : (N : ℕ) → ProbabilityMeasure (LocalCutoffTuple N))
    (hL : ∀ N, TendstoInDistribution (fun (k : ℕ) (ω : Ω) => finiteCutoffWindows N (halfPath ζ k ω)) atTop
      (id : LocalCutoffTuple N → LocalCutoffTuple N) (fun _ => P) (L N : Measure (LocalCutoffTuple N))) :
    ∃ ν : ProbabilityMeasure CadlagLocal, (∀ N, ν.map (finiteCutoffWindows N) = L N) ∧
      TendstoInDistribution (fun (k : ℕ) (ω : Ω) => halfPath ζ k ω) atTop
        (id : CadlagLocal → CadlagLocal) (fun _ => P) (ν : Measure CadlagLocal) := sorry
```

**F6a-e Limit properties (4 × M + S, ≈3000).** `IsStrictStableUpwardLevyLaw (3/2) μ` field by field:
- `isProb`: by construction.
- `indepIncr`, `stationaryIncr`, `strictlyStable`, `nondegenerate`: from `StablePartitionChar κ μ` (F6a: the fdd formula holds
  on the co-countable set `S` of times; extend to all times by right-continuity of paths and dominated convergence), then F6b:
  `iIndepFun_iff_charFunDual_pi` (Mathlib) for independence, `Measure.ext_of_charFun` for stationarity and stability
  (`ψ_κ(λ u) = λ^{3/2} ψ_κ(u)`, `λ > 0`), `κ.im > 0` for nondegeneracy (`exp(-ψ_κ) ≢ 1`).

```lean
/-- Lévy properties from the partition characteristic function. -/
theorem levy_of_stablePartitionChar (κ : ℂ) (hκ : 0 < κ.im) (μ : Measure CadlagLocalZero)
    [IsProbabilityMeasure μ] (h : StablePartitionChar κ μ) :
    (∀ (n : ℕ) (t : Fin (n + 1) → ℝ), 0 ≤ t 0 → Monotone t →
      iIndepFun (fun (j : Fin n) (x : CadlagLocalZero) => evalAt (t j.succ) x - evalAt (t j.castSucc) x) μ) ∧
    (∀ s h : ℝ, 0 ≤ s → 0 ≤ h → μ.map (fun x => evalAt (s + h) x - evalAt s x) = μ.map (evalAt h)) ∧
    (∀ t : ℝ, 0 < t → μ.map (evalAt t) = μ.map (fun x => t ^ (1 / (3 / 2 : ℝ)) * evalAt 1 x)) ∧
    μ {x | evalAt 1 x ≠ 0} ≠ 0 := sorry
```

- `meanZero` (F6c): the one-dimensional marginal `evalAt 1` is the weak limit (`evalAt 1` is a.s. continuous for the limit by
  F3's stochastic continuity, `tendsto_map_of_ae_continuousAt`) of `S_N / N^{2/3}`, uniformly integrable by
  `heavyTail_maximal` (`P[|S_k| > A k^{2/3}] ≤ C' A^{-3/2}`):

```lean
/-- moment transfer: weak limits of uniformly integrable mean-zero laws are integrable, mean zero. -/
theorem integrable_meanZero_of_tendsto_unifInt (μn : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
    (h : Tendsto μn atTop (𝓝 μ)) (hint : ∀ n, Integrable id (μn n : Measure ℝ))
    (hmean : ∀ n, ∫ y, y ∂(μn n : Measure ℝ) = 0)
    (hUI : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ n, ∫ y in {y | M < |y|}, |y| ∂(μn n : Measure ℝ) ≤ ε) :
    Integrable id (μ : Measure ℝ) ∧ ∫ y, y ∂(μ : Measure ℝ) = 0 := sorry
```

- `upwardJumps` (F6d): positive half: the sets `{x | all jumps on [0,T] ≥ -ε}` are closed (DLQG1's window version
  `isClosed_j1Window_jump_lower_bound` is ≈60 lines: generic, re-prove), the prelimit mass tends to 1
  (`P[∃ j ≤ NT, ζ_j ≤ -ε N^{2/3}] ≤ NT·C·exp(-c₁ ε N^{2/3}) → 0` for the exponential lower tail; for the negative half
  `ζ' = -ξ(-·) ≥ -1` a.s.), portmanteau for closed sets (`limsup_measure_closed_le_of_tendsto`), then `ε = 1/m`, `T = m`:

```lean
/-- upward jumps: the jump lower-bound sets are closed in the local topology. -/
theorem isClosed_jumpLowerBound (ε T : ℝ) :
    IsClosed {x : CadlagLocal | ∀ t : Set.Ici (0 : ℝ), (t : ℝ) ≤ T →
      -ε ≤ x.1 t - Function.leftLim x.1 t} := sorry
```

- F6e: `CadlagLocal → CadlagLocalZero` (`{x | x 0 = 0}` is closed, the laws live there):

```lean
/-- F6d: transfer from the local carrier to the zero-at-zero subtype. -/
theorem tendstoInDistribution_zero_of_local {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (p : ℕ → Ω → CadlagLocalZero)
    (ν : ProbabilityMeasure CadlagLocal) (hν : (ν : Measure CadlagLocal) {x | x.1 ⟨0, le_rfl⟩ = 0} = 1)
    (h : TendstoInDistribution (fun k ω => (p k ω).1) atTop (id : CadlagLocal → CadlagLocal)
      (fun _ => P) (ν : Measure CadlagLocal)) :
    ∃ μ : ProbabilityMeasure CadlagLocalZero,
      (μ : Measure CadlagLocalZero).map Subtype.val = (ν : Measure CadlagLocal) ∧
      TendstoInDistribution p atTop (id : CadlagLocalZero → CadlagLocalZero) (fun _ => P) (μ : Measure _) := sorry
```

**Pair theorem (assembled from F3-F6, S ≈300).**

```lean
theorem halfLine_fclt_pair {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (ζ₁ : ℕ → Ω₁ → ℝ) (ζ₂ : ℕ → Ω₂ → ℝ) (c : ℝ) (hc : 0 < c)
    (hm₁ : ∀ j, Measurable (ζ₁ j)) (hi₁ : iIndepFun ζ₁ P₁) (hd₁ : ∀ j, IdentDistrib (ζ₁ j) (ζ₁ 0) P₁ P₁)
    (hint₁ : Integrable (ζ₁ 0) P₁) (hmean₁ : ∫ ω, ζ₁ 0 ω ∂P₁ = 0)
    (hup₁ : (fun x : ℝ => P₁.real {ω | x ≤ ζ₁ 0 ω} - c * x ^ (-(3 / 2 : ℝ))) =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    (hlow₁ : ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧ ∀ x : ℝ, 0 ≤ x → P₁.real {ω | ζ₁ 0 ω ≤ -x} ≤ C * Real.exp (-(c₁ * x)))
    (hm₂ : ∀ j, Measurable (ζ₂ j)) (hi₂ : iIndepFun ζ₂ P₂) (hd₂ : ∀ j, IdentDistrib (ζ₂ j) (ζ₂ 0) P₂ P₂)
    (hint₂ : Integrable (ζ₂ 0) P₂) (hmean₂ : ∫ ω, ζ₂ 0 ω ∂P₂ = 0)
    (hup₂ : (fun x : ℝ => P₂.real {ω | x ≤ ζ₂ 0 ω} - c * x ^ (-(3 / 2 : ℝ))) =o[atTop] fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
    (hlow₂ : ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧ ∀ x : ℝ, 0 ≤ x → P₂.real {ω | ζ₂ 0 ω ≤ -x} ≤ C * Real.exp (-(c₁ * x))) :
    ∃ μ : ProbabilityMeasure CadlagLocalZero,
      IsStrictStableUpwardLevyLaw (3 / 2) (μ : Measure CadlagLocalZero) ∧
      TendstoInDistribution (fun (k : ℕ) (ω : Ω₁) => halfPathZero ζ₁ k ω) atTop
        (id : CadlagLocalZero → CadlagLocalZero) (fun _ => P₁) (μ : Measure CadlagLocalZero) ∧
      TendstoInDistribution (fun (k : ℕ) (ω : Ω₂) => halfPathZero ζ₂ k ω) atTop
        (id : CadlagLocalZero → CadlagLocalZero) (fun _ => P₂) (μ : Measure CadlagLocalZero) := sorry
```

### 3.3 Two-sided assembly (F7, ≈2100 in three packets)

Slutsky for metric targets (Mathlib's `tendstoInDistribution_of_tendstoInMeasure_sub` needs a normed group; the direct proof
copies its pattern with bounded Lipschitz test functions):

```lean
/-- Slutsky for metric targets (Mathlib's version needs a normed group). -/
theorem tendstoInDistribution_of_dist_le {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure Ω') [IsProbabilityMeasure ν]
    (X Y : ℕ → Ω → E) (Z : Ω' → E)
    (hXZ : TendstoInDistribution X atTop Z (fun _ => P) ν) (hY : ∀ k, AEMeasurable (Y k) P)
    (δ : ℕ → Ω → ℝ) (hδ : ∀ k ω, dist (Y k ω) (X k ω) ≤ δ k ω)
    (hδm : ∀ k, AEMeasurable (δ k) P)
    (hδ0 : Tendsto (fun k => ∫ ω, min 1 (δ k ω) ∂P) atTop (𝓝 0)) :
    TendstoInDistribution Y atTop Z (fun _ => P) ν := sorry
```

Independent halves converge jointly (independence of `ζ⁺ = ξ(·+1)` and `ζ⁻ = -ξ(-(·+1))` from `iIndepFun ξ` by
`indep_iSup_of_disjoint`; law of the pair = product; `tendsto_prod_of_tendsto` + `continuous_wholeLineGlueZero`):

```lean
/-- Independent halves converge jointly; glue is continuous. -/
theorem tendstoInDistribution_glue {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (p q : ℕ → Ω → CadlagLocalZero)
    (μ ν : ProbabilityMeasure CadlagLocalZero)
    (hp : TendstoInDistribution p atTop (id : CadlagLocalZero → CadlagLocalZero) (fun _ => P) (μ : Measure _))
    (hq : TendstoInDistribution q atTop (id : CadlagLocalZero → CadlagLocalZero) (fun _ => P) (ν : Measure _))
    (hind : ∀ k, IndepFun (p k) (q k) P) :
    TendstoInDistribution (fun k ω => wholeLineGlueZero (p k ω, q k ω)) atTop wholeLineGlueZero
      (fun _ => P) ((μ : Measure CadlagLocalZero).prod (ν : Measure CadlagLocalZero)) := sorry
```

Measurability of the path map into `WholeLineCadlag` (needed for `TendstoInDistribution.forall_aemeasurable`). Plan: the map
`x ↦ scalingPathR x k` is continuous for the product topology on `ℤ → ℝ` (each Billingsley window distance involves finitely many
coordinates and is bounded by the sup distance via `j1WindowDist_le_sup_dist`, tails of the weighted sum are `≤ 2^{-m}`), hence
Borel measurable, and the product σ-algebra on `ℤ → ℝ` equals the Borel one:

```lean
/-- measurability of the real-valued rescaled floor path in the local whole-line topology. -/
theorem measurable_scalingPathR (k : ℕ) :
    Measurable (fun x : ℤ → ℝ => (⟨fun t => (((k + 1 : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) * x ⌊((k + 1 : ℕ) : ℝ) * t⌋,
      floorStep_isCadlag x _ ((k + 1 : ℕ) : ℝ) (by positivity)⟩ : WholeLineCadlag)) := sorry
```

### 3.4 The origin mismatch (decision recorded)

With `S = twoSidedWalk ξ`, the left-limit version of `s ↦ k^{-2/3} S(⌊-ks⌋)` is `s ↦ k^{-2/3} (-ξ 0 - Σ_{i=1}^{⌈ks⌉-1} ξ(-i))`:
the reversed walk has **one extra term `-ξ 0` at the origin**. Hence `scalingPathR(S) = wholeLineGlueZero(p⁺, p⁻) - k^{-2/3} ξ(0) 1_{t<0}`
exactly, with `p⁺ = halfPathZero (ξ(·+1))`, `p⁻ = halfPathZero (-ξ(-(·+1)))`, both zero at 0. The perturbation is a step, not
continuous in J1, so the proof uses the *sup-norm* bound `dist ≤ k^{-2/3} |ξ 0|` (the identity time change) and the Slutsky lemma
with `δ_k = k^{-2/3} |ξ 0|`, `E min(1, δ_k) → 0` by dominated convergence (no moment assumption):

```lean
/-- the exact decomposition: scaling path = glue of the two half paths + a small constant on `t < 0`. -/
theorem dist_scalingPathR_glue_le {Ω : Type*} (ξ : ℤ → Ω → ℝ) (ω : Ω) (k : ℕ) :
    dist (wholeLineGlueZero (halfPathZero (fun j ω => ξ ((j : ℤ) + 1) ω) k ω,
        halfPathZero (fun j ω => -ξ (-((j : ℤ) + 1)) ω) k ω))
      ⟨fun t => (((k + 1 : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) * twoSidedWalk ξ ⌊((k + 1 : ℕ) : ℝ) * t⌋ ω, sorry⟩
      ≤ (((k + 1 : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) * |ξ 0 ω| := sorry
```

(The brief's wording "left-limit convention AUTO-13" is exactly the `leftLim` in `wholeLineGlue_negative`: for `t < 0`,
`glue(t) = y.leftLim ⟨-t, _⟩`; I checked the identity of §3.4 index by index.)

### 3.5 Packet table

| id | content | size | depends on | main risk |
|---|---|---|---|---|
| F1 | defs, càdlàg, telescoping, bridging | S ≈450 | - | - |
| F2 | A1, A2, `Im κ > 0` | M ≈1200 | F1 | improper integrals, Fubini; Fresnel only if closed form wanted |
| F3 | window tight + fdd + pair limit + stochastic continuity | M ≈1100 | F1, F2 | continuity-time bookkeeping on `S` |
| F4 | cutoff-product / restriction continuity, cutoff factor | M ≈700 | F1 | port of DLQG1 proofs (policy Q1) |
| F5 | projective realization on `CadlagLocal`, measurability, local convergence | M ≈1300 | F3, F4 | trajectory gluing càdlàg (≈250 lines) |
| F6a | `StablePartitionChar` for the limit at all times | M ≈700 | F3, F5 | extension from `S` to all times |
| F6b | Lévy fields from the char. function | M ≈700 | F6a | `iIndepFun` over `Fin n` via `charFunDual_pi` |
| F6c | UI transfer, integrable + mean zero | M ≈700 | F5, F6a | layer-cake estimate for `E[|Y| 1_{|Y|>M}]` (or Fresnel shortcut, §1) |
| F6d | closed jump sets, portmanteau, half-line transfer | M ≈800 | F5 | cutoff-weighted `leftLim` lemma |
| F6e | `CadlagLocal → CadlagLocalZero` transfer | S ≈250 | F5 | embedding/portmanteau API |
| F7a | metric Slutsky | S ≈250 | - | - |
| F7b | independent halves, glue, whole-line measurability, decomposition | M ≈1100 | F5, F6e, F7a | measurability via product-topology continuity |
| F7c | pair theorem + G1 assembly | S ≈650 | all | - |
| F8 | Thm 1.6 provider | S ≈150 | G1, sealed 1.7.1-4, 1.8 | - |
Total ≈ 9.9k lines (L). Critical path F1 → F2 → F3 → F5 → F6a → F6b/c/d → F7c.
Parallelism (two agents): {F2} ∥ {F4, F7a, F7b-part}; then {F3} ∥ {F6b} (needs only the char-fn statement).
Dependency on the project's sealed state: G1 needs none of Thms 1.5, 1.7, 1.8; only F8 does. So F1-F7 can run **now**, in parallel
with fronts A/B (no draft anchor needed).

## 4. DLQG1 imports

### 4.1 Imported (closure computed with the survey's script pointed at `.lake/packages/DirectedDistances`)

| module (DirectedDistances.Probability.) | what | closure |
|---|---|---|
| `ScaledWindowModulusGtOne` | `scaledPartialSumWindow_isTight_gt_one` | 34 / 12,315 |
| `SkewedStableProcessFdd` | `tendsto_skewStable_processVector_law` | 9 / 1,152 |
| `SkewedStableHexpOfPos` | (optional: `charFun_hexp_of_pos_expansion`, one-sided expansions) | 3 / 437 |
| `SkorokhodJ1WindowConvergence` | `tendsto_of_tight_of_fdd`, `tendsto_map_windowEvalVec`, `tendsto_map_of_ae_continuousAt` | 34 / 9,783 |
| `SkorokhodJ1WindowContinuityTimes` | `continuityTimes`, `countable_compl_continuityTimes` | 30 / 7,987 |
| `SkorokhodJ1WindowCylinder` | `measure_ext_of_fdd'` (uniqueness of window limits) | 31 / 9,040 |
| `SkorokhodJ1WindowBorel` | `measurable_scaledPartialSumWindow` | 26 / 7,192 |
| `SkorokhodJ1WindowPolish` | `J1WindowD`, `restrictJ1Window`, Polish instance | in the above |
| `SkorokhodJ1LocalLawCriterionFinal` | `tendsto_of_tendsto_finiteCutoffWindows`, `finiteCutoffWindows`, local metric | 39 / 11,975 |
| `SkorokhodJ1LocalProjectiveLimit` | `projectiveProbabilityOnInverseLimit` | 32 / 9,941 (built by me) |
| `WholeLineGlueLaw` | `wholeLineGlueZero`, `continuous_wholeLineGlueZero`, `CadlagLocalZero` | 45 / 13,580 |
| `ProductLawConvergence` | `probabilityProduct`, `tendsto_prod_of_tendsto` | 1 / 71 |
| `PowerTailBounds` | `exists_powerTailBound` | 1 / 661 |
| `HeavyTailMaximal` | `heavyTail_maximal` | 1 / 743 |
| `TwoSidedFluctuation` | `twoSidedWalk` | 2 / 918 |
| `SkorokhodFloorStep` (via the above) | `floorStep_isCadlag`, `floorStep_left_limit` | in the above |

**Union closure: 63 modules, 19,294 lines** (`python3 -I closure.py` equivalent, `miss.py`: all oleans present after building
`SkorokhodJ1LocalProjectiveLimit` and `SkewedStableHexpOfPos`, `lake build` 2.6 s). Joint-import check: probe `T1.lean`
imports all 15 and `#check`s `projectiveProbabilityOnInverseLimit`, `measure_ext_of_fdd'`, `heavyTail_maximal`,
`restrictJ1Window`, `probabilityProduct`: OK. Disk: 13 GB free before and after.

### 4.2 Not importable; generic content to re-prove in-project (not copy)

| DLQG1 module | closure | generic pieces trapped inside | planned |
|---|---|---|---|
| `Recursive.BusemannPositiveHalfLaw` | 396 / 115,318 | `cutoffJ1Window`+`continuous_cutoffJ1Window` (≈120 lines), `positiveHalfCutoffFactor`, `PositiveHalfWindowTrajectory`/`positiveHalfWindowGlue` (≈250), `measurable_of_measurable_finiteCutoffWindows` (≈40) | F4, F5 |
| `Recursive.BusemannWindowLimitContinuity` | 386 / 111,174 | `continuousAt_restrictJ1Window_of_path_continuousAt` (≈200, Billingsley Thm 16.2) | F4 |
| `Probability.StableProcessPathSupport` | 1226 / 410,789 | `isClosed_j1Window_jump_lower_bound` (≈60) and helpers | F6d |
Union of the first two with the FCLT set: 404 modules / 117,559 lines; 294 of their 396 modules are not built. Importing instead of
re-proving would save ≈1.4k lines (F4 and part of F5) at the cost of building ≈300 modules (≈15-20 min at 4 threads by the
survey's extrapolation, ≈0.7-1 GB). I did not build them (limit ~200 modules). Open question Q1.

## 5. Risks

1. **F2 (Abelian lemma).** Not in DLQG1 or Mathlib. Improper integrals in Lean are laborious, but the estimate is classical and
   self-contained; fallback G1-exp (§1). Mitigation: a spike on `∫₀^∞ (e^{iu} - 1) u^{-3/2} du` convergence and the `o(t^{3/2})` split
   before committing F3.
2. **Same-`μ` for both halves.** Solved by the pair theorem (window limits coincide via `measure_ext_of_fdd'`; the cutoff
   marginals then coincide, hence one `ν` realizes both). If that bookkeeping blows up, fallback: uniqueness of laws on
   `CadlagLocalZero` from fdd (needs `Borel = σ(evaluations)` on the local space, not in DLQG1).
3. **Stochastic continuity / fixed times.** `tendsto_map_of_ae_continuousAt` needs the limit to be a.s. continuous at the integer
   times; DLQG1 proves this in a heavy module (`sdpBusemannWindowLimit_continuousAt`); here it follows from `x(t) =d x(t-s)`-type
   fdd and cadlag (≈150 lines, F3).
4. **Measurability into the Borel σ-algebra of `WholeLineCadlag`** (hidden requirement of `TendstoInDistribution`; `P.map f = 0`
   for non-AEMeasurable `f`, which would make tightness vacuous). Plan in §3.3; ≈500 lines.
5. **Origin mismatch** (§3.4): resolved by the sup-norm Slutsky; no extra moment hypothesis.
6. **UI for the mean** needs the maximal inequality constant uniformly in `k`: DLQG1's `heavyTail_maximal` gives it
   (`k ≥ 1`, `A ≥ 1`).
7. **Build/perf.** The generic files import 63 DLQG1 modules + Mathlib probability; each file ≤ 1500 lines, so ≥ 8 files.
8. **Policy** (CLAUDE.md "never copy its code" vs ≈1.4k lines of re-proof): Q1.

## 6. Open questions

- **Q1 (author/orchestrator).** Re-prove F4/F5/F6d pieces in-project (recommended: smaller build, no dependency on a 396-module
  Busemann-specific closure) or build and import `Recursive.BusemannPositiveHalfLaw` + `BusemannWindowLimitContinuity`
  (404 modules)? Re-proving is re-implementation of generic lemmas, not copying text, but this should be ruled explicitly.
- **Q2.** Accept the tail-hypothesis design (G1, §2.1) and the same-constant pair theorem? The statement is not weaker than
  the paper's (every hypothesis is a conclusion of a sealed anchor).
- **Q3.** Closed form `tailKappa c = c√(2π)(1+i)` (Fresnel, ≈300 lines) in exchange for importing DLQG1's stable-law moment lemmas
  (removes F6c, ≈700 lines)? Decide after the F2 spike.
- **Q4.** Whether G1 should live in `Infrastructure/LimitTheory/HeavyTail/` (proposed) with the frozen definitions
  `IsStrictStableUpwardLevyLaw`/`EvalAt` imported by an Infrastructure file (allowed: sealed definitions), or the limit-law
  predicate-dependent part should sit in `Internal/`.
- **Q5.** Thm 1.8 as frozen asserts `P[X(1)-X(0) ≥ x] ~ c x^{-3/2}` with `≥`; DLQG1's `exists_powerTailBound` uses `x < ·`. Handled by a
  sandwich in A2 (no statement change).

## 7. What was verified in probes

- `S1.lean`: `scalingPathR`, G1, and the Thm 1.6 provider (`thm_1_6_of_generic`) elaborate; the provider proof is complete except for
  the G1 call (uses the proved telescoping lemma).
- `S2.lean`: every statement of §3 elaborates (`sorry` bodies).
- `S3.lean`: DLQG1's `scaledPartialSumWindow_isTight_gt_one` and `tendsto_skewStable_processVector_law` apply to our hypotheses
  with `ν = 3/2`, `κp = tailKappa c`, `κm = star (tailKappa c)` (given A1, A2).
- `T1.lean`: the 15-module import set is jointly importable.
- Name-clash check: none of the new global names occurs in `DirectedUST/`, DLQG1 or Mathlib.
