module

public import DirectedUST.Internal.Section4.ShiftRight
public import DirectedUST.Internal.Section4.ShiftLeft
public import DirectedUST.Internal.Thm15.Hit
public import DirectedUST.Internal.Thm15.Measurable
public import DirectedUST.Frozen.Probability.InstIsProbabilityMeasureWalkLaw
public import Mathlib.Probability.IdentDistrib

/-!
# Stationarity of the Busemann increments (Theorem 1.7 (2), packet P44 of S4G)

* `identDistrib_of_shift_stopped`: if `f = g ∘ θ_τ` almost surely for an a.s. finite coordinate
  stopping time `τ`, then `f` and `g` are identically distributed under `walkLaw`
  (strong Markov property `strongMarkov_inter` with `A = univ`);
* `incr_busemannFn_identDistrib_right`, `incr_busemannFn_identDistrib_left`: for the canonical
  Busemann function, via SI-R at `η_{k-1}` and SI-L at `τ_{-k}`;
The anchor `thm_1_7_2` itself (transport from `busemannFn` by `ae_eq_busemannFn`) is in the provider
  `DirectedUST.Internal.Anchors.Thm_1_7_2`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Infrastructure.Walk
open scoped ENNReal

namespace DirectedUST.Internal

/-- Strong Markov transfer: `f = g ∘ θ_τ` a.s. for an a.s. finite stopping time gives equality of laws. -/
theorem identDistrib_of_shift_stopped {β : Type*} [MeasurableSpace β]
    {τ : (ℕ → Step) → ℕ∞} (hτ : IsCoordStoppingTime τ) (hfin : ∀ᵐ ω ∂walkLaw, τ ω ≠ ⊤)
    {f g : (ℕ → Step) → β} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ᵐ ω ∂walkLaw, f ω = g (shiftN (τ ω).toNat ω)) :
    IdentDistrib f g walkLaw walkLaw := by
  refine ⟨hf.aemeasurable, hg.aemeasurable, ?_⟩
  ext B hB
  rw [Measure.map_apply hf hB, Measure.map_apply hg hB]
  have hSM := strongMarkov_inter uniformStep (τ := τ) (A := Set.univ) (B := g ⁻¹' B)
    (fun n => by simpa using hτ n) (hg hB)
  have h1 : walkLaw {ω | τ ω ≠ ⊤} = 1 :=
    (mem_ae_iff_prob_eq_one hτ.measurableSet_top.compl).1 hfin
  have h2 : walkLaw (f ⁻¹' B) = walkLaw (Set.univ ∩ {ω | τ ω ≠ ⊤} ∩
      {ω | shiftN (τ ω).toNat ω ∈ g ⁻¹' B}) := by
    refine measure_congr ?_
    filter_upwards [h, hfin] with ω h3 h4
    simp [h3, h4]
  have h5 : Set.univ ∩ {ω | τ ω ≠ ⊤} = {ω | τ ω ≠ ⊤} := Set.univ_inter _
  rw [h2]
  have hSM' : walkLaw (Set.univ ∩ {ω | τ ω ≠ ⊤} ∩ {ω | shiftN (τ ω).toNat ω ∈ g ⁻¹' B}) =
      walkLaw (Set.univ ∩ {ω | τ ω ≠ ⊤}) * walkLaw (g ⁻¹' B) := hSM
  rw [hSM', h5, h1, one_mul]

/-- the first hitting time of `-k` by `R` is a.s. finite -/
theorem ae_stopR_ne_top (k : ℕ) : ∀ᵐ ω ∂walkLaw,
      ((hitTimeR ω k).map (fun n : ℕ => (n : ℕ∞))).getD ⊤ ≠ ⊤ := by
    filter_upwards [ae_hit] with ω hω
    obtain ⟨n, hn⟩ := (hω k).2
    have : hitTimeR ω k ≠ none := fun h => (Mullin.hitTimeR_eq_none_iff ω k).1 h n hn
    cases h : hitTimeR ω k with
    | none => exact absurd h this
    | some m => simp

/-- the first hitting time of `-m` by `L` is a.s. finite -/
theorem ae_stopL_ne_top (m : ℕ) : ∀ᵐ ω ∂walkLaw,
      ((hitTimeL ω m).map (fun n : ℕ => (n : ℕ∞))).getD ⊤ ≠ ⊤ := by
    filter_upwards [ae_hit] with ω hω
    obtain ⟨n, hn⟩ := (hω m).1
    have : hitTimeL ω m ≠ none := fun h => (Mullin.hitTimeL_eq_none_iff ω m).1 h n hn
    cases h : hitTimeL ω m with
    | none => exact absurd h this
    | some m => simp

theorem measurable_incr_busemannFn (j : ℤ) :
    Measurable fun ω : ℕ → Step => incr (busemannFn ω) j :=
  (measurable_busemannFn_apply j).sub (measurable_busemannFn_apply (j - 1))

/-- Right stationarity for the canonical Busemann function: `D_{k+1} ~ D_1` for `k ≥ 1`. -/
theorem identDistrib_incr_busemannFn_right (k : ℕ) (hk : 1 ≤ k) :
    IdentDistrib (fun ω => incr (busemannFn ω) ((k : ℤ) + 1)) (fun ω => incr (busemannFn ω) 1)
      walkLaw walkLaw := by
  have hfin := ae_stopR_ne_top k
  refine identDistrib_of_shift_stopped (isCoordStoppingTime_hitTimeR k) hfin
    (measurable_incr_busemannFn _) (measurable_incr_busemannFn 1) ?_
  filter_upwards [busemannFn_shift_right k hk, hfin] with ω h hf
  cases hh : hitTimeR ω k with
  | none => simp [hh] at hf
  | some n =>
    have := h n hh 1 le_rfl
    simpa [hh] using this

/-- Left stationarity for the canonical Busemann function: `D_{-m} ~ D_0`. -/
theorem identDistrib_incr_busemannFn_left (m : ℕ) :
    IdentDistrib (fun ω => incr (busemannFn ω) (-(m : ℤ))) (fun ω => incr (busemannFn ω) 0)
      walkLaw walkLaw := by
  have hfin := ae_stopL_ne_top m
  refine identDistrib_of_shift_stopped (isCoordStoppingTime_hitTimeL m) hfin
    (measurable_incr_busemannFn _) (measurable_incr_busemannFn 0) ?_
  filter_upwards [busemannFn_shift_left m, hfin] with ω h hf
  cases hh : hitTimeL ω m with
  | none => simp [hh] at hf
  | some n =>
    have := h n hh 0
    simpa [hh] using this

end DirectedUST.Internal
