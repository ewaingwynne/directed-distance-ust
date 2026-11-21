module

public import DirectedUST.Frozen.Probability.ScalingPath
public import DirectedUST.Frozen.Probability.EvalAt
public import DirectedDistances.Probability.WholeLineGlueLaw
public import DirectedDistances.Probability.TwoSidedFluctuation
public import DirectedDistances.Probability.ScaledPartialSumWindow
public import DirectedDistances.Probability.SkorokhodFloorStep

/-!
# Heavy-tailed FCLT: basic definitions (packet F1)

Source-independent limit-theory infrastructure for Theorem 1.6 (design `review/plans/FCLT-design.md`,
§2.1, §3.2 F1).  Contents:

* `scalingPathR`: the real-valued rescaled floor path `t ↦ k^{-2/3} x(⌊k t⌋)` as a whole-line càdlàg
  path (the frozen `DirectedUST.scalingPath` is its integer-valued instance, `scalingPath_eq`);
* `halfPath`, `halfPathZero`: the half-line rescaled partial-sum paths in the local J1 carriers;
* `tailKappa`, `psiKappa`, `StablePartitionChar`: the stable constant of a `c x^{-3/2}` tail, the
  Lévy exponent, and the partition characteristic function of the limit;
* `twoSidedWalk_telescope`: the two-sided walk of the increments of `x` is `x` when `x 0 = 0`.
-/

open MeasureTheory ProbabilityTheory Filter Asymptotics
open DirectedDistances.Probability
open scoped Topology

namespace DirectedUST.Infrastructure.HeavyTail

@[expose] public section

noncomputable section

/-- The real-valued rescaled floor path `t ↦ (k+1)^{-2/3} x ⌊(k+1) t⌋` as a càdlàg path on `ℝ`. -/
def scalingPathR (x : ℤ → ℝ) (k : ℕ) : WholeLineCadlag :=
  ⟨fun t => (((k + 1 : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) * x ⌊((k + 1 : ℕ) : ℝ) * t⌋,
    floorStep_isCadlag x _ ((k + 1 : ℕ) : ℝ) (by positivity)⟩

/-- The integer-valued frozen scaling path is the real-valued one. -/
theorem scalingPath_eq (X : ℤ → ℤ) (k : ℕ) :
    DirectedUST.scalingPath X k = scalingPathR (fun j => (X j : ℝ)) k := rfl

/-- Restricting a càdlàg function on `ℝ` to the nonnegative half-line gives a càdlàg function. -/
theorem isCadlag_restrict_Ici {f : ℝ → ℝ} (hf : IsCadlag f) :
    IsCadlag (fun t : Set.Ici (0 : ℝ) => f (t : ℝ)) := by
  constructor
  · intro a
    have hi : Tendsto (fun t : Set.Ici (0 : ℝ) => (t : ℝ)) (𝓝[Set.Ioi a] a)
        (𝓝[Set.Ioi (a : ℝ)] (a : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(continuous_subtype_val.continuousAt.tendsto).mono_left nhdsWithin_le_nhds, ?_⟩
      apply eventually_nhdsWithin_of_forall
      intro u hu
      exact Set.mem_Ioi.mpr hu
    exact (hf.isRightContinuous (a : ℝ)).tendsto.comp hi
  · intro a
    obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (a : ℝ)
    have hi : Tendsto (fun t : Set.Ici (0 : ℝ) => (t : ℝ)) (𝓝[Set.Iio a] a)
        (𝓝[Set.Iio (a : ℝ)] (a : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(continuous_subtype_val.continuousAt.tendsto).mono_left nhdsWithin_le_nhds, ?_⟩
      apply eventually_nhdsWithin_of_forall
      intro u hu
      exact Set.mem_Iio.mpr hu
    exact ⟨l, hl.comp hi⟩

/-- The half-line rescaled partial-sum path `t ↦ (k+1)^{-2/3} ∑_{j < ⌊(k+1) t⌋} ζ j` in the local
J1 carrier of càdlàg paths on `[0, ∞)`. -/
def halfPath {Ω : Type*} (ζ : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : CadlagLocal :=
  ⟨fun t => (((k + 1 : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) * partialSumZ ζ ω ⌊((k + 1 : ℕ) : ℝ) * (t : ℝ)⌋,
    isCadlag_restrict_Ici
      (f := fun t : ℝ => (((k + 1 : ℕ) : ℝ)) ^ (-(2 / 3 : ℝ)) * partialSumZ ζ ω ⌊((k + 1 : ℕ) : ℝ) * t⌋)
      (floorStep_isCadlag (partialSumZ ζ ω) _ ((k + 1 : ℕ) : ℝ) (by positivity))⟩

/-- `halfPath ζ k ω` vanishes at time `0`. -/
theorem halfPath_zero {Ω : Type*} (ζ : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    (halfPath ζ k ω).1 ⟨0, le_rfl⟩ = 0 := by
  simp [halfPath, partialSumZ]

/-- The same half-line path as an element of the zero-at-zero carrier. -/
def halfPathZero {Ω : Type*} (ζ : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : CadlagLocalZero :=
  ⟨halfPath ζ k ω, halfPath_zero ζ k ω⟩

/-- The explicit stable constant of a `c x^{-3/2}` upper tail:
`-(i c) ∫₀^∞ (e^{iu} - 1) u^{-3/2} du`. -/
def tailKappa (c : ℝ) : ℂ :=
  -(Complex.I * (c : ℂ)) *
    ∫ u in Set.Ioi (0 : ℝ), (Complex.exp (Complex.I * (u : ℂ)) - 1) * ((u : ℂ) ^ (-(3 / 2 : ℂ)))

/-- The Lévy exponent `ψ_κ(u) = κ |u|^{3/2}` for `u ≥ 0` and `conj κ |u|^{3/2}` for `u < 0`. -/
def psiKappa (κ : ℂ) (u : ℝ) : ℂ :=
  (if 0 ≤ u then κ else star κ) * ((|u| ^ (3 / 2 : ℝ) : ℝ) : ℂ)

/-- The partition characteristic function of a limit law `μ` on zero-at-zero càdlàg paths, with
Lévy exponent `ψ_κ`. -/
def StablePartitionChar (κ : ℂ) (μ : Measure CadlagLocalZero) : Prop :=
  ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), 0 ≤ t 0 → Monotone t → ∀ u : Fin n → ℝ,
    ∫ x, Complex.exp (Complex.I * ((∑ j : Fin n,
        u j * (DirectedUST.evalAt (t j.succ) x - DirectedUST.evalAt (t j.castSucc) x) : ℝ) : ℂ)) ∂μ
      = ∏ j : Fin n, Complex.exp (-(((t j.succ - t j.castSucc : ℝ) : ℂ) * psiKappa κ (u j)))

/-- Telescoping: the two-sided walk of the increments of `x` is `x` itself when `x 0 = 0`. -/
theorem twoSidedWalk_telescope {Ω : Type*} (x : ℤ → Ω → ℝ) (ω : Ω) (h0 : x 0 ω = 0) (l : ℤ) :
    twoSidedWalk (fun k ω' => x k ω' - x (k - 1) ω') l ω = x l ω := by
  unfold twoSidedWalk
  split_ifs with hl
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hl
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have hs : Finset.Ioc (0 : ℤ) ((n + 1 : ℕ) : ℤ) =
          insert ((n + 1 : ℕ) : ℤ) (Finset.Ioc 0 (n : ℤ)) := by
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
      have : Finset.Ioc (-(((0 : ℕ) : ℤ) + 1)) 0 = {0} := by
        ext z; simp only [Finset.mem_Ioc, Finset.mem_singleton]; push_cast; omega
      rw [this]; simp [h0]
    | succ n ih =>
      have hs : Finset.Ioc (-(((n + 1 : ℕ) : ℤ) + 1)) 0 =
          insert (-(((n + 1 : ℕ) : ℤ) + 1) + 1) (Finset.Ioc (-((n : ℤ) + 1)) 0) := by
        ext z; simp only [Finset.mem_Ioc, Finset.mem_insert]; push_cast; omega
      rw [hs, Finset.sum_insert (by simp)]
      have ih' := ih (by omega)
      push_cast at ih' ⊢
      have e1 : -((n : ℤ) + 1 + 1) + 1 = -((n : ℤ) + 1) := by ring
      have e2 : -((n : ℤ) + 1) - 1 = -((n : ℤ) + 1 + 1) := by ring
      rw [e1, e2]
      linarith

end

end

end DirectedUST.Infrastructure.HeavyTail
