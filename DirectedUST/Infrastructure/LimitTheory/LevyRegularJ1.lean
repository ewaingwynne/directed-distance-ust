module

public import DirectedDistances.Probability.WholeLineGlueLaw
import all DirectedDistances.Probability.SkorokhodJ1WholeLineLocal

/-!
# An open set in the whole-line local J1 topology (packet S6-I2, part (b))

`{f | ∃ t ∈ (-1, 0), f t < -ε}` is open in `WholeLineCadlag`: a J1-close path `g` takes, at a time
within the displacement of the time change of any prescribed `t₀ ∈ (-1, 0)`, a value close to `f t₀`.
-/

open Filter Topology
open DirectedDistances.Probability

namespace DirectedUST.Infrastructure.LevyRegular

@[expose] public section

noncomputable section

theorem isOpen_exists_lt (ε : ℝ) :
    IsOpen {f : WholeLineCadlag | ∃ t : ℝ, -1 < t ∧ t < 0 ∧ f.1 t < -ε} := by
  rw [Metric.isOpen_iff]
  rintro f ⟨t0, ht1, ht0, hft⟩
  set c : ℝ := min (min 1 (t0 + 1)) (min (-t0) (-ε - f.1 t0)) with hc
  have hcpos : 0 < c := by
    simp only [hc, lt_min_iff]
    refine ⟨⟨by norm_num, by linarith⟩, by linarith, by linarith⟩
  have hc1 : c ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c ≤ t0 + 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c ≤ -t0 := (min_le_right _ _).trans (min_le_left _ _)
  have hc4 : c ≤ -ε - f.1 t0 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c / 4, by positivity, fun g hg => ?_⟩
  have hdist : wholeLineLocalJ1Distance g f < c / 4 := hg
  have hnn : ∀ m : ℕ, 0 ≤ wholeLineLocalJ1Term m g f := fun m => by
    unfold wholeLineLocalJ1Term wholeLineJ1WindowDistance
    exact mul_nonneg (by positivity)
      (le_min zero_le_one (j1WindowDist_nonneg (by positivity) _ _))
  have hsum : Summable (fun m => wholeLineLocalJ1Term m g f) := by
    have hweight : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) := by
      simpa [Nat.add_comm] using
        (summable_nat_add_iff (f := fun n : ℕ => (1 / 2 : ℝ) ^ n) 1).mpr summable_geometric_two
    refine Summable.of_nonneg_of_le hnn (fun m => ?_) hweight
    calc wholeLineLocalJ1Term m g f ≤ (1 / 2 : ℝ) ^ (m + 1) * 1 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = _ := by ring
  have hterm : wholeLineLocalJ1Term 1 g f < c / 4 :=
    (hsum.le_tsum 1 (fun j _ => hnn j)).trans_lt hdist
  have hW : wholeLineJ1WindowDistance 1 g f < c := by
    unfold wholeLineLocalJ1Term at hterm
    have h2 : (1 / 2 : ℝ) ^ (1 + 1) = 1 / 4 := by norm_num
    rw [h2] at hterm
    have h1 : min 1 (wholeLineJ1WindowDistance 1 g f) < c := by linarith
    rcases min_lt_iff.mp h1 with h | h
    · linarith
    · exact h
  obtain ⟨φ, hφ1, hφ2⟩ := exists_timeChange_of_j1WindowDist_lt (by positivity) _ _ c hW
  let u : J1Window (2 * (((1 : ℕ) : ℝ) + 1)) := ⟨t0 + 2, by
    constructor <;> push_cast <;> linarith⟩
  have e1 := hφ1 u
  have e2 := hφ2 u
  have e1' := abs_lt.mp e1
  have hpg : (wholeLineJ1WindowPath 1 g).1 (φ u) =
      wholeLineJ1Cutoff 1 ((φ u : ℝ) - (((1 : ℕ) : ℝ) + 1)) * g.1 ((φ u : ℝ) - (((1 : ℕ) : ℝ) + 1)) :=
    rfl
  have hpf : (wholeLineJ1WindowPath 1 f).1 u =
      wholeLineJ1Cutoff 1 ((u : ℝ) - (((1 : ℕ) : ℝ) + 1)) * f.1 ((u : ℝ) - (((1 : ℕ) : ℝ) + 1)) :=
    rfl
  have hu : (u : ℝ) = t0 + 2 := rfl
  have hc1' : wholeLineJ1Cutoff 1 ((φ u : ℝ) - (((1 : ℕ) : ℝ) + 1)) = 1 := by
    apply wholeLineJ1Cutoff_eq_one
    rw [abs_le]
    push_cast
    constructor <;> linarith [e1'.1, e1'.2]
  have hc2' : wholeLineJ1Cutoff 1 ((u : ℝ) - (((1 : ℕ) : ℝ) + 1)) = 1 := by
    apply wholeLineJ1Cutoff_eq_one
    rw [abs_le]
    push_cast
    constructor <;> linarith
  rw [hpg, hpf, hc1', hc2', one_mul, one_mul] at e2
  have e3 := abs_lt.mp e2
  have hu2 : (u : ℝ) - (((1 : ℕ) : ℝ) + 1) = t0 := by rw [hu]; push_cast; ring
  rw [hu2] at e3
  refine ⟨(φ u : ℝ) - (((1 : ℕ) : ℝ) + 1), ?_, ?_, ?_⟩
  · push_cast; linarith [e1'.1]
  · push_cast; linarith [e1'.2]
  · linarith [e3.2]

end

end

end DirectedUST.Infrastructure.LevyRegular
