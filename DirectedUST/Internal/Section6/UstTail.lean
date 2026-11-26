module

public import DirectedUST.Internal.Section6.UstReduction
public import DirectedUST.Internal.Section6.TailPrefix

/-!
# The polynomially lossy tail bound for the UST walk (packet S6-E)

* `walkLaw_real_excSet`: `P[prefix_{2n} ∈ E_n] = #E_n 4^{-2n}`.
* `ust_count_lower`: `1/(216 n^5) ≤ P[prefix_{2n} ∈ E_n]` (shuffles of two Dyck words).
* `ust_tail_poly`: the UST analogue of `sec6_tail_prefix`: for `n ≥ 2`, `C > 0`,
  `P_UST[∃ x y, sdp(x,y) ≥ C n^{1/3} (log n)²] ≤ c n^{10} exp(-c' C^{3/4} (log n)^{3/2})`
  (conditioning on `E_n` costs `n^5`, the union over `i ≤ j` and the prefix bound `(2n)^5`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Mullin DirectedUST.Mated
open DirectedUST.Infrastructure.Walk
open scoped ENNReal

namespace DirectedUST.Internal

theorem walkLaw_real_excSet (n : ℕ) :
    walkLaw.real {ω | prefixFn (2 * n) ω ∈ excSet n} =
      ((excSet n).ncard : ℝ) * (1 / 4 : ℝ) ^ (2 * n) := by
  rw [measureReal_def, walkLaw_prefix_apply, ENNReal.toReal_mul, ENNReal.toReal_pow]
  simp

/-- **`ust_count_lower`**: `P[E_n] ≥ 1/(216 n^5)` for the uniform walk of length `2n`. -/
theorem ust_count_lower {n : ℕ} (hn : 1 ≤ n) :
    1 / (216 * (n : ℝ) ^ 5) ≤ walkLaw.real {ω | prefixFn (2 * n) ω ∈ excSet n} := by
  rw [walkLaw_real_excSet]
  have h := QuadrantCount.excursion_count_lower hn
  change 16 ^ n ≤ 216 * n ^ 5 * (excSet n).ncard at h
  have hr : (16 : ℝ) ^ n ≤ 216 * (n : ℝ) ^ 5 * (excSet n).ncard := by exact_mod_cast h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (1 / 4 : ℝ) ^ (2 * n) = 1 / 16 ^ n := by
    rw [pow_mul, one_div, one_div, inv_pow, inv_pow]; norm_num
  rw [e, div_le_iff₀ (by positivity)]
  rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

theorem uniformWalk_real_excSet (n : ℕ) :
    (uniformWalk (2 * n)).real (excSet n) = ((excSet n).ncard : ℝ) * (1 / 4 : ℝ) ^ (2 * n) := by
  rw [measureReal_def, uniformWalk_apply, ENNReal.toReal_mul, ENNReal.toReal_pow]
  simp

/-- The same bound for the uniform walk measure on `Fin (2n) → Step`. -/
theorem ust_count_lower_uniformWalk {n : ℕ} (hn : 1 ≤ n) :
    1 / (216 * (n : ℝ) ^ 5) ≤ (uniformWalk (2 * n)).real (excSet n) := by
  rw [uniformWalk_real_excSet, ← walkLaw_real_excSet]
  exact ust_count_lower hn

/-- The set of walks with two vertices at directed distance `≥ T`. -/
def farSet (n : ℕ) (T : ℝ≥0∞) : Set (Fin (2 * n) → Step) :=
  {w | ∃ x y : MullinVertex (List.ofFn w), T ≤ sdpE x y}

/-- The prefix event of `sec6_tail_prefix` at length `2n`. -/
def prefixFar (n : ℕ) (T : ℝ≥0∞) : Set (ℕ → Step) :=
  {ω | ∃ i j : Fin ((prefixList ω (2 * n)).length + 1), i ≤ j ∧
    T ≤ sdpE (MullinVertex.u (prefixList ω (2 * n)) i) (MullinVertex.u (prefixList ω (2 * n)) j)}

theorem prefix_subset_prefixFar (n : ℕ) {T T' : ℝ≥0∞} (hT : T' + T' ≤ T) :
    {ω | prefixFn (2 * n) ω ∈ excSet n ∩ farSet n T} ⊆ prefixFar n T' := by
  intro ω hω
  obtain ⟨⟨hq, hl⟩, x, y, hxy⟩ := hω
  have := exists_pair_of_exists_pair (List.ofFn (prefixFn (2 * n) ω)) hq hl hT x y hxy
  rw [prefixFar, Set.mem_ofPred_eq, prefixList_eq_ofFn]
  exact this

/-- **`ust_reduction`**: the UST tail is at most the uniform-walk tail at half the threshold,
divided by `P[E_n]`. -/
theorem ust_reduction {n : ℕ} (hn : 1 ≤ n) {T T' : ℝ≥0∞} (hT : T' + T' ≤ T) :
    (ustWalkLaw n).real (farSet n T) ≤
      walkLaw.real (prefixFar n T') / walkLaw.real {ω | prefixFn (2 * n) ω ∈ excSet n} := by
  have hpos : 0 < walkLaw.real {ω | prefixFn (2 * n) ω ∈ excSet n} :=
    lt_of_lt_of_le (by have : (0 : ℝ) < n := by exact_mod_cast hn
                       positivity) (ust_count_lower hn)
  have hE : walkLaw {ω | prefixFn (2 * n) ω ∈ excSet n} ≠ 0 := by
    intro h
    rw [measureReal_def, h] at hpos
    simp at hpos
  have h1 : ustWalkLaw n (farSet n T) ≤
      walkLaw (prefixFar n T') / walkLaw {ω | prefixFn (2 * n) ω ∈ excSet n} := by
    rw [walkLaw_prefix_ratio]
    exact ENNReal.div_le_div_right (measure_mono (prefix_subset_prefixFar n hT)) _
  have h2 : walkLaw (prefixFar n T') / walkLaw {ω | prefixFn (2 * n) ω ∈ excSet n} ≠ ⊤ :=
    ENNReal.div_ne_top (measure_ne_top _ _) hE
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_div]
  exact ENNReal.toReal_mono h2 h1

/-- **The UST tail with a polynomial loss.** -/
theorem ust_tail_poly : ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ n : ℕ, 2 ≤ n → ∀ C : ℝ, 0 < C →
    (ustWalkLaw n).real {w | ∃ x y : MullinVertex (List.ofFn w),
        ENNReal.ofReal (C * (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log n) ^ 2) ≤ sdpE x y} ≤
      c * (n : ℝ) ^ 10 * Real.exp (-(c' * C ^ (3 / 4 : ℝ) * (Real.log n) ^ (3 / 2 : ℝ))) := by
  obtain ⟨c0, c0', hc0, hc0', htail⟩ := sec6_tail_prefix
  refine ⟨c0 * 32 * 216, c0' / (4 : ℝ) ^ (3 / 4 : ℝ), by positivity, by positivity, ?_⟩
  intro n hn C hC
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 < Real.log n := Real.log_pos (by linarith)
  set L := Real.log n with hLdef
  set Ct : ℝ := C * L ^ 2 / 4 with hCt
  have hCtpos : 0 < Ct := by positivity
  have hdbl : ENNReal.ofReal (Ct * ((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) +
      ENNReal.ofReal (Ct * ((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ≤
      ENNReal.ofReal (C * (n : ℝ) ^ (1 / 3 : ℝ) * L ^ 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h2 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hm : ((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ) = 2 ^ (1 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
      push_cast
      exact Real.mul_rpow (by norm_num) hn0.le
    rw [hm, hCt]
    have hp : 0 ≤ C * (n : ℝ) ^ (1 / 3 : ℝ) * L ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 hp, hp]
  have hred := ust_reduction hn1 hdbl
  have htl := htail (2 * n) (by omega) Ct hCtpos
  have hcnt := ust_count_lower hn1
  have hpos : 0 < walkLaw.real {ω | prefixFn (2 * n) ω ∈ excSet n} :=
    lt_of_lt_of_le (by positivity) hcnt
  have hfar : farSet n (ENNReal.ofReal (C * (n : ℝ) ^ (1 / 3 : ℝ) * L ^ 2)) =
      {w | ∃ x y : MullinVertex (List.ofFn w),
        ENNReal.ofReal (C * (n : ℝ) ^ (1 / 3 : ℝ) * L ^ 2) ≤ sdpE x y} := rfl
  rw [hfar] at hred
  refine hred.trans ?_
  have hG : walkLaw.real (prefixFar n (ENNReal.ofReal (Ct * ((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)))) ≤
      c0 * ((2 * n : ℕ) : ℝ) ^ 5 * Real.exp (-(c0' * Ct ^ (3 / 4 : ℝ))) := htl
  have hCt34 : Ct ^ (3 / 4 : ℝ) = C ^ (3 / 4 : ℝ) * L ^ (3 / 2 : ℝ) / (4 : ℝ) ^ (3 / 4 : ℝ) := by
    rw [hCt, Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow hC.le (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    norm_num
  have hexp : Real.exp (-(c0' * Ct ^ (3 / 4 : ℝ))) =
      Real.exp (-(c0' / (4 : ℝ) ^ (3 / 4 : ℝ) * C ^ (3 / 4 : ℝ) * L ^ (3 / 2 : ℝ))) := by
    congr 2
    rw [hCt34]; ring
  rw [hexp] at hG
  rw [div_le_iff₀ hpos]
  have hinv : (1 : ℝ) ≤ 216 * (n : ℝ) ^ 5 * walkLaw.real {ω | prefixFn (2 * n) ω ∈ excSet n} := by
    have := hcnt
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hE0 : 0 ≤ Real.exp (-(c0' / (4 : ℝ) ^ (3 / 4 : ℝ) * C ^ (3 / 4 : ℝ) * L ^ (3 / 2 : ℝ))) :=
    (Real.exp_pos _).le
  have hG0 : 0 ≤ walkLaw.real (prefixFar n (ENNReal.ofReal (Ct * ((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)))) :=
    measureReal_nonneg
  calc walkLaw.real (prefixFar n (ENNReal.ofReal (Ct * ((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ))))
      ≤ walkLaw.real (prefixFar n (ENNReal.ofReal (Ct * ((2 * n : ℕ) : ℝ) ^ (1 / 3 : ℝ)))) *
          (216 * (n : ℝ) ^ 5 * walkLaw.real {ω | prefixFn (2 * n) ω ∈ excSet n}) :=
        le_mul_of_one_le_right hG0 hinv
    _ ≤ (c0 * ((2 * n : ℕ) : ℝ) ^ 5 *
          Real.exp (-(c0' / (4 : ℝ) ^ (3 / 4 : ℝ) * C ^ (3 / 4 : ℝ) * L ^ (3 / 2 : ℝ)))) *
          (216 * (n : ℝ) ^ 5 * walkLaw.real {ω | prefixFn (2 * n) ω ∈ excSet n}) :=
        mul_le_mul_of_nonneg_right hG (by positivity)
    _ = _ := by push_cast; ring

end DirectedUST.Internal
