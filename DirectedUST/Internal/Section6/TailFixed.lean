module

public import DirectedUST.Internal.Section6.TailHoeffding
public import DirectedUST.Internal.Section6.TailIncr

/-!
# Fixed-`k` tail bound (packet S6-C, equations (6.7)-(6.14))

`sec6_fixed_k`: `P[sdp(u_0,u_k) ≥ C̃ k^{1/3}] ≤ c k³ exp(-c' C̃^{3/4})` in the prefix map of
size `k`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter DirectedUST DirectedUST.Mullin
  DirectedUST.Infrastructure.Walk
open scoped ENNReal Topology

namespace DirectedUST.Internal

/-- The threshold `x = C̃^{3/8} √k` of (6.10). -/
noncomputable def tailX (k : ℕ) (Ct : ℝ) : ℝ := Ct ^ (3 / 8 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)

theorem tailX_sq {k : ℕ} {Ct : ℝ} (hC : 0 < Ct) :
    tailX k Ct ^ 2 = Ct ^ (3 / 4 : ℝ) * k := by
  unfold tailX
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)), ← Real.rpow_mul hC.le,
    ← Real.rpow_mul (Nat.cast_nonneg k)]
  norm_num

theorem tailX_pow {k : ℕ} {Ct : ℝ} (hC : 0 < Ct) :
    tailX k Ct ^ (2 / 3 : ℝ) = Ct ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) := by
  unfold tailX
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hC.le,
    ← Real.rpow_mul (Nat.cast_nonneg k)]
  norm_num

/-- Deterministic reduction (6.9)-(6.12): on `{sdp(u_0,u_k) ≥ C̃ k^{1/3}} ∩ {k ∈ S}` either
`L(k) ≤ -x` or some partial sum `∑_{i<j} D_i`, `j ≤ m = ⌈x⌉`, is `≥ C̃ k^{1/3}`. -/
theorem sec6_det {ω : ℕ → Step} {k : ℕ} {Ct : ℝ} (hk1 : 1 ≤ k) (hC : 0 < Ct)
    (hk : IsSimultaneousRunningMin ω k)
    (h69 : sdpEnds (prefixList ω k) =
      ENNReal.ofReal (-((busemannFn ω (walkAt ω k).1 : ℤ) : ℝ)))
    (hsum : ∀ n : ℕ, -((busemannFn ω (-(n : ℤ)) : ℤ) : ℝ) = ∑ i ∈ Finset.range n, busD i ω)
    (hE : ENNReal.ofReal (Ct * (k : ℝ) ^ (1 / 3 : ℝ)) ≤ sdpEnds (prefixList ω k)) :
    (((walkAt ω k).1 : ℤ) : ℝ) ≤ -tailX k Ct ∨
      ∃ j ≤ ⌈tailX k Ct⌉₊, Ct * (k : ℝ) ^ (1 / 3 : ℝ) ≤ ∑ i ∈ Finset.range j, busD i ω := by
  have hL0 : (walkAt ω k).1 ≤ 0 := by
    have := (hk.2 0 (Nat.zero_le _)).1
    rwa [walkAt_zero_fst] at this
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (walkAt ω k).1 = -(n : ℤ) := ⟨(-(walkAt ω k).1).toNat, by omega⟩
  have hpos : 0 < Ct * (k : ℝ) ^ (1 / 3 : ℝ) := by
    have : (0 : ℝ) < k := by exact_mod_cast hk1
    positivity
  rw [h69, ENNReal.ofReal_le_ofReal_iff'] at hE
  have hy : Ct * (k : ℝ) ^ (1 / 3 : ℝ) ≤ ∑ i ∈ Finset.range n, busD i ω := by
    rcases hE with h | h
    · rw [← hsum n, ← hn]; exact h
    · exact absurd h (not_le.2 hpos)
  by_cases hA : (((walkAt ω k).1 : ℤ) : ℝ) ≤ -tailX k Ct
  · exact Or.inl hA
  · right
    refine ⟨n, ?_, hy⟩
    rw [hn] at hA
    push_cast at hA
    exact_mod_cast ((by linarith [not_le.1 hA] : (n : ℝ) ≤ tailX k Ct).trans (Nat.le_ceil _))

/-- **`sec6_fixed_k`** (equation (6.14)): `P[sdp(u_0,u_k) ≥ C̃ k^{1/3}] ≤ c k³ exp(-c' C̃^{3/4})`
for the prefix map of size `k`; the constants do not depend on `k`, `C̃`. -/
theorem sec6_fixed_k : ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ k : ℕ, 1 ≤ k → ∀ Ct : ℝ, 0 < Ct →
    walkLaw.real {ω | ENNReal.ofReal (Ct * (k : ℝ) ^ (1 / 3 : ℝ)) ≤ sdpEnds (prefixList ω k)} ≤
      c * (k : ℝ) ^ 3 * Real.exp (-(c' * Ct ^ (3 / 4 : ℝ))) := by
  have hprob : IsProbabilityMeasure walkLaw := by unfold walkLaw; infer_instance
  obtain ⟨c_a, c_b, ha, hb, hmax⟩ := sec6_max_partial_sum
  set c' : ℝ := min (1 / 2) (c_b * (2 : ℝ) ^ (-(2 / 3 : ℝ))) with hc'
  have hc'pos : 0 < c' := lt_min (by norm_num) (by positivity)
  refine ⟨max (4 * (1 + c_a)) (Real.exp c'), c', lt_max_of_lt_left (by positivity), hc'pos, ?_⟩
  intro k hk Ct hC
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set y : ℝ := Ct ^ (3 / 4 : ℝ) with hy
  have hypos : 0 < y := by positivity
  set E : Set (ℕ → Step) :=
    {ω | ENNReal.ofReal (Ct * (k : ℝ) ^ (1 / 3 : ℝ)) ≤ sdpEnds (prefixList ω k)} with hE
  set x := tailX k Ct with hx
  have hxpos : 0 < x := by rw [hx]; unfold tailX; positivity
  have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk1
  by_cases hx1 : x < 1
  · -- small threshold: the bound is trivial
    have hsq : y * k < 1 := by
      have := tailX_sq (k := k) hC
      rw [← hx] at this
      nlinarith
    have hy1 : y < 1 := by nlinarith
    have h1 : walkLaw.real E ≤ 1 := measureReal_le_one
    have h2 : (1 : ℝ) ≤ Real.exp c' * Real.exp (-(c' * y)) := by
      rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith
    calc walkLaw.real E ≤ 1 := h1
      _ ≤ Real.exp c' * 1 * Real.exp (-(c' * y)) := by
          rw [mul_one]; exact h2
      _ ≤ max (4 * (1 + c_a)) (Real.exp c') * (k : ℝ) ^ 3 * Real.exp (-(c' * y)) := by
          gcongr
          · exact le_max_right _ _
  · have hx1 := not_lt.1 hx1
    -- main case
    set m := ⌈x⌉₊ with hm
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (by
      intro h; rw [hm, Nat.ceil_eq_zero] at h; linarith)
    have hmx : (m : ℝ) ≤ 2 * x := by
      have := Nat.ceil_lt_add_one hxpos.le
      linarith
    set lam : ℝ := (2 : ℝ) ^ (-(2 / 3 : ℝ)) * y with hlam
    have hlampos : 0 < lam := by positivity
    -- the set bound
    set A : Set (ℕ → Step) := {ω | (((walkAt ω k).1 : ℤ) : ℝ) ≤ -x} with hA
    set B : Set (ℕ → Step) := {ω | ∃ j ≤ m, lam * (m : ℝ) ^ (2 / 3 : ℝ) ≤
        ∑ i ∈ Finset.range j, busD i ω} with hB
    have hAle : walkLaw.real A ≤ Real.exp (-(y / 2)) := by
      have := walkLaw_L_le_neg k hxpos.le
      refine this.trans (le_of_eq ?_)
      congr 1
      rw [show x ^ 2 = y * k from tailX_sq hC]
      field_simp
    have hBle : walkLaw.real B ≤ c_a * Real.exp (-(c_b * lam)) := hmax m hm1 lam hlampos
    have hlam_ge : lam * (m : ℝ) ^ (2 / 3 : ℝ) ≤ Ct * (k : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 : (m : ℝ) ^ (2 / 3 : ℝ) ≤ (2 * x) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hmx (by norm_num)
      rw [Real.mul_rpow (by norm_num) hxpos.le, tailX_pow hC] at h1
      have h2 : lam * (2 : ℝ) ^ (2 / 3 : ℝ) = y := by
        rw [hlam, mul_assoc, mul_comm y, ← mul_assoc, ← Real.rpow_add (by norm_num)]
        norm_num
      have h3 : y * Ct ^ (1 / 4 : ℝ) = Ct := by
        rw [hy, ← Real.rpow_add hC]; norm_num
      calc lam * (m : ℝ) ^ (2 / 3 : ℝ)
          ≤ lam * ((2 : ℝ) ^ (2 / 3 : ℝ) * (Ct ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ))) := by
            gcongr
        _ = (lam * (2 : ℝ) ^ (2 / 3 : ℝ)) * Ct ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 3 : ℝ) := by ring
        _ = Ct * (k : ℝ) ^ (1 / 3 : ℝ) := by rw [h2, h3]
    -- almost sure inclusion `E ∩ S ⊆ A ∪ B`
    have hinc : (E ∩ {ω | IsSimultaneousRunningMin ω k}) ≤ᵐ[walkLaw] (A ∪ B) := by
      filter_upwards [sec6_eq69_ae, ae_neg_busemann_eq_sum] with ω h69 hsum hω
      obtain ⟨hE', hS⟩ := hω
      rcases sec6_det hk hC hS (h69 k hS) hsum hE' with h | ⟨j, hj, hjy⟩
      · exact Or.inl h
      · refine Or.inr ⟨j, hj, hlam_ge.trans hjy⟩
    have hmeas : walkLaw (E ∩ {ω | IsSimultaneousRunningMin ω k}) ≤ walkLaw A + walkLaw B :=
      (measure_mono_ae hinc).trans (measure_union_le _ _)
    have hmain : walkLaw E ≤ ((k : ℝ≥0∞) + 1) ^ 2 * (walkLaw A + walkLaw B) :=
      (sdp_event_le hk _).trans (by gcongr)
    have hreal : walkLaw.real E ≤ ((k : ℝ) + 1) ^ 2 * (walkLaw.real A + walkLaw.real B) := by
      have hfin : ((k : ℝ≥0∞) + 1) ^ 2 * (walkLaw A + walkLaw B) ≠ ⊤ := by
        refine ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _,
          measure_ne_top _ _⟩)
      have := ENNReal.toReal_mono hfin hmain
      rw [measureReal_def]
      refine this.trans (le_of_eq ?_)
      rw [ENNReal.toReal_mul, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      have e : ((k : ℝ≥0∞) + 1).toReal = (k : ℝ) + 1 := by
        rw [ENNReal.toReal_add (by simp) (by simp)]; simp
      rw [ENNReal.toReal_pow, e]
      rfl
    -- exponents
    have hexp1 : Real.exp (-(y / 2)) ≤ Real.exp (-(c' * y)) := by
      apply Real.exp_le_exp.2
      have : c' ≤ 1 / 2 := min_le_left _ _
      nlinarith
    have hexp2 : Real.exp (-(c_b * lam)) ≤ Real.exp (-(c' * y)) := by
      apply Real.exp_le_exp.2
      have : c' ≤ c_b * (2 : ℝ) ^ (-(2 / 3 : ℝ)) := min_le_right _ _
      rw [hlam]
      nlinarith
    have hsum' : walkLaw.real A + walkLaw.real B ≤ (1 + c_a) * Real.exp (-(c' * y)) := by
      have : c_a * Real.exp (-(c_b * lam)) ≤ c_a * Real.exp (-(c' * y)) := by gcongr
      nlinarith
    have hkk : ((k : ℝ) + 1) ^ 2 ≤ 4 * (k : ℝ) ^ 3 := by nlinarith [hk1, sq_nonneg (k : ℝ)]
    calc walkLaw.real E ≤ ((k : ℝ) + 1) ^ 2 * (walkLaw.real A + walkLaw.real B) := hreal
      _ ≤ (4 * (k : ℝ) ^ 3) * ((1 + c_a) * Real.exp (-(c' * y))) := by
          gcongr
      _ = (4 * (1 + c_a)) * (k : ℝ) ^ 3 * Real.exp (-(c' * y)) := by ring
      _ ≤ max (4 * (1 + c_a)) (Real.exp c') * (k : ℝ) ^ 3 * Real.exp (-(c' * y)) := by
          gcongr
          exact le_max_left _ _

end DirectedUST.Internal
