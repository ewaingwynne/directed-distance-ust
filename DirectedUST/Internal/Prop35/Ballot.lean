/-
Directed distances in spanning-tree-decorated planar maps: a Lean formalization.
-/
module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Ballot-type counting for the quadrant

`G k h` is the number of `k`-step simple walks on `ℤ` started at `h ≥ 0` that stay `≥ 0`
(reflection principle: the number of walks ending in `[0, 2h+1]`).  `Q n a b` counts `n`-step walks of
`ℤ²` with the four unit steps that stay in the closed quadrant `[0,∞)²` when started at `(a,b)`.
-/

@[expose] public section

namespace DirectedUST.Internal.Prop35

open Finset

/-- Weighted binomial sum over a predicate on the number of up-steps. -/
def binSum (k : ℕ) (p : ℕ → Prop) [DecidablePred p] : ℕ :=
  ∑ u ∈ range (k + 1), if p u then k.choose u else 0

theorem binSum_succ (k : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    binSum (k + 1) p = binSum k (fun u => p (u + 1)) + binSum k p := by
  unfold binSum
  beta_reduce
  rw [sum_range_succ' _ (k + 1)]
  have h1 : ∀ u ∈ range (k + 1), (if p (u + 1) then (k + 1).choose (u + 1) else 0) =
      (if p (u + 1) then k.choose u else 0) + (if p (u + 1) then k.choose (u + 1) else 0) := by
    intro u _
    split_ifs
    · rw [Nat.choose_succ_succ]
    · rfl
  rw [sum_congr rfl h1, sum_add_distrib]
  have h2 : (∑ u ∈ range (k + 1), if p (u + 1) then k.choose (u + 1) else 0) +
      (if p 0 then (k + 1).choose 0 else 0) = ∑ u ∈ range (k + 1), if p u then k.choose u else 0 := by
    have := sum_range_succ' (fun u => if p u then k.choose u else 0) (k + 1)
    rw [sum_range_succ (fun u => if p u then k.choose u else 0) (k + 1)] at this
    simp only [Nat.choose_succ_self, ite_self] at this
    simp only [Nat.choose_zero_right] at this ⊢
    omega
  omega

theorem binSum_add_eq {k : ℕ} {p q r s : ℕ → Prop} [DecidablePred p] [DecidablePred q]
    [DecidablePred r] [DecidablePred s]
    (h : ∀ u, ((if p u then 1 else 0) + (if q u then 1 else 0) : ℕ) =
      (if r u then 1 else 0) + (if s u then 1 else 0)) :
    binSum k p + binSum k q = binSum k r + binSum k s := by
  unfold binSum
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  have := h u
  split_ifs at this ⊢ <;> omega

/-- Walks from `h` of `k` steps staying `≥ 0`. -/
def G (k h : ℕ) : ℕ := binSum k fun u => k ≤ h + 2 * u ∧ 2 * u ≤ k + h + 1

theorem G_zero (h : ℕ) : G 0 h = 1 := by
  simp [G, binSum]

theorem G_succ_zero (k : ℕ) : G (k + 1) 0 = G k 1 := by
  unfold G
  rw [binSum_succ]
  have := binSum_add_eq (k := k)
    (p := fun u => (k + 1 ≤ 0 + 2 * (u + 1) ∧ 2 * (u + 1) ≤ k + 1 + 0 + 1))
    (q := fun u => (k + 1 ≤ 0 + 2 * u ∧ 2 * u ≤ k + 1 + 0 + 1))
    (r := fun u => k ≤ 1 + 2 * u ∧ 2 * u ≤ k + 1 + 1)
    (s := fun u => u + 1 ≤ 0) (by intro u; beta_reduce; split_ifs <;> omega)
  have h0 : binSum k (fun u => u + 1 ≤ 0) = 0 := by simp [binSum]
  rw [h0, add_zero] at this
  simpa using this

theorem G_succ_succ (k h : ℕ) : G (k + 1) (h + 1) = G k (h + 2) + G k h := by
  unfold G
  rw [binSum_succ]
  exact binSum_add_eq (k := k)
    (p := fun u => (k + 1 ≤ h + 1 + 2 * (u + 1) ∧ 2 * (u + 1) ≤ k + 1 + (h + 1) + 1))
    (q := fun u => (k + 1 ≤ h + 1 + 2 * u ∧ 2 * u ≤ k + 1 + (h + 1) + 1))
    (r := fun u => k ≤ h + 2 + 2 * u ∧ 2 * u ≤ k + (h + 2) + 1)
    (s := fun u => k ≤ h + 2 * u ∧ 2 * u ≤ k + h + 1) (by intro u; beta_reduce; split_ifs <;> omega)


/-- `G` extended by zero to negative starting heights. -/
def Gz (k : ℕ) (h : ℤ) : ℕ := if 0 ≤ h then G k h.toNat else 0

theorem Gz_succ (k : ℕ) {h : ℤ} (hh : 0 ≤ h) : Gz (k + 1) h = Gz k (h - 1) + Gz k (h + 1) := by
  lift h to ℕ using hh
  rcases h with _ | j
  · simp [Gz, G_succ_zero]
  · have e1 : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by push_cast; ring
    have e2 : ((j + 1 : ℕ) : ℤ) + 1 = ((j + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2]
    have h1 : (0 : ℤ) ≤ (j : ℤ) + 1 := by positivity
    have h2 : (0 : ℤ) ≤ (j : ℤ) + 2 := by positivity
    have h3 : ((j : ℤ) + 2).toNat = j + 2 := by omega
    simp [Gz, G_succ_succ, h1, h2, h3, add_comm]

/-- Number of `n`-step quadrant walks started at `(a, b)`, in the closed form coming from the
decomposition into horizontal and vertical steps. -/
def Q (n : ℕ) (a b : ℤ) : ℕ :=
  ∑ k ∈ range (n + 1), n.choose k * Gz k a * Gz (n - k) b

theorem Q_succ (n : ℕ) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Q (n + 1) a b = Q n (a - 1) b + Q n (a + 1) b + (Q n a (b - 1) + Q n a (b + 1)) := by
  unfold Q
  set F : ℕ → ℕ := fun j => n.choose j * Gz j a * Gz (n + 1 - j) b with hF
  have h1 : ∑ k ∈ range (n + 1 + 1), (n + 1).choose k * Gz k a * Gz (n + 1 - k) b =
      ∑ k ∈ range (n + 1), n.choose k * Gz (k + 1) a * Gz (n - k) b + ∑ j ∈ range (n + 1), F j := by
    rw [sum_range_succ' _ (n + 1)]
    have h2 : ∑ j ∈ range (n + 1), F j = ∑ k ∈ range (n + 1), F (k + 1) + F 0 := by
      have e := sum_range_succ F (n + 1)
      have e' := sum_range_succ' F (n + 1)
      have hz : F (n + 1) = 0 := by simp [hF]
      omega
    rw [h2]
    have h3 : ∀ k ∈ range (n + 1), (n + 1).choose (k + 1) * Gz (k + 1) a * Gz (n + 1 - (k + 1)) b =
        n.choose k * Gz (k + 1) a * Gz (n - k) b + F (k + 1) := by
      intro k _
      simp only [hF, Nat.choose_succ_succ, Nat.add_sub_add_right]
      ring
    rw [sum_congr rfl h3, sum_add_distrib]
    simp [hF]
    ring
  rw [h1]
  have h4 : ∑ k ∈ range (n + 1), n.choose k * Gz (k + 1) a * Gz (n - k) b =
      ∑ k ∈ range (n + 1), n.choose k * Gz k (a - 1) * Gz (n - k) b +
      ∑ k ∈ range (n + 1), n.choose k * Gz k (a + 1) * Gz (n - k) b := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [Gz_succ k ha]; ring
  have h5 : ∑ j ∈ range (n + 1), F j =
      ∑ k ∈ range (n + 1), n.choose k * Gz k a * Gz (n - k) (b - 1) +
      ∑ k ∈ range (n + 1), n.choose k * Gz k a * Gz (n - k) (b + 1) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk' : n + 1 - k = (n - k) + 1 := by have := mem_range.1 hk; omega
    simp only [hF, hk']
    rw [Gz_succ _ hb]; ring
  rw [h4, h5]


theorem G_zero_right (k : ℕ) : G k 0 = k.choose ((k + 1) / 2) := by
  unfold G binSum
  rw [sum_eq_single ((k + 1) / 2)]
  · split_ifs with h
    · rfl
    · omega
  · intro u _ hu
    split_ifs with h
    · omega
    · rfl
  · intro h
    exfalso; apply h; rw [mem_range]; omega

theorem sq_centralBinom (j : ℕ) (hj : 1 ≤ j) : 16 ^ j ≤ (Nat.centralBinom j) ^ 2 * (4 * j) := by
  induction j, hj using Nat.le_induction with
  | base => simp [Nat.centralBinom, Nat.choose]
  | succ j hj ih =>
    have hrec := Nat.succ_mul_centralBinom_succ j
    set X := Nat.centralBinom j
    set Y := Nat.centralBinom (j + 1)
    have h1 : (j + 1) ^ 2 * Y ^ 2 = 4 * (2 * j + 1) ^ 2 * X ^ 2 := by
      have : ((j + 1) * Y) ^ 2 = (2 * (2 * j + 1) * X) ^ 2 := by rw [hrec]
      nlinarith [this]
    have h2 : 4 * j * ((2 * j + 1) ^ 2 * X ^ 2) ≥ 4 * j * ((j + 1) * 16 ^ j) := by
      have : (2 * j + 1) ^ 2 * (16 ^ j) ≥ 4 * j * ((j + 1) * 16 ^ j) := by
        have : 4 * j * (j + 1) ≤ (2 * j + 1) ^ 2 := by nlinarith
        nlinarith [Nat.zero_le (16 ^ j)]
      nlinarith [Nat.mul_le_mul_left ((2 * j + 1) ^ 2) ih]
    have h3 : (2 * j + 1) ^ 2 * X ^ 2 ≥ (j + 1) * 16 ^ j :=
      Nat.le_of_mul_le_mul_left h2 (by omega)
    have h4 : (j + 1) ^ 2 * (16 ^ (j + 1)) ≤ (j + 1) ^ 2 * (Y ^ 2 * (4 * (j + 1))) := by
      have : 16 ^ (j + 1) = 16 * 16 ^ j := by ring
      rw [this]
      nlinarith [h1, h3]
    exact Nat.le_of_mul_le_mul_left h4 (by positivity)

theorem sq_G_zero (k : ℕ) : 4 ^ k ≤ (G k 0) ^ 2 * (2 * (k + 1)) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [G_zero_right]
    have e : (2 * m + 1) / 2 = m := by omega
    rw [e, show (2 * m).choose m = Nat.centralBinom m from rfl]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Nat.centralBinom]
    · have := sq_centralBinom m hm
      have h16 : 4 ^ (2 * m) = 16 ^ m := by rw [pow_mul]; norm_num
      rw [h16]
      nlinarith [Nat.zero_le (Nat.centralBinom m ^ 2)]
  · rw [G_zero_right]
    have e : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [e, Nat.choose_symm_half m] 
    have hc : 2 * (2 * m + 1).choose m = Nat.centralBinom (m + 1) := by
      rw [Nat.centralBinom, show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.choose_succ_succ,
        ← Nat.choose_symm_half m]
      rw [Nat.choose_symm_half m]; ring
    have := sq_centralBinom (m + 1) (by omega)
    rw [← hc] at this
    have h16 : 4 ^ (2 * m + 1) = 4 * 16 ^ m := by rw [pow_succ, pow_mul]; norm_num; ring
    rw [h16, pow_succ] at *
    nlinarith [Nat.zero_le ((2 * m + 1).choose m ^ 2)]


theorem pair_bound (k l : ℕ) : 2 ^ (k + l) ≤ G k 0 * G l 0 * (k + l + 2) := by
  have hk := sq_G_zero k
  have hl := sq_G_zero l
  have h1 : (2 ^ (k + l)) ^ 2 ≤ (G k 0 * G l 0 * (k + l + 2)) ^ 2 := by
    have e : (2 ^ (k + l)) ^ 2 = 4 ^ k * 4 ^ l := by
      rw [← pow_mul, mul_comm, pow_mul, pow_add]; norm_num
    rw [e]
    calc 4 ^ k * 4 ^ l ≤ ((G k 0) ^ 2 * (2 * (k + 1))) * ((G l 0) ^ 2 * (2 * (l + 1))) :=
          Nat.mul_le_mul hk hl
      _ = (G k 0 * G l 0) ^ 2 * (4 * ((k + 1) * (l + 1))) := by ring
      _ ≤ (G k 0 * G l 0) ^ 2 * (k + l + 2) ^ 2 := by
          apply Nat.mul_le_mul_left
          nlinarith [sq_nonneg ((k : ℤ) - l)]
      _ = (G k 0 * G l 0 * (k + l + 2)) ^ 2 := by ring
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h1

theorem Gz_zero_right (k : ℕ) : Gz k 0 = G k 0 := by simp [Gz]

theorem Q_zero_lower (n : ℕ) : 4 ^ n ≤ Q n 0 0 * (n + 2) := by
  unfold Q
  rw [Finset.sum_mul]
  have h : ∀ k ∈ range (n + 1), n.choose k * 2 ^ n ≤ n.choose k * Gz k 0 * Gz (n - k) 0 * (n + 2) := by
    intro k hk
    have hk' : k ≤ n := by have := mem_range.1 hk; omega
    have := pair_bound k (n - k)
    rw [Nat.add_sub_cancel' hk'] at this
    rw [Gz_zero_right, Gz_zero_right]
    calc n.choose k * 2 ^ n ≤ n.choose k * (G k 0 * G (n - k) 0 * (n + 2)) :=
          Nat.mul_le_mul_left _ this
      _ = _ := by ring
  calc 4 ^ n = (∑ k ∈ range (n + 1), n.choose k) * 2 ^ n := by
        rw [Nat.sum_range_choose, ← pow_add, ← two_mul, pow_mul]; norm_num
    _ = ∑ k ∈ range (n + 1), n.choose k * 2 ^ n := by rw [Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum h

end DirectedUST.Internal.Prop35
