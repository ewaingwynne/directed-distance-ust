module

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import DirectedUST.Frozen.Probability.SignWalk

/-!
# Dyck sign vectors and Mathlib `DyckWord`s (packet T9)

`IsDyckSign ε`: the walk `signWalk ε` of `ε : Fin (2n) → Bool` stays nonnegative and returns to `0`
at time `2n`.  `dyckSignEquiv : DyckSign n ≃ {p : DyckWord // p.semilength = n}` and
`card_dyckSign : Nat.card (DyckSign n) = catalan n`; also the elementary bound `catalan_ge`.
-/

@[expose] public section

namespace DirectedUST.Mated

open DirectedUST DyckStep Finset

/-- The `j`-th step of `signWalk ε` (zero beyond the end). -/
def signStep {m : ℕ} (ε : Fin m → Bool) (j : ℕ) : ℤ :=
  if h : j < m then (if ε ⟨j, h⟩ then 1 else -1) else 0

theorem signStep_of_ge {m : ℕ} (ε : Fin m → Bool) {j : ℕ} (h : m ≤ j) : signStep ε j = 0 := by
  simp [signStep, not_lt.mpr h]

theorem signWalk_nat {m : ℕ} (ε : Fin m → Bool) (a : ℕ) :
    signWalk ε (a : ℤ) = ∑ j ∈ range a, signStep ε j := by
  unfold signWalk
  have h1 : ∑ j : Fin m with (j.val : ℤ) < (a : ℤ), (if ε j then (1 : ℤ) else -1)
      = ∑ j ∈ range m, if j < a then signStep ε j else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if j < a then signStep ε j else 0) m,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [signStep, j.2]
  rw [h1, ← Finset.sum_filter]
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    simp only [mem_range, mem_filter] at hj ⊢
    exact hj.2
  · intro j hj hj'
    simp only [mem_range, mem_filter, not_and] at hj hj'
    exact signStep_of_ge ε (not_lt.mp fun h => hj' h hj)


theorem signWalk_nonpos {m : ℕ} (ε : Fin m → Bool) {k : ℤ} (hk : k ≤ 0) : signWalk ε k = 0 := by
  unfold signWalk
  refine Finset.sum_eq_zero fun j hj => ?_
  simp only [mem_filter, mem_univ, true_and] at hj
  omega

theorem signWalk_succ {m : ℕ} (ε : Fin m → Bool) (a : ℕ) :
    signWalk ε ((a : ℤ) + 1) = signWalk ε (a : ℤ) + signStep ε a := by
  have := signWalk_nat ε (a + 1)
  rw [Finset.sum_range_succ, ← signWalk_nat] at this
  exact_mod_cast this

/-- The sign vector `ε : Fin (2n) → Bool` is a Dyck word: its walk is nonnegative and returns to
`0` at time `2n`. -/
def IsDyckSign {n : ℕ} (ε : Fin (2 * n) → Bool) : Prop :=
  (∀ k : ℤ, 0 ≤ signWalk ε k) ∧ signWalk ε (2 * n) = 0

/-- The Dyck sign vectors of length `2n`. -/
abbrev DyckSign (n : ℕ) : Type := {ε : Fin (2 * n) → Bool // IsDyckSign ε}

/-- Value of a Dyck letter. -/
def lval : DyckStep → ℤ
  | U => 1
  | D => -1

/-- Value of the `j`-th letter of a list (zero beyond the end). -/
def lstep (l : List DyckStep) (j : ℕ) : ℤ :=
  match l[j]? with
  | some s => lval s
  | none => 0

theorem count_take_diff (l : List DyckStep) (k : ℕ) :
    ((l.take k).count U : ℤ) - (l.take k).count D = ∑ j ∈ range k, lstep l j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, List.take_add_one]
    unfold lstep
    rcases h : l[k]? with _ | s
    · simp
    · rcases s.dichotomy with rfl | rfl <;> simp [lval] <;> omega

theorem signWalk_eq_diff {m : ℕ} (ε : Fin m → Bool) (l : List DyckStep) (hl : l.length = m)
    (hε : ∀ i : Fin m, ε i = true ↔ l[i.val]? = some U) (a : ℕ) :
    signWalk ε (a : ℤ) = ((l.take a).count U : ℤ) - (l.take a).count D := by
  rw [signWalk_nat, count_take_diff]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold signStep lstep
  by_cases hj : j < m
  · have hj' : j < l.length := hl ▸ hj
    simp only [hj, dite_true]
    rw [List.getElem?_eq_getElem hj']
    have := hε ⟨j, hj⟩
    rw [List.getElem?_eq_getElem hj', Option.some.injEq] at this
    rcases (l[j]'hj').dichotomy with h | h
    · rw [h] at this ⊢; simp [lval] at this ⊢; simp [this]
    · rw [h] at this ⊢; simp [lval] at this ⊢; simp [this]
  · simp only [hj, dite_false]
    rw [List.getElem?_eq_none (by omega)]


/-- The Dyck letter list of a sign vector (`true ↦ U`, `false ↦ D`). -/
def signList {m : ℕ} (ε : Fin m → Bool) : List DyckStep :=
  List.ofFn fun i => if ε i then U else D

theorem signList_length {m : ℕ} (ε : Fin m → Bool) : (signList ε).length = m := by
  simp [signList]

theorem signList_getElem? {m : ℕ} (ε : Fin m → Bool) (i : Fin m) :
    ε i = true ↔ (signList ε)[i.val]? = some U := by
  simp only [signList, List.getElem?_ofFn, i.2, dite_true]
  cases h : ε i <;> simp

theorem signWalk_signList {m : ℕ} (ε : Fin m → Bool) (a : ℕ) :
    signWalk ε (a : ℤ) = (((signList ε).take a).count U : ℤ) - ((signList ε).take a).count D :=
  signWalk_eq_diff ε _ (signList_length ε) (signList_getElem? ε) a

/-- The Dyck word of a Dyck sign vector. -/
def dyckOfSign {n : ℕ} (ε : DyckSign n) : DyckWord where
  toList := signList ε.1
  count_U_eq_count_D := by
    have h := signWalk_signList ε.1 (2 * n)
    have h0 := ε.2.2
    have hl := signList_length ε.1
    rw [List.take_of_length_le hl.le] at h
    push_cast at h
    omega
  count_D_le_count_U i := by
    have h := signWalk_signList ε.1 i
    have := ε.2.1 i
    omega

theorem semilength_dyckOfSign {n : ℕ} (ε : DyckSign n) : (dyckOfSign ε).semilength = n := by
  have h := (dyckOfSign ε).two_mul_semilength_eq_length
  have hl : (dyckOfSign ε).toList.length = 2 * n := signList_length ε.1
  omega

/-- The sign vector of a Dyck word of semilength `n`. -/
def signOfDyck {n : ℕ} (p : {p : DyckWord // p.semilength = n}) : Fin (2 * n) → Bool :=
  fun i => decide (p.1.toList[i.val]? = some U)

theorem length_of_semilength {n : ℕ} (p : {p : DyckWord // p.semilength = n}) :
    p.1.toList.length = 2 * n := by
  have h := p.1.two_mul_semilength_eq_length
  omega

theorem signWalk_signOfDyck {n : ℕ} (p : {p : DyckWord // p.semilength = n}) (a : ℕ) :
    signWalk (signOfDyck p) (a : ℤ) =
      ((p.1.toList.take a).count U : ℤ) - (p.1.toList.take a).count D :=
  signWalk_eq_diff (signOfDyck p) p.1.toList (length_of_semilength p) (fun i => by simp [signOfDyck]) a

theorem isDyckSign_signOfDyck {n : ℕ} (p : {p : DyckWord // p.semilength = n}) :
    IsDyckSign (signOfDyck p) := by
  refine ⟨fun k => ?_, ?_⟩
  · rcases le_or_gt k 0 with hk | hk
    · rw [signWalk_nonpos _ hk]
    · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
      rw [signWalk_signOfDyck]
      have := p.1.count_D_le_count_U a
      omega
  · have h := signWalk_signOfDyck p (2 * n)
    rw [List.take_of_length_le (length_of_semilength p).le] at h
    have := p.1.count_U_eq_count_D
    push_cast at h
    omega

/-- Dyck sign vectors of length `2n` are Dyck words of semilength `n`. -/
def dyckSignEquiv (n : ℕ) : DyckSign n ≃ {p : DyckWord // p.semilength = n} where
  toFun ε := ⟨dyckOfSign ε, semilength_dyckOfSign ε⟩
  invFun p := ⟨signOfDyck p, isDyckSign_signOfDyck p⟩
  left_inv ε := by
    apply Subtype.ext
    funext i
    have := signList_getElem? ε.1 i
    simp only [signOfDyck, dyckOfSign]
    cases h : ε.1 i <;> simp_all
  right_inv p := by
    apply Subtype.ext
    apply DyckWord.ext
    simp only [dyckOfSign, signList, signOfDyck]
    apply List.ext_getElem? 
    intro j
    rw [List.getElem?_ofFn]
    by_cases hj : j < 2 * n
    · have hj' : j < p.1.toList.length := (length_of_semilength p) ▸ hj
      simp only [hj, dite_true]
      have e : p.1.toList[j]? = some (p.1.toList[j]'hj') := List.getElem?_eq_getElem hj'
      rcases (p.1.toList[j]'hj').dichotomy with h | h <;> simp [e, h]
    · simp only [hj, dite_false]
      rw [List.getElem?_eq_none]
      have := length_of_semilength p
      omega

theorem card_dyckSign (n : ℕ) : Nat.card (DyckSign n) = catalan n := by
  rw [Nat.card_congr (dyckSignEquiv n), Nat.card_eq_fintype_card,
    DyckWord.card_dyckWord_semilength_eq_catalan]

/-- `4^n ≤ (2n+1)(n+1) C_n`. -/
theorem catalan_ge (n : ℕ) : 4 ^ n ≤ (2 * n + 1) * ((n + 1) * catalan n) := by
  rw [succ_mul_catalan_eq_centralBinom]
  exact Nat.four_pow_le_two_mul_add_one_mul_centralBinom n

/-- Real form: `C_n / 4^n ≥ 1 / ((2n+1)(n+1))`. -/
theorem catalan_div_pow_ge (n : ℕ) :
    1 / (((2 * n + 1) * (n + 1) : ℕ) : ℝ) ≤ (catalan n : ℝ) / 4 ^ n := by
  have h := catalan_ge n
  have h' : ((4 : ℝ)) ^ n ≤ (((2 * n + 1) * (n + 1) : ℕ) : ℝ) * catalan n := by
    exact_mod_cast (by nlinarith [h] : 4 ^ n ≤ (2 * n + 1) * (n + 1) * catalan n)
  have hp : (0 : ℝ) < 4 ^ n := by positivity
  have hq : (0 : ℝ) < (((2 * n + 1) * (n + 1) : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hq hp]
  linarith

end DirectedUST.Mated
