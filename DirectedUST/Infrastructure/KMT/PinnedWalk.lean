module

public import DirectedUST.Infrastructure.KMT.TusnadyTop
public import DirectedUST.Infrastructure.KMT.TusnadyCond
public import Mathlib.Probability.UniformOn

/-!
# Pinned walks and their splitting at a cut point (KM3, combinatorial side)

Source: S. Chatterjee, *A new approach to strong embeddings*, arXiv:0711.0501v3, §4, proof of
Thm 4.1: the sets `𝓐^n_a` (`\eqref{adef}`), the density `f^n_a = 1/|𝓐^n_a|` (`\eqref{fform}`), and
the splitting `g^{n,k}_a(s) f^k_s(𝐬) f^{n-k}_{a-s}(𝐬') = 1/|𝓐^n_a|` (`\eqref{gform}` and step 1).

* `IsPinnedWalk`, `pinnedWalks n a`, `pinnedFinset n a`: the set `𝓐^n_a` and its `Finset` form;
  `isPinnedWalk_iff`: pinned walks are exactly the paths `walkOf e` of `±1` sequences with sum `a`.
* `map_walkOf_perm`: the walk of a uniformly permuted `±1` sequence with sum `a` is uniform on
  `𝓐^n_a` (the carrier of `tusnady_cond`).
* `concatWalk`, `cutVal`, `splitLeft`, `splitRight`: gluing/splitting of walks at the cut `k`.
* `map_concat_pinned`: if the conditional law of the two halves given the middle value `s` is the
  product of the uniform laws on `𝓐^k_s` and `𝓐^{n-k}_{a-s}`, then concatenating the glued pieces
  gives the uniform law on `𝓐^n_a`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DirectedUST.Infrastructure.KMT

@[expose] public section

/-- Chatterjee (4.x): a *pinned walk* of length `n` ending at `a`:
`s_0 = 0`, `s_n = a`, `|s_i - s_{i-1}| = 1`. -/
def IsPinnedWalk (n : ℕ) (a : ℤ) (w : Fin (n + 1) → ℤ) : Prop :=
  w 0 = 0 ∧ w (Fin.last n) = a ∧ ∀ i : Fin n, |w i.succ - w i.castSucc| = 1

/-- `𝓐^n_a`: the set of pinned walks of length `n` ending at `a`. -/
def pinnedWalks (n : ℕ) (a : ℤ) : Set (Fin (n + 1) → ℤ) := {w | IsPinnedWalk n a w}

/-- The path `(S_0, …, S_n)` of the walk with steps `e`. -/
def walkOf {n : ℕ} (e : Fin n → Bool) : Fin (n + 1) → ℤ := fun i => walkSum e i.val

theorem walkSum_succ {n : ℕ} (e : Fin n → Bool) {k : ℕ} (hk : k < n) :
    walkSum e (k + 1) = walkSum e k + sgn (e ⟨k, hk⟩) := by
  unfold walkSum
  have : (Finset.univ.filter fun j : Fin n => j.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun j : Fin n => j.val < k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [this, Finset.sum_insert (by simp)]
  ring

theorem walkOf_zero {n : ℕ} (e : Fin n → Bool) : walkOf e 0 = 0 := by
  simp [walkOf, walkSum]

theorem walkOf_last {n : ℕ} (e : Fin n → Bool) : walkOf e (Fin.last n) = walkSum e n := rfl

theorem walkOf_succ_sub {n : ℕ} (e : Fin n → Bool) (i : Fin n) :
    walkOf e i.succ - walkOf e i.castSucc = sgn (e i) := by
  simp only [walkOf, Fin.val_succ, Fin.val_castSucc]
  rw [walkSum_succ e i.2]
  simp

theorem walkOf_isPinned {n : ℕ} (e : Fin n → Bool) : IsPinnedWalk n (walkSum e n) (walkOf e) := by
  refine ⟨walkOf_zero e, walkOf_last e, fun i => ?_⟩
  rw [walkOf_succ_sub]
  cases e i <;> simp [sgn]

theorem walkOf_injective {n : ℕ} : Function.Injective (walkOf (n := n)) := by
  intro e e' h
  funext i
  have h1 := walkOf_succ_sub e i
  have h2 := walkOf_succ_sub e' i
  rw [h] at h1
  have : sgn (e i) = sgn (e' i) := by rw [← h1, h2]
  cases he : e i <;> cases he' : e' i <;> simp_all [sgn]

/-- The step sequence of a walk. -/
def stepsOf {n : ℕ} (w : Fin (n + 1) → ℤ) : Fin n → Bool :=
  fun i => decide (w i.succ - w i.castSucc = 1)

theorem walkSum_stepsOf {n : ℕ} {w : Fin (n + 1) → ℤ} (h0 : w 0 = 0)
    (hs : ∀ i : Fin n, |w i.succ - w i.castSucc| = 1) :
    ∀ k : ℕ, (hk : k ≤ n) → walkSum (stepsOf w) k = w ⟨k, by omega⟩ := by
  intro k
  induction k with
  | zero => intro _; simpa [walkSum] using h0.symm
  | succ k ih =>
    intro hk
    have hk' : k < n := by omega
    rw [walkSum_succ _ hk', ih hk'.le]
    have := hs ⟨k, hk'⟩
    have e1 : (⟨k, hk'⟩ : Fin n).succ = ⟨k + 1, by omega⟩ := rfl
    have e2 : (⟨k, hk'⟩ : Fin n).castSucc = ⟨k, by omega⟩ := rfl
    rw [e1, e2] at this
    unfold stepsOf
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.1 this with h | h
    · simp only [e1, e2, h, decide_true, sgn, ite_true]; omega
    · have : ¬ (w ⟨k + 1, by omega⟩ - w ⟨k, by omega⟩ = 1) := by omega
      simp only [e1, e2, this, decide_false, sgn]; simp; omega

theorem isPinnedWalk_iff {n : ℕ} {a : ℤ} {w : Fin (n + 1) → ℤ} :
    IsPinnedWalk n a w ↔ ∃ e : Fin n → Bool, walkSum e n = a ∧ walkOf e = w := by
  constructor
  · rintro ⟨h0, hl, hs⟩
    refine ⟨stepsOf w, ?_, ?_⟩
    · rw [walkSum_stepsOf h0 hs n le_rfl]; exact hl
    · funext i
      simp only [walkOf]
      rw [walkSum_stepsOf h0 hs i.val (by omega)]
  · rintro ⟨e, he, rfl⟩
    rw [← he]; exact walkOf_isPinned e

open Classical in
/-- `𝓐^n_a` as a `Finset` (image of the sequences with sum `a`). -/
noncomputable def pinnedFinset (n : ℕ) (a : ℤ) : Finset (Fin (n + 1) → ℤ) :=
  ((Finset.univ : Finset (Fin n → Bool)).filter fun e => walkSum e n = a).image walkOf

theorem mem_pinnedFinset {n : ℕ} {a : ℤ} {w : Fin (n + 1) → ℤ} :
    w ∈ pinnedFinset n a ↔ IsPinnedWalk n a w := by
  classical
  rw [isPinnedWalk_iff]
  simp [pinnedFinset]

theorem pinnedWalks_eq_coe (n : ℕ) (a : ℤ) : pinnedWalks n a = ↑(pinnedFinset n a) := by
  ext w; simp [pinnedWalks, mem_pinnedFinset]

theorem pinnedWalks_finite (n : ℕ) (a : ℤ) : (pinnedWalks n a).Finite := by
  rw [pinnedWalks_eq_coe]; exact Finset.finite_toSet _

open Classical in
theorem card_pinnedFinset (n : ℕ) (a : ℤ) :
    (pinnedFinset n a).card =
      ((Finset.univ : Finset (Fin n → Bool)).filter fun e => walkSum e n = a).card :=
  Finset.card_image_of_injective _ walkOf_injective

/-- `a` is an allowed value of `S_n`: there is a pinned walk ending at `a`. -/
def IsAllowed (n : ℕ) (a : ℤ) : Prop := (pinnedWalks n a).Nonempty

theorem isAllowed_walkSum {n : ℕ} (e : Fin n → Bool) : IsAllowed n (walkSum e n) :=
  ⟨walkOf e, walkOf_isPinned e⟩

theorem sum_sgn_eq {n : ℕ} (e : Fin n → Bool) :
    walkSum e n = 2 * ((Finset.univ.filter fun j => e j = true).card : ℤ) - n := by
  classical
  rw [walkSum_univ]
  have : ∀ j, sgn (e j) = 2 * (if e j = true then (1 : ℤ) else 0) - 1 := by
    intro j; cases e j <;> simp [sgn]
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp

theorem exists_perm_comp {n : ℕ} {e e' : Fin n → Bool} (h : walkSum e n = walkSum e' n) :
    ∃ σ : Equiv.Perm (Fin n), e' = fun j => e (σ j) := by
  classical
  rw [sum_sgn_eq, sum_sgn_eq] at h
  have h1 : (Finset.univ.filter fun j => e j = true).card =
      (Finset.univ.filter fun j => e' j = true).card := by omega
  have h2 : (Finset.univ.filter fun j => e j = false).card =
      (Finset.univ.filter fun j => e' j = false).card := by
    have a1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun j => e j = true)
    have a2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun j => e' j = true)
    simp only [Bool.not_eq_true] at a1 a2
    omega
  have key : ∀ b : Bool, Nonempty ({j // e' j = b} ≃ {j // e j = b}) := by
    intro b
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    cases b
    · exact h2.symm
    · exact h1.symm
  refine ⟨Equiv.ofFiberEquiv (fun b => (key b).some), ?_⟩
  funext j
  exact (Equiv.ofFiberEquiv_map (fun b => (key b).some) j).symm

section Uniform

open Classical in
theorem uniformOn_finset_apply {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (A : Finset X) (T : Set X) :
    uniformOn (↑A : Set X) T = ((A.filter (· ∈ T)).card : ℝ≥0∞) / A.card := by
  rw [uniformOn, cond_apply A.measurableSet, Measure.count_apply_finset,
    show (↑A ∩ T : Set X) = ↑(A.filter (· ∈ T)) by ext; simp, Measure.count_apply_finset,
    ENNReal.div_eq_inv_mul]

open Classical in
theorem uniformOn_finset_singleton {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (A : Finset X) (x : X) :
    uniformOn (↑A : Set X) {x} = if x ∈ A then ((A.card : ℝ≥0∞))⁻¹ else 0 := by
  rw [← Finset.coe_singleton, uniformOn_apply_finset]
  by_cases hx : x ∈ A
  · rw [Finset.inter_singleton_of_mem hx]
    simp [hx, ENNReal.div_eq_inv_mul]
  · rw [Finset.inter_singleton_of_notMem hx]
    simp [hx]

theorem lintegral_uniformOn_finset {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] (A : Finset X) (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂(uniformOn (↑A : Set X)) = (A.card : ℝ≥0∞)⁻¹ * ∑ x ∈ A, f x := by
  classical
  rw [lintegral_countable']
  simp only [uniformOn_finset_singleton]
  rw [tsum_eq_sum (s := A) (fun b hb => by simp [hb])]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x hx => by simp [hx, mul_comm]

theorem uniformOn_prod_finset {X Y : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y]
    (A : Finset X) (B : Finset Y) :
    (uniformOn (↑A : Set X)).prod (uniformOn (↑B : Set Y)) = uniformOn (↑(A ×ˢ B) : Set (X × Y)) := by
  classical
  apply Measure.ext_of_singleton
  rintro ⟨x, y⟩
  rw [uniformOn_finset_singleton (A ×ˢ B) (x, y), ← Set.singleton_prod_singleton,
    Measure.prod_prod, uniformOn_finset_singleton, uniformOn_finset_singleton,
    Finset.card_product, Nat.cast_mul]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx, hy, Finset.mem_product]
  rcases eq_or_ne (A.card : ℝ≥0∞) 0 with h | h
  · simp [h]
  rcases eq_or_ne (B.card : ℝ≥0∞) 0 with h' | h'
  · simp [h']
  rw [ENNReal.mul_inv (Or.inl h) (Or.inl (ENNReal.natCast_ne_top _))]

end Uniform

section PermLaw

theorem card_perm_fiber {n : ℕ} (e : Fin n → Bool) {e₁ : Fin n → Bool}
    (h : walkSum e n = walkSum e₁ n) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => (fun j => e (π j)) = e₁).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => (fun j => e (π j)) = e).card := by
  classical
  obtain ⟨σ, hσ⟩ := exists_perm_comp h
  refine Finset.card_nbij' (fun π => π * σ⁻¹) (fun π => π * σ) ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    funext j
    have := congrFun hπ (σ⁻¹ j)
    simp only [Equiv.Perm.coe_mul, Function.comp_apply] at this ⊢
    rw [this, hσ]; simp
  · intro π hπ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    funext j
    have := congrFun hπ (σ j)
    simp only [Equiv.Perm.coe_mul, Function.comp_apply] at this ⊢
    rw [this, hσ]
  · intro π _; simp
  · intro π _; simp

theorem walkSum_perm {n : ℕ} (e : Fin n → Bool) (π : Equiv.Perm (Fin n)) :
    walkSum (fun j => e (π j)) n = walkSum e n := by
  rw [walkSum_univ, walkSum_univ]
  exact Equiv.sum_comp π (fun j => sgn (e j))

open Classical in
theorem card_walk_fiber {n : ℕ} (e : Fin n → Bool) {a : ℤ} (he : walkSum e n = a)
    {u : Fin (n + 1) → ℤ} (hu : u ∈ pinnedFinset n a) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => walkOf (fun j => e (π j)) = u).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) => (fun j => e (π j)) = e).card := by
  obtain ⟨e₁, he₁, rfl⟩ := isPinnedWalk_iff.1 (mem_pinnedFinset.1 hu)
  have : (Finset.univ.filter fun π : Equiv.Perm (Fin n) => walkOf (fun j => e (π j)) = walkOf e₁) =
      Finset.univ.filter fun π : Equiv.Perm (Fin n) => (fun j => e (π j)) = e₁ := by
    ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => walkOf_injective h, fun h => by rw [h]⟩
  rw [this]
  exact card_perm_fiber e (by rw [he, he₁])

open Classical in
theorem map_walkOf_perm {n : ℕ} (e : Fin n → Bool) {a : ℤ} (he : walkSum e n = a) :
    (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).map
        (fun π => walkOf fun j => e (π j)) = uniformOn (pinnedWalks n a) := by
  rw [pinnedWalks_eq_coe]
  apply Measure.ext_of_singleton
  intro u
  have hmeas : Measurable (fun π : Equiv.Perm (Fin n) => walkOf fun j => e (π j)) :=
    Measurable.of_discrete
  rw [Measure.map_apply hmeas (measurableSet_singleton u), uniformOn_finset_singleton,
    ← Finset.coe_univ, uniformOn_finset_apply]
  have hfib : (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
      π ∈ (fun π : Equiv.Perm (Fin n) => walkOf fun j => e (π j)) ⁻¹' {u}) =
      Finset.univ.filter fun π : Equiv.Perm (Fin n) => walkOf (fun j => e (π j)) = u := by
    ext π; simp
  rw [hfib]
  by_cases hu : u ∈ pinnedFinset n a
  · simp only [hu, ↓reduceIte]
    rw [card_walk_fiber e he hu]
    set c := (Finset.univ.filter fun π : Equiv.Perm (Fin n) => (fun j => e (π j)) = e).card
    have hc : 0 < c := Finset.card_pos.2 ⟨1, by simp⟩
    have htot : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = (pinnedFinset n a).card * c := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin n) =>
        walkOf fun j => e (π j)) (t := pinnedFinset n a)]
      · rw [Finset.sum_congr rfl fun u' hu' => card_walk_fiber e he hu']
        simp only [Finset.sum_const, smul_eq_mul]
        rw [mul_comm]
      · intro π _
        rw [Finset.mem_coe, mem_pinnedFinset]
        have := walkOf_isPinned fun j => e (π j)
        rwa [walkSum_perm, he] at this
    rw [htot, Nat.cast_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv, mul_assoc,
      ENNReal.inv_mul_cancel]
    · exact mul_one _
    · exact_mod_cast hc.ne'
    · exact ENNReal.natCast_ne_top c
    · right; exact ENNReal.natCast_ne_top c
    · left; exact ENNReal.natCast_ne_top _
  · simp only [hu, ↓reduceIte]
    have : (Finset.univ.filter fun π : Equiv.Perm (Fin n) => walkOf (fun j => e (π j)) = u) = ∅ := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro rfl
      apply hu
      rw [mem_pinnedFinset]
      have := walkOf_isPinned fun j => e (π j)
      rwa [walkSum_perm, he] at this
    rw [this]
    simp

end PermLaw

section Split

variable {n k : ℕ}

/-- The left part `(u_0, …, u_k)` of a walk. -/
def splitLeft (hk : k ≤ n) (u : Fin (n + 1) → ℤ) : Fin (k + 1) → ℤ :=
  fun i => u ⟨i.val, by omega⟩

/-- The right part `(u_{k+j} - u_k)_{j ≤ n-k}` of a walk. -/
def splitRight (hk : k ≤ n) (u : Fin (n + 1) → ℤ) : Fin (n - k + 1) → ℤ :=
  fun j => u ⟨k + j.val, by omega⟩ - u ⟨k, by omega⟩

/-- The value `u_k` of a walk at the cut point. -/
def cutVal (hk : k ≤ n) (u : Fin (n + 1) → ℤ) : ℤ := u ⟨k, by omega⟩

/-- Concatenation: `U_i = w_i` for `i ≤ k`, `U_i = s + w'_{i-k}` for `i ≥ k`. -/
def concatWalk (hk : k ≤ n) (w : Fin (k + 1) → ℤ) (s : ℤ) (w' : Fin (n - k + 1) → ℤ) :
    Fin (n + 1) → ℤ :=
  fun i => if h : i.val ≤ k then w ⟨i.val, by omega⟩ else s + w' ⟨i.val - k, by omega⟩

theorem isPinned_left {a : ℤ} {u : Fin (n + 1) → ℤ} (hk : k ≤ n) (hu : IsPinnedWalk n a u) :
    IsPinnedWalk k (cutVal hk u) (splitLeft hk u) := by
  obtain ⟨h0, hl, hs⟩ := hu
  refine ⟨h0, rfl, fun i => ?_⟩
  exact hs ⟨i.val, by omega⟩

theorem isPinned_right {a : ℤ} {u : Fin (n + 1) → ℤ} (hk : k ≤ n) (hu : IsPinnedWalk n a u) :
    IsPinnedWalk (n - k) (a - cutVal hk u) (splitRight hk u) := by
  obtain ⟨h0, hl, hs⟩ := hu
  refine ⟨by simp [splitRight], ?_, fun j => ?_⟩
  · simp only [splitRight, cutVal]
    have : (⟨k + (Fin.last (n - k)).val, by omega⟩ : Fin (n + 1)) = Fin.last n := by
      ext; simp; omega
    rw [this, hl]
  · have := hs ⟨k + j.val, by omega⟩
    simp only [splitRight]
    have e1 : (⟨k + (j.succ).val, by omega⟩ : Fin (n + 1)) = (⟨k + j.val, by omega⟩ : Fin n).succ := by
      ext; simp; omega
    have e2 : (⟨k + (j.castSucc).val, by omega⟩ : Fin (n + 1)) =
        (⟨k + j.val, by omega⟩ : Fin n).castSucc := by
      ext; simp
    rw [e1, e2, show ∀ x y c : ℤ, x - c - (y - c) = x - y from fun x y c => by ring]
    exact this

theorem isPinned_concat {a s : ℤ} {w : Fin (k + 1) → ℤ} {w' : Fin (n - k + 1) → ℤ}
    (hk : k < n) (hw : IsPinnedWalk k s w) (hw' : IsPinnedWalk (n - k) (a - s) w') :
    IsPinnedWalk n a (concatWalk hk.le w s w') := by
  obtain ⟨h0, hl, hs⟩ := hw
  obtain ⟨h0', hl', hs'⟩ := hw'
  refine ⟨?_, ?_, fun i => ?_⟩
  · simp only [concatWalk]
    simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte]
    exact h0
  · simp only [concatWalk]
    have hnk : ¬ (Fin.last n).val ≤ k := by simp; omega
    simp only [hnk, ↓reduceDIte]
    have : (⟨(Fin.last n).val - k, by omega⟩ : Fin (n - k + 1)) = Fin.last (n - k) := by
      ext; simp
    rw [this, hl']; ring
  · simp only [concatWalk, Fin.val_succ, Fin.val_castSucc]
    by_cases h1 : i.val + 1 ≤ k
    · have h1' : i.val ≤ k := by omega
      simp only [h1, h1', ↓reduceDIte]
      exact hs ⟨i.val, by omega⟩
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : i.val ≤ k
      · have hik : i.val = k := by omega
        simp only [h2, ↓reduceDIte]
        have e1 : (⟨i.val, by omega⟩ : Fin (k + 1)) = Fin.last k := by ext; simp [hik]
        rw [e1, hl]
        have := hs' ⟨i.val - k, by omega⟩
        have e2 : (⟨i.val - k, by omega⟩ : Fin (n - k)).castSucc = (0 : Fin (n - k + 1)) := by
          ext; simp [hik]
        have e3 : (⟨i.val - k, by omega⟩ : Fin (n - k)).succ = ⟨i.val + 1 - k, by omega⟩ := by
          ext; simp; omega
        rw [e2, e3, h0'] at this
        simpa using this
      · simp only [h2, ↓reduceDIte]
        have := hs' ⟨i.val - k, by omega⟩
        have e2 : (⟨i.val - k, by omega⟩ : Fin (n - k)).castSucc = ⟨i.val - k, by omega⟩ := rfl
        have e3 : (⟨i.val - k, by omega⟩ : Fin (n - k)).succ = ⟨i.val + 1 - k, by omega⟩ := by
          ext; simp; omega
        rw [e2, e3] at this
        convert this using 2 <;> ring

theorem cutVal_concat (hk : k ≤ n) (w : Fin (k + 1) → ℤ) (s : ℤ) (w' : Fin (n - k + 1) → ℤ) :
    cutVal hk (concatWalk hk w s w') = w ⟨k, by omega⟩ := by
  simp [cutVal, concatWalk]

theorem splitLeft_concat (hk : k ≤ n) (w : Fin (k + 1) → ℤ) (s : ℤ) (w' : Fin (n - k + 1) → ℤ) :
    splitLeft hk (concatWalk hk w s w') = w := by
  funext i
  have : i.val ≤ k := by omega
  simp [splitLeft, concatWalk, this]

theorem splitRight_concat {a s : ℤ} (hk : k ≤ n) {w : Fin (k + 1) → ℤ} {w' : Fin (n - k + 1) → ℤ}
    (hw : IsPinnedWalk k s w) (hw' : IsPinnedWalk (n - k) (a - s) w') :
    splitRight hk (concatWalk hk w s w') = w' := by
  funext j
  have hws : w ⟨k, by omega⟩ = s := by
    have := hw.2.1
    exact this
  simp only [splitRight, concatWalk]
  by_cases hj : j.val = 0
  · have h1 : k + j.val ≤ k := by omega
    simp only [h1, le_refl, ↓reduceDIte]
    have hj0 : j = 0 := by ext; simpa using hj
    have hw0 : w' j = 0 := by rw [hj0]; exact hw'.1
    have e : (⟨k + j.val, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := by ext; simp [hj]
    rw [hw0, e]; ring
  · have h1 : ¬ k + j.val ≤ k := by omega
    simp only [h1, le_refl, ↓reduceDIte]
    have e : (⟨k + j.val - k, by omega⟩ : Fin (n - k + 1)) = j := by ext; simp
    rw [e, hws]; ring

theorem concat_split (hk : k ≤ n) (u : Fin (n + 1) → ℤ) :
    concatWalk hk (splitLeft hk u) (cutVal hk u) (splitRight hk u) = u := by
  funext i
  simp only [concatWalk, splitLeft, splitRight, cutVal]
  by_cases h : i.val ≤ k
  · simp [h]
  · simp only [h, ↓reduceDIte]
    have : (⟨k + (i.val - k), by omega⟩ : Fin (n + 1)) = i := by ext; simp; omega
    rw [this]; ring

theorem cutVal_eq_last {s : ℤ} {w : Fin (k + 1) → ℤ} (hw : IsPinnedWalk k s w) :
    w ⟨k, by omega⟩ = s := hw.2.1

open Classical in
theorem card_cut_fiber {a : ℤ} (hk : k < n) (s : ℤ) :
    ((pinnedFinset n a).filter fun u => cutVal hk.le u = s).card =
      (pinnedFinset k s).card * (pinnedFinset (n - k) (a - s)).card := by
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun u => (splitLeft hk.le u, splitRight hk.le u))
    (fun q => concatWalk hk.le q.1 s q.2) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, mem_pinnedFinset] at hu
    simp only [Finset.mem_coe, Finset.mem_product, mem_pinnedFinset]
    have h1 := isPinned_left hk.le hu.1
    have h2 := isPinned_right hk.le hu.1
    rw [hu.2] at h1 h2
    exact ⟨h1, h2⟩
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_product, mem_pinnedFinset] at hq
    simp only [Finset.mem_coe, Finset.mem_filter, mem_pinnedFinset]
    exact ⟨isPinned_concat hk hq.1 hq.2, by rw [cutVal_concat]; exact cutVal_eq_last hq.1⟩
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, mem_pinnedFinset] at hu
    simp only
    rw [← hu.2]
    exact concat_split hk.le u
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_product, mem_pinnedFinset] at hq
    simp only
    exact Prod.ext (splitLeft_concat hk.le _ _ _) (splitRight_concat hk.le hq.1 hq.2)

open Classical in
theorem concat_mem_iff {a s : ℤ} (hk : k < n) {q : (Fin (k + 1) → ℤ) × (Fin (n - k + 1) → ℤ)}
    (hq : q ∈ pinnedFinset k s ×ˢ pinnedFinset (n - k) (a - s)) {u : Fin (n + 1) → ℤ} :
    concatWalk hk.le q.1 s q.2 = u ↔
      u ∈ pinnedFinset n a ∧ cutVal hk.le u = s ∧ q = (splitLeft hk.le u, splitRight hk.le u) := by
  rw [Finset.mem_product, mem_pinnedFinset, mem_pinnedFinset] at hq
  constructor
  · rintro rfl
    refine ⟨mem_pinnedFinset.2 (isPinned_concat hk hq.1 hq.2), ?_, ?_⟩
    · rw [cutVal_concat]; exact cutVal_eq_last hq.1
    · exact Prod.ext (splitLeft_concat hk.le _ _ _).symm (splitRight_concat hk.le hq.1 hq.2).symm
  · rintro ⟨hu, hs, rfl⟩
    subst hs
    exact concat_split hk.le u

open Classical in
theorem map_concat_pinned {a : ℤ} (hk : k < n)
    (K : Kernel ℤ ((Fin (k + 1) → ℤ) × (Fin (n - k + 1) → ℤ))) [IsSFiniteKernel K]
    (hK : ∀ᵐ s ∂((uniformOn (pinnedWalks n a)).map (cutVal hk.le)),
      K s = (uniformOn (pinnedWalks k s)).prod (uniformOn (pinnedWalks (n - k) (a - s)))) :
    (((uniformOn (pinnedWalks n a)).map (cutVal hk.le)) ⊗ₘ K).map
        (fun p => concatWalk hk.le p.2.1 p.1 p.2.2) = uniformOn (pinnedWalks n a) := by
  simp only [pinnedWalks_eq_coe] at hK ⊢
  apply Measure.ext_of_singleton
  intro u
  have hmeas : Measurable (fun p : ℤ × ((Fin (k + 1) → ℤ) × (Fin (n - k + 1) → ℤ)) =>
      concatWalk hk.le p.2.1 p.1 p.2.2) := measurable_of_countable _
  rw [Measure.map_apply hmeas (measurableSet_singleton u), Measure.compProd_apply (hmeas
    (measurableSet_singleton u))]
  have h1 : ∀ᵐ s ∂((uniformOn (↑(pinnedFinset n a) : Set (Fin (n + 1) → ℤ))).map (cutVal hk.le)),
      K s (Prod.mk s ⁻¹' ((fun p : ℤ × ((Fin (k + 1) → ℤ) × (Fin (n - k + 1) → ℤ)) =>
        concatWalk hk.le p.2.1 p.1 p.2.2) ⁻¹' {u})) =
      uniformOn (↑(pinnedFinset k s ×ˢ pinnedFinset (n - k) (a - s)) :
        Set ((Fin (k + 1) → ℤ) × (Fin (n - k + 1) → ℤ)))
        {q | concatWalk hk.le q.1 s q.2 = u} := by
    filter_upwards [hK] with s hs
    rw [hs, uniformOn_prod_finset]
    rfl
  rw [lintegral_congr_ae h1, lintegral_map (measurable_of_countable _) (measurable_of_countable _),
    lintegral_uniformOn_finset, uniformOn_finset_singleton]
  set A := pinnedFinset n a with hA
  have hF : ∀ s : ℤ, uniformOn (↑(pinnedFinset k s ×ˢ pinnedFinset (n - k) (a - s)) :
      Set ((Fin (k + 1) → ℤ) × (Fin (n - k + 1) → ℤ)))
        {q | concatWalk hk.le q.1 s q.2 = u} =
      if u ∈ A ∧ cutVal hk.le u = s then
        (((pinnedFinset k s).card * (pinnedFinset (n - k) (a - s)).card : ℕ) : ℝ≥0∞)⁻¹
      else 0 := by
    intro s
    rw [uniformOn_finset_apply]
    by_cases h : u ∈ A ∧ cutVal hk.le u = s
    · have hfil : ∀ [DecidablePred (· ∈ {q : (Fin (k + 1) → ℤ) × (Fin (n - k + 1) → ℤ) |
            concatWalk hk.le q.1 s q.2 = u})], (pinnedFinset k s ×ˢ pinnedFinset (n - k) (a - s)).filter
          (· ∈ {q : (Fin (k + 1) → ℤ) × (Fin (n - k + 1) → ℤ) |
            concatWalk hk.le q.1 s q.2 = u}) = {(splitLeft hk.le u, splitRight hk.le u)} := by
        intro _
        ext q
        simp only [Finset.mem_filter, Set.mem_setOf_eq, Finset.mem_singleton]
        constructor
        · rintro ⟨hq, hq2⟩
          exact ((concat_mem_iff hk hq).1 hq2).2.2
        · rintro rfl
          have hu' := mem_pinnedFinset.1 h.1
          have h1 := isPinned_left hk.le hu'
          have h2 := isPinned_right hk.le hu'
          rw [h.2] at h1 h2
          have hq : (splitLeft hk.le u, splitRight hk.le u) ∈
              pinnedFinset k s ×ˢ pinnedFinset (n - k) (a - s) := by
            rw [Finset.mem_product, mem_pinnedFinset, mem_pinnedFinset]; exact ⟨h1, h2⟩
          exact ⟨hq, (concat_mem_iff hk hq).2 ⟨h.1, h.2, rfl⟩⟩
      simp only [h, and_self, ↓reduceIte]
      simp only [hfil, Finset.card_singleton, Finset.card_product, Nat.cast_one, Nat.cast_mul]
      rw [ENNReal.div_eq_inv_mul, mul_one]
    · have hfil : ∀ [DecidablePred (· ∈ {q : (Fin (k + 1) → ℤ) × (Fin (n - k + 1) → ℤ) |
            concatWalk hk.le q.1 s q.2 = u})], (pinnedFinset k s ×ˢ pinnedFinset (n - k) (a - s)).filter
          (· ∈ {q : (Fin (k + 1) → ℤ) × (Fin (n - k + 1) → ℤ) |
            concatWalk hk.le q.1 s q.2 = u}) = ∅ := by
        intro _
        ext q
        simp only [Finset.mem_filter, Set.mem_setOf_eq, Finset.notMem_empty, iff_false]
        rintro ⟨hq, hq2⟩
        exact h (((concat_mem_iff hk hq).1 hq2).1 |> fun h1 => ⟨h1, ((concat_mem_iff hk hq).1 hq2).2.1⟩)
      simp only [h, ↓reduceIte]
      simp only [hfil, Finset.card_empty, Nat.cast_zero]
      exact ENNReal.zero_div
  simp only [hF]
  by_cases hu : u ∈ A
  · simp only [hu, true_and, ↓reduceIte]
    set s₀ := cutVal hk.le u with hs₀
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hcount : ((A.filter fun x => s₀ = cutVal hk.le x).card) =
        (pinnedFinset k s₀).card * (pinnedFinset (n - k) (a - s₀)).card := by
      rw [← card_cut_fiber hk s₀]
      congr 1
      ext x; simp [eq_comm, hA]
    have hconst : ∀ x ∈ A.filter (fun x => s₀ = cutVal hk.le x),
        (((pinnedFinset k (cutVal hk.le x)).card *
          (pinnedFinset (n - k) (a - cutVal hk.le x)).card : ℕ) : ℝ≥0∞)⁻¹ =
        (((pinnedFinset k s₀).card * (pinnedFinset (n - k) (a - s₀)).card : ℕ) : ℝ≥0∞)⁻¹ := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [← hx.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcount]
    have hpos : 0 < (pinnedFinset k s₀).card * (pinnedFinset (n - k) (a - s₀)).card := by
      have hu' := mem_pinnedFinset.1 hu
      have h1 := isPinned_left hk.le hu'
      have h2 := isPinned_right hk.le hu'
      exact Nat.mul_pos (Finset.card_pos.2 ⟨_, mem_pinnedFinset.2 h1⟩)
        (Finset.card_pos.2 ⟨_, mem_pinnedFinset.2 h2⟩)
    rw [ENNReal.mul_inv_cancel (by exact_mod_cast hpos.ne') (ENNReal.natCast_ne_top _), mul_one]
  · simp only [hu, false_and, ↓reduceIte, Finset.sum_const_zero, mul_zero]

end Split

end

end DirectedUST.Infrastructure.KMT
