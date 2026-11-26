module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Bool.Count
public import Mathlib.Data.Set.Card
public import DirectedUST.Infrastructure.Walk.QuadrantCountShuffle
public import DirectedUST.Frozen.Walk.InstFintypeStep

/-!
# A polynomial lower bound for the number of quadrant excursions (packet S6-E, `ust_count_lower`)

Shuffles of two Dyck words (Mathlib `DyckWord`, `catalan`) inject into the quadrant excursions of
length `2n`: `choose (2n) (2k) * catalan k * catalan (n-k) ≤ #E_n`.  With the central binomial
bound `4^m ≤ (2m+1) * centralBinom m` this gives `16^n ≤ 216 n^5 #E_n` for `n ≥ 1`
(`excursion_count_lower`).  No Stirling.
-/

@[expose] public section

namespace DirectedUST.Infrastructure.Walk.QuadrantCount

open DirectedUST DyckStep

/-- The masks of length `m` with exactly `k` entries `true`. -/
def masks : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | m + 1, 0 => (masks m 0).image (List.cons false)
  | m + 1, k + 1 => (masks m (k + 1)).image (List.cons false) ∪ (masks m k).image (List.cons true)

theorem mem_masks : ∀ (m k : ℕ) (l : List Bool), l ∈ masks m k ↔ l.length = m ∧ l.count true = k := by
  intro m
  induction m with
  | zero =>
    intro k l
    cases k <;> cases l <;> simp [masks]
  | succ m ih =>
    intro k l
    cases k with
    | zero =>
      cases l with
      | nil => simp [masks]
      | cons c l => cases c <;> simp [masks, ih]
    | succ k =>
      cases l with
      | nil => simp [masks]
      | cons c l => cases c <;> simp [masks, ih]

theorem card_masks : ∀ (m k : ℕ), (masks m k).card = m.choose k := by
  intro m
  induction m with
  | zero => intro k; cases k <;> simp [masks]
  | succ m ih =>
    intro k
    cases k with
    | zero => simp [masks, Finset.card_image_of_injective _ (List.cons_injective), ih]
    | succ k =>
      rw [masks, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ List.cons_injective,
        Finset.card_image_of_injective _ List.cons_injective, ih, ih, Nat.choose_succ_succ', add_comm]
      rw [Finset.disjoint_left]
      intro l h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1
      obtain ⟨_, _, h⟩ := h2
      simp at h

/-- The Dyck words of semilength `k`. -/
def dyckSet (k : ℕ) : Finset DyckWord :=
  (Finset.univ : Finset {p : DyckWord // p.semilength = k}).image Subtype.val

theorem mem_dyckSet {k : ℕ} {p : DyckWord} : p ∈ dyckSet k ↔ p.semilength = k := by
  simp [dyckSet]

theorem card_dyckSet (k : ℕ) : (dyckSet k).card = catalan k := by
  rw [dyckSet, Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
    DyckWord.card_dyckWord_semilength_eq_catalan]

/-- The index set of shuffles. -/
def tripleSet (n k : ℕ) : Finset (List Bool × DyckWord × DyckWord) :=
  masks (2 * n) (2 * k) ×ˢ (dyckSet k ×ˢ dyckSet (n - k))

theorem card_tripleSet (n k : ℕ) :
    (tripleSet n k).card = (2 * n).choose (2 * k) * (catalan k * catalan (n - k)) := by
  rw [tripleSet, Finset.card_product, Finset.card_product, card_masks, card_dyckSet, card_dyckSet]

theorem triple_counts {n k : ℕ} (hk : k ≤ n) {t : List Bool × DyckWord × DyckWord}
    (ht : t ∈ tripleSet n k) :
    t.1.length = 2 * n ∧ t.1.count true = t.2.1.toList.length ∧
      t.1.count false = t.2.2.toList.length := by
  simp only [tripleSet, Finset.mem_product, mem_masks, mem_dyckSet] at ht
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ht
  have a1 := t.2.1.two_mul_semilength_eq_length
  have a2 := t.2.2.two_mul_semilength_eq_length
  have := List.count_true_add_count_false t.1
  refine ⟨h1, by omega, by omega⟩

/-- The shuffle of a triple, as a list of steps. -/
def shufOf (t : List Bool × DyckWord × DyckWord) : List Step :=
  shuf t.1 t.2.1.toList t.2.2.toList

/-- A list of length `2n` read as a walk. -/
def listToWalk (n : ℕ) (l : List Step) : Fin (2 * n) → Step := fun i => l.getD i Step.e1

theorem ofFn_listToWalk {n : ℕ} {l : List Step} (h : l.length = 2 * n) :
    List.ofFn (listToWalk n l) = l := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp [listToWalk, h2]

theorem card_le_ncard_excursions (n : ℕ) {k : ℕ} (hk : k ≤ n) :
    (2 * n).choose (2 * k) * (catalan k * catalan (n - k)) ≤
      {w : Fin (2 * n) → Step | IsQuadrantExcursion w}.ncard := by
  have hfin : {w : Fin (2 * n) → Step | IsQuadrantExcursion w}.Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ hfin, ← card_tripleSet]
  refine Finset.card_le_card_of_injOn (fun t => listToWalk n (shufOf t)) ?_ ?_
  · intro t ht
    obtain ⟨h0, h1, h2⟩ := triple_counts hk ht
    have hlen : (shufOf t).length = 2 * n := by
      rw [shufOf, length_shuf _ _ _ h1 h2, h0]
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, IsQuadrantExcursion]
    rw [ofFn_listToWalk hlen]
    exact shuf_isQuadrant _ _ _ h1 h2
  · intro t ht t' ht' h
    obtain ⟨h0, h1, h2⟩ := triple_counts hk ht
    obtain ⟨h0', h1', h2'⟩ := triple_counts hk ht'
    have hlen : (shufOf t).length = 2 * n := by
      rw [shufOf, length_shuf _ _ _ h1 h2, h0]
    have hlen' : (shufOf t').length = 2 * n := by
      rw [shufOf, length_shuf _ _ _ h1' h2', h0']
    have h' : shufOf t = shufOf t' := by
      have := congrArg (fun w => List.ofFn w) h
      simpa only [ofFn_listToWalk hlen, ofFn_listToWalk hlen'] using this
    have e1 := unshuf_shuf _ _ _ h1 h2
    have e2 := unshuf_shuf _ _ _ h1' h2'
    rw [shufOf] at h'
    rw [h'] at e1
    rw [shufOf, e1] at *
    have e := e1.symm.trans e2
    simp only [Prod.mk.injEq] at e
    obtain ⟨r1, r2, r3⟩ := e
    exact Prod.ext r1 (Prod.ext (DyckWord.ext r2) (DyckWord.ext r3))

theorem catalan_lower (m : ℕ) : 4 ^ m ≤ (2 * m + 1) * (m + 1) * catalan m := by
  have h1 := Nat.four_pow_le_two_mul_add_one_mul_centralBinom m
  have h2 := succ_mul_catalan_eq_centralBinom m
  calc 4 ^ m ≤ (2 * m + 1) * Nat.centralBinom m := h1
    _ = (2 * m + 1) * ((m + 1) * catalan m) := by rw [h2]
    _ = _ := by ring

theorem exists_half_choose (n : ℕ) :
    ∃ k, k ≤ n ∧ Nat.centralBinom n ≤ 2 * (2 * n).choose (2 * k) := by
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' n
  · refine ⟨k, by omega, ?_⟩
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * k = n by omega]
    omega
  · refine ⟨k, by omega, ?_⟩
    have h := Nat.choose_succ_right_eq (2 * n) (2 * k)
    rw [show 2 * k + 1 = n by omega, show 2 * n - 2 * k = n + 1 by omega,
      ← Nat.centralBinom_eq_two_mul_choose] at h
    have hn : 1 ≤ n := by omega
    have : Nat.centralBinom n * n ≤ 2 * (2 * n).choose (2 * k) * n := by
      rw [h]; nlinarith [Nat.zero_le ((2 * n).choose (2 * k))]
    exact Nat.le_of_mul_le_mul_right this (by omega)

/-- `16^n ≤ 2 (2n+1)^3 (n+1)^2 #E_n`. -/
theorem excursion_count_lower_aux (n : ℕ) :
    16 ^ n ≤ 2 * (2 * n + 1) ^ 3 * (n + 1) ^ 2 *
      {w : Fin (2 * n) → Step | IsQuadrantExcursion w}.ncard := by
  obtain ⟨k, hk, hch⟩ := exists_half_choose n
  have hcount := card_le_ncard_excursions n hk
  set ch := (2 * n).choose (2 * k)
  have hA : 4 ^ n ≤ (2 * n + 1) * (2 * ch) :=
    (Nat.four_pow_le_two_mul_add_one_mul_centralBinom n).trans
      (Nat.mul_le_mul_left _ hch)
  have hB : 4 ^ k ≤ (2 * n + 1) * (n + 1) * catalan k :=
    (catalan_lower k).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (by omega) (by omega)))
  have hC : 4 ^ (n - k) ≤ (2 * n + 1) * (n + 1) * catalan (n - k) :=
    (catalan_lower (n - k)).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (by omega) (by omega)))
  have e : 16 ^ n = 4 ^ n * (4 ^ k * 4 ^ (n - k)) := by
    rw [← pow_add, Nat.add_sub_cancel' hk, ← mul_pow]
    norm_num
  calc 16 ^ n = 4 ^ n * (4 ^ k * 4 ^ (n - k)) := e
    _ ≤ ((2 * n + 1) * (2 * ch)) *
        (((2 * n + 1) * (n + 1) * catalan k) * ((2 * n + 1) * (n + 1) * catalan (n - k))) :=
      Nat.mul_le_mul hA (Nat.mul_le_mul hB hC)
    _ = 2 * (2 * n + 1) ^ 3 * (n + 1) ^ 2 * (ch * (catalan k * catalan (n - k))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hcount

/-- **`excursion_count_lower`**: `16^n ≤ 216 n^5 #E_n` for `n ≥ 1`. -/
theorem excursion_count_lower {n : ℕ} (hn : 1 ≤ n) :
    16 ^ n ≤ 216 * n ^ 5 * {w : Fin (2 * n) → Step | IsQuadrantExcursion w}.ncard := by
  refine (excursion_count_lower_aux n).trans (Nat.mul_le_mul_right _ ?_)
  have h1 : 2 * n + 1 ≤ 3 * n := by omega
  have h2 : n + 1 ≤ 2 * n := by omega
  calc 2 * (2 * n + 1) ^ 3 * (n + 1) ^ 2 ≤ 2 * (3 * n) ^ 3 * (2 * n) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _))
          (Nat.pow_le_pow_left h2 _)
    _ = 216 * n ^ 5 := by ring

end DirectedUST.Infrastructure.Walk.QuadrantCount
