module

public import DirectedUST.Frozen.MullinMap.MData_orbCount
public import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Adequacy of the list-bounded orbit computations

The frozen definitions `iterList`, `MData.orbit`, `MData.orbKey`, `MData.orbCount` compute the
orbits of a map `f : D → D` on the dart list `m.dom` by a fuel window of length `m.dom.length`.
This file proves that for a permutation `f` of the (duplicate-free) list `m.dom` the window is
long enough: `f^[k] x ∈ m.orbit f x` for all `k`, `orbKey` identifies the `f`-orbits, and `f`
induces an `Equiv.Perm {d // d ∈ m.dom}` (`PermOn.toPerm`), whose cycles are the orbits.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

/-! ### `iterList` -/

section IterList

variable {α : Type*}

theorem scanl_getElem?_iterate {β : Type*} (f : α → α) (l : List β) (x : α) (i : ℕ) :
    (l.scanl (fun y _ => f y) x)[i]? = if i ≤ l.length then some (f^[i] x) else none := by
  induction l generalizing x i with
  | nil => cases i <;> simp
  | cons b l ih =>
    cases i with
    | zero => simp
    | succ i => simp [List.scanl_cons, ih, Function.iterate_succ_apply]

theorem getElem?_iterList (f : α → α) (n : ℕ) (x : α) (i : ℕ) :
    (iterList f n x)[i]? = if i < n then some (f^[i] x) else none := by
  unfold iterList
  rw [List.getElem?_take, scanl_getElem?_iterate]
  by_cases h : i < n <;> simp [h, Nat.le_of_lt]

theorem length_iterList (f : α → α) (n : ℕ) (x : α) : (iterList f n x).length = n := by
  unfold iterList
  simp

/-- The `i`-th entry of `iterList f n x` is `f^[i] x`. -/
theorem getElem_iterList (f : α → α) (n : ℕ) (x : α) (i : ℕ)
    (h : i < (iterList f n x).length) : (iterList f n x)[i] = f^[i] x := by
  have h' : i < n := by simpa [length_iterList] using h
  have := getElem?_iterList f n x i
  rw [List.getElem?_eq_getElem h] at this
  simp only [h', ↓reduceIte] at this
  exact Option.some.inj this

theorem mem_iterList {f : α → α} {n : ℕ} {x y : α} :
    y ∈ iterList f n x ↔ ∃ k, k < n ∧ f^[k] x = y := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨i, hi⟩
    rw [getElem?_iterList] at hi
    by_cases h : i < n
    · simp only [h, ↓reduceIte] at hi
      exact ⟨i, h, Option.some.inj hi⟩
    · simp only [h, ↓reduceIte] at hi
      cases hi
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, by simp [getElem?_iterList, hk]⟩

end IterList

/-! ### Permutations of the dart list -/

variable {D : Type}

/-- `f` is a permutation of the dart list. -/
def PermOn (m : MData D) (f : D → D) : Prop :=
  (∀ d ∈ m.dom, f d ∈ m.dom) ∧ (∀ d ∈ m.dom, ∀ e ∈ m.dom, f d = f e → d = e)

namespace PermOn

variable {m : MData D} {f : D → D}

theorem iterate_mem (hf : PermOn m f) {x : D} (hx : x ∈ m.dom) (k : ℕ) : f^[k] x ∈ m.dom := by
  induction k generalizing x with
  | zero => simpa using hx
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (hf.1 x hx)

theorem iterate_inj (hf : PermOn m f) (k : ℕ) {x y : D} (hx : x ∈ m.dom) (hy : y ∈ m.dom)
    (h : f^[k] x = f^[k] y) : x = y := by
  induction k generalizing x y with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    exact hf.2 x hx y hy (ih (hf.1 x hx) (hf.1 y hy) h)

/-- Every dart of the list is `f`-periodic with a period at most the length of the list. -/
theorem exists_period (hf : PermOn m f) {x : D} (hx : x ∈ m.dom) :
    ∃ p, 0 < p ∧ p ≤ m.dom.length ∧ f^[p] x = x := by
  classical
  have hcard : m.dom.toFinset.card < (Finset.range (m.dom.length + 1)).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le (List.toFinset_card_le _)
  obtain ⟨i, hi, j, hj, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := fun i => f^[i] x) (by
        intro i _
        simpa using hf.iterate_mem hx i)
  have key : ∀ i j, i < j → j ≤ m.dom.length → f^[i] x = f^[j] x →
      ∃ p, 0 < p ∧ p ≤ m.dom.length ∧ f^[p] x = x := by
    intro i j hlt hle h
    refine ⟨j - i, by omega, by omega, ?_⟩
    have h2 : f^[i] x = f^[i] (f^[j - i] x) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact h
    exact (hf.iterate_inj i hx (hf.iterate_mem hx _) h2).symm
  simp only [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h (by omega) heq
  · exact key j i h (by omega) heq.symm

end PermOn

variable {m : MData D} {f : D → D}

/-- The fuel window of `MData.orbit` is long enough: the whole forward orbit of a dart is
listed. -/
theorem iterate_mem_orbit (hnd : m.dom.Nodup) (hf : PermOn m f)
    {x : D} (hx : x ∈ m.dom) (k : ℕ) : f^[k] x ∈ m.orbit f x := by
  have _ := hnd
  obtain ⟨p, hp, hple, hfix⟩ := hf.exists_period hx
  have hper : Function.IsPeriodicPt f p x := hfix
  unfold MData.orbit
  rw [mem_iterList]
  exact ⟨k % p, lt_of_lt_of_le (Nat.mod_lt _ hp) hple, hper.iterate_mod_apply k⟩

theorem mem_orbit_iff (hnd : m.dom.Nodup) (hf : PermOn m f)
    {x y : D} (hx : x ∈ m.dom) : y ∈ m.orbit f x ↔ ∃ k, f^[k] x = y := by
  constructor
  · intro h
    unfold MData.orbit at h
    obtain ⟨k, _, hk⟩ := mem_iterList.1 h
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    exact iterate_mem_orbit hnd hf hx k

theorem orbit_subset (hf : PermOn m f) {x y : D} (hx : x ∈ m.dom) (h : y ∈ m.orbit f x) :
    y ∈ m.dom := by
  unfold MData.orbit at h
  obtain ⟨k, _, rfl⟩ := mem_iterList.1 h
  exact hf.iterate_mem hx k

theorem self_mem_orbit (hnd : m.dom.Nodup) (hf : PermOn m f) {x : D} (hx : x ∈ m.dom) :
    x ∈ m.orbit f x := iterate_mem_orbit hnd hf hx 0

/-! ### Reachability -/

theorem PermOn.reach_symm (hf : PermOn m f) {x y : D} (hx : x ∈ m.dom)
    (h : ∃ k, f^[k] x = y) : ∃ k, f^[k] y = x := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨p, hp, _, hfix⟩ := hf.exists_period hx
  have hper : Function.IsPeriodicPt f p x := hfix
  have h1 : Function.IsPeriodicPt f (p * k) x := hper.mul_const k
  have hk : k ≤ p * k := Nat.le_mul_of_pos_left k hp
  refine ⟨p * k - k, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk]
  exact h1

theorem reach_trans {x y z : D} (h1 : ∃ k, f^[k] x = y) (h2 : ∃ k, f^[k] y = z) :
    ∃ k, f^[k] x = z := by
  obtain ⟨a, rfl⟩ := h1
  obtain ⟨b, rfl⟩ := h2
  exact ⟨b + a, by rw [Function.iterate_add_apply]⟩

/-! ### `orbKey` -/

variable [DecidableEq D]

theorem foldl_min_spec (a : ℕ) (l : List ℕ) :
    List.foldl min a l ∈ a :: l ∧ ∀ b ∈ a :: l, List.foldl min a l ≤ b := by
  induction l generalizing a with
  | nil => simp
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := ih (min a c)
    simp only [List.foldl_cons]
    constructor
    · rcases List.mem_cons.1 h1 with h | h
      · rcases le_total a c with hac | hac
        · rw [h, min_eq_left hac]; simp
        · rw [h, min_eq_right hac]; simp
      · simp [h]
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact (h2 (min b c) (by simp)).trans (min_le_left _ _)
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact (h2 (min a b) (by simp)).trans (min_le_right _ _)
        · exact h2 b (by simp [hb])

/-- The canonical index of an orbit is the `dom`-position of an element of the orbit, and is
minimal among them. -/
theorem orbKey_spec (hnd : m.dom.Nodup) (hf : PermOn m f) {x : D} (hx : x ∈ m.dom) :
    ∃ z, (∃ k, f^[k] x = z) ∧ z ∈ m.dom ∧ m.orbKey f x = m.dom.idxOf z ∧
      ∀ w, (∃ k, f^[k] x = w) → m.dom.idxOf z ≤ m.dom.idxOf w := by
  obtain ⟨h1, h2⟩ := foldl_min_spec (m.dom.idxOf x) ((m.orbit f x).map m.dom.idxOf)
  have hkey : m.orbKey f x = List.foldl min (m.dom.idxOf x) ((m.orbit f x).map m.dom.idxOf) := rfl
  rw [← hkey] at h1 h2
  have hmin : ∀ w, (∃ k, f^[k] x = w) → m.orbKey f x ≤ m.dom.idxOf w := by
    intro w hw
    apply h2
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem ((mem_orbit_iff hnd hf hx).2 hw))
  rcases List.mem_cons.1 h1 with h | h
  · refine ⟨x, ⟨0, rfl⟩, hx, h, ?_⟩
    intro w hw; rw [← h]; exact hmin w hw
  · obtain ⟨z, hz, hzk⟩ := List.mem_map.1 h
    refine ⟨z, (mem_orbit_iff hnd hf hx).1 hz, orbit_subset hf hx hz, hzk.symm, ?_⟩
    intro w hw; rw [hzk]; exact hmin w hw

theorem orbKey_eq_iff (hnd : m.dom.Nodup) (hf : PermOn m f)
    {x y : D} (hx : x ∈ m.dom) (hy : y ∈ m.dom) :
    m.orbKey f x = m.orbKey f y ↔ ∃ k, f^[k] x = y := by
  obtain ⟨zx, hzx, hzxd, hkx, hminx⟩ := orbKey_spec hnd hf hx
  obtain ⟨zy, hzy, hzyd, hky, hminy⟩ := orbKey_spec hnd hf hy
  constructor
  · intro h
    rw [hkx, hky] at h
    have hz : zx = zy := (List.idxOf_inj hzxd).1 h
    subst hz
    exact reach_trans hzx (hf.reach_symm hy hzy)
  · intro hxy
    rw [hkx, hky]
    have hyx := hf.reach_symm hx hxy
    apply le_antisymm
    · exact hminx zy (reach_trans hxy hzy)
    · exact hminy zx (reach_trans hyx hzx)

/-! ### Transfer to `Equiv.Perm {d // d ∈ m.dom}` -/

instance finite_subtype_mem (l : List D) : Finite {d // d ∈ l} :=
  (List.finite_toSet l).to_subtype

/-- A permutation `f` of the dart list is a permutation of the finite type `{d // d ∈ m.dom}`. -/
noncomputable def PermOn.toPerm {m : MData D} {f : D → D} (hf : PermOn m f) :
    Equiv.Perm {d // d ∈ m.dom} :=
  Equiv.ofBijective (fun x => ⟨f x.1, hf.1 x.1 x.2⟩)
    (Finite.injective_iff_bijective.1
      (fun x y h => Subtype.ext (hf.2 _ x.2 _ y.2 (congrArg Subtype.val h))))

omit [DecidableEq D] in
theorem PermOn.toPerm_apply_coe {m : MData D} {f : D → D} (hf : PermOn m f)
    (x : {d // d ∈ m.dom}) : (hf.toPerm x).1 = f x.1 := rfl

omit [DecidableEq D] in
theorem PermOn.toPerm_pow_coe {m : MData D} {f : D → D} (hf : PermOn m f)
    (k : ℕ) (x : {d // d ∈ m.dom}) : ((hf.toPerm ^ k) x).1 = f^[k] x.1 := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply]
    rfl

omit [DecidableEq D] in
/-- The cycles of the transferred permutation are the `f`-orbits. -/
theorem PermOn.sameCycle_toPerm_iff {m : MData D} {f : D → D} (hf : PermOn m f)
    (x y : {d // d ∈ m.dom}) : hf.toPerm.SameCycle x y ↔ ∃ k, f^[k] x.1 = y.1 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact ⟨k, by rw [← hf.toPerm_pow_coe, hk]⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply Subtype.ext
    rw [zpow_natCast, hf.toPerm_pow_coe, hk]

end DirectedUST.Mullin
