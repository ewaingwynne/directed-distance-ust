module

public import DirectedUST.Infrastructure.Mullin.Generic.WordMatching
public import DirectedUST.Infrastructure.Mullin.Generic.Reconstruct
public import DirectedUST.Frozen.Boltzmann.IsA
public import DirectedUST.Frozen.Walk.Step_vec

/-!
# Boundary counts of an encoding walk (packet LG16b, part 1)

`isA_encodingWalk`: the encoding walk of an intrinsic Mullin map `m` with `vidx = |ba|` and
`ebar = none` lies in `A_{|ba|, #halves}`: it ends at `(-|ba|, -#halves)` and stays above it.
Proof: the position matchings `TPair`, `NTPair` of the contour (`Reconstruct`) give, for each
coordinate, `#closers = #openers + #unmatched closers` on every prefix up to the openers all being
matched; the unmatched closers of coordinate 1 are the darts of `ba` (all `n1` since
`vidx = |ba|`), those of coordinate 2 are the half edges (all `n2` since `ebar = none`).
-/

@[expose] public section

namespace DirectedUST.Mullin

open Classical

section Count

variable {O C : ℕ → Prop} {R : ℕ → ℕ → Prop}

/-- the number of positions `< k` satisfying `P` -/
noncomputable def cntP (P : ℕ → Prop) (k : ℕ) : ℕ := ((Finset.range k).filter P).card

theorem cntP_succ (P : ℕ → Prop) (k : ℕ) :
    cntP P (k + 1) = cntP P k + if P k then 1 else 0 := by
  unfold cntP
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : P k
  · simp [h]
  · simp [h]

theorem cntP_mono (P : ℕ → Prop) {k l : ℕ} (h : k ≤ l) : cntP P k ≤ cntP P l :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

/-- positions `< k` carrying a matched closer -/
noncomputable def cntM (R : ℕ → ℕ → Prop) (C : ℕ → Prop) (k : ℕ) : ℕ :=
  cntP (fun j => C j ∧ ∃ i, R i j) k

/-- positions carrying an unmatched closer -/
def Ucl (C : ℕ → Prop) (R : ℕ → ℕ → Prop) (j : ℕ) : Prop := C j ∧ ¬ ∃ i, R i j

theorem cnt_split (C : ℕ → Prop) (R : ℕ → ℕ → Prop) (k : ℕ) :
    cntP C k = cntM R C k + cntP (Ucl C R) k := by
  unfold cntM cntP Ucl
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range]
    tauto
  · rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h2.2.2 h1.2.2

theorem cntM_le (hR : PosMatching O C R) (k : ℕ) :
    cntM R C k ≤ cntP O k := by
  unfold cntM cntP
  refine Finset.card_le_card_of_injOn
    (fun j => if h : ∃ i, R i j then Classical.choose h else 0) ?_ ?_
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj ⊢
    obtain ⟨hjk, -, h⟩ := hj
    rw [dite_eq_left h]
    have := Classical.choose_spec h
    exact ⟨lt_trans (hR.lt this) hjk, hR.opener this⟩
  · intro j hj j' hj' he
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj hj'
    obtain ⟨-, -, h⟩ := hj
    obtain ⟨-, -, h'⟩ := hj'
    simp only [dite_eq_left h, dite_eq_left h'] at he
    have e1 := Classical.choose_spec h
    have e2 := Classical.choose_spec h'
    rw [he] at e1
    exact hR.right_unique e1 e2

theorem le_cntM (hR : PosMatching O C R) (hno : ∀ i, O i → ∃ j, R i j) {n : ℕ}
    (hn : ∀ i j, R i j → j < n) : cntP O n ≤ cntM R C n := by
  unfold cntM cntP
  refine Finset.card_le_card_of_injOn
    (fun i => if h : ∃ j, R i j then Classical.choose h else 0) ?_ ?_
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi ⊢
    obtain ⟨-, hO⟩ := hi
    have h := hno i hO
    rw [dite_eq_left h]
    have := Classical.choose_spec h
    exact ⟨hn _ _ this, hR.closer this, i, this⟩
  · intro i hi i' hi' he
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hi'
    have h := hno i hi.2
    have h' := hno i' hi'.2
    simp only [dite_eq_left h, dite_eq_left h'] at he
    have e1 := Classical.choose_spec h
    have e2 := Classical.choose_spec h'
    rw [he] at e1
    exact hR.left_unique e1 e2

/-- prefix inequality: `#C ≤ #O + #unmatched C` on every prefix, if all openers are matched -/
theorem cntP_C_le (hR : PosMatching O C R) (k : ℕ) :
    cntP C k ≤ cntP O k + cntP (Ucl C R) k := by
  rw [cnt_split C R k]
  have := cntM_le hR k
  omega

/-- total balance: `#C = #O + #unmatched C` if all openers are matched -/
theorem cntP_C_eq (hR : PosMatching O C R) (hno : ∀ i, O i → ∃ j, R i j) {n : ℕ}
    (hn : ∀ i j, R i j → j < n) :
    cntP C n = cntP O n + cntP (Ucl C R) n := by
  rw [cnt_split C R n]
  have h1 := cntM_le hR n
  have h2 := le_cntM hR hno hn
  omega

end Count

/-! ### Counting positions of a nodup list -/

theorem cntP_eq_length_filter {D : Type} [DecidableEq D] (c : List D) (hnd : c.Nodup) (q : D → Bool)
    (P : ℕ → Prop) (hP : ∀ j (hj : j < c.length), P j ↔ q c[j] = true) :
    cntP P c.length = (c.filter q).length := by
  unfold cntP
  rw [← List.toFinset_card_of_nodup (hnd.filter q)]
  refine Finset.card_bij (fun j hj => c[j]'(by
      have := (Finset.mem_filter.1 hj).1
      simpa using this)) ?_ ?_ ?_
  · intro j hj
    have hj' := Finset.mem_filter.1 hj
    have hlt : j < c.length := by simpa using hj'.1
    simp only [List.mem_toFinset, List.mem_filter]
    exact ⟨List.getElem_mem hlt, (hP j hlt).1 hj'.2⟩
  · intro j hj j' hj' he
    exact (List.Nodup.getElem_inj_iff hnd).1 he
  · intro x hx
    simp only [List.mem_toFinset, List.mem_filter] at hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx.1
    exact ⟨j, Finset.mem_filter.2 ⟨by simpa using hj, (hP j hj).2 hx.2⟩, rfl⟩

/-! ### From counts to `IsA` -/

/-- vector sums along a prefix -/
def vsum1 (w : List Step) (k : ℕ) : ℤ := ((w.take k).map fun x => x.vec.1).sum
def vsum2 (w : List Step) (k : ℕ) : ℤ := ((w.take k).map fun x => x.vec.2).sum

theorem vsum1_eq (w : List Step) (k : ℕ) :
    vsum1 w k = (cntP (fun i => w[i]? = some Step.e1) k : ℤ) -
      cntP (fun i => w[i]? = some Step.n1) k := by
  induction k with
  | zero => simp [vsum1, cntP]
  | succ k ih =>
    rw [cntP_succ, cntP_succ]
    unfold vsum1 at ih ⊢
    rw [List.take_add_one, List.map_append, List.sum_append, ih]
    cases hk : w[k]? with
    | none => simp
    | some x => cases x <;> simp [Step.vec] <;> ring

theorem vsum2_eq (w : List Step) (k : ℕ) :
    vsum2 w k = (cntP (fun i => w[i]? = some Step.e2) k : ℤ) -
      cntP (fun i => w[i]? = some Step.n2) k := by
  induction k with
  | zero => simp [vsum2, cntP]
  | succ k ih =>
    rw [cntP_succ, cntP_succ]
    unfold vsum2 at ih ⊢
    rw [List.take_add_one, List.map_append, List.sum_append, ih]
    cases hk : w[k]? with
    | none => simp
    | some x => cases x <;> simp [Step.vec] <;> ring

theorem scanl_vec_eq (l : List Step) (init : ℤ × ℤ) :
    l.scanl (fun p x => (p.1 + x.vec.1, p.2 + x.vec.2)) init =
      (List.range (l.length + 1)).map fun k => (init.1 + vsum1 l k, init.2 + vsum2 l k) := by
  induction l generalizing init with
  | nil => simp [vsum1, vsum2]
  | cons x l ih =>
    rw [List.scanl_cons, ih, List.length_cons,
      show List.range (l.length + 1 + 1) = 0 :: (List.range (l.length + 1)).map Nat.succ from
        List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp [vsum1, vsum2]
    · apply List.map_congr_left
      intro k _
      simp [vsum1, vsum2, add_assoc, Function.comp]

theorem walkPos_eq (w : List Step) :
    walkPos w = (List.range (w.length + 1)).map fun k => (vsum1 w k, vsum2 w k) := by
  unfold walkPos
  rw [scanl_vec_eq]
  simp

theorem isA_of_counts (w : List Step) (ℓ r : ℕ)
    (h1 : ∀ k ≤ w.length, cntP (fun i => w[i]? = some Step.n1) k ≤
      cntP (fun i => w[i]? = some Step.e1) k + ℓ)
    (h1' : cntP (fun i => w[i]? = some Step.n1) w.length =
      cntP (fun i => w[i]? = some Step.e1) w.length + ℓ)
    (h2 : ∀ k ≤ w.length, cntP (fun i => w[i]? = some Step.n2) k ≤
      cntP (fun i => w[i]? = some Step.e2) k + r)
    (h2' : cntP (fun i => w[i]? = some Step.n2) w.length =
      cntP (fun i => w[i]? = some Step.e2) w.length + r) : IsA ℓ r w := by
  unfold IsA
  rw [walkPos_eq]
  constructor
  · rw [List.getLastD_eq_getLast?, List.getLast?_map, List.getLast?_range]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Option.map_some, Option.getD_some, Prod.mk.injEq, Nat.add_sub_cancel]
    rw [vsum1_eq, vsum2_eq]
    omega
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
    have hk' : k ≤ w.length := by simpa [Nat.lt_succ_iff] using hk
    rw [vsum1_eq, vsum2_eq]
    have := h1 k hk'
    have := h2 k hk'
    constructor <;> omega


/-! ### The encoding walk of an intrinsic Mullin map -/

section Mullin

variable {D : Type} [DecidableEq D] {m : MData D}

open Recon

theorem enc_pairs (hm : m.IsMullin) :
    PosMatching (fun i => m.encodingWalk[i]? = some Step.e1)
      (fun i => m.encodingWalk[i]? = some Step.n1) (TPair m) ∧
    PosMatching (fun i => m.encodingWalk[i]? = some Step.e2)
      (fun i => m.encodingWalk[i]? = some Step.n2) (NTPair m) :=
  ⟨posMatchingT hm (IsMullin.contour_nodup hm) (fun _ hd => IsMullin.mem_contour_iff hm hd)
    (contour_filter_ba hm) (fun hij hkl hik hkj => IsMullin.tpair_nested hm hij hkl hik hkj)
    (fun hij hit htj => IsMullin.tpair_no_ba hm hij hit htj),
   posMatchingNT hm (IsMullin.contour_nodup hm) (fun _ hd => IsMullin.mem_contour_iff hm hd)
    (contour_filter_ba hm) (contour_filter_half hm)
    (fun hij hkl hik hkj => IsMullin.ntpair_nested hm hij hkl hik hkj)
    (fun hij hit htj => IsMullin.ntpair_no_half hm hij hit htj)⟩

theorem enc_no_unmatched_e1 (hm : m.IsMullin) (hv : m.vidx = m.baSeg.length) {i : ℕ}
    (hi : m.encodingWalk[i]? = some Step.e1) : ∃ j, TPair m i j := by
  have hlen := encodingWalk_length' m
  have hi' : i < m.contour.length := by
    have := (List.getElem?_eq_some_iff.1 hi).1
    omega
  obtain ⟨x, hx⟩ : ∃ x, m.contour[i]? = some x := ⟨_, List.getElem?_eq_getElem hi'⟩
  have ht := tree_of_letter1 hm hx (Or.inl hi)
  have hxb : x ∉ m.baSeg := by
    intro hb
    rw [lab_ba m hx hb] at hi
    have : m.baSeg.idxOf x < m.vidx := by
      rw [hv]; exact List.idxOf_lt_length_iff.2 hb
    simp [this] at hi
  obtain ⟨j, -, -, h⟩ := tpair_partner hm (IsMullin.contour_nodup hm)
    (fun _ hd => IsMullin.mem_contour_iff hm hd) (contour_filter_ba hm) hx hxb ht
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact ⟨j, h⟩
  · have := (tpair_labels hm (IsMullin.contour_nodup hm) h).2
    rw [hi] at this
    simp at this

theorem enc_no_unmatched_e2 (hm : m.IsMullin) (he : m.ebar = none) {i : ℕ}
    (hi : m.encodingWalk[i]? = some Step.e2) : ∃ j, NTPair m i j := by
  have hlen := encodingWalk_length' m
  have hi' : i < m.contour.length := by
    have := (List.getElem?_eq_some_iff.1 hi).1
    omega
  obtain ⟨x, hx⟩ : ∃ x, m.contour[i]? = some x := ⟨_, List.getElem?_eq_getElem hi'⟩
  have ht := tree_false_of_letter2 hm hx (Or.inl hi)
  have hxb : x ∉ m.baSeg := fun h => by
    have := mu_baT m hm x h
    rw [ht] at this; exact absurd this (by simp)
  have hne : m.alp x ≠ x := by
    intro ha
    rw [lab_half_none m hx hxb ht ha he] at hi
    simp at hi
  obtain ⟨j, -, -, h⟩ := ntpair_partner hm (IsMullin.contour_nodup hm)
    (fun _ hd => IsMullin.mem_contour_iff hm hd) (contour_filter_ba hm) hx ht hne
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact ⟨j, h⟩
  · have := (ntpair_labels hm (IsMullin.contour_nodup hm) h).2
    rw [hi] at this
    simp at this

theorem enc_ucl1 (hm : m.IsMullin) (hv : m.vidx = m.baSeg.length) {j : ℕ} {x : D}
    (hx : m.contour[j]? = some x) :
    Ucl (fun i => m.encodingWalk[i]? = some Step.n1) (TPair m) j ↔ x ∈ m.baSeg := by
  have hnd := IsMullin.contour_nodup hm
  constructor
  · rintro ⟨hn, hun⟩
    by_contra hb
    have ht := tree_of_letter1 hm hx (Or.inr hn)
    obtain ⟨j', -, -, h⟩ := tpair_partner hm hnd (fun _ hd => IsMullin.mem_contour_iff hm hd)
      (contour_filter_ba hm) hx hb ht
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · have := (tpair_labels hm hnd h).1
      rw [hn] at this
      simp at this
    · exact hun ⟨j', h⟩
  · intro hb
    refine ⟨?_, ?_⟩
    · change m.encodingWalk[j]? = some Step.n1
      rw [lab_ba m hx hb]
      have : m.baSeg.idxOf x < m.vidx := by
        rw [hv]; exact List.idxOf_lt_length_iff.2 hb
      simp [this]
    · rintro ⟨i, -, x', -, hj, -, -, hab⟩
      rw [hx] at hj
      exact hab (Option.some.inj hj ▸ hb)

theorem enc_ucl2 (hm : m.IsMullin) (he : m.ebar = none) {j : ℕ} {x : D}
    (hx : m.contour[j]? = some x) :
    Ucl (fun i => m.encodingWalk[i]? = some Step.n2) (NTPair m) j ↔ m.alp x = x := by
  have hnd := IsMullin.contour_nodup hm
  have hxd := contour_sub_dom m hm hx
  constructor
  · rintro ⟨hn, hun⟩
    by_contra hne
    have ht := tree_false_of_letter2 hm hx (Or.inr hn)
    obtain ⟨j', -, -, h⟩ := ntpair_partner hm hnd (fun _ hd => IsMullin.mem_contour_iff hm hd)
      (contour_filter_ba hm) hx ht hne
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · have := (ntpair_labels hm hnd h).1
      rw [hn] at this
      simp at this
    · exact hun ⟨j', h⟩
  · intro ha
    have ht : m.tree x = false := by
      by_contra hne
      have ht : m.tree x = true := by simpa using hne
      exact (mu_tree m hm hxd ht).2 ha
    have hxb : x ∉ m.baSeg := fun h => by
      have := mu_baT m hm x h
      rw [ht] at this; exact absurd this (by simp)
    refine ⟨lab_half_none m hx hxb ht ha he, ?_⟩
    rintro ⟨i, -, x', hx', hj, -, hne⟩
    rw [hx] at hj
    have e := Option.some.inj hj
    apply hne
    have haa := (mu_closure m hm (contour_sub_dom m hm hx')).2.2.2.1
    have h3 := ha
    rw [e, haa] at h3
    exact h3.symm

theorem ucl1_count (hm : m.IsMullin) (hv : m.vidx = m.baSeg.length) :
    cntP (Ucl (fun i => m.encodingWalk[i]? = some Step.n1) (TPair m)) m.encodingWalk.length =
      m.baSeg.length := by
  have hlen := encodingWalk_length' m
  rw [hlen]
  have := cntP_eq_length_filter m.contour (IsMullin.contour_nodup hm)
    (fun x => decide (x ∈ m.baSeg))
    (Ucl (fun i => m.encodingWalk[i]? = some Step.n1) (TPair m)) (fun j hj => by
      have hx : m.contour[j]? = some m.contour[j] := List.getElem?_eq_getElem hj
      rw [enc_ucl1 hm hv hx]; simp)
  rw [this, contour_filter_ba hm]

theorem ucl2_count (hm : m.IsMullin) (he : m.ebar = none) :
    cntP (Ucl (fun i => m.encodingWalk[i]? = some Step.n2) (NTPair m)) m.encodingWalk.length =
      m.halves.length := by
  have hlen := encodingWalk_length' m
  rw [hlen]
  have := cntP_eq_length_filter m.contour (IsMullin.contour_nodup hm)
    (fun x => decide (m.alp x = x))
    (Ucl (fun i => m.encodingWalk[i]? = some Step.n2) (NTPair m)) (fun j hj => by
      have hx : m.contour[j]? = some m.contour[j] := List.getElem?_eq_getElem hj
      rw [enc_ucl2 hm he hx]; simp)
  rw [this, contour_filter_half hm, List.length_reverse]

/-- **Boundary counts of an encoding walk.**  The encoding walk of an intrinsic Mullin map with
marked vertex at the end of `ba` and no marked half edge ends at its simultaneous running minimum
`(-|ba|, -#halves)`. -/
theorem isA_encodingWalk (hm : m.IsMullin) (hv : m.vidx = m.baSeg.length) (he : m.ebar = none) :
    IsA m.baSeg.length m.halves.length m.encodingWalk := by
  obtain ⟨P1, P2⟩ := enc_pairs hm
  have hlen := encodingWalk_length' m
  have hn1 : ∀ i j, TPair m i j → j < m.encodingWalk.length := by
    rintro i j ⟨-, x, -, hj, -⟩
    have := (List.getElem?_eq_some_iff.1 hj).1
    omega
  have hn2 : ∀ i j, NTPair m i j → j < m.encodingWalk.length := by
    rintro i j ⟨-, x, -, hj, -⟩
    have := (List.getElem?_eq_some_iff.1 hj).1
    omega
  have c1 := ucl1_count hm hv
  have c2 := ucl2_count hm he
  have no1 : ∀ i, m.encodingWalk[i]? = some Step.e1 → ∃ j, TPair m i j :=
    fun i hi => enc_no_unmatched_e1 hm hv hi
  have no2 : ∀ i, m.encodingWalk[i]? = some Step.e2 → ∃ j, NTPair m i j :=
    fun i hi => enc_no_unmatched_e2 hm he hi
  refine isA_of_counts _ _ _ (fun k hk => ?_) ?_ (fun k hk => ?_) ?_
  · have := cntP_C_le P1 k
    have := cntP_mono (Ucl (fun i => m.encodingWalk[i]? = some Step.n1) (TPair m)) hk
    omega
  · have := cntP_C_eq P1 no1 hn1
    omega
  · have := cntP_C_le P2 k
    have := cntP_mono (Ucl (fun i => m.encodingWalk[i]? = some Step.n2) (NTPair m)) hk
    omega
  · have := cntP_C_eq P2 no2 hn2
    omega

end Mullin

end DirectedUST.Mullin
