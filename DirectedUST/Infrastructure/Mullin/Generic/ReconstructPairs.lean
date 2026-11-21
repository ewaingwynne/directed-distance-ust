module

public import DirectedUST.Frozen.MullinMap.MData_IsMullin
public import DirectedUST.Frozen.MullinMap.MData_Iso
public import DirectedUST.Frozen.MullinMap.MData_encodingWalk
public import DirectedUST.Infrastructure.Mullin.Generic.WordMatching

/-!
# Pairs of the contour of a Mullin map (infrastructure of the abstract reconstruction)

The darts of the contour `m.contour` are visited once each (`m.contour.Nodup`); a tree edge
outside `ba` is visited twice (`TPair`), a non-tree edge is crossed twice (`NTPair`), and the
remaining positions (half edges, darts of `ba`) are `Unmatched`.  This file contains the
definitions `NTPair`, `TPair`, `Unmatched` and the structural lemmas used by
`ReconstructAbstract`: the labels of `encodingWalk` at each kind of position, the partner of a
position, the fact that `TPair`/`NTPair` are `PosMatching`s of the word coordinates (under the
four non-crossing hypotheses, which are *not* proved here), and that equal encoding walks force
equal local data.  All statements about the contour take the coverage and order facts of the
contour as explicit hypotheses.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

namespace Recon

theorem scanl_idx {α β : Type*} (f : α → α) (l : List β) (x : α) (i : ℕ) :
    (l.scanl (fun y _ => f y) x)[i]? = if i ≤ l.length then some (f^[i] x) else none := by
  induction l generalizing x i with
  | nil => cases i <;> simp
  | cons b l ih =>
    cases i with
    | zero => simp
    | succ i => simp [List.scanl_cons, ih, Function.iterate_succ_apply]

theorem iterList_idx {α : Type*} (f : α → α) (n : ℕ) (x : α) (i : ℕ) :
    (iterList f n x)[i]? = if i < n then some (f^[i] x) else none := by
  unfold iterList
  rw [List.getElem?_take, scanl_idx]
  simp only [List.length_range]
  by_cases h : i < n
  · simp [h, Nat.le_of_lt h]
  · simp [h]

theorem iterList_step {α : Type*} (f : α → α) (n : ℕ) (x : α) {i : ℕ} (hi : i + 1 < n) :
    (iterList f n x)[i+1]? = ((iterList f n x)[i]?).map f := by
  rw [iterList_idx, iterList_idx]
  simp only [hi, show i < n from by omega, ↓reduceIte]
  simp [Function.iterate_succ_apply']

theorem iterList_length {α : Type*} (f : α → α) (n : ℕ) (x : α) : (iterList f n x).length = n := by
  unfold iterList
  simp

variable {D : Type} [DecidableEq D]

/-- the contour as prefix of the iterate list. -/
theorem contour_eq (m : MData D) :
    m.contour = (iterList m.cstep (m.dom.length + 2) (m.sigInv m.c1)).take
      ((((((iterList m.cstep (m.dom.length + 2) (m.sigInv m.c1)).drop 1).take m.dom.length).takeWhile
        fun x => x ≠ m.sigInv m.c2).length) + 1) := rfl

theorem contour_ne_nil (m : MData D) : m.contour ≠ [] := by
  intro h
  have : m.contour.length = 0 := by rw [h]; rfl
  unfold MData.contour at this
  simp [iterList_length] at this

theorem contour_zero (m : MData D) : m.contour[0]? = some (m.sigInv m.c1) := by
  unfold MData.contour
  simp only [List.getElem?_take]
  rw [iterList_idx]
  simp

theorem contour_succ (m : MData D) {i : ℕ} {y : D} (h : m.contour[i+1]? = some y) :
    ∃ x, m.contour[i]? = some x ∧ y = m.cstep x := by
  unfold MData.contour at h ⊢
  simp only [List.getElem?_take] at h ⊢
  set L := (((((iterList m.cstep (m.dom.length + 2) (m.sigInv m.c1)).drop 1).take
      m.dom.length).takeWhile fun x => x ≠ m.sigInv m.c2).length) with hL
  have hLle : L ≤ m.dom.length := by
    rw [hL]
    refine le_trans (List.IsPrefix.length_le (List.takeWhile_prefix _)) ?_
    simp [iterList_length]
  by_cases hi : i + 1 < L + 1
  · simp only [hi, ↓reduceIte] at h
    simp only [show i < L + 1 by omega, ↓reduceIte]
    rw [iterList_idx] at h ⊢
    simp only [show i + 1 < m.dom.length + 2 by omega, show i < m.dom.length + 2 by omega,
      ↓reduceIte] at h ⊢
    simp at h ⊢
    rw [← h, ← Function.iterate_succ_apply, Function.iterate_succ_apply']
  · simp only [hi, ↓reduceIte] at h; simp at h


theorem idxOf_reverse_of_nodup {L : List D} (hL : L.Nodup) {a : D} (ha : a ∈ L) :
    L.reverse.idxOf a = L.length - 1 - L.idxOf a := by
  have hk : L.idxOf a < L.length := List.idxOf_lt_length_iff.mpr ha
  have hrk : L.length - 1 - L.idxOf a < L.reverse.length := by simp; omega
  have h1 : L.reverse[L.length - 1 - L.idxOf a] = a := by
    rw [List.getElem_reverse]
    have : L.length - 1 - (L.length - 1 - L.idxOf a) = L.idxOf a := by omega
    simp only [this]
    exact List.getElem_idxOf hk
  have := List.Nodup.idxOf_getElem (List.nodup_reverse.mpr hL) (L.length - 1 - L.idxOf a) hrk
  rw [h1] at this
  exact this

theorem idxOf_filter_lt {l : List D} (hl : l.Nodup) (p : D → Bool) :
    ∀ {i j : ℕ} {a b : D}, l[i]? = some a → l[j]? = some b → i < j → p a = true → p b = true →
      (l.filter p).idxOf a < (l.filter p).idxOf b := by
  induction l with
  | nil => intro i j a b ha; simp at ha
  | cons x l ih =>
    intro i j a b ha hb hij pa pb
    have hl' := List.nodup_cons.mp hl
    cases j with
    | zero => omega
    | succ j =>
      simp only [List.getElem?_cons_succ] at hb
      have hbx : b ≠ x := fun h => hl'.1 (h ▸ List.mem_of_getElem? hb)
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
        subst ha
        have hpb : (List.filter p (x :: l)) = x :: List.filter p l := List.filter_cons_of_pos pa
        rw [hpb, List.idxOf_cons_self, List.idxOf_cons_ne _ hbx.symm]
        omega
      | succ i =>
        simp only [List.getElem?_cons_succ] at ha
        have hax : a ≠ x := fun h => hl'.1 (h ▸ List.mem_of_getElem? ha)
        have := ih hl'.2 ha hb (by omega) pa pb
        by_cases px : p x = true
        · rw [List.filter_cons_of_pos px, List.idxOf_cons_ne _ hax.symm, List.idxOf_cons_ne _ hbx.symm]
          omega
        · rw [List.filter_cons_of_neg px]; exact this


section Labels

variable (m : MData D)

theorem lab_ba {i : ℕ} {x : D} (hx : m.contour[i]? = some x) (hb : x ∈ m.baSeg) :
    m.encodingWalk[i]? = some (if m.baSeg.idxOf x < m.vidx then Step.n1 else Step.e1) := by
  simp [MData.encodingWalk, List.getElem?_mapIdx, hx, hb]

theorem lab_tree {i : ℕ} {x : D} (hx : m.contour[i]? = some x) (hb : x ∉ m.baSeg)
    (ht : m.tree x = true) :
    m.encodingWalk[i]? = some (if m.alp x ∈ m.contour.take i then Step.n1 else Step.e1) := by
  simp [MData.encodingWalk, List.getElem?_mapIdx, hx, hb, ht]

theorem lab_half_none {i : ℕ} {x : D} (hx : m.contour[i]? = some x) (hb : x ∉ m.baSeg)
    (ht : m.tree x = false) (ha : m.alp x = x) (he : m.ebar = none) :
    m.encodingWalk[i]? = some Step.n2 := by
  simp [MData.encodingWalk, List.getElem?_mapIdx, hx, hb, ht, ha, he]

theorem lab_half_some {i : ℕ} {x e : D} (hx : m.contour[i]? = some x) (hb : x ∉ m.baSeg)
    (ht : m.tree x = false) (ha : m.alp x = x) (he : m.ebar = some e) :
    m.encodingWalk[i]? =
      some (if m.halves.idxOf x ≤ m.halves.idxOf e then Step.e2 else Step.n2) := by
  simp [MData.encodingWalk, List.getElem?_mapIdx, hx, hb, ht, ha, he]

theorem lab_nt {i : ℕ} {x : D} (hx : m.contour[i]? = some x) (hb : x ∉ m.baSeg)
    (ht : m.tree x = false) (ha : m.alp x ≠ x) :
    m.encodingWalk[i]? = some (if m.alp x ∈ m.contour.take i then Step.n2 else Step.e2) := by
  simp [MData.encodingWalk, List.getElem?_mapIdx, hx, hb, ht, ha]

theorem encodingWalk_length' : m.encodingWalk.length = m.contour.length := by
  simp [MData.encodingWalk]

end Labels

/-! ### Pairs of the contour -/

end Recon

/-- positions `i < j` of the first and second crossing of a non-tree edge -/
def NTPair {D : Type} [DecidableEq D] (m : MData D) (i j : ℕ) : Prop :=
  i < j ∧ ∃ x, m.contour[i]? = some x ∧ m.contour[j]? = some (m.alp x) ∧ m.tree x = false ∧
    m.alp x ≠ x

/-- positions `i < j` of the first and second visit of a tree edge outside `ba` -/
def TPair {D : Type} [DecidableEq D] (m : MData D) (i j : ℕ) : Prop :=
  i < j ∧ ∃ x, m.contour[i]? = some x ∧ m.contour[j]? = some (m.alp x) ∧ m.tree x = true ∧
    x ∉ m.baSeg ∧ m.alp x ∉ m.baSeg

/-- a position carrying a half edge or a dart of `ba` ("unmatched") -/
def Unmatched {D : Type} [DecidableEq D] (m : MData D) (t : ℕ) : Prop :=
  ∃ x, m.contour[t]? = some x ∧ (m.alp x = x ∨ x ∈ m.baSeg)

namespace Recon

variable {D : Type} [DecidableEq D]

section Basic

variable (m : MData D)

theorem mu_closure (hm : m.IsMullin) {d : D} (hd : d ∈ m.dom) :
    m.alp d ∈ m.dom ∧ m.sig d ∈ m.dom ∧ m.sigInv d ∈ m.dom ∧
    m.alp (m.alp d) = d ∧ m.sig (m.sigInv d) = d ∧ m.sigInv (m.sig d) = d := by
  obtain ⟨-, hcl, -⟩ := hm
  exact hcl d hd

theorem mu_tree (hm : m.IsMullin) {d : D} (hd : d ∈ m.dom) (ht : m.tree d = true) :
    m.tree (m.alp d) = true ∧ m.alp d ≠ d := by
  obtain ⟨-, -, -, h4, -⟩ := hm
  exact h4 d hd ht

theorem mu_c1 (hm : m.IsMullin) : m.c1 ∈ m.dom := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := hm
  exact h

theorem mu_c2 (hm : m.IsMullin) : m.c2 ∈ m.dom := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := hm
  exact h

theorem mu_c2_orbit (hm : m.IsMullin) : m.c2 ∈ m.orbit m.phi m.c1 := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hm
  exact h

theorem mu_baT (hm : m.IsMullin) : ∀ d ∈ m.baSeg, m.tree d = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := hm
  exact h

theorem mu_vidx (hm : m.IsMullin) : m.vidx ≤ m.baSeg.length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hm
  exact h

theorem mu_half (hm : m.IsMullin) : ∀ d ∈ m.dom, m.alp d = d → d ∈ m.restSeg := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hm
  exact h

theorem mu_ebar (hm : m.IsMullin) : m.ebar = none ∨ ∃ e ∈ m.dom, m.ebar = some e ∧ m.alp e = e := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hm
  exact h

theorem tree_alp (hm : m.IsMullin) {d : D} (hd : d ∈ m.dom) : m.tree (m.alp d) = m.tree d := by
  obtain ⟨h1, -, -, h4, -⟩ := mu_closure m hm hd
  cases ht : m.tree d
  · cases hta : m.tree (m.alp d)
    · rfl
    · have := (mu_tree m hm h1 hta).1
      rw [(mu_closure m hm hd).2.2.2.1] at this
      rw [ht] at this; exact this.symm
  · exact (mu_tree m hm hd ht).1

/-- every state of the contour is a dart. -/
theorem contour_sub_dom (hm : m.IsMullin) : ∀ {i : ℕ} {x : D}, m.contour[i]? = some x → x ∈ m.dom := by
  intro i
  induction i with
  | zero =>
    intro x hx
    rw [contour_zero] at hx
    cases hx
    exact (mu_closure m hm (mu_c1 m hm)).2.2.1
  | succ i ih =>
    intro y hy
    obtain ⟨x, hx, rfl⟩ := contour_succ m hy
    have hxd := ih hx
    unfold MData.cstep
    split_ifs with ht
    · exact (mu_closure m hm (mu_closure m hm hxd).1).2.2.1
    · exact (mu_closure m hm hxd).2.2.1

theorem mem_contour_sub_dom (hm : m.IsMullin) {x : D} (hx : x ∈ m.contour) : x ∈ m.dom := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  exact contour_sub_dom m hm hi

variable {m}

theorem ba_sub_contour (hba : m.contour.filter (fun x => decide (x ∈ m.baSeg)) = m.baSeg) :
    ∀ b ∈ m.baSeg, b ∈ m.contour := by
  intro b hb
  rw [← hba] at hb
  exact (List.mem_filter.mp hb).1

theorem ba_nodup (hnd : m.contour.Nodup)
    (hba : m.contour.filter (fun x => decide (x ∈ m.baSeg)) = m.baSeg) : m.baSeg.Nodup := by
  rw [← hba]; exact hnd.filter _

/-- the reverse of a boundary dart is not in the contour. -/
theorem alp_ba_not_mem (hm : m.IsMullin)
    (hmem : ∀ d ∈ m.dom, d ∈ m.contour ↔ d ∉ m.baSeg.map m.alp)
    (hba : m.contour.filter (fun x => decide (x ∈ m.baSeg)) = m.baSeg) {b : D} (hb : b ∈ m.baSeg) :
    m.alp b ∉ m.contour := by
  have hbd := mem_contour_sub_dom m hm (ba_sub_contour hba b hb)
  intro h
  exact (hmem _ (mu_closure m hm hbd).1).mp h (List.mem_map.mpr ⟨b, hb, rfl⟩)

/-- the reverse of a non-boundary contour dart is a non-boundary contour dart. -/
theorem alp_mem_contour (hm : m.IsMullin)
    (hmem : ∀ d ∈ m.dom, d ∈ m.contour ↔ d ∉ m.baSeg.map m.alp)
    (hba : m.contour.filter (fun x => decide (x ∈ m.baSeg)) = m.baSeg) {x : D}
    (hx : x ∈ m.contour) (hxb : x ∉ m.baSeg) : m.alp x ∈ m.contour ∧ m.alp x ∉ m.baSeg := by
  have hxd := mem_contour_sub_dom m hm hx
  obtain ⟨had, -, -, haa, -⟩ := mu_closure m hm hxd
  constructor
  · rw [hmem _ had]
    rintro hmap
    obtain ⟨b, hb, hbx⟩ := List.mem_map.mp hmap
    have hbd := mem_contour_sub_dom m hm (ba_sub_contour hba b hb)
    have : b = x := by
      have h1 := (mu_closure m hm hbd).2.2.2.1
      rw [hbx, haa] at h1
      exact h1.symm
    exact hxb (this ▸ hb)
  · intro hab
    exact alp_ba_not_mem hm hmem hba hab (by rw [haa]; exact hx)

end Basic


section Pairs

variable {m : MData D}

theorem getElem?_lt {l : List D} {i : ℕ} {x : D} (h : l[i]? = some x) : i < l.length :=
  (List.getElem?_eq_some_iff.mp h).1

theorem pos_inj (hnd : m.contour.Nodup) {i j : ℕ} {x : D} (hi : m.contour[i]? = some x)
    (hj : m.contour[j]? = some x) : i = j :=
  (List.Nodup.getElem?_inj (getElem?_lt hi) hnd).mp (by rw [hi, hj])

/-- partner of a tree dart outside `ba`. -/
theorem tpair_partner (hm : m.IsMullin) (hnd : m.contour.Nodup)
    (hmem : ∀ d ∈ m.dom, d ∈ m.contour ↔ d ∉ m.baSeg.map m.alp)
    (hba : m.contour.filter (fun x => decide (x ∈ m.baSeg)) = m.baSeg) {i : ℕ} {x : D}
    (hx : m.contour[i]? = some x) (hxb : x ∉ m.baSeg) (ht : m.tree x = true) :
    ∃ j, m.contour[j]? = some (m.alp x) ∧ j ≠ i ∧
      ((i < j ∧ TPair m i j) ∨ (j < i ∧ TPair m j i)) := by
  have hxc : x ∈ m.contour := List.mem_iff_getElem?.mpr ⟨i, hx⟩
  obtain ⟨hac, hab⟩ := alp_mem_contour hm hmem hba hxc hxb
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hac
  have hxd := mem_contour_sub_dom m hm hxc
  have haa := (mu_closure m hm hxd).2.2.2.1
  have hne : m.alp x ≠ x := (mu_tree m hm hxd ht).2
  have hji : j ≠ i := by
    rintro rfl
    rw [hx] at hj
    exact hne (Option.some.inj hj).symm
  refine ⟨j, hj, hji, ?_⟩
  rcases Nat.lt_or_gt_of_ne hji with h | h
  · right
    refine ⟨h, h, m.alp x, hj, ?_, (mu_tree m hm hxd ht).1, hab, ?_⟩
    · rw [haa]; exact hx
    · rw [haa]; exact hxb
  · left
    exact ⟨h, h, x, hx, hj, ht, hxb, hab⟩

theorem ntpair_partner (hm : m.IsMullin) (hnd : m.contour.Nodup)
    (hmem : ∀ d ∈ m.dom, d ∈ m.contour ↔ d ∉ m.baSeg.map m.alp)
    (hba : m.contour.filter (fun x => decide (x ∈ m.baSeg)) = m.baSeg) {i : ℕ} {x : D}
    (hx : m.contour[i]? = some x) (ht : m.tree x = false) (hne : m.alp x ≠ x) :
    ∃ j, m.contour[j]? = some (m.alp x) ∧ j ≠ i ∧
      ((i < j ∧ NTPair m i j) ∨ (j < i ∧ NTPair m j i)) := by
  have hxc : x ∈ m.contour := List.mem_iff_getElem?.mpr ⟨i, hx⟩
  have hxb : x ∉ m.baSeg := fun h => by
    have := mu_baT m hm x h
    rw [ht] at this; exact absurd this (by simp)
  obtain ⟨hac, hab⟩ := alp_mem_contour hm hmem hba hxc hxb
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hac
  have hxd := mem_contour_sub_dom m hm hxc
  have haa := (mu_closure m hm hxd).2.2.2.1
  have hji : j ≠ i := by
    rintro rfl
    rw [hx] at hj
    exact hne (Option.some.inj hj).symm
  have hta : m.tree (m.alp x) = false := by
    rw [tree_alp m hm hxd]; exact ht
  refine ⟨j, hj, hji, ?_⟩
  rcases Nat.lt_or_gt_of_ne hji with h | h
  · right
    refine ⟨h, h, m.alp x, hj, ?_, hta, ?_⟩
    · rw [haa]; exact hx
    · rw [haa]; exact hne.symm
  · left
    exact ⟨h, h, x, hx, hj, ht, hne⟩

theorem tpair_labels (hm : m.IsMullin) (hnd : m.contour.Nodup) {i j : ℕ} (h : TPair m i j) :
    m.encodingWalk[i]? = some Step.e1 ∧ m.encodingWalk[j]? = some Step.n1 := by
  obtain ⟨hij, x, hx, hj, ht, hxb, hab⟩ := h
  constructor
  · rw [lab_tree m hx hxb ht]
    have : m.alp x ∉ m.contour.take i := by
      intro hmem
      obtain ⟨k, hk, hkx⟩ := List.mem_take_iff_getElem.mp hmem
      have hk' : m.contour[k]? = some (m.alp x) := List.getElem?_eq_some_iff.mpr ⟨(lt_min_iff.mp hk).2, hkx⟩
      have := pos_inj hnd hk' hj
      have : k < i := (lt_min_iff.mp hk).1
      omega
    simp [this]
  · have haa := (mu_closure m hm (contour_sub_dom m hm hx)).2.2.2.1
    rw [lab_tree m hj hab ((tree_alp m hm (contour_sub_dom m hm hx)).trans ht)]
    have : m.alp (m.alp x) ∈ m.contour.take j := by
      rw [haa]
      obtain ⟨hi', hxi⟩ := List.getElem?_eq_some_iff.mp hx
      exact List.mem_take_iff_getElem.mpr ⟨i, lt_min hij hi', hxi⟩
    simp [this]

theorem ntpair_labels (hm : m.IsMullin) (hnd : m.contour.Nodup) {i j : ℕ} (h : NTPair m i j) :
    m.encodingWalk[i]? = some Step.e2 ∧ m.encodingWalk[j]? = some Step.n2 := by
  obtain ⟨hij, x, hx, hj, ht, hne⟩ := h
  have hxd := contour_sub_dom m hm hx
  have hxb : x ∉ m.baSeg := fun h => by
    have := mu_baT m hm x h
    rw [ht] at this; exact absurd this (by simp)
  constructor
  · rw [lab_nt m hx hxb ht hne]
    have : m.alp x ∉ m.contour.take i := by
      intro hmem
      obtain ⟨k, hk, hkx⟩ := List.mem_take_iff_getElem.mp hmem
      have hk' : m.contour[k]? = some (m.alp x) := List.getElem?_eq_some_iff.mpr ⟨(lt_min_iff.mp hk).2, hkx⟩
      have := pos_inj hnd hk' hj
      have : k < i := (lt_min_iff.mp hk).1
      omega
    simp [this]
  · have haa := (mu_closure m hm hxd).2.2.2.1
    have hta : m.tree (m.alp x) = false := (tree_alp m hm hxd).trans ht
    have hab : m.alp x ∉ m.baSeg := fun h => by
      have := mu_baT m hm _ h
      rw [hta] at this; exact absurd this (by simp)
    rw [lab_nt m hj hab hta (by rw [haa]; exact hne.symm)]
    have : m.alp (m.alp x) ∈ m.contour.take j := by
      rw [haa]
      obtain ⟨hi', hxi⟩ := List.getElem?_eq_some_iff.mp hx
      exact List.mem_take_iff_getElem.mpr ⟨i, lt_min hij hi', hxi⟩
    simp [this]

end Pairs


section Letters

variable {m : MData D}

theorem letter_of_tree (hm : m.IsMullin) {i : ℕ} {x : D} (hx : m.contour[i]? = some x)
    (ht : m.tree x = true) : m.encodingWalk[i]? = some Step.e1 ∨ m.encodingWalk[i]? = some Step.n1 := by
  by_cases hb : x ∈ m.baSeg
  · rw [lab_ba m hx hb]
    split_ifs <;> simp
  · rw [lab_tree m hx hb ht]
    split_ifs <;> simp

theorem letter_of_nontree (hm : m.IsMullin) {i : ℕ} {x : D} (hx : m.contour[i]? = some x)
    (ht : m.tree x = false) : m.encodingWalk[i]? = some Step.e2 ∨ m.encodingWalk[i]? = some Step.n2 := by
  have hb : x ∉ m.baSeg := fun h => by
    have := mu_baT m hm x h
    rw [ht] at this; exact absurd this (by simp)
  by_cases ha : m.alp x = x
  · rcases mu_ebar m hm with he | ⟨e, -, he, -⟩
    · rw [lab_half_none m hx hb ht ha he]; simp
    · rw [lab_half_some m hx hb ht ha he]
      split_ifs <;> simp
  · rw [lab_nt m hx hb ht ha]
    split_ifs <;> simp

theorem tree_of_letter1 (hm : m.IsMullin) {i : ℕ} {x : D} (hx : m.contour[i]? = some x)
    (h : m.encodingWalk[i]? = some Step.e1 ∨ m.encodingWalk[i]? = some Step.n1) : m.tree x = true := by
  by_contra hne
  have ht : m.tree x = false := by simpa using hne
  rcases letter_of_nontree hm hx ht with h' | h' <;> rcases h with h | h <;>
    rw [h] at h' <;> simp at h'

theorem tree_false_of_letter2 (hm : m.IsMullin) {i : ℕ} {x : D} (hx : m.contour[i]? = some x)
    (h : m.encodingWalk[i]? = some Step.e2 ∨ m.encodingWalk[i]? = some Step.n2) : m.tree x = false := by
  by_contra hne
  have ht : m.tree x = true := by simpa using hne
  rcases letter_of_tree hm hx ht with h' | h' <;> rcases h with h | h <;>
    rw [h] at h' <;> simp at h'

end Letters


section Matchings

variable {m : MData D}

theorem ba_idx_lt (hnd : m.contour.Nodup)
    (hba : m.contour.filter (fun x => decide (x ∈ m.baSeg)) = m.baSeg) {s t : ℕ} {x y : D}
    (hs : m.contour[s]? = some x) (ht : m.contour[t]? = some y) (hst : s < t) (hx : x ∈ m.baSeg)
    (hy : y ∈ m.baSeg) : m.baSeg.idxOf x < m.baSeg.idxOf y := by
  have := idxOf_filter_lt hnd (fun x => decide (x ∈ m.baSeg)) hs ht hst (by simp [hx]) (by simp [hy])
  rwa [hba] at this

theorem half_idx_lt (hnd : m.contour.Nodup)
    (hhal : m.contour.filter (fun x => decide (m.alp x = x)) = m.halves.reverse) {s t : ℕ} {x y : D}
    (hs : m.contour[s]? = some x) (ht : m.contour[t]? = some y) (hst : s < t) (hx : m.alp x = x)
    (hy : m.alp y = y) : m.halves.idxOf y < m.halves.idxOf x := by
  have h1 := idxOf_filter_lt hnd (fun x => decide (m.alp x = x)) hs ht hst (by simp [hx]) (by simp [hy])
  set F := m.contour.filter (fun x => decide (m.alp x = x)) with hF
  have hFn : F.Nodup := hnd.filter _
  have hH : m.halves = F.reverse := by rw [hhal, List.reverse_reverse]
  have hxF : x ∈ F := List.mem_filter.mpr ⟨List.mem_iff_getElem?.mpr ⟨s, hs⟩, by simp [hx]⟩
  have hyF : y ∈ F := List.mem_filter.mpr ⟨List.mem_iff_getElem?.mpr ⟨t, ht⟩, by simp [hy]⟩
  rw [hH, idxOf_reverse_of_nodup hFn hxF, idxOf_reverse_of_nodup hFn hyF]
  have := List.idxOf_lt_length_iff.mpr hyF
  omega

theorem posMatching_t (hm : m.IsMullin) (hnd : m.contour.Nodup)
    (hmem : ∀ d ∈ m.dom, d ∈ m.contour ↔ d ∉ m.baSeg.map m.alp)
    (hba : m.contour.filter (fun x => decide (x ∈ m.baSeg)) = m.baSeg)
    (hnest : ∀ {i j k l : ℕ}, TPair m i j → TPair m k l → i < k → k < j → l < j)
    (hnu : ∀ {i j t : ℕ}, TPair m i j → i < t → t < j → ¬ Unmatched m t) :
    PosMatching (fun i => m.encodingWalk[i]? = some Step.e1)
      (fun i => m.encodingWalk[i]? = some Step.n1) (TPair m) where
  lt := fun h => h.1
  opener := fun h => (tpair_labels hm hnd h).1
  closer := fun h => (tpair_labels hm hnd h).2
  right_unique := by
    intro i j j' h h'
    obtain ⟨-, x, hx, hj, -⟩ := h
    obtain ⟨-, x', hx', hj', -⟩ := h'
    rw [hx] at hx'
    obtain rfl := Option.some.inj hx'
    exact pos_inj hnd hj hj'
  left_unique := by
    intro i i' j h h'
    obtain ⟨-, x, hx, hj, -⟩ := h
    obtain ⟨-, x', hx', hj', -⟩ := h'
    rw [hj] at hj'
    have e := Option.some.inj hj'
    have := congrArg m.alp e
    rw [(mu_closure m hm (contour_sub_dom m hm hx)).2.2.2.1,
      (mu_closure m hm (contour_sub_dom m hm hx')).2.2.2.1] at this
    subst this
    exact pos_inj hnd hx hx'
  nested := hnest
  cover := by
    intro i j t hij hit htj hOC
    have htn : t < m.contour.length := by
      obtain ⟨-, x0, -, hj, -⟩ := hij
      have := getElem?_lt hj
      omega
    obtain ⟨x, hx⟩ : ∃ x, m.contour[t]? = some x := ⟨_, List.getElem?_eq_getElem htn⟩
    have hnu' := hnu hij hit htj
    have hun : ¬ (m.alp x = x ∨ x ∈ m.baSeg) := fun h => hnu' ⟨x, hx, h⟩
    replace hun := not_or.mp hun
    have htree : m.tree x = true := tree_of_letter1 hm hx (by
      rcases hOC with h | h
      · exact Or.inl h
      · exact Or.inr h)
    obtain ⟨j', hj', hne, h⟩ := tpair_partner hm hnd hmem hba hx (hun.2) htree
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inr ⟨j', h⟩
    · exact Or.inl ⟨j', h⟩
  order := by
    intro s t hst hOs hns hCt hnt
    have hwl := encodingWalk_length' m
    have hsn : s < m.contour.length := by
      by_contra hcon
      rw [List.getElem?_eq_none (by omega)] at hOs
      simp at hOs
    have htn : t < m.contour.length := by
      by_contra hcon
      rw [List.getElem?_eq_none (by omega)] at hCt
      simp at hCt
    obtain ⟨x, hx⟩ : ∃ x, m.contour[s]? = some x := ⟨_, List.getElem?_eq_getElem hsn⟩
    obtain ⟨y, hy⟩ : ∃ y, m.contour[t]? = some y := ⟨_, List.getElem?_eq_getElem htn⟩
    have htx := tree_of_letter1 hm hx (Or.inl hOs)
    have hty := tree_of_letter1 hm hy (Or.inr hCt)
    have hxb : x ∈ m.baSeg := by
      by_contra hxb
      obtain ⟨j', hj', hne, h⟩ := tpair_partner hm hnd hmem hba hx hxb htx
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · exact hns ⟨j', h⟩
      · have := (tpair_labels hm hnd h).2
        rw [hOs] at this
        simp at this
    have hyb : y ∈ m.baSeg := by
      by_contra hyb
      obtain ⟨j', hj', hne, h⟩ := tpair_partner hm hnd hmem hba hy hyb hty
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · have := (tpair_labels hm hnd h).1
        rw [hCt] at this
        simp at this
      · exact hnt ⟨j', h⟩
    have hlt := ba_idx_lt hnd hba hx hy hst hxb hyb
    rw [lab_ba m hx hxb] at hOs
    rw [lab_ba m hy hyb] at hCt
    have hvx := mu_vidx m hm
    by_cases h1 : m.baSeg.idxOf x < m.vidx
    · simp [h1] at hOs
    · by_cases h2 : m.baSeg.idxOf y < m.vidx
      · omega
      · simp [h2] at hCt


theorem posMatching_nt (hm : m.IsMullin) (hnd : m.contour.Nodup)
    (hmem : ∀ d ∈ m.dom, d ∈ m.contour ↔ d ∉ m.baSeg.map m.alp)
    (hba : m.contour.filter (fun x => decide (x ∈ m.baSeg)) = m.baSeg)
    (hhal : m.contour.filter (fun x => decide (m.alp x = x)) = m.halves.reverse)
    (hnest : ∀ {i j k l : ℕ}, NTPair m i j → NTPair m k l → i < k → k < j → l < j)
    (hnu : ∀ {i j t : ℕ}, NTPair m i j → i < t → t < j → ¬ Unmatched m t) :
    PosMatching (fun i => m.encodingWalk[i]? = some Step.e2)
      (fun i => m.encodingWalk[i]? = some Step.n2) (NTPair m) where
  lt := fun h => h.1
  opener := fun h => (ntpair_labels hm hnd h).1
  closer := fun h => (ntpair_labels hm hnd h).2
  right_unique := by
    intro i j j' h h'
    obtain ⟨-, x, hx, hj, -⟩ := h
    obtain ⟨-, x', hx', hj', -⟩ := h'
    rw [hx] at hx'
    obtain rfl := Option.some.inj hx'
    exact pos_inj hnd hj hj'
  left_unique := by
    intro i i' j h h'
    obtain ⟨-, x, hx, hj, -⟩ := h
    obtain ⟨-, x', hx', hj', -⟩ := h'
    rw [hj] at hj'
    have e := Option.some.inj hj'
    have := congrArg m.alp e
    rw [(mu_closure m hm (contour_sub_dom m hm hx)).2.2.2.1,
      (mu_closure m hm (contour_sub_dom m hm hx')).2.2.2.1] at this
    subst this
    exact pos_inj hnd hx hx'
  nested := hnest
  cover := by
    intro i j t hij hit htj hOC
    have htn : t < m.contour.length := by
      obtain ⟨-, x0, -, hj, -⟩ := hij
      have := getElem?_lt hj
      omega
    obtain ⟨x, hx⟩ : ∃ x, m.contour[t]? = some x := ⟨_, List.getElem?_eq_getElem htn⟩
    have hnu' := hnu hij hit htj
    have hun : ¬ (m.alp x = x ∨ x ∈ m.baSeg) := fun h => hnu' ⟨x, hx, h⟩
    replace hun := not_or.mp hun
    have htree : m.tree x = false := tree_false_of_letter2 hm hx (by
      rcases hOC with h | h
      · exact Or.inl h
      · exact Or.inr h)
    obtain ⟨j', hj', hne, h⟩ := ntpair_partner hm hnd hmem hba hx htree hun.1
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inr ⟨j', h⟩
    · exact Or.inl ⟨j', h⟩
  order := by
    intro s t hst hOs hns hCt hnt
    have hwl := encodingWalk_length' m
    have hsn : s < m.contour.length := by
      by_contra hcon
      rw [List.getElem?_eq_none (by omega)] at hOs
      simp at hOs
    have htn : t < m.contour.length := by
      by_contra hcon
      rw [List.getElem?_eq_none (by omega)] at hCt
      simp at hCt
    obtain ⟨x, hx⟩ : ∃ x, m.contour[s]? = some x := ⟨_, List.getElem?_eq_getElem hsn⟩
    obtain ⟨y, hy⟩ : ∃ y, m.contour[t]? = some y := ⟨_, List.getElem?_eq_getElem htn⟩
    have htx := tree_false_of_letter2 hm hx (Or.inl hOs)
    have hty := tree_false_of_letter2 hm hy (Or.inr hCt)
    have hxb : x ∉ m.baSeg := fun h => by
      have := mu_baT m hm x h
      rw [htx] at this; exact absurd this (by simp)
    have hyb : y ∉ m.baSeg := fun h => by
      have := mu_baT m hm y h
      rw [hty] at this; exact absurd this (by simp)
    have hax : m.alp x = x := by
      by_contra hne
      obtain ⟨j', hj', -, h⟩ := ntpair_partner hm hnd hmem hba hx htx hne
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · exact hns ⟨j', h⟩
      · have := (ntpair_labels hm hnd h).2
        rw [hOs] at this
        simp at this
    have hay : m.alp y = y := by
      by_contra hne
      obtain ⟨j', hj', -, h⟩ := ntpair_partner hm hnd hmem hba hy hty hne
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · have := (ntpair_labels hm hnd h).1
        rw [hCt] at this
        simp at this
      · exact hnt ⟨j', h⟩
    have hlt := half_idx_lt hnd hhal hx hy hst hax hay
    rcases mu_ebar m hm with he | ⟨e, -, he, -⟩
    · rw [lab_half_none m hx hxb htx hax he] at hOs
      simp at hOs
    · rw [lab_half_some m hx hxb htx hax he] at hOs
      rw [lab_half_some m hy hyb hty hay he] at hCt
      by_cases h1 : m.halves.idxOf x ≤ m.halves.idxOf e
      · by_cases h2 : m.halves.idxOf y ≤ m.halves.idxOf e
        · simp [h2] at hCt
        · omega
      · simp [h1] at hOs

end Matchings

section Transfer

variable {D' : Type} [DecidableEq D'] {m : MData D} {m' : MData D'}

/-- With equal encoding walks, the pair relations of the two contours agree. -/
theorem rel_eq (hw : m.encodingWalk = m'.encodingWalk)
    (hPt : PosMatching (fun i => m.encodingWalk[i]? = some Step.e1)
      (fun i => m.encodingWalk[i]? = some Step.n1) (TPair m))
    (hPt' : PosMatching (fun i => m'.encodingWalk[i]? = some Step.e1)
      (fun i => m'.encodingWalk[i]? = some Step.n1) (TPair m'))
    (hPn : PosMatching (fun i => m.encodingWalk[i]? = some Step.e2)
      (fun i => m.encodingWalk[i]? = some Step.n2) (NTPair m))
    (hPn' : PosMatching (fun i => m'.encodingWalk[i]? = some Step.e2)
      (fun i => m'.encodingWalk[i]? = some Step.n2) (NTPair m')) :
    (∀ i j, TPair m i j ↔ TPair m' i j) ∧ (∀ i j, NTPair m i j ↔ NTPair m' i j) := by
  rw [← hw] at hPt' hPn'
  constructor
  · exact PosMatching.unique (fun i h1 h2 => by rw [h1] at h2; simp at h2) hPt hPt'
  · exact PosMatching.unique (fun i h1 h2 => by rw [h1] at h2; simp at h2) hPn hPn'

end Transfer

section Characterize

variable {m : MData D}

/-- boundary darts are exactly the unmatched tree darts. -/
theorem mem_ba_iff (hm : m.IsMullin) (hnd : m.contour.Nodup)
    (hmem : ∀ d ∈ m.dom, d ∈ m.contour ↔ d ∉ m.baSeg.map m.alp)
    (hba : m.contour.filter (fun x => decide (x ∈ m.baSeg)) = m.baSeg) {i : ℕ} {x : D}
    (hx : m.contour[i]? = some x) :
    x ∈ m.baSeg ↔ (m.tree x = true ∧ (∀ j, ¬ TPair m i j) ∧ (∀ j, ¬ TPair m j i)) := by
  constructor
  · intro hb
    refine ⟨mu_baT m hm x hb, ?_, ?_⟩
    · rintro j ⟨-, x', hx', -, -, hxb, -⟩
      rw [hx] at hx'
      obtain rfl := Option.some.inj hx'
      exact hxb hb
    · rintro j ⟨-, x', hx', hj', -, -, hab⟩
      rw [hx] at hj'
      obtain rfl := Option.some.inj hj'
      exact hab hb
  · rintro ⟨ht, h1, h2⟩
    by_contra hb
    obtain ⟨j, -, -, h⟩ := tpair_partner hm hnd hmem hba hx hb ht
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · exact h1 j h
    · exact h2 j h

/-- half edges are exactly the unmatched non-tree darts. -/
theorem half_iff (hm : m.IsMullin) (hnd : m.contour.Nodup)
    (hmem : ∀ d ∈ m.dom, d ∈ m.contour ↔ d ∉ m.baSeg.map m.alp)
    (hba : m.contour.filter (fun x => decide (x ∈ m.baSeg)) = m.baSeg) {i : ℕ} {x : D}
    (hx : m.contour[i]? = some x) :
    m.alp x = x ↔ (m.tree x = false ∧ (∀ j, ¬ NTPair m i j) ∧ (∀ j, ¬ NTPair m j i)) := by
  have hxd := contour_sub_dom m hm hx
  constructor
  · intro ha
    refine ⟨?_, ?_, ?_⟩
    · by_contra hne
      have ht : m.tree x = true := by simpa using hne
      exact (mu_tree m hm hxd ht).2 ha
    · rintro j ⟨-, x', hx', -, -, hne⟩
      rw [hx] at hx'
      obtain rfl := Option.some.inj hx'
      exact hne ha
    · rintro j ⟨-, x', hx', hj', -, hne⟩
      rw [hx] at hj'
      have e := Option.some.inj hj'
      apply hne
      have haa := (mu_closure m hm (contour_sub_dom m hm hx')).2.2.2.1
      have h3 := ha
      rw [e, haa] at h3
      exact h3.symm
  · rintro ⟨ht, h1, h2⟩
    by_contra hne
    obtain ⟨j, -, -, h⟩ := ntpair_partner hm hnd hmem hba hx ht hne
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · exact h1 j h
    · exact h2 j h


theorem tpair_pos_iff (hm : m.IsMullin) (hnd : m.contour.Nodup)
    (hmem : ∀ d ∈ m.dom, d ∈ m.contour ↔ d ∉ m.baSeg.map m.alp)
    (hba : m.contour.filter (fun x => decide (x ∈ m.baSeg)) = m.baSeg) {i : ℕ} {x : D}
    (hx : m.contour[i]? = some x) (hxb : x ∉ m.baSeg) (ht : m.tree x = true) (j : ℕ) :
    m.contour[j]? = some (m.alp x) ↔ (TPair m i j ∨ TPair m j i) := by
  constructor
  · intro hj
    obtain ⟨j', hj', -, h⟩ := tpair_partner hm hnd hmem hba hx hxb ht
    have := pos_inj hnd hj hj'
    subst this
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (⟨-, x', hx', hj, -⟩ | ⟨-, x', hx', hj, -⟩)
    · rw [hx] at hx'
      obtain rfl := Option.some.inj hx'
      exact hj
    · rw [hx] at hj
      have e := Option.some.inj hj
      rw [e, (mu_closure m hm (contour_sub_dom m hm hx')).2.2.2.1]
      exact hx'

theorem ntpair_pos_iff (hm : m.IsMullin) (hnd : m.contour.Nodup)
    (hmem : ∀ d ∈ m.dom, d ∈ m.contour ↔ d ∉ m.baSeg.map m.alp)
    (hba : m.contour.filter (fun x => decide (x ∈ m.baSeg)) = m.baSeg) {i : ℕ} {x : D}
    (hx : m.contour[i]? = some x) (ht : m.tree x = false) (hne : m.alp x ≠ x) (j : ℕ) :
    m.contour[j]? = some (m.alp x) ↔ (NTPair m i j ∨ NTPair m j i) := by
  constructor
  · intro hj
    obtain ⟨j', hj', -, h⟩ := ntpair_partner hm hnd hmem hba hx ht hne
    have := pos_inj hnd hj hj'
    subst this
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (⟨-, x', hx', hj, -⟩ | ⟨-, x', hx', hj, -⟩)
    · rw [hx] at hx'
      obtain rfl := Option.some.inj hx'
      exact hj
    · rw [hx] at hj
      have e := Option.some.inj hj
      rw [e, (mu_closure m hm (contour_sub_dom m hm hx')).2.2.2.1]
      exact hx'

end Characterize

section PosData

variable {D' : Type} [DecidableEq D'] {m : MData D} {m' : MData D'}

/-- The local data of the contours at a common position coincide. -/
theorem pos_data (hw : m.encodingWalk = m'.encodingWalk)
    (Rt : ∀ i j, TPair m i j ↔ TPair m' i j) (Rn : ∀ i j, NTPair m i j ↔ NTPair m' i j)
    (hm : m.IsMullin) (hnd : m.contour.Nodup)
    (hmem : ∀ d ∈ m.dom, d ∈ m.contour ↔ d ∉ m.baSeg.map m.alp)
    (hba : m.contour.filter (fun x => decide (x ∈ m.baSeg)) = m.baSeg)
    (hm' : m'.IsMullin) (hnd' : m'.contour.Nodup)
    (hmem' : ∀ d ∈ m'.dom, d ∈ m'.contour ↔ d ∉ m'.baSeg.map m'.alp)
    (hba' : m'.contour.filter (fun x => decide (x ∈ m'.baSeg)) = m'.baSeg)
    {i : ℕ} {x : D} {x' : D'} (hx : m.contour[i]? = some x) (hx' : m'.contour[i]? = some x') :
    m.tree x = m'.tree x' ∧ (x ∈ m.baSeg ↔ x' ∈ m'.baSeg) ∧ (m.alp x = x ↔ m'.alp x' = x') ∧
      (∀ j : ℕ, m.contour[j]? = some (m.alp x) ↔ m'.contour[j]? = some (m'.alp x')) := by
  have htree : m.tree x = m'.tree x' := by
    cases ht : m.tree x
    · have := letter_of_nontree hm hx ht
      rw [hw] at this
      exact (tree_false_of_letter2 hm' hx' this).symm
    · have := letter_of_tree hm hx ht
      rw [hw] at this
      exact (tree_of_letter1 hm' hx' this).symm
  have hbaiff : x ∈ m.baSeg ↔ x' ∈ m'.baSeg := by
    rw [mem_ba_iff hm hnd hmem hba hx, mem_ba_iff hm' hnd' hmem' hba' hx', htree]
    simp only [Rt]
  have hhalf : m.alp x = x ↔ m'.alp x' = x' := by
    rw [half_iff hm hnd hmem hba hx, half_iff hm' hnd' hmem' hba' hx', htree]
    simp only [Rn]
  refine ⟨htree, hbaiff, hhalf, ?_⟩
  intro j
  by_cases hb : x ∈ m.baSeg
  · have hb' := hbaiff.mp hb
    constructor
    · intro h
      exact absurd (List.mem_iff_getElem?.mpr ⟨j, h⟩) (alp_ba_not_mem hm hmem hba hb)
    · intro h
      exact absurd (List.mem_iff_getElem?.mpr ⟨j, h⟩) (alp_ba_not_mem hm' hmem' hba' hb')
  · have hb' : x' ∉ m'.baSeg := fun h => hb (hbaiff.mpr h)
    cases ht : m.tree x
    · have ht' : m'.tree x' = false := by rw [← htree]; exact ht
      by_cases ha : m.alp x = x
      · have ha' := hhalf.mp ha
        rw [ha, ha']
        constructor
        · intro h; have e := pos_inj hnd h hx; subst e; exact hx'
        · intro h; have e := pos_inj hnd' h hx'; subst e; exact hx
      · have ha' : m'.alp x' ≠ x' := fun h => ha (hhalf.mpr h)
        rw [ntpair_pos_iff hm hnd hmem hba hx ht ha, ntpair_pos_iff hm' hnd' hmem' hba' hx' ht' ha']
        simp only [Rn]
    · have ht' : m'.tree x' = true := by rw [← htree]; exact ht
      rw [tpair_pos_iff hm hnd hmem hba hx hb ht, tpair_pos_iff hm' hnd' hmem' hba' hx' hb' ht']
      simp only [Rt]

end PosData

/-! ### List helpers and the boundary arc -/

section Lists

theorem idxOf_map_of_injOn {α β : Type*} [DecidableEq α] [DecidableEq β] {l : List α} {f : α → β}
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) {a : α} (ha : a ∈ l) :
    (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => simp at ha
  | cons x t ih =>
    by_cases hax : a = x
    · subst hax; simp
    · have hfa : f x ≠ f a := fun h => hax (hinj a ha x (by simp) h.symm)
      have hat : a ∈ t := by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h hax
        · exact h
      rw [List.map_cons, List.idxOf_cons_ne _ hfa, List.idxOf_cons_ne _ (Ne.symm hax),
        ih (fun u hu v hv => hinj u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)) hat]

theorem takeWhile_length_lt {α : Type*} (p : α → Bool) :
    ∀ l : List α, (∃ x ∈ l, p x = false) →
      ∃ h : (l.takeWhile p).length < l.length, p l[(l.takeWhile p).length] = false := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons a t ih =>
    intro ⟨x, hx, hpx⟩
    by_cases hpa : p a = true
    · have : ∃ x ∈ t, p x = false := by
        rcases List.mem_cons.mp hx with h | h
        · subst h; rw [hpa] at hpx; simp at hpx
        · exact ⟨x, h, hpx⟩
      obtain ⟨h1, h2⟩ := ih this
      have e : (a :: t).takeWhile p = a :: t.takeWhile p := by simp [hpa]
      refine ⟨by rw [e]; simp; omega, ?_⟩
      simp only [e, List.length_cons, List.getElem_cons_succ]
      exact h2
    · have e : (a :: t).takeWhile p = [] := by simp [hpa]
      refine ⟨by rw [e]; simp, ?_⟩
      simp only [e, List.length_nil]
      simpa using hpa

end Lists

section BaSeg

variable {m : MData D}

theorem baSeg_eq (m : MData D) : m.baSeg =
    (iterList m.phi m.dom.length m.c1).take
      ((iterList m.phi m.dom.length m.c1).takeWhile fun x => decide (x ≠ m.c2)).length := rfl

theorem iterList_zero {α : Type*} (f : α → α) {n : ℕ} (hn : 0 < n) (x : α) :
    (iterList f n x)[0]? = some x := by
  rw [iterList_idx]; simp [hn]

theorem ba_nil_imp (hm : m.IsMullin) (h : m.baSeg = []) : m.c1 = m.c2 := by
  have hc1 := mu_c1 m hm
  have hN : 0 < m.dom.length := List.length_pos_of_mem hc1
  rw [baSeg_eq] at h
  obtain ⟨st, hst⟩ : ∃ st, st = iterList m.phi m.dom.length m.c1 := ⟨_, rfl⟩
  rw [← hst] at h
  have h0 : st[0]? = some m.c1 := by rw [hst]; exact iterList_zero _ hN _
  obtain ⟨t, ht⟩ : ∃ t, st = m.c1 :: t := by
    cases hs : st with
    | nil => rw [hs] at h0; simp at h0
    | cons a t => rw [hs] at h0; simp at h0; exact ⟨t, by rw [h0]⟩
  rw [ht] at h
  by_contra hne
  have : (m.c1 :: t).takeWhile (fun x => decide (x ≠ m.c2)) = m.c1 :: t.takeWhile (fun x => decide (x ≠ m.c2)) := by
    simp [hne]
  rw [this] at h
  simp at h

theorem ba_head (hm : m.IsMullin) (h : m.baSeg ≠ []) : m.baSeg[0]? = some m.c1 := by
  have hc1 := mu_c1 m hm
  have hN : 0 < m.dom.length := List.length_pos_of_mem hc1
  rw [baSeg_eq] at h ⊢
  obtain ⟨st, hst⟩ : ∃ st, st = iterList m.phi m.dom.length m.c1 := ⟨_, rfl⟩
  rw [← hst] at h ⊢
  have h0 : st[0]? = some m.c1 := by rw [hst]; exact iterList_zero _ hN _
  have hlen : 0 < (st.takeWhile fun x => decide (x ≠ m.c2)).length := by
    rcases Nat.eq_zero_or_pos (st.takeWhile fun x => decide (x ≠ m.c2)).length with h' | h'
    · rw [h'] at h; simp at h
    · exact h'
  rw [List.getElem?_take]
  simp only [hlen, ↓reduceIte]
  exact h0

theorem ba_chain (hm : m.IsMullin) {k : ℕ} {b : D} (hb : m.baSeg[k]? = some b) :
    (∃ b2, m.baSeg[k+1]? = some b2 ∧ m.phi b = b2) ∨ (m.baSeg[k+1]? = none ∧ m.phi b = m.c2) := by
  have hc2 := mu_c2_orbit m hm
  unfold MData.orbit at hc2
  rw [baSeg_eq] at hb ⊢
  obtain ⟨st, hst⟩ : ∃ st, st = iterList m.phi m.dom.length m.c1 := ⟨_, rfl⟩
  rw [← hst] at hb hc2 ⊢
  have key := takeWhile_length_lt (fun x => decide (x ≠ m.c2)) st ⟨m.c2, hc2, by simp⟩
  obtain ⟨L, hL⟩ : ∃ L, L = (st.takeWhile fun x => decide (x ≠ m.c2)).length := ⟨_, rfl⟩
  have key' : ∃ h : L < st.length, decide (st[L] ≠ m.c2) = false := by
    subst hL; exact key
  obtain ⟨hLlt, hpL⟩ := key'
  have hstlen : st.length = m.dom.length := by rw [hst]; exact iterList_length _ _ _
  rw [← hL] at hb ⊢
  have hkL : k < L := by
    by_contra hcon
    rw [List.getElem?_take] at hb
    simp only [hcon, ↓reduceIte] at hb
    simp at hb
  rw [List.getElem?_take] at hb
  simp only [hkL, ↓reduceIte] at hb
  have hstep : st[k+1]? = some (m.phi b) := by
    rw [hst, iterList_step _ _ _ (by omega), ← hst, hb]; rfl
  by_cases hk1 : k + 1 < L
  · left
    refine ⟨m.phi b, ?_, rfl⟩
    rw [List.getElem?_take]
    simp only [hk1, ↓reduceIte]
    exact hstep
  · right
    have hkL' : k + 1 = L := by omega
    refine ⟨?_, ?_⟩
    · rw [List.getElem?_take]
      simp only [hk1, ↓reduceIte]
    · have h1 : st[L]? = some (m.phi b) := by rw [← hkL']; exact hstep
      obtain ⟨hh, hget⟩ := List.getElem?_eq_some_iff.mp h1
      have : st[L] = m.c2 := by simpa using hpL
      exact hget.symm.trans this

end BaSeg

end Recon

end DirectedUST.Mullin
