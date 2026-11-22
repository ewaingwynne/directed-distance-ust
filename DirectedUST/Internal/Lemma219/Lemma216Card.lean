module

public import DirectedUST.Internal.Lemma219.Sep
public import DirectedUST.Internal.Lemma219.Lemma216Geom
public import DirectedUST.Infrastructure.Mullin.Geodesic.EulerAdd

/-!
# Lemma 2.16, counting vertices and tree darts of the two cut maps (packet LG13, part 4)

Generic statements on a Mullin data `m` with a directed geodesic `P` of length `n`, and two
duplicate-free dart lists `DL`, `DR` with `z ∈ DL ↔ z ∈ dom ∧ leftDartSet z`,
`z ∈ DR ↔ z ∈ dom ∧ rightDartSet z`.

* `leftDartSet_and_right_iff`: the common darts of the two sets are the darts of the edges of `P`.
* `vertex_add_gen`: `V(m) + (n + 1) = V(m^L) + V(m^R)` (the vertex count of `CutSplit.vertex_add`,
  with the sector package replaced by SEP-LR and the vertices of `P`).
* `tree_count_gen`: `t_L + t_R = t + 2 n` for the numbers of tree darts of the two cut maps (the
  tree of `m^R` is the tree of `m` together with the edges of `P`).
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

section Gen

variable {D : Type} [DecidableEq D] {m : MData D} (h : m.IsMullin) {P : List D}

/-- the darts of `DL ∩ DR` are the darts of the edges of `P` -/
theorem left_and_right_iff {x : D} :
    leftDartSet h P x ∧ rightDartSet h P x ↔ (x ∈ P ∨ m.alp x ∈ P) := by
  constructor
  · rintro ⟨hl, hr⟩
    unfold rightDartSet at hr
    rcases hr with h1 | h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · exact Or.inr h1
    · exfalso
      unfold leftDartSet at hl
      rcases hl with h3 | h3 | h3
      · exact h1 (Or.inl h3)
      · exact h1 (Or.inr h3)
      · exact h3 h2
  · intro hx
    refine ⟨?_, ?_⟩
    · rcases hx with hx | hx
      · exact leftDartSet_of_mem h hx
      · exact Or.inr (Or.inl (List.mem_append.2 (Or.inr hx)))
    · rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)

/-- a dart whose edge is on `P` sits at a vertex of `P` -/
theorem vertex_of_P_edge (hP : IsPath12 m P) {x : D} (hx : x ∈ m.dom)
    (hxP : x ∈ P ∨ m.alp x ∈ P) : ∃ i, i ≤ P.length ∧ pv h P i = vt h x := by
  rcases hxP with hxP | hxP
  · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hxP
    rw [← qd_eq_getElem m hl]
    exact ⟨l, hl.le, pv_lt h hl⟩
  · obtain ⟨l, hl, he⟩ := List.getElem_of_mem hxP
    rw [← qd_eq_getElem m hl] at he
    have hxx : x = m.alp (qd m P l) := by rw [he, h.alp_alp hx]
    exact ⟨l + 1, hl, by rw [hxx, pv_succ h hP hl]⟩

/-- a dart of `P`, or the reverse of the last one, at each vertex `pv i` -/
theorem exists_P_edge_at (hP : IsPath12 m P) (hne : P ≠ []) {i : ℕ} (hi : i ≤ P.length) :
    ∃ z, z ∈ m.dom ∧ (z ∈ P ∨ m.alp z ∈ P) ∧ vt h z = pv h P i := by
  have hn : 0 < P.length := List.length_pos_iff.2 hne
  rcases Nat.lt_or_ge i P.length with hlt | hge
  · exact ⟨qd m P i, qd_dom hP hlt, Or.inl (qd_mem m hlt), (pv_lt h hlt).symm⟩
  · have e : i = P.length := by omega
    subst e
    refine ⟨m.alp (qd m P (P.length - 1)), alp_qd_dom h hP (by omega), Or.inr ?_,
      (pv_n h hne).symm⟩
    rw [h.alp_alp (qd_dom hP (by omega))]
    exact qd_mem m (by omega)

theorem P_nodup (hs : PSimple h P) : P.Nodup := by
  have := (List.nodup_append.1 hs).1
  exact List.Nodup.of_map _ this

/-- **vertices:** `V(m) + (n + 1) = V(m^L) + V(m^R)` for the two restrictions to `DL`, `DR`. -/
theorem vertex_add_gen (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P)
    {DL DR : List D} (hL : ∀ z, z ∈ DL ↔ z ∈ m.dom ∧ leftDartSet h P z)
    (hR : ∀ z, z ∈ DR ↔ z ∈ m.dom ∧ rightDartSet h P z) (ndL : DL.Nodup) (ndR : DR.Nodup)
    (trL trR : D → Bool) (c1L c2L c1R c2R : D) (vL vR : ℕ) :
    m.orbCount m.sig + (P.length + 1) =
      (restrict m DL trL c1L c2L vL).orbCount (restrict m DL trL c1L c2L vL).sig +
      (restrict m DR trR c1R c2R vR).orbCount (restrict m DR trR c1R c2R vR).sig := by
  classical
  have hsubL : DL ⊆ m.dom := fun z hz => ((hL z).1 hz).1
  have hsubR : DR ⊆ m.dom := fun z hz => ((hR z).1 hz).1
  rw [orbCount_sigOn h hsubL ndL, orbCount_sigOn h hsubR ndR]
  have hV : m.orbCount m.sig = ((m.orbKey m.sig) '' {d | d ∈ m.dom}).ncard :=
    orbCount_eq_ncard_key h.nodup h.permOn_sig _ (fun x hx y hy =>
      (orbKey_eq_iff h.nodup h.permOn_sig hx hy).symm)
  rw [hV]
  set k := m.orbKey m.sig with hk
  have hkv : ∀ {x y : D}, x ∈ m.dom → y ∈ m.dom → (k x = k y ↔ vt h x = vt h y) := by
    intro x y hx hy
    rw [hk, orbKey_eq_iff h.nodup h.permOn_sig hx hy, vt_eq_iff h hx hy]
  have hfinL : ((k '' {d | d ∈ DL})).Finite := (List.finite_toSet DL).image _
  have hfinR : ((k '' {d | d ∈ DR})).Finite := (List.finite_toSet DR).image _
  have hunion : k '' {d | d ∈ m.dom} = k '' {d | d ∈ DL} ∪ k '' {d | d ∈ DR} := by
    ext n
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨d, hd, rfl⟩
      by_cases hl : leftDartSet h P d
      · exact Or.inl ⟨d, (hL d).2 ⟨hd, hl⟩, rfl⟩
      · exact Or.inr ⟨d, (hR d).2 ⟨hd, rightDartSet_of_not_left h hl⟩, rfl⟩
    · rintro (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩)
      · exact ⟨d, hsubL hd, rfl⟩
      · exact ⟨d, hsubR hd, rfl⟩
  have hex : ∀ i, i ≤ P.length → ∃ z, z ∈ m.dom ∧ (z ∈ P ∨ m.alp z ∈ P) ∧ vt h z = pv h P i :=
    fun i hi => exists_P_edge_at h hP hne hi
  have : Nonempty D := ⟨m.c1⟩
  choose! rep hrepd hrepP hrepv using hex
  let Q : Finset ℕ := (Finset.range (P.length + 1)).image fun i => k (rep i)
  have hinter : k '' {d | d ∈ DL} ∩ k '' {d | d ∈ DR} = ↑Q := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Q,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
      have hxd := hsubL hx
      have hyd := hsubR hy
      have hvxy : vt h x = vt h y := (hkv hxd hyd).1 hxy.symm
      by_cases hyL : y ∈ DL
      · have hP' : y ∈ P ∨ m.alp y ∈ P :=
          (left_and_right_iff h).1 ⟨((hL y).1 hyL).2, ((hR y).1 hy).2⟩
        obtain ⟨i, hi, hie⟩ := vertex_of_P_edge h hP hyd hP'
        refine ⟨i, by omega, ?_⟩
        exact (hkv (hrepd i hi) hxd).2 (by rw [hrepv i hi, hie, hvxy])
      · obtain ⟨i, hi, hie⟩ := sep_lr_gen h hP hne hs hxd hyd ((hL x).1 hx).2
          (fun hl => hyL ((hL y).2 ⟨hyd, hl⟩)) hvxy
        refine ⟨i, by omega, ?_⟩
        exact (hkv (hrepd i hi) hxd).2 (by rw [hrepv i hi, hie])
    · rintro ⟨i, hi, rfl⟩
      have hi' : i ≤ P.length := by omega
      have hb := (left_and_right_iff h).2 (hrepP i hi')
      exact ⟨⟨rep i, (hL _).2 ⟨hrepd i hi', hb.1⟩, rfl⟩, ⟨rep i, (hR _).2 ⟨hrepd i hi', hb.2⟩, rfl⟩⟩
  have hQ : Q.card = P.length + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have hi' : i ≤ P.length := by simpa [Nat.lt_succ_iff] using hi
    have hj' : j ≤ P.length := by simpa [Nat.lt_succ_iff] using hj
    have := (hkv (hrepd i hi') (hrepd j hj')).1 hij
    rw [hrepv i hi', hrepv j hj'] at this
    exact pv_inj h hne hs hi' hj' this
  have := Set.ncard_union_add_ncard_inter _ _ hfinL hfinR
  rw [← hunion, hinter, Set.ncard_coe_finset, hQ] at this
  omega

theorem len_filter_eq {l : List D} (hnd : l.Nodup) (p : D → Bool) :
    (l.filter p).length = (l.toFinset.filter fun d => p d = true).card := by
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext a
  simp

/-- the number of darts on the edges of `P` is `2 n` -/
theorem card_P_edges (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P) :
    (m.dom.toFinset.filter fun d => d ∈ P ∨ m.alp d ∈ P).card = 2 * P.length := by
  classical
  have hPd : ∀ x ∈ P, x ∈ m.dom := fun x hx => by
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hx
    rw [← qd_eq_getElem m hl]
    exact qd_dom hP hl
  have hnd := P_nodup h hs
  have hnd2 : (P.map m.alp).Nodup := by
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) hnd
    have := congrArg m.alp hxy
    rwa [h.alp_alp (hPd x hx), h.alp_alp (hPd y hy)] at this
  have heq : (m.dom.toFinset.filter fun d => d ∈ P ∨ m.alp d ∈ P) =
      P.toFinset ∪ (P.map m.alp).toFinset := by
    ext d
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_union, List.mem_map]
    constructor
    · rintro ⟨hd, hd1 | hd1⟩
      · exact Or.inl hd1
      · exact Or.inr ⟨m.alp d, hd1, h.alp_alp hd⟩
    · rintro (hd1 | ⟨y, hy, rfl⟩)
      · exact ⟨hPd d hd1, Or.inl hd1⟩
      · exact ⟨h.alp_mem (hPd y hy), Or.inr (by rw [h.alp_alp (hPd y hy)]; exact hy)⟩
  rw [heq, Finset.card_union_of_disjoint, List.toFinset_card_of_nodup hnd,
    List.toFinset_card_of_nodup hnd2, List.length_map]
  · ring
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [List.mem_toFinset, List.mem_map] at hx hx'
    obtain ⟨y, hy, rfl⟩ := hx'
    obtain ⟨l, hl, e⟩ := List.getElem_of_mem hx
    obtain ⟨l', hl', e'⟩ := List.getElem_of_mem hy
    apply alp_qd_ne_qd h hP hne hs hl' hl
    rw [qd_eq_getElem m hl, qd_eq_getElem m hl', e, e']

theorem ite_arith (a b e t : Prop) [Decidable a] [Decidable b] [Decidable e] [Decidable t]
    (hab : a ∨ b) (hiff : (a ∧ b) ↔ e) :
    ((if a ∧ t then 1 else 0) + (if b ∧ (t ∨ e) then 1 else 0) : ℕ) =
      (if t then 1 else 0) + (if e then 1 else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases ht : t <;> by_cases he : e <;>
    simp_all

/-- **tree darts:** the numbers of tree darts of the two cut maps add up to those of `m` plus the
`2 n` darts of the edges of `P` (the tree of `m^R` contains every edge of `P`). -/
theorem tree_count_gen (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P)
    {DL DR : List D} (hL : ∀ z, z ∈ DL ↔ z ∈ m.dom ∧ leftDartSet h P z)
    (hR : ∀ z, z ∈ DR ↔ z ∈ m.dom ∧ rightDartSet h P z) (ndL : DL.Nodup) (ndR : DR.Nodup)
    (trR : D → Bool) (htr : ∀ d ∈ DR, trR d = true ↔ (m.tree d = true ∨ d ∈ P ∨ m.alp d ∈ P)) :
    (DL.filter fun d => m.tree d).length + (DR.filter fun d => trR d).length =
      (m.dom.filter fun d => m.tree d).length + 2 * P.length := by
  classical
  have hsubL : DL ⊆ m.dom := fun z hz => ((hL z).1 hz).1
  have hsubR : DR ⊆ m.dom := fun z hz => ((hR z).1 hz).1
  rw [← card_P_edges h hP hne hs, len_filter_eq ndL, len_filter_eq ndR, len_filter_eq h.nodup]
  set F := m.dom.toFinset with hF
  have e1 : DL.toFinset.filter (fun d => m.tree d = true) =
      F.filter fun d => d ∈ DL ∧ m.tree d = true := by
    ext d
    simp only [Finset.mem_filter, List.mem_toFinset, hF]
    exact ⟨fun ⟨h1, h2⟩ => ⟨hsubL h1, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩
  have e2 : DR.toFinset.filter (fun d => trR d = true) =
      F.filter fun d => d ∈ DR ∧ (m.tree d = true ∨ (d ∈ P ∨ m.alp d ∈ P)) := by
    ext d
    simp only [Finset.mem_filter, List.mem_toFinset, hF]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hsubR h1, h1, (htr d h1).1 h2⟩
    · rintro ⟨_, h1, h2⟩
      exact ⟨h1, (htr d h1).2 h2⟩
  rw [e1, e2, Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdd : d ∈ m.dom := List.mem_toFinset.1 hd
  have h1 : d ∈ DL ∨ d ∈ DR := by
    by_cases hl : leftDartSet h P d
    · exact Or.inl ((hL d).2 ⟨hdd, hl⟩)
    · exact Or.inr ((hR d).2 ⟨hdd, rightDartSet_of_not_left h hl⟩)
  have h2 : (d ∈ DL ∧ d ∈ DR) ↔ (d ∈ P ∨ m.alp d ∈ P) := by
    rw [← left_and_right_iff h (x := d)]
    constructor
    · rintro ⟨a, b⟩; exact ⟨((hL d).1 a).2, ((hR d).1 b).2⟩
    · rintro ⟨a, b⟩; exact ⟨(hL d).2 ⟨hdd, a⟩, (hR d).2 ⟨hdd, b⟩⟩
  exact ite_arith (d ∈ DL) (d ∈ DR) (d ∈ P ∨ m.alp d ∈ P) (m.tree d = true) h1 h2

end Gen

end DirectedUST.Internal
