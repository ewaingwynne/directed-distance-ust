module

public import DirectedUST.Infrastructure.Mullin.Procedure.SurgeryPushL
public import DirectedUST.Infrastructure.Mullin.Generic.Orbit
public import DirectedUST.Frozen.MullinMap.MData_baSeg
public import Mathlib.Data.List.TakeWhile
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_phiM

/-!
# The boundary dictionary for `baSeg` (packet PR2)

`baSeg_of_chain` is the abstract path lemma for the frozen `MData.baSeg`;
`toData_baSeg` identifies `baSeg` of the Mullin map of a triangulation with the left stack:
`s.toData.baSeg = s.lst.reverse.map Sum.inl` (the yellow-then-red arc `ba` read from `u_0`).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

theorem baSeg_of_chain {D : Type} [DecidableEq D] (m : MData D) (L : List D)
    (hchain : List.IsChain (fun a b => m.phi a = b) (L ++ [m.c2]))
    (hhead : (L ++ [m.c2]).head? = some m.c1) (hne : ∀ x ∈ L, x ≠ m.c2)
    (hlen : L.length + 1 ≤ m.dom.length) : m.baSeg = L := by
  set T := L ++ [m.c2] with hT
  have hTlen : T.length = L.length + 1 := by simp [hT]
  have key : ∀ i (hi : i < T.length), m.phi^[i] m.c1 = T[i] := by
    intro i
    induction i with
    | zero =>
      intro hi
      have : T[0] = m.c1 := by
        have := hhead
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at this
        exact Option.some.inj this
      simpa using this.symm
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega)]
      exact (List.isChain_iff_getElem.1 hchain) i hi
  have hst : ∀ i (hi : i < T.length), (iterList m.phi m.dom.length m.c1)[i]? = some T[i] := by
    intro i hi
    rw [getElem?_iterList, if_pos (by omega), key i hi]
  have hpre : (iterList m.phi m.dom.length m.c1).take T.length = T := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < T.length
    · rw [List.getElem?_take_of_lt hi, hst i hi, List.getElem?_eq_getElem hi]
    · rw [List.getElem?_take, if_neg hi, List.getElem?_eq_none (by omega)]
  have hdec : iterList m.phi m.dom.length m.c1 =
      L ++ m.c2 :: (iterList m.phi m.dom.length m.c1).drop T.length := by
    conv_lhs => rw [← List.take_append_drop T.length (iterList m.phi m.dom.length m.c1), hpre]
    simp [hT]
  unfold MData.baSeg
  simp only
  rw [hdec]
  have h1 : (L ++ m.c2 :: (iterList m.phi m.dom.length m.c1).drop T.length).takeWhile
      (fun x => decide (x ≠ m.c2)) = L := by
    rw [List.takeWhile_append]
    have hL : L.takeWhile (fun x => decide (x ≠ m.c2)) = L := by
      rw [List.takeWhile_eq_self_iff]; intro x hx; simpa using hne x hx
    rw [hL, if_pos rfl, List.takeWhile_cons_of_neg (by simp)]
    simp
  rw [h1]
  exact List.take_left' rfl

/-! ### The face permutation along the left stack -/

variable {s : MullinTriangulation}

theorem list_split3 {α : Type*} (L R : List α) (i : ℕ) (hi : i + 1 < L.length) :
    L ++ R = L.take i ++ L[i] :: L[i + 1] :: (L.drop (i + 2) ++ R) := by
  have e1 : L.drop i = L[i] :: L.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
  have e2 : L.drop (i + 1) = L[i + 1] :: L.drop (i + 2) := List.drop_eq_getElem_cons hi
  have := List.take_append_drop i L
  rw [e1, e2] at this
  have h : L ++ R = (L.take i ++ L[i] :: L[i + 1] :: L.drop (i + 2)) ++ R := by rw [this]
  exact h.trans (by rw [List.append_assoc]; rfl)

theorem WF.phi_chain_lst (hs : WF s) {i : ℕ} (hi : i + 1 < (s.lst.reverse ++ [s.act]).length) :
    s.phi (s.lst.reverse ++ [s.act])[i] = (s.lst.reverse ++ [s.act])[i + 1] := by
  set L' := s.lst.reverse ++ [s.act] with hL'
  have hb : s.bdry = (1 :: L'.take i) ++ L'[i] :: L'[i + 1] :: (L'.drop (i + 2) ++ s.rst) := by
    have h1 : s.bdry = 1 :: (L' ++ s.rst) := by simp [MullinTriangulation.bdry, hL']
    have h2 := list_split3 L' s.rst i hi
    rw [h1, h2]; simp
  exact hs.phi_bdry_cons hb

theorem nfStop_bdry_RY (hs : WF s) {d : ℕ} (hd : d ∈ s.bdry) (hry : s.isRY d = true) :
    s.nfStop d = some (Sum.inl d) := by
  unfold MullinTriangulation.nfStop
  rw [(hs.triOf_eq_none_iff (hs.bdry_lt hd)).2 hd]
  simp [hry]

theorem WF.mem_lst_bdry (hs : WF s) {q : ℕ} (hq : q ∈ s.lst) : q ∈ s.bdry := by
  simp [MullinTriangulation.bdry, hq]

theorem WF.isRY_lst (hs : WF s) {q : ℕ} (hq : q ∈ s.lst) : s.isRY q = true := by
  have := hs.lst_col q hq
  simp [MullinTriangulation.isRY]; tauto

theorem phiM_inl_lst_of_lst (hs : WF s) {q q' : ℕ} (hq : q ∈ s.lst) (hq' : q' ∈ s.lst)
    (h : s.phi q = q') : s.phiM (Sum.inl q) = Sum.inl q' := by
  have hlt := hs.lst_lt q hq
  have h1 : s.phiM (Sum.inl q) = s.nextFrom (dartRev q) := rfl
  rw [h1]
  refine nextFrom_of_stop1 _ _ ?_
  show s.nfStop (s.phi (dartRev (dartRev q))) = _
  rw [dartRev_dartRev, h]
  exact nfStop_bdry_RY hs (hs.mem_lst_bdry hq') (hs.isRY_lst hq')

theorem phiM_inl_lst_act (hs : WF s) (hE : 2 ≤ s.edges.length) {q : ℕ} (hq : q ∈ s.lst)
    (h : s.phi q = s.act) : s.phiM (Sum.inl q) = s.endM := by
  have hlt := hs.lst_lt q hq
  have h1 : s.phiM (Sum.inl q) = s.nextFrom (dartRev q) := rfl
  have hry := hs.ry_dart hlt (hs.lst_col q hq)
  have hred : s.vred[s.dtail (dartRev q)]! = true := by
    show s.vred[s.dhead q]! = true
    exact hry.2
  have hrot : s.rotCW (dartRev q) = s.act := by
    unfold MullinTriangulation.rotCW; rw [dartRev_dartRev]; exact h
  rw [h1, hs.nextFrom_shift hE (dartRev_lt hlt) hred (by rw [hrot]; exact hs.nfStop_act), hrot]
  rfl

/-! ### The start corner and the end corner -/

theorem WF.startM_nil (hs : WF s) (hl : s.lst = []) : s.startM = s.endM := by
  unfold MullinTriangulation.startM MullinTriangulation.endM
  have h1 : s.phi 1 = s.act := by rw [hs.phi_one, hl]; simp
  have : s.isRY s.act = false := by simp [MullinTriangulation.isRY, hs.act_green]
  simp [h1, this]

theorem WF.startM_cons (hs : WF s) {q : ℕ} (hq : s.lst.reverse.head? = some q) :
    s.startM = Sum.inl q := by
  unfold MullinTriangulation.startM
  have h1 : s.phi 1 = q := by
    rw [hs.phi_one]
    cases hr : s.lst.reverse with
    | nil => rw [hr] at hq; simp at hq
    | cons q' qs => rw [hr] at hq; simp at hq; simp [hq]
  have hqm : q ∈ s.lst := by
    rw [← List.mem_reverse]
    cases hr : s.lst.reverse with
    | nil => rw [hr] at hq; simp at hq
    | cons q' qs => rw [hr] at hq; simp at hq; simp [hq]
  simp [h1, hs.isRY_lst hqm]

theorem WF.endM_mem (hs : WF s) (hE : 2 ≤ s.edges.length) :
    s.endM ∈ s.mdarts ∧ (∀ q ∈ s.lst, s.endM ≠ Sum.inl q) := by
  rcases hs.nextFrom_cases hE hs.act_lt hs.act_tail_red with
    ⟨d, hd, hlt, hry, htl⟩ | ⟨t, ht, hd, hb, -⟩
  · have e : s.endM = Sum.inl d := hd
    refine ⟨?_, ?_⟩
    · rw [e]
      unfold MullinTriangulation.mdarts
      rw [List.mem_append]; left
      exact List.mem_map.2 ⟨d, List.mem_filter.2 ⟨List.mem_range.2 hlt, hry⟩, rfl⟩
    · intro q hq h
      rw [e] at h
      have hdq : d = q := Sum.inl.inj h
      subst hdq
      have hinj : ∀ a ∈ s.bdry, ∀ b ∈ s.bdry, s.dtail a = s.dtail b → a = b := fun a ha b hb h =>
        List.inj_on_of_nodup_map hs.bdry_vert_nodup ha hb h
      have := hinj d (hs.mem_lst_bdry hq) s.act (by simp [MullinTriangulation.bdry]) htl
      exact hs.act_nmem.2.1 (this ▸ hq)
  · have e : s.endM = Sum.inr t.birth := hd
    refine ⟨?_, fun q _ h => by rw [e] at h; exact Sum.inr_ne_inl h⟩
    rw [e]
    unfold MullinTriangulation.mdarts
    rw [List.mem_append]; right
    exact List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, hb⟩, rfl⟩

/-- **Dictionary for the yellow-red arc**: the boundary arc `ba` of the Mullin map of `s` is the
left stack read from `u_0`, as darts of `M̄`. -/
theorem toData_baSeg (hs : WF s) (hE : 2 ≤ s.edges.length) :
    s.toData.baSeg = s.lst.reverse.map Sum.inl := by
  obtain ⟨hc2mem, hc2ne⟩ := hs.endM_mem hE
  set L := s.lst.reverse.map (Sum.inl : ℕ → MDart) with hLdef
  -- the path `L ++ [c2]` is the image of `lst.reverse ++ [act]`
  let g : ℕ → MDart := fun x => if x = s.act then s.endM else Sum.inl x
  have hgL : (s.lst.reverse ++ [s.act]).map g = L ++ [s.endM] := by
    simp only [List.map_append, List.map_cons, List.map_nil, g, if_true, hLdef]
    congr 1
    apply List.map_congr_left
    intro q hq
    have : q ≠ s.act := fun h => hs.act_nmem.2.1 (h ▸ List.mem_reverse.1 hq)
    simp [this]
  have hchain : List.IsChain (fun a b => s.toData.phi a = b) (L ++ [s.toData.c2]) := by
    show List.IsChain (fun a b => s.phiM a = b) (L ++ [s.endM])
    rw [← hgL, List.isChain_map, List.isChain_iff_getElem]
    intro i hi
    have hi' : i < s.lst.length := by simpa using hi
    have hmem : (s.lst.reverse ++ [s.act])[i] ∈ s.lst := by
      rw [List.getElem_append_left (by simpa using hi')]
      exact List.mem_reverse.1 (List.getElem_mem _)
    have hne : (s.lst.reverse ++ [s.act])[i] ≠ s.act := fun h => hs.act_nmem.2.1 (h ▸ hmem)
    have hphi := hs.phi_chain_lst hi
    have hmem' : (s.lst.reverse ++ [s.act])[i + 1] ∈ s.lst.reverse ++ [s.act] := List.getElem_mem _
    simp only [g, if_neg hne]
    rcases List.mem_append.1 hmem' with h | h
    · have hq' : (s.lst.reverse ++ [s.act])[i + 1] ∈ s.lst := List.mem_reverse.1 h
      have hne' : (s.lst.reverse ++ [s.act])[i + 1] ≠ s.act := fun h' => hs.act_nmem.2.1 (h' ▸ hq')
      rw [if_neg hne']
      exact phiM_inl_lst_of_lst hs hmem hq' hphi
    · have : (s.lst.reverse ++ [s.act])[i + 1] = s.act := by simpa using h
      rw [if_pos this]
      exact phiM_inl_lst_act hs hE hmem (hphi.trans this)
  have hhead : (L ++ [s.toData.c2]).head? = some s.toData.c1 := by
    show (L ++ [s.endM]).head? = some s.startM
    cases hl : s.lst with
    | nil => simp [hLdef, hl, hs.startM_nil hl]
    | cons p rest =>
      have hr : s.lst.reverse ≠ [] := by simp [hl]
      obtain ⟨q, qs, hq⟩ := List.exists_cons_of_ne_nil hr
      have : s.lst.reverse.head? = some q := by rw [hq]; rfl
      rw [hs.startM_cons this]
      simp [hLdef, hq]
  have hne : ∀ x ∈ L, x ≠ s.toData.c2 := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact fun h => hc2ne q (List.mem_reverse.1 hq) h.symm
  have hlen : L.length + 1 ≤ s.toData.dom.length := by
    have hnd : (s.lst.reverse).Nodup := by
      have := hs.bdry_nodup
      simp only [MullinTriangulation.bdry, List.cons_append, List.nil_append, List.nodup_cons,
        List.nodup_append] at this
      exact this.2.1.1
    have hT : (L ++ [s.endM]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd.map Sum.inl_injective, by simp, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst hy
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      exact fun h => hc2ne q (List.mem_reverse.1 hq) h.symm
    have hsub : (L ++ [s.endM]) ⊆ s.mdarts := by
      intro x hx
      rcases List.mem_append.1 hx with h | h
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
        have hql := List.mem_reverse.1 hq
        unfold MullinTriangulation.mdarts
        rw [List.mem_append]; left
        exact List.mem_map.2 ⟨q, List.mem_filter.2 ⟨List.mem_range.2 (hs.lst_lt q hql),
          hs.isRY_lst hql⟩, rfl⟩
      · simp only [List.mem_singleton] at h; rw [h]; exact hc2mem
    have := (hT.subperm hsub).length_le
    have h2 : s.toData.dom = s.mdarts := rfl
    rw [h2]
    simpa [hLdef] using this
  exact baSeg_of_chain s.toData L hchain hhead hne hlen

/-- The dictionary for `baSeg` holds along every walk. -/
theorem ofWalk_baSeg (xs : List Step) :
    (MullinTriangulation.ofWalk xs).toData.baSeg =
      (MullinTriangulation.ofWalk xs).lst.reverse.map Sum.inl := by
  by_cases hxs : xs = []
  · subst hxs; decide
  · exact toData_baSeg (ofWalk_wf xs) (ofWalk_two_le_edges hxs)

end DirectedUST.Mullin
