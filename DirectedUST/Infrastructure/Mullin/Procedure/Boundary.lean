module

public import DirectedUST.Infrastructure.Mullin.Procedure.RotLaws
public import DirectedUST.Infrastructure.Mullin.Procedure.Arcs
public import DirectedUST.Frozen.MullinMap.MData_IsMullin

/-!
# The boundary conjuncts of `MData.IsMullin` for the Mullin map of a triangulation (packet PR3)
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {s : MullinTriangulation}

/-- Conjunct 4: the tree darts come in pairs. -/
theorem WF.toData_tree_alp (hs : WF s) : ∀ d ∈ s.toData.dom, s.toData.tree d = true →
    s.toData.tree (s.toData.alp d) = true ∧ s.toData.alp d ≠ d := by
  intro d hd ht
  rcases mem_mdarts_cases hd with ⟨d0, rfl, hlt, hry⟩ | ⟨t, ht', rfl, hb⟩
  · refine ⟨?_, ?_⟩
    · show s.isRY (dartRev d0) = true
      rw [isRY_dartRev]; exact hry
    · intro h
      have : dartRev d0 = d0 := Sum.inl.inj h
      exact dartRev_ne d0 this
  · exact absurd ht (by simp [MullinTriangulation.toData, MullinTriangulation.inT])

/-- Conjunct 9: the arc `ba` consists of tree darts. -/
theorem WF.toData_baSeg_tree (hs : WF s) (hE : 2 ≤ s.edges.length) :
    ∀ d ∈ s.toData.baSeg, s.toData.tree d = true := by
  rw [toData_baSeg hs hE]
  intro d hd
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hd
  exact hs.isRY_lst (List.mem_reverse.1 hq)

/-- Conjunct 11: `vidx ≤ |ba|`. -/
theorem WF.toData_vidx_le (hs : WF s) (hE : 2 ≤ s.edges.length) :
    s.toData.vidx ≤ s.toData.baSeg.length := by
  rw [toData_baSeg hs hE]
  show s.lowerLeft.length ≤ _
  simp only [MullinTriangulation.lowerLeft, List.length_map, List.length_reverse]
  exact (List.length_filter_le _ _).trans (by simp)

/-! ### The vertex of a dart of `M̄` -/

/-- The vertex of a dart of `M̄` (the tail of its probing source). -/
def mdartVtx (s : MullinTriangulation) : MDart → ℕ
  | .inl d => s.dtail d
  | .inr j => s.redV (s.tri j)

theorem WF.mdartVtx_eq_src (hs : WF s) {d : MDart} (hd : d ∈ s.mdarts) :
    mdartVtx s d = s.dtail (srcOf s d) := by
  rcases mem_mdarts_cases hd with ⟨d0, rfl, -, -⟩ | ⟨t, ht, rfl, hb⟩
  · rfl
  · obtain ⟨-, -, h3⟩ := hs.tri_birth_mem ht
    have hspec := hs.blue_tri_spec ht hb
    simp only [mdartVtx, srcOf, h3]
    exact hspec.2.2.1.symm

theorem WF.mdartVtx_sig (hs : WF s) (hE : 2 ≤ s.edges.length) {d : MDart} (hd : d ∈ s.mdarts) :
    mdartVtx s (s.sig d) = mdartVtx s d := by
  obtain ⟨hlt, hred⟩ := hs.srcOf_spec hd
  rw [hs.mdartVtx_eq_src hd, sig_eq_nextFrom_src]
  rcases hs.nextFrom_cases hE hlt hred with ⟨d', h, -, -, ht⟩ | ⟨t, ht, h, -, hr⟩
  · rw [h]; exact ht
  · rw [h]
    simp only [mdartVtx, (hs.tri_birth_mem ht).2.2]
    exact hr

theorem WF.mdartVtx_sig_iter (hs : WF s) (hE : 2 ≤ s.edges.length) {d : MDart} (hd : d ∈ s.mdarts)
    (k : ℕ) : mdartVtx s (s.sig^[k] d) = mdartVtx s d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hmem : s.sig^[k] d ∈ s.mdarts := (hs.permOn_sig hE).iterate_mem (m := s.toData) hd k
    rw [Function.iterate_succ_apply', hs.mdartVtx_sig hE hmem, ih]

theorem WF.lst_nodup_rev (hs : WF s) : s.lst.reverse.Nodup := by
  have := hs.bdry_nodup
  simp only [MullinTriangulation.bdry, List.cons_append, List.nil_append, List.nodup_cons,
    List.nodup_append] at this
  exact this.2.1.1

theorem WF.bdry_tail_inj (hs : WF s) {a b : ℕ} (ha : a ∈ s.bdry) (hb : b ∈ s.bdry)
    (h : s.dtail a = s.dtail b) : a = b :=
  List.inj_on_of_nodup_map hs.bdry_vert_nodup ha hb h

/-- Two darts of the left stack lie in the same rotation cycle only if they are equal. -/
theorem WF.key_inj (hs : WF s) (hE : 2 ≤ s.edges.length) {q q' : ℕ} (hq : q ∈ s.lst)
    (hq' : q' ∈ s.lst) (h : s.toData.orbKey s.toData.sig (Sum.inl q) =
      s.toData.orbKey s.toData.sig (Sum.inl q')) : q = q' := by
  have hm : Sum.inl q ∈ s.toData.dom := inl_mem_mdarts (hs.lst_lt q hq) (hs.isRY_lst hq)
  have hm' : Sum.inl q' ∈ s.toData.dom := inl_mem_mdarts (hs.lst_lt q' hq') (hs.isRY_lst hq')
  obtain ⟨k, hk⟩ := (orbKey_eq_iff hs.mdarts_nodup (hs.permOn_sig hE) hm hm').1 h
  have := hs.mdartVtx_sig_iter hE (d := Sum.inl q) hm k
  have hk' : s.sig^[k] (Sum.inl q) = Sum.inl q' := hk
  rw [hk'] at this
  exact hs.bdry_tail_inj (hs.mem_lst_bdry hq) (hs.mem_lst_bdry hq') this.symm

/-- Conjunct 10, first part: the vertices of the darts of `ba` are distinct. -/
theorem WF.toData_baSeg_keys_nodup (hs : WF s) (hE : 2 ≤ s.edges.length) :
    (s.toData.baSeg.map (s.toData.orbKey s.toData.sig)).Nodup := by
  rw [toData_baSeg hs hE, List.map_map]
  refine List.Nodup.map_on (fun q hq q' hq' h => ?_) hs.lst_nodup_rev
  exact hs.key_inj hE (List.mem_reverse.1 hq) (List.mem_reverse.1 hq') h

/-- Conjunct 10, second part: the end vertex of `ba` is not a vertex of an earlier dart. -/
theorem WF.toData_baSeg_keys_last (hs : WF s) (hE : 2 ≤ s.edges.length) {d : MDart}
    (hd : s.toData.baSeg.getLast? = some d) :
    s.toData.orbKey s.toData.sig (s.toData.alp d) ∉
      s.toData.baSeg.map (s.toData.orbKey s.toData.sig) := by
  rw [toData_baSeg hs hE] at hd ⊢
  have h0 : s.lst ≠ [] := by
    intro h; rw [h] at hd; simp at hd
  obtain ⟨p, rest, hl⟩ := List.exists_cons_of_ne_nil h0
  have hglast : (s.lst.reverse.map (Sum.inl : ℕ → MDart)).getLast? = some (Sum.inl p) := by
    simp [List.getLast?_map, List.getLast?_reverse, hl]
  rw [hglast] at hd
  have hdp : d = Sum.inl p := (Option.some.inj hd).symm
  subst hdp
  intro hab
  obtain ⟨x, hx, hx2⟩ := List.mem_map.1 hab
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  have hqm : q ∈ s.lst := List.mem_reverse.1 hq
  have hpm : p ∈ s.lst := by rw [hl]; simp
  have hpd : Sum.inl p ∈ s.toData.dom := inl_mem_mdarts (hs.lst_lt p hpm) (hs.isRY_lst hpm)
  have hqd : Sum.inl q ∈ s.toData.dom := inl_mem_mdarts (hs.lst_lt q hqm) (hs.isRY_lst hqm)
  have hap : s.toData.alp (Sum.inl p) ∈ s.toData.dom := (hs.alp_mem hpd).1
  obtain ⟨k, hk⟩ := (orbKey_eq_iff hs.mdarts_nodup (hs.permOn_sig hE) hqd hap).1 hx2
  have h1 := hs.mdartVtx_sig_iter hE (d := Sum.inl q) hqd k
  have hk' : s.sig^[k] (Sum.inl q) = Sum.inl (dartRev p) := hk
  rw [hk'] at h1
  have h2 : s.dtail (dartRev p) = s.dtail q := h1
  have hdh : s.dhead p = s.dtail s.act := by
    have := hs.lchain
    rw [hl] at this
    exact (List.isChain_cons_cons.1 this).1
  have h3 : s.dtail (dartRev p) = s.dhead p := by
    simp [MullinTriangulation.dhead, dartRev_dartRev]
  have hact : s.act = q := by
    refine hs.bdry_tail_inj (by simp [MullinTriangulation.bdry]) (hs.mem_lst_bdry hqm) ?_
    rw [← hdh, ← h3, h2]
  exact hs.act_nmem.2.1 (hact ▸ hqm)

/-- Conjunct 14: the marked half edge is empty or a half edge. -/
theorem WF.toData_ebar (hs : WF s) :
    s.toData.ebar = none ∨ ∃ e ∈ s.toData.dom, s.toData.ebar = some e ∧ s.toData.alp e = e := by
  cases hq : s.upperRight.getLast? with
  | none => left; show s.ebar = none; unfold MullinTriangulation.ebar; rw [hq]; rfl
  | some q =>
    right
    have hqm : q ∈ s.upperRight := List.mem_of_getLast? hq
    simp only [MullinTriangulation.upperRight, List.mem_filter, decide_eq_true_eq] at hqm
    obtain ⟨hqr, hqb⟩ := hqm
    obtain ⟨t, ht⟩ := hs.rst_triOf hqr
    obtain ⟨htm, hdt⟩ := triOf_mem ht
    have hng : s.ng t = dartRev q := by
      symm
      refine (hs.ng_spec htm).2.2 _ hdt ?_
      rw [dcol_dartRev, hqb]; decide
    have hb : s.isBlueTri t = true := by
      unfold MullinTriangulation.isBlueTri
      rw [hng, isRY_dartRev]
      simp [MullinTriangulation.isRY, hqb]
    refine ⟨Sum.inr t.birth, inr_mem_mdarts htm hb, by
      show s.ebar = _
      unfold MullinTriangulation.ebar
      rw [hq]; simp [ht], ?_⟩
    show s.alp (Sum.inr t.birth) = Sum.inr t.birth
    rw [hs.alp_eq_self_iff htm, hng, dartRev_dartRev]
    exact (hs.triOf_eq_none_iff (hs.rst_lt q hqr)).2 (by simp [MullinTriangulation.bdry, hqr])

end DirectedUST.Mullin
