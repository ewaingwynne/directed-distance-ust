module

public import DirectedUST.Infrastructure.Mullin.Infinite.Monotone
public import DirectedUST.Infrastructure.Mullin.Infinite.CutVertex

/-!
# Restriction of later-stage arrows at a critical time (packet INF-A4, addendum)

`arr_restrict_critical`: if `n` is a critical time and `a ≠ b` are vertices of `m_{0,n}`, then every
arrow `a → b` of a later stage `N ≥ n` is already an arrow of stage `n`.  The dart of such an arrow
is an old dart (new darts have both endpoints in `{u_n} ∪ new`, `CutInvT`), its `alp`, tree
indicator, tail and head are those of stage `n`, the contour of stage `n` is a prefix of that of
stage `N` and contains every old non-tree dart, and the boundary arc of stage `N` is that of stage
`n` extended by new darts (the left stack of a critical stage is a suffix of all later left stacks).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {S T : MullinTriangulation}

theorem isRY_ext {E : List TEdge} (h : T.edges = S.edges ++ E) {d : ℕ}
    (hd : d < 2 * S.edges.length) : T.isRY d = S.isRY d := by
  unfold MullinTriangulation.isRY; rw [dcol_ext h hd]

theorem isBlueTri_ext (hS : WF S) {E : List TEdge} (h : T.edges = S.edges ++ E) {t : TTri}
    (ht : t ∈ S.tris) : T.isBlueTri t = S.isBlueTri t := by
  unfold MullinTriangulation.isBlueTri
  rw [ng_ext hS h ht, isRY_ext h (hS.tri_lt t ht _ (hS.ng_spec ht).1)]

/-- Tails of old darts are the same at a later stage of a critical extension. -/
theorem tailM_ext (hS : WF S) (hI : CutInvT S T) {y : MDart} (hy : y ∈ S.mdarts) :
    T.tailM y = S.tailM y := by
  obtain ⟨E0, hE0⟩ := hI.edges_pre
  obtain ⟨N0, hN0⟩ := hI.tris_pre
  obtain ⟨V0, hV0⟩ := hI.vred_pre
  rcases mem_mdarts_cases hy with ⟨d0, rfl, hlt, -⟩ | ⟨t, ht, rfl, -⟩
  · simp only [MullinTriangulation.tailM]
    exact dtail_ext hE0 hlt
  · obtain ⟨h1, h2, h3⟩ := hS.tri_birth_mem ht
    simp only [MullinTriangulation.tailM]
    rw [tri_ext hN0 h1 h2, h3, redV_ext hS hE0 hV0.symm ht]

theorem mdart_inl_new_ends (hI : CutInvT S T) {d : ℕ} (hd : d < 2 * T.edges.length)
    (hry : T.dcol d = .red ∨ T.dcol d = .yellow) (hnew : ¬ d < 2 * S.edges.length) :
    IsNewOrCut S (T.dtail d) ∧ IsNewOrCut S (T.dhead d) := by
  have hge : S.edges.length ≤ d / 2 := by omega
  have hmem := getElem!_mem_drop hge (i := d / 2) (l := T.edges) (by omega)
  obtain ⟨hc, hends⟩ := dart_edge T d
  have hnew' := hI.edges_new _ hmem (by rw [← hc]; exact hry)
  rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact hnew'
  · rw [h1, h2]; exact ⟨hnew'.2, hnew'.1⟩

theorem mdart_inr_new_ends (hS : WF S) (hT : WF T) (hI : CutInvT S T) {j : ℕ}
    (hj1 : 1 ≤ j) (hjT : j ≤ T.tris.length) (hold' : S.tris.length < j) :
    IsNewOrCut S (T.redV (T.tri j)) ∧ IsNewOrCut S (T.tailM (T.alp (.inr j))) := by
  obtain ⟨N0, hN0⟩ := hI.tris_pre
  have hmem : T.tri j ∈ T.tris.drop S.tris.length := by
    unfold MullinTriangulation.tri
    exact getElem!_mem_drop (by omega) (by omega)
  refine ⟨hI.tris_new _ hmem, ?_⟩
  obtain ⟨j', hj'⟩ := alp_inr_eq T j
  rw [hj']
  show IsNewOrCut S (T.redV (T.tri j'))
  simp only [MullinTriangulation.alp] at hj'
  cases hto : T.triOf (dartRev (T.ng (T.tri j))) with
  | none => rw [hto] at hj'; simp at hj'; subst hj'; exact hI.tris_new _ hmem
  | some t' =>
    rw [hto] at hj'
    simp only [Sum.inr.injEq] at hj'
    subst hj'
    obtain ⟨ht', hdart⟩ := triOf_mem hto
    have hng := hI.tris_ng_new _ hmem
    have hge := dartRev_ge hng
    have ht'N : t' ∈ T.tris.drop S.tris.length := by
      have h' := ht'
      rw [hN0, List.mem_append] at h'
      rw [hN0, List.drop_left]
      rcases h' with h | h
      · exfalso
        have := hS.tri_lt t' h _ hdart
        omega
      · exact h
    rw [(hT.tri_birth_mem ht').2.2]
    exact hI.tris_new _ ht'N

/-- A dart of a later stage joining two distinct vertices of the critical stage is an old dart, with
the same `alp` and tree indicator. -/
theorem old_of_ends (hS : WF S) (hT : WF T) (hI : CutInvT S T) {x : MDart} (hx : x ∈ T.mdarts)
    {a b : ℕ} (hab : a ≠ b) (ha : IsVertT S a) (hb : IsVertT S b) (hta : T.tailM x = a)
    (hhb : T.headM x = b) :
    x ∈ S.mdarts ∧ T.alp x = S.alp x ∧ T.inT x = S.inT x := by
  obtain ⟨E0, hE0⟩ := hI.edges_pre
  have hu : ∀ {v : ℕ}, IsVertT S v → IsNewOrCut S v → v = S.u := fun {v} hv hn => by
    by_contra h; exact not_isVertT_of_newOrCut hS hn h hv
  rcases mem_mdarts_cases hx with ⟨d0, rfl, hlt, hry⟩ | ⟨t, ht, rfl, hbl⟩
  · have hry' : T.dcol d0 = .red ∨ T.dcol d0 = .yellow := by
      unfold MullinTriangulation.isRY at hry
      simpa using hry
    by_cases hold : d0 < 2 * S.edges.length
    · have hry2 : S.isRY d0 = true := by rw [← isRY_ext hE0 hold]; exact hry
      exact ⟨inl_mem_mdarts hold hry2, rfl, by simp [MullinTriangulation.inT, isRY_ext hE0 hold]⟩
    · exfalso
      obtain ⟨h1, h2⟩ := mdart_inl_new_ends hI hlt hry' hold
      exact hab ((hu ha (hta ▸ h1)).trans (hu hb (hhb ▸ h2)).symm)
  · obtain ⟨h1, h2, h3⟩ := hT.tri_birth_mem ht
    by_cases hold : t.birth ≤ S.tris.length
    · obtain ⟨hm1, hm2⟩ := hS.tri_mem h1 hold
      obtain ⟨N0, hN0⟩ := hI.tris_pre
      have htS : t = S.tri t.birth := by
        rw [tri_ext hN0 h1 hold] at h3; exact h3.symm
      have hbl' : S.isBlueTri (S.tri t.birth) = true := by
        rw [← isBlueTri_ext hS hE0 hm1, ← htS]; exact hbl
      have hmem : Sum.inr (S.tri t.birth).birth ∈ S.mdarts := inr_mem_mdarts hm1 hbl'
      rw [hm2] at hmem
      refine ⟨hmem, ?_, rfl⟩
      obtain ⟨j', hj'⟩ := alp_inr_eq T t.birth
      rw [hj', hI.alp_old t.birth h1 hold j' hj']
    · exfalso
      obtain ⟨n1, n2⟩ := mdart_inr_new_ends hS hT hI h1 h2 (by omega)
      have hh : T.headM (Sum.inr t.birth) = T.tailM (T.alp (.inr t.birth)) := rfl
      have ht1 : T.tailM (Sum.inr t.birth) = T.redV (T.tri t.birth) := rfl
      exact hab ((hu ha (hta ▸ ht1 ▸ n1)).trans (hu hb (hhb ▸ hh ▸ n2)).symm)

theorem contour_ofWalk_prefix (xs zs : List Step) (hxs : xs ≠ []) :
    (MullinTriangulation.ofWalk xs).toData.contour <+:
      (MullinTriangulation.ofWalk (xs ++ zs)).toData.contour := by
  induction zs using List.reverseRecOn with
  | nil => simp
  | append_singleton zs z ih =>
    rw [← List.append_assoc,
      contour_ofWalk_append _ _ (List.append_ne_nil_of_left_ne_nil hxs _)]
    exact ih.trans (List.prefix_append _ _)

/-- Old darts in the boundary arc of a later stage of a critical extension lie in the old arc. -/
theorem baSeg_old_of_critical (xs zs : List Step) (hc : IsCriticalAt xs) {y : MDart}
    (hy : y ∈ (MullinTriangulation.ofWalk xs).mdarts)
    (hb : y ∈ (MullinTriangulation.ofWalk (xs ++ zs)).toData.baSeg) :
    y ∈ (MullinTriangulation.ofWalk xs).toData.baSeg := by
  have hI := cutInvT_append xs zs hc.1 hc.2
  obtain ⟨Rs, hRs, hRge, -⟩ := hI.lst_suffix
  rw [ofWalk_baSeg] at hb ⊢
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
  rw [hRs, List.mem_reverse, List.mem_append] at hq
  rcases hq with hq | hq
  · exfalso
    have := hRge q hq
    rcases mem_mdarts_cases hy with ⟨e, he, hlt, -⟩ | ⟨t, -, he, -⟩
    · cases he; omega
    · cases he
  · exact List.mem_map.2 ⟨q, List.mem_reverse.2 hq, rfl⟩

theorem baSeg_sub_of_critical (xs zs : List Step) (hc : IsCriticalAt xs) {y : MDart}
    (hb : y ∈ (MullinTriangulation.ofWalk xs).toData.baSeg) :
    y ∈ (MullinTriangulation.ofWalk (xs ++ zs)).toData.baSeg := by
  have hI := cutInvT_append xs zs hc.1 hc.2
  obtain ⟨Rs, hRs, -⟩ := hI.lst_suffix
  rw [ofWalk_baSeg] at hb ⊢
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
  rw [hRs]
  exact List.mem_map.2 ⟨q, List.mem_reverse.2 (List.mem_append_right _ (List.mem_reverse.1 hq)), rfl⟩

theorem mem_contour_of_not_tree {D : Type} [DecidableEq D] {m : MData D} (hM : m.IsMullin) {d : D}
    (hd : d ∈ m.dom) (ht : ¬ m.tree d = true) : d ∈ m.contour := by
  rw [IsMullin.mem_contour_iff hM hd]
  intro h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
  exact ht (hM.tree_alp (hM.baSeg_subset_dom hb) (hM.tree_baSeg b hb))

theorem arr_restrict_of_append (xs zs : List Step) (hc : IsCriticalAt xs) {a b : ℕ}
    (hab : Arr (xs ++ zs) a b) (ha : IsVert xs a) (hb : IsVert xs b) (hne : a ≠ b) :
    Arr xs a b := by
  by_cases hxs : xs = []
  · subst hxs
    have key : ∀ v, IsVert [] v → v = 0 := by
      intro v hv
      rcases hv with h | h
      · exact h
      · have : (MullinTriangulation.ofWalk []).vred = [true, false] := rfl
        rw [this] at h
        rcases v with _ | _ | v <;> simp at h ⊢
    exact absurd ((key a ha).trans (key b hb).symm) hne
  have hS := ofWalk_wf xs
  have hT := ofWalk_wf (xs ++ zs)
  have hI := cutInvT_append xs zs hc.1 hc.2
  have hM := ofWalk_isMullin xs hxs
  obtain ⟨x, hx, hta, hhb⟩ := hab
  have hxT := orientation_subset_mdarts _ hx
  obtain ⟨hxS, halp, hin⟩ := old_of_ends hS hT hI hxT hne ha hb hta hhb
  have hald : (MullinTriangulation.ofWalk xs).alp x ∈ (MullinTriangulation.ofWalk xs).mdarts := hM.alp_mem hxS
  refine ⟨x, ?_, ?_, ?_⟩
  · -- orientation
    have hxo : x ∈ (MullinTriangulation.ofWalk (xs ++ zs)).toData.orient := hx
    simp only [MData.orient, List.mem_filter] at hxo
    obtain ⟨-, hxo'⟩ := hxo
    show x ∈ (MullinTriangulation.ofWalk xs).toData.orient
    simp only [MData.orient, List.mem_filter]
    refine ⟨hxS, ?_⟩
    have hbaf : ∀ y ∈ (MullinTriangulation.ofWalk xs).mdarts, y ∈ (MullinTriangulation.ofWalk (xs ++ zs)).toData.baSeg → y ∈ (MullinTriangulation.ofWalk xs).toData.baSeg :=
      fun y hy hb => baSeg_old_of_critical xs zs hc hy hb
    obtain ⟨r, hr⟩ := contour_ofWalk_prefix xs zs hxs
    have halp' : (MullinTriangulation.ofWalk (xs ++ zs)).toData.alp x = (MullinTriangulation.ofWalk xs).toData.alp x := halp
    by_cases ht : (MullinTriangulation.ofWalk xs).toData.tree x = true
    · have htT : (MullinTriangulation.ofWalk (xs ++ zs)).toData.tree x = true := by
        have : (MullinTriangulation.ofWalk (xs ++ zs)).inT x = (MullinTriangulation.ofWalk xs).inT x := hin
        exact this.trans ht
      simp only [ht, htT, ↓reduceIte, halp'] at hxo' ⊢
      have P : x ∈ (MullinTriangulation.ofWalk (xs ++ zs)).toData.baSeg ∨ (MullinTriangulation.ofWalk xs).toData.alp x ∉ (MullinTriangulation.ofWalk (xs ++ zs)).toData.baSeg := by simpa using hxo'
      suffices h : x ∈ (MullinTriangulation.ofWalk xs).toData.baSeg ∨ (MullinTriangulation.ofWalk xs).toData.alp x ∉ (MullinTriangulation.ofWalk xs).toData.baSeg by simpa using h
      rcases P with h | h
      · exact Or.inl (hbaf x hxS h)
      · exact Or.inr (fun h' => h (baSeg_sub_of_critical xs zs hc h'))
    · have htT : ¬ (MullinTriangulation.ofWalk (xs ++ zs)).toData.tree x = true := fun h =>
        ht (by
          have : (MullinTriangulation.ofWalk (xs ++ zs)).inT x =
            (MullinTriangulation.ofWalk xs).inT x := hin
          exact this.symm.trans h)
      simp only [htT, Bool.false_eq_true, ↓reduceIte, halp'] at hxo'
      simp only [ht, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hne', hlt⟩ := Bool.and_eq_true_iff.1 hxo'
      have hxc : x ∈ (MullinTriangulation.ofWalk xs).toData.contour :=
        mem_contour_of_not_tree hM hxS ht
      have hac : (MullinTriangulation.ofWalk xs).toData.alp x ∈
          (MullinTriangulation.ofWalk xs).toData.contour := by
        refine mem_contour_of_not_tree hM hald (fun h => ht ?_)
        have := hM.tree_alp hald h
        have e : (MullinTriangulation.ofWalk xs).toData.alp
            ((MullinTriangulation.ofWalk xs).alp x) = x := (hM.2.1 x hxS).2.2.2.1
        rwa [e] at this
      rw [Bool.and_eq_true_iff]
      refine ⟨hne', ?_⟩
      have hlt' := of_decide_eq_true hlt
      rw [← hr] at hlt'
      let _ : BEq MDart := instBEqOfDecidableEq
      have e1 := List.idxOf_append_of_mem (l₂ := r) hxc
      have e2 := List.idxOf_append_of_mem (l₂ := r) hac
      exact decide_eq_true (lt_of_eq_of_lt e1.symm (lt_of_lt_of_eq hlt' e2))
  · rw [← hta]; exact (tailM_ext hS hI hxS).symm
  · rw [← hhb]
    unfold MullinTriangulation.headM
    rw [halp]
    exact (tailM_ext hS hI hald).symm

/-- **Restriction at a critical time.** If `n` is a critical time, an arrow of a later stage `N ≥ n`
between two distinct vertices of `m_{0,n}` is already an arrow of stage `n`. -/
theorem arr_restrict_critical (Z : ℕ → Step) {n N : ℕ} (hn : IsCriticalAt (prefixList Z n))
    (hnN : n ≤ N) {a b : ℕ} (hab : Arr (prefixList Z N) a b) (ha : IsVert (prefixList Z n) a)
    (hb : IsVert (prefixList Z n) b) (hne : a ≠ b) : Arr (prefixList Z n) a b := by
  obtain ⟨zs, hzs⟩ := prefixList_append_of_le Z hnN
  rw [hzs] at hab
  exact arr_restrict_of_append _ zs hn hab ha hb hne

end DirectedUST.Mullin
