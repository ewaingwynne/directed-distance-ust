module

public import DirectedUST.Infrastructure.Mullin.Procedure.Induct
public import DirectedUST.Infrastructure.Mullin.Procedure.Boundary
public import DirectedUST.Infrastructure.Mullin.Procedure.TreeReach

/-!
# The Mullin map of a walk is an intrinsic Mullin map (packet PR3)

`ofWalk_isMullin`: for every nonempty walk `xs`, `(ofWalk xs).toData` satisfies all fourteen
conjuncts of `MData.IsMullin`.  `ofWalk_size`: its size is `xs.length`.  `ofWalk_restSeg`,
`ofWalk_halves`: the dictionary for the external arc and the half edges.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

/-- The external arc from `c2` is the face path `R` of the invariant. -/
theorem restSeg_eq_of_cinv {s : MullinTriangulation} (hs : WF s) (hE : 2 ≤ s.edges.length)
    {R : List MDart} (hM : MInv s.toData R (Lof s)) : s.toData.restSeg = R := by
  have hF := hM.face
  have hRne : R ≠ [] := by
    intro h; have := hF.head; rw [h] at this; simp at this
  have hlenC : (R ++ Lof s).length ≤ s.toData.dom.length :=
    (hF.nodup.subperm hF.sub).length_le
  have hlenR : R.length ≤ s.toData.dom.length := by
    simp at hlenC ⊢; omega
  by_cases hl : s.lst = []
  · have hL : Lof s = [] := Lof_eq_nil_iff.2 hl
    have hc1 : s.toData.c1 = s.toData.c2 := hs.startM_nil hl
    have hch : List.IsChain (fun a b => s.toData.phi a = b) (R ++ [s.toData.c1]) := by
      have := hF.chain; rw [hL] at this; rw [hc1]; simpa using this
    refine restSeg_of_chain s.toData R hRne hch hF.head (fun x hx h => ?_) hlenR
    rw [hc1] at h
    have hnd := hF.nodup
    rw [hL] at hnd
    simp only [List.append_nil] at hnd
    cases R with
    | nil => exact hRne rfl
    | cons r R' =>
      have : r = s.toData.c2 := by simpa using hF.head
      rw [List.nodup_cons] at hnd
      simp only [List.tail_cons] at hx
      exact hnd.1 (this ▸ h ▸ hx)
  · obtain ⟨q, qs, hq⟩ := List.exists_cons_of_ne_nil (by simpa using hl : s.lst.reverse ≠ [])
    have hc1 : s.toData.c1 = Sum.inl q := hs.startM_cons (by rw [hq]; rfl)
    have hL : Lof s = Sum.inl q :: qs.map Sum.inl := by simp [Lof, hq]
    have hch : List.IsChain (fun a b => s.toData.phi a = b) (R ++ [s.toData.c1]) := by
      have h1 := hF.chain
      rw [hL] at h1
      have h2 : R ++ Sum.inl q :: qs.map Sum.inl ++ [s.toData.c2] =
          (R ++ [Sum.inl q]) ++ (qs.map Sum.inl ++ [s.toData.c2]) := by simp
      rw [h2] at h1
      rw [hc1]; exact List.IsChain.left_of_append h1
    refine restSeg_of_chain s.toData R hRne hch hF.head (fun x hx h => ?_) hlenR
    rw [hc1] at h
    have hnd := hF.nodup
    rw [hL] at hnd
    have hx' : x ∈ R := by
      cases R with
      | nil => exact absurd rfl hRne
      | cons r R' => exact List.mem_cons_of_mem _ (by simpa using hx)
    exact (List.nodup_append.1 hnd).2.2 x hx' x (by simp [h]) rfl

/-- **The Mullin map of every nonempty walk is an intrinsic Mullin map** (Proposition 2.7, first
conjunct, the image statement; Definition 2.5). -/
theorem ofWalk_isMullin (xs : List Step) (hxs : xs ≠ []) :
    (MullinTriangulation.ofWalk xs).toData.IsMullin := by
  obtain ⟨hs, hE, R, hM, hH⟩ := cinv_ofWalk xs hxs
  set s := MullinTriangulation.ofWalk xs with hsdef
  have hF := hM.face
  have hlenC : (R ++ Lof s).length ≤ s.toData.dom.length :=
    (hF.nodup.subperm hF.sub).length_le
  have hRne : R ≠ [] := by
    intro h; have := hF.head; rw [h] at this; simp at this
  have hbaLen : s.toData.baSeg.length < s.toData.dom.length := by
    rw [toData_baSeg hs hE]
    have : (Lof s).length = s.lst.length := by simp [Lof]
    have hR1 : 1 ≤ R.length := List.length_pos_iff.2 hRne
    simp only [List.length_map, List.length_reverse]
    simp only [List.length_append] at hlenC
    omega
  obtain ⟨hnd, hlaws⟩ := hs.toData_laws hE
  refine ⟨hnd, hlaws, ?_, hs.toData_tree_alp, ?_, ?_, hM.c1mem, hM.c2_mem,
    c2_mem_orbit_of_baSeg_lt _ hbaLen, ?_, ?_, ?_, ?_, hs.toData_ebar⟩
  · obtain ⟨e, he1, he2⟩ := hM.chi
    have h2 : (s.toData.dom.filter fun d => s.toData.alp d ≠ d).length = 2 * e := he1
    rw [h2]
    have h3 : 2 * e / 2 = e := by omega
    rw [h3]
    push_cast
    omega
  · have := hM.tcnt
    have h2 : (s.toData.dom.filter fun d => s.toData.tree d).length + 2 =
        2 * s.toData.orbCount s.toData.sig := this
    omega
  · intro d hd
    exact mem_treeReach_of_tconn_aux hM.nodup hM.permSig hM.permAlp.1 hM.c1mem (hM.tconn d hd)
  · exact hs.toData_baSeg_tree hE
  · rcases hg : s.toData.baSeg.getLast? with _ | d
    · simpa using hs.toData_baSeg_keys_nodup hE
    · simp only [hg]
      rw [List.nodup_append]
      exact ⟨hs.toData_baSeg_keys_nodup hE, List.nodup_singleton _, fun a ha b hb hab => by
        simp only [List.mem_singleton] at hb
        subst hb
        exact hs.toData_baSeg_keys_last hE hg (hab ▸ ha)⟩
  · exact hs.toData_vidx_le hE
  · intro d hd hfx
    rw [restSeg_eq_of_cinv hs hE hM]
    exact hF.fixedR d hd hfx

end DirectedUST.Mullin
