module

public import DirectedUST.Infrastructure.Mullin.Procedure.PopWF
public import DirectedUST.Infrastructure.Mullin.Procedure.Lookup

/-!
# Append-only agreement of lookups under one step of the Mullin procedure

A step appends edges and one triangle and leaves the old darts alone.  This file proves that the
frozen lookups (`dcol`, `dtail`, `isRY`, `ng`, `isBlueTri`, `triOf`, `redV`, `outD`, `tri`, `phi`)
agree on old darts and old triangles.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

/-- `s'` extends `s` by appending the edges `new`, the vertices `vs` and the triangle `T`. -/
structure AppendOnly (s s' : MullinTriangulation) (new : List TEdge) (T : TTri) : Prop where
  edges : s'.edges = s.edges ++ new
  tris : s'.tris = s.tris ++ [T]
  vred : ∃ vs, s'.vred = s.vred ++ vs

/-- Replacing the stretch `M` after `z` by `M'` does not change the cyclic successor of the darts
outside `z :: M`. -/
theorem cycNext_splice {A R M M' : List ℕ} {z d : ℕ} (hnd1 : (A ++ z :: M ++ R).Nodup)
    (hnd2 : (A ++ z :: M' ++ R).Nodup) (hd : d ∈ A ++ R) :
    cycNext (A ++ z :: M' ++ R) d = cycNext (A ++ z :: M ++ R) d := by
  rw [List.mem_append] at hd
  rcases hd with hd | hd
  · obtain ⟨A1, A2, rfl⟩ := List.append_of_mem hd
    cases A2 with
    | nil =>
      have e1 : A1 ++ [d] ++ z :: M' ++ R = A1 ++ d :: z :: (M' ++ R) := by simp
      have e2 : A1 ++ [d] ++ z :: M ++ R = A1 ++ d :: z :: (M ++ R) := by simp
      rw [e1] at hnd2 ⊢
      rw [e2] at hnd1 ⊢
      rw [cycNext_cons_cons hnd1, cycNext_cons_cons hnd2]
    | cons b A3 =>
      have e1 : A1 ++ d :: b :: A3 ++ z :: M' ++ R = A1 ++ d :: b :: (A3 ++ z :: M' ++ R) := by simp
      have e2 : A1 ++ d :: b :: A3 ++ z :: M ++ R = A1 ++ d :: b :: (A3 ++ z :: M ++ R) := by simp
      rw [e1] at hnd2 ⊢
      rw [e2] at hnd1 ⊢
      rw [cycNext_cons_cons hnd1, cycNext_cons_cons hnd2]
  · obtain ⟨R1, R2, rfl⟩ := List.append_of_mem hd
    cases R2 with
    | nil =>
      have e1 : A ++ z :: M' ++ (R1 ++ [d]) = (A ++ z :: M' ++ R1) ++ [d] := by simp
      have e2 : A ++ z :: M ++ (R1 ++ [d]) = (A ++ z :: M ++ R1) ++ [d] := by simp
      rw [e1] at hnd2 ⊢
      rw [e2] at hnd1 ⊢
      rw [cycNext_last hnd1, cycNext_last hnd2]
      cases A <;> simp
    | cons b R3 =>
      have e1 : A ++ z :: M' ++ (R1 ++ d :: b :: R3) = (A ++ z :: M' ++ R1) ++ d :: b :: R3 := by simp
      have e2 : A ++ z :: M ++ (R1 ++ d :: b :: R3) = (A ++ z :: M ++ R1) ++ d :: b :: R3 := by simp
      rw [e1] at hnd2 ⊢
      rw [e2] at hnd1 ⊢
      rw [cycNext_cons_cons hnd1, cycNext_cons_cons hnd2]

/-- The unique predecessor of `a` in a cyclic duplicate-free list. -/
theorem cycNext_eq_imp {A R : List ℕ} {z a d : ℕ} (hnd : (A ++ z :: a :: R).Nodup)
    (hd : d ∈ A ++ z :: a :: R) (h : cycNext (A ++ z :: a :: R) d = a) : d = z := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hd
  rw [cycNext_getElem hnd hi] at h
  have hlen : (A ++ z :: a :: R).length = A.length + 2 + R.length := by simp; omega
  have hmod : (i + 1) % (A ++ z :: a :: R).length < (A ++ z :: a :: R).length := Nat.mod_lt _ (by omega)
  have ha : (A ++ z :: a :: R)[A.length + 1]'(by simp) = a := by simp
  have hinj := (List.Nodup.getElem_inj_iff hnd).1 (h.trans ha.symm)
  have hi' : i = A.length := by
    by_cases hlt : i + 1 < (A ++ z :: a :: R).length
    · rw [Nat.mod_eq_of_lt hlt] at hinj; omega
    · have : i + 1 = (A ++ z :: a :: R).length := by omega
      rw [this, Nat.mod_self] at hinj; omega
  subst hi'
  simp


/-! ### The boundary around the active dart -/

theorem WF.bdry_split {s : MullinTriangulation} (hs : WF s) :
    ∃ A : List ℕ, s.bdry = A ++ s.lst.headD 1 :: s.act :: s.rst := by
  unfold MullinTriangulation.bdry
  cases hl : s.lst with
  | nil => exact ⟨[], by simp⟩
  | cons p rest => exact ⟨1 :: rest.reverse, by simp⟩

theorem WF.phi_z0 {s : MullinTriangulation} (hs : WF s) : s.phi (s.lst.headD 1) = s.act := by
  obtain ⟨A, hA⟩ := hs.bdry_split
  exact hs.phi_bdry_cons hA

theorem WF.act_nmem_tri {s : MullinTriangulation} (hs : WF s) :
    ∀ t ∈ s.tris, s.act ∉ t.darts := by
  intro t ht hmem
  have hb : s.act ∈ s.bdry := by simp [MullinTriangulation.bdry]
  have := (hs.bdry_iff s.act hs.act_lt).1 hb
  exact this (List.mem_flatMap.2 ⟨t, ht, hmem⟩)

/-- The only dart whose face successor is the active dart is the top of the left stack (or `1`). -/
theorem WF.phi_eq_act {s : MullinTriangulation} (hs : WF s) {d : ℕ} (hd : d < 2 * s.edges.length)
    (h : s.phi d = s.act) : d = s.lst.headD 1 := by
  cases ht : s.triOf d with
  | some t =>
    exfalso
    have := hs.phi_mem_tri ht
    rw [h] at this
    exact hs.act_nmem_tri t (triOf_mem ht).1 this
  | none =>
    have hb := (hs.triOf_eq_none_iff hd).1 ht
    rw [hs.phi_of_bdry hd hb] at h
    obtain ⟨A, hA⟩ := hs.bdry_split
    rw [hA] at hb h
    exact cycNext_eq_imp (hA ▸ hs.bdry_nodup) hb h

/-- The darts `inl d` of `M̄` (the red and yellow darts of `t`). -/
def inlDarts (s : MullinTriangulation) : List MDart :=
  ((List.range (2 * s.edges.length)).filter fun d => s.isRY d).map Sum.inl

/-- The half-edge darts `inr j` of `M̄` (one per blue/purple triangle). -/
def inrDarts (s : MullinTriangulation) : List MDart :=
  (s.tris.filter fun t => s.isBlueTri t).map fun t => Sum.inr t.birth

theorem mdarts_eq (s : MullinTriangulation) : s.mdarts = inlDarts s ++ inrDarts s := rfl

variable {s s' : MullinTriangulation} {new : List TEdge} {T : TTri}

namespace AppendOnly

theorem dcol_old (ho : AppendOnly s s' new T) {d : ℕ} (hd : d < 2 * s.edges.length) :
    s'.dcol d = s.dcol d := dcol_of_edges_append s s' new ho.edges (by omega)

theorem dtail_old (ho : AppendOnly s s' new T) {d : ℕ} (hd : d < 2 * s.edges.length) :
    s'.dtail d = s.dtail d := dtail_of_edges_append s s' new ho.edges (by omega)

theorem dhead_old (ho : AppendOnly s s' new T) {d : ℕ} (hd : d < 2 * s.edges.length) :
    s'.dhead d = s.dhead d := dhead_of_edges_append s s' new ho.edges (by omega)

theorem isRY_old (ho : AppendOnly s s' new T) {d : ℕ} (hd : d < 2 * s.edges.length) :
    s'.isRY d = s.isRY d := by
  simp [MullinTriangulation.isRY, ho.dcol_old hd]

theorem edges_le (ho : AppendOnly s s' new T) : s.edges.length ≤ s'.edges.length := by
  rw [ho.edges]; simp

theorem ng_old (hs : WF s) (ho : AppendOnly s s' new T) {t : TTri} (ht : t ∈ s.tris) :
    s'.ng t = s.ng t := by
  unfold MullinTriangulation.ng
  rw [List.find?_congr (p₂ := fun d => s.dcol d != .green)]
  intro d hd
  simp only [ho.dcol_old (hs.tri_lt t ht d hd)]

theorem isBlueTri_old (hs : WF s) (ho : AppendOnly s s' new T) {t : TTri} (ht : t ∈ s.tris) :
    s'.isBlueTri t = s.isBlueTri t := by
  unfold MullinTriangulation.isBlueTri
  rw [ho.ng_old hs ht, ho.isRY_old]
  exact (hs.ng_spec ht |> fun h => hs.tri_lt t ht _ h.1)

theorem triOf_old (ho : AppendOnly s s' new T) {d : ℕ} {t : TTri} (h : s.triOf d = some t) :
    s'.triOf d = some t := by
  unfold MullinTriangulation.triOf at h ⊢
  rw [ho.tris, List.find?_append, h]; rfl

theorem triOf_new (ho : AppendOnly s s' new T) {d : ℕ} (h : s.triOf d = none) :
    s'.triOf d = if d ∈ T.darts then some T else none := by
  unfold MullinTriangulation.triOf at h ⊢
  rw [ho.tris, List.find?_append, h]
  simp only [Option.none_or, List.find?_singleton, TTri.darts, List.mem_cons, List.not_mem_nil,
    or_false]
  by_cases hm : d = T.d1 ∨ d = T.d2 ∨ d = T.d3
  · rcases hm with hm | hm | hm <;> simp [hm]
  · simp only [not_or] at hm
    simp [hm.1, hm.2.1, hm.2.2]

theorem triOf_new_of_nmem (ho : AppendOnly s s' new T) {d : ℕ} (h : s.triOf d = none)
    (hd : d ∉ T.darts) : s'.triOf d = none := by
  simp [ho.triOf_new h, hd]

theorem triOf_new_of_mem (ho : AppendOnly s s' new T) {d : ℕ} (h : s.triOf d = none)
    (hd : d ∈ T.darts) : s'.triOf d = some T := by
  simp [ho.triOf_new h, hd]

theorem phi_old_tri (ho : AppendOnly s s' new T) {d : ℕ} {t : TTri} (h : s.triOf d = some t) :
    s'.phi d = s.phi d := by
  unfold MullinTriangulation.phi
  rw [ho.triOf_old h, h]

/-- Probing agrees on an old dart that is not a dart of the new triangle. -/
theorem nfStop_old (hs : WF s) (ho : AppendOnly s s' new T) {d : ℕ} (hdl : d < 2 * s.edges.length)
    (hd : d ∉ T.darts) : s'.nfStop d = s.nfStop d := by
  unfold MullinTriangulation.nfStop
  cases h : s.triOf d with
  | some t =>
    rw [ho.triOf_old h]
    simp only [ho.isBlueTri_old hs (triOf_mem h).1, ho.isRY_old hdl]
  | none =>
    rw [ho.triOf_new_of_nmem h hd]
    simp only [ho.isRY_old hdl]

theorem redV_old (hs : WF s) (ho : AppendOnly s s' new T) {t : TTri} (ht : t ∈ s.tris) :
    s'.redV t = s.redV t := by
  obtain ⟨vs, hv⟩ := ho.vred
  unfold MullinTriangulation.redV
  have : (t.darts.map s'.dtail) = t.darts.map s.dtail :=
    List.map_congr_left (fun d hd => ho.dtail_old (hs.tri_lt t ht d hd))
  rw [this]
  congr 1
  apply List.find?_congr
  intro v hv'
  simp only [List.mem_map] at hv'
  obtain ⟨d, hd, rfl⟩ := hv'
  have := hs.dtail_lt (hs.tri_lt t ht d hd)
  rw [hv, wf_getElem!_append_left _ _ this]

theorem outD_old (hs : WF s) (ho : AppendOnly s s' new T) {t : TTri} (ht : t ∈ s.tris) :
    s'.outD t = s.outD t := by
  unfold MullinTriangulation.outD
  rw [ho.redV_old hs ht]
  congr 1
  apply List.find?_congr
  intro d hd
  rw [ho.dtail_old (hs.tri_lt t ht d hd)]

theorem tri_old (ho : AppendOnly s s' new T) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ s.tris.length) :
    s'.tri j = s.tri j := by
  unfold MullinTriangulation.tri
  rw [ho.tris]
  exact wf_getElem!_append_left _ _ (by omega)

end AppendOnly

/-! ### The probing source of a dart of `M̄` -/

/-- The dart of `t` whose rotation probe computes `sig d`. -/
def srcOf (s : MullinTriangulation) : MDart → ℕ
  | .inl d => d
  | .inr j => s.outD (s.tri j)

theorem sig_eq_nextFrom_src (s : MullinTriangulation) (d : MDart) :
    s.sig d = s.nextFrom (srcOf s d) := by
  cases d <;> rfl

theorem mem_mdarts_cases {s : MullinTriangulation} {d : MDart} (h : d ∈ s.mdarts) :
    (∃ d0, d = Sum.inl d0 ∧ d0 < 2 * s.edges.length ∧ s.isRY d0 = true) ∨
    (∃ t ∈ s.tris, d = Sum.inr t.birth ∧ s.isBlueTri t = true) := by
  unfold MullinTriangulation.mdarts at h
  rw [List.mem_append] at h
  rcases h with h | h
  · left
    obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 h
    obtain ⟨hd0, hry⟩ := List.mem_filter.1 hd0
    exact ⟨d0, rfl, List.mem_range.1 hd0, hry⟩
  · right
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    obtain ⟨ht, hb⟩ := List.mem_filter.1 ht
    exact ⟨t, ht, rfl, hb⟩

theorem WF.srcOf_spec {s : MullinTriangulation} (hs : WF s) {d : MDart} (h : d ∈ s.mdarts) :
    srcOf s d < 2 * s.edges.length ∧ s.vred[s.dtail (srcOf s d)]! = true := by
  rcases mem_mdarts_cases h with ⟨d0, rfl, hlt, hry⟩ | ⟨t, ht, rfl, hb⟩
  · refine ⟨hlt, ?_⟩
    have : s.dcol d0 = .red ∨ s.dcol d0 = .yellow := by
      simpa [MullinTriangulation.isRY] using hry
    exact (hs.ry_dart hlt this).1
  · obtain ⟨-, -, hs3⟩ := hs.tri_birth_mem ht
    have hspec := hs.blue_tri_spec ht hb
    have heq : srcOf s (Sum.inr t.birth) = s.outD t := by simp [srcOf, hs3]
    rw [heq]
    refine ⟨hs.tri_lt t ht _ hspec.2.1, ?_⟩
    rw [hspec.2.2.1]; exact hspec.1

theorem AppendOnly.srcOf_old {s s' : MullinTriangulation} {new : List TEdge} {T : TTri}
    (hs : WF s) (ho : AppendOnly s s' new T) {d : MDart} (h : d ∈ s.mdarts) :
    srcOf s' d = srcOf s d := by
  rcases mem_mdarts_cases h with ⟨d0, rfl, hlt, hry⟩ | ⟨t, ht, rfl, hb⟩
  · rfl
  · obtain ⟨h1, h2, hs3⟩ := hs.tri_birth_mem ht
    simp only [srcOf]
    rw [ho.tri_old h1 h2, hs3, ho.outD_old hs ht]

end DirectedUST.Mullin
