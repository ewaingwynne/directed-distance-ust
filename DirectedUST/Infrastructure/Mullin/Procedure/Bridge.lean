module

public import DirectedUST.Infrastructure.Mullin.Procedure.StepInv
public import DirectedUST.Infrastructure.Mullin.Procedure.RotLaws
public import DirectedUST.Infrastructure.Mullin.Procedure.SurgeryStep
public import DirectedUST.Infrastructure.Mullin.Procedure.SurgeryDict

/-!
# The concrete invariant of the Mullin procedure (packet PR3)

`CInv s` is the abstract invariant `MInv` for the Mullin map of the triangulation `s`, together
with the dictionary for the half edges: the half edges on the external face, read from `c2`, are
`halves = rst.map hOf`.  The one-step lemmas `cinv_pushL`, `cinv_pushR`, `cinv_popL`,
`cinv_popR` combine the surgery lemmas of packet PR2 with the abstract step lemmas.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

/-- The half edge of the triangle across the dart `q` (of the right stack). -/
def hOf (s : MullinTriangulation) (q : ℕ) : MDart :=
  match s.triOf (dartRev q) with
  | some t => Sum.inr t.birth
  | none => Sum.inr 0

/-- The arc `ba` as a list of darts of `M̄`. -/
def Lof (s : MullinTriangulation) : List MDart := s.lst.reverse.map Sum.inl

/-- The concrete invariant. -/
def CInv (s : MullinTriangulation) : Prop :=
  WF s ∧ 2 ≤ s.edges.length ∧ ∃ R : List MDart, MInv s.toData R (Lof s) ∧
    R.filter (fun x => decide (s.alp x = x)) = s.rst.map (hOf s)

variable {s s' : MullinTriangulation}

theorem Lof_eq_nil_iff : Lof s = [] ↔ s.lst = [] := by simp [Lof]

theorem hOf_old {new : List TEdge} {T : TTri} (hs : WF s) (ho : AppendOnly s s' new T) {q : ℕ}
    (hq : q ∈ s.rst) : hOf s' q = hOf s q := by
  obtain ⟨t, ht⟩ := hs.rst_triOf hq
  unfold hOf
  rw [ho.triOf_old ht, ht]

theorem inr_new_nmem (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1) :
    Sum.inr j ∉ s.mdarts := by
  intro h
  rcases mem_mdarts_cases h with ⟨d0, hd, -⟩ | ⟨t, ht, hd, -⟩
  · exact absurd hd (by simp)
  · have := (hs.tri_birth_mem ht).2.1
    have e : j = t.birth := Sum.inr.inj hd
    omega

theorem inl_new_nmem (hs : WF s) {d : ℕ} (hd : 2 * s.edges.length ≤ d) :
    Sum.inl d ∉ s.mdarts := by
  intro h
  rcases mem_mdarts_cases h with ⟨d0, hd0, hlt, -⟩ | ⟨t, ht, hd0, -⟩
  · have : d = d0 := Sum.inl.inj hd0
    omega
  · exact absurd hd0 (by simp)

theorem sig_old_of_disj {m m' : MData MDart} {n : MDart} (hs : PermOn m' m'.sig)
    (hn' : n ∈ m'.dom) (hd' : ∀ d ∈ m.dom, d ∈ m'.dom) (hn : n ∉ m.dom)
    (hdisj : ∀ d ∈ m.dom, m'.sig d = m.sig d ∨ (m.sig d = m.c2 ∧ m'.sig d = n))
    (hnew : m'.sig n = m.c2) : ∀ d ∈ m.dom, m'.sig d = redir m.sig m.c2 n d := by
  intro d hd
  have hne : d ≠ n := fun h => hn (h ▸ hd)
  rw [redir_old hne]
  by_cases h : m.sig d = m.c2
  · rw [if_pos h]
    rcases hdisj d hd with h1 | ⟨-, h2⟩
    · exfalso
      exact hne (hs.2 d (hd' d hd) n hn' (by rw [h1, h, hnew]))
    · exact h2
  · rw [if_neg h]
    rcases hdisj d hd with h1 | ⟨h2, -⟩
    · exact h1
    · exact absurd h2 h

theorem cinv_pushR (hI : CInv s) {j : ℕ} (hj : j = s.tris.length + 1) {c : EdgeColor}
    (hc : c = .blue ∨ (c = .purple ∧ ∀ q ∈ s.rst.head?, s.dcol q ≠ .blue)) :
    CInv (s.pushR j c) := by
  obtain ⟨hs, hE, R, hM, hH⟩ := hI
  have hs' := pushR_wf hs hj hc
  have hE' : 2 ≤ (s.pushR j c).edges.length := by
    have := pushR_edges_length s j c; omega
  obtain ⟨hd0, hd1, halp, halpn, htree, htreen, hsig, hsign, hc2, hc1a, hc1b, -, -⟩ :=
    pushR_toData hs hE hj hc
  have hdom : (s.pushR j c).toData.dom = s.toData.dom ++ [Sum.inr j] := by
    rw [hd1, hd0]; simp
  have hnmem : Sum.inr j ∉ s.toData.dom := inr_new_nmem hs hj
  have hCorner : Corner s.toData (s.pushR j c).toData (Sum.inr j) :=
    ⟨hnmem, sig_old_of_disj (hs'.permOn_sig hE') (by rw [hdom]; simp)
      (fun d hd => by rw [hdom]; simp [hd]) hnmem hsig hsign, hsign⟩
  have hM' := inv_pushR (m' := (s.pushR j c).toData) hM (by rw [hdom]) hCorner halp halpn htree
    htreen hc2 ⟨fun hL => hc1a (Lof_eq_nil_iff.1 hL),
      fun hL => hc1b (fun h => hL (Lof_eq_nil_iff.2 h))⟩
  refine ⟨hs', hE', Sum.inr j :: R, hM', ?_⟩
  have hRc : R.filter (fun x => decide ((s.pushR j c).alp x = x)) =
      R.filter (fun x => decide (s.alp x = x)) :=
    List.filter_congr (fun x hx => by
      have := hM.face.sub x (List.mem_append_left _ hx)
      simp only [decide_eq_decide]
      exact by rw [show (s.pushR j c).alp x = s.alp x from halp x this])
  have hh0 : hOf (s.pushR j c) (2 * s.edges.length) = Sum.inr j := by
    unfold hOf
    rw [dartRev_even, pushR_triOf_T hs j c (Or.inr (Or.inl rfl))]
  have hrst : (s.pushR j c).rst = (2 * s.edges.length) :: s.rst := rfl
  rw [hrst, List.map_cons, hh0, List.filter_cons, if_pos (decide_eq_true
    (show (s.pushR j c).alp (Sum.inr j) = Sum.inr j from halpn)), hRc, hH]
  congr 1
  exact (List.map_congr_left (fun q hq => (hOf_old hs (pushR_appendOnly s j c) hq).symm))

theorem cinv_pushL (hI : CInv s) {j : ℕ} (hj : j = s.tris.length + 1) {c : EdgeColor}
    (hc : c = .red ∨ (c = .yellow ∧ ∀ p ∈ s.lst.head?, s.dcol p ≠ .red)) :
    CInv (s.pushL j c) := by
  obtain ⟨hs, hE, R, hM, hH⟩ := hI
  have hs' := pushL_wf hs hj hc
  have hE' : 2 ≤ (s.pushL j c).edges.length := by
    have := pushL_edges_length s j c; omega
  obtain ⟨hd0, hd1, halp, halp0, halp1, htree, htree0, htree1, hsig, hsig0, hsig1, hc2, hc1a,
    hc1b, -, -⟩ := pushL_toData hs hE hj hc
  set E := s.edges.length with hEdef
  have hdom : (s.pushL j c).toData.dom.Perm (s.toData.dom ++ [Sum.inl (2 * E), Sum.inl (2 * E + 1)]) := by
    rw [hd1, hd0]
    simpa [List.append_assoc] using
      List.Perm.append_left (inlDarts s) (List.perm_append_comm (l₁ := [Sum.inl (2 * E),
        Sum.inl (2 * E + 1)]) (l₂ := inrDarts s))
  have hn0 : Sum.inl (2 * E) ∉ s.toData.dom := inl_new_nmem hs (by omega)
  have hn1 : Sum.inl (2 * E + 1) ∉ s.toData.dom := inl_new_nmem hs (by omega)
  have hn0' : Sum.inl (2 * E) ∈ (s.pushL j c).toData.dom := hdom.mem_iff.2 (by simp)
  have hCorner : Corner s.toData (s.pushL j c).toData (Sum.inl (2 * E)) :=
    ⟨hn0, sig_old_of_disj (hs'.permOn_sig hE') hn0' (fun d hd => hdom.mem_iff.2 (List.mem_append_left _ hd))
      hn0 hsig hsig0, hsig0⟩
  have hM' := inv_pushL (m' := (s.pushL j c).toData) hM hdom hCorner hn1
    (by simp) hsig1 halp halp0 halp1 htree htree0 htree1 hc2
    ⟨fun hL => hc1a (Lof_eq_nil_iff.1 hL), fun hL => hc1b (fun h => hL (Lof_eq_nil_iff.2 h))⟩
  have hL : Lof (s.pushL j c) = Lof s ++ [Sum.inl (2 * E)] := by
    simp [Lof, MullinTriangulation.pushL, hEdef]
  refine ⟨hs', hE', Sum.inl (2 * E + 1) :: R, by rw [hL]; exact hM', ?_⟩
  have hRc : R.filter (fun x => decide ((s.pushL j c).alp x = x)) =
      R.filter (fun x => decide (s.alp x = x)) :=
    List.filter_congr (fun x hx => by
      have := hM.face.sub x (List.mem_append_left _ hx)
      simp only [decide_eq_decide]
      exact by rw [show (s.pushL j c).alp x = s.alp x from halp x this])
  have hnf : ¬ ((s.pushL j c).alp (Sum.inl (2 * E + 1)) = Sum.inl (2 * E + 1)) := by
    have : (s.pushL j c).alp (Sum.inl (2 * E + 1)) = Sum.inl (2 * E) := halp1
    rw [this]; simp
  rw [List.filter_cons_of_neg (by simpa using hnf), hRc, hH]
  exact (List.map_congr_left (fun q hq => (hOf_old hs (pushL_appendOnly s j c) hq).symm))

theorem cinv_popL (hI : CInv s) {j : ℕ} (hj : j = s.tris.length + 1) {p : ℕ} {rest : List ℕ}
    (hl : s.lst = p :: rest) (hp : s.dcol p = .red) : CInv (s.popL j p rest) := by
  obtain ⟨hs, hE, R, hM, hH⟩ := hI
  have hs' := popL_wf hs hj hl hp
  have hE' : 2 ≤ (s.popL j p rest).edges.length := by
    have := popL_edges_length s j p rest; omega
  obtain ⟨hdom, halp, hsig, htree, hc1, hc2, -, -⟩ := popL_toData hs hE hj hl hp
  have hL : Lof s = Lof (s.popL j p rest) ++ [Sum.inl p] := by
    simp [Lof, hl, MullinTriangulation.popL]
  have hM' := inv_popL (m' := (s.popL j p rest).toData) hM hL hdom hsig halp htree hc2 hc1
  refine ⟨hs', hE', Sum.inl p :: R, hM', ?_⟩
  have hRc : R.filter (fun x => decide ((s.popL j p rest).alp x = x)) =
      R.filter (fun x => decide (s.alp x = x)) :=
    List.filter_congr (fun x hx => by
      have := hM.face.sub x (List.mem_append_left _ hx)
      simp only [decide_eq_decide]
      exact by rw [show (s.popL j p rest).alp x = s.alp x from halp x this])
  have hnf : ¬ ((s.popL j p rest).alp (Sum.inl p) = Sum.inl p) := by
    show ¬ (Sum.inl (dartRev p) = Sum.inl p)
    simpa using dartRev_ne p
  rw [List.filter_cons_of_neg (by simpa using hnf), hRc, hH]
  exact (List.map_congr_left (fun q hq => (hOf_old hs (popL_appendOnly s j p rest) hq).symm))

theorem cinv_popR (hI : CInv s) {j : ℕ} (hj : j = s.tris.length + 1) {q : ℕ} {rest : List ℕ}
    (hrst : s.rst = q :: rest) (hq : s.dcol q = .blue) : CInv (s.popR j q rest) := by
  obtain ⟨hs, hE, R, hM, hH⟩ := hI
  have hs' := popR_wf hs hj hrst hq
  have hE' : 2 ≤ (s.popR j q rest).edges.length := by
    have := popR_edges_length s j q rest; omega
  obtain ⟨hd0, hd1, hnone, hsome, htree, htreen, hsig, hsign, hc2, hc1a, hc1b, -, -, -⟩ :=
    popR_toData hs hE hj hrst hq
  obtain ⟨t', ht'⟩ := hs.rst_triOf (q := q) (by rw [hrst]; simp)
  obtain ⟨hmemh, hfixh, halph, halpn, halpo⟩ := hsome t' ht'
  set h : MDart := Sum.inr t'.birth with hhdef
  have hdom : (s.popR j q rest).toData.dom = s.toData.dom ++ [Sum.inr j] := by
    rw [hd1, hd0]; simp
  have hnmem : Sum.inr j ∉ s.toData.dom := inr_new_nmem hs hj
  have hCorner : Corner s.toData (s.popR j q rest).toData (Sum.inr j) :=
    ⟨hnmem, sig_old_of_disj (hs'.permOn_sig hE') (by rw [hdom]; simp)
      (fun d hd => by rw [hdom]; simp [hd]) hnmem hsig hsign, hsign⟩
  -- the half edge `h` is the first fixed dart of `R`
  have hh1 : s.rst.map (hOf s) = h :: rest.map (hOf s) := by
    rw [hrst, List.map_cons]
    unfold hOf
    rw [ht']
  rw [hh1] at hH
  obtain ⟨P, Q, hRPQ, hP, hfx, hQ⟩ := List.filter_eq_cons_iff.1 hH
  have hPfix : ∀ a ∈ P, s.toData.alp a ≠ a := fun a ha h' => hP a ha (decide_eq_true h')
  have hhfix : s.toData.alp h = h := hfixh
  have hth : s.toData.tree h = false := rfl
  subst hRPQ
  have hM' := inv_popR (m' := (s.popR j q rest).toData) hM (by rw [hdom]) hCorner hPfix hhfix hth
    halpo halph halpn htree htreen hc2 ⟨fun hL => hc1a (Lof_eq_nil_iff.1 hL),
      fun hL => hc1b (fun h => hL (Lof_eq_nil_iff.2 h))⟩
  refine ⟨hs', hE', Sum.inr j :: Q, hM', ?_⟩
  have hndR : (P ++ h :: Q).Nodup := (List.nodup_append.1 hM.face.nodup).1
  have hhQ : h ∉ Q := (List.nodup_cons.1 (List.nodup_append.1 hndR).2.1).1
  have hRc : Q.filter (fun x => decide ((s.popR j q rest).alp x = x)) =
      Q.filter (fun x => decide (s.alp x = x)) :=
    List.filter_congr (fun x hx => by
      have := hM.face.sub x (by simp [hx])
      have hxh : x ≠ h := fun e => hhQ (e ▸ hx)
      simp only [decide_eq_decide]
      exact by rw [show (s.popR j q rest).alp x = s.alp x from halpo x this hxh])
  have hnf : ¬ ((s.popR j q rest).alp (Sum.inr j) = Sum.inr j) := by
    have : (s.popR j q rest).alp (Sum.inr j) = h := halpn
    rw [this]
    intro e
    exact (inr_new_nmem hs hj) (by
      have : j = t'.birth := (Sum.inr.inj e).symm
      rw [this]; exact hmemh)
  show List.filter _ (Sum.inr j :: Q) = rest.map (hOf (s.popR j q rest))
  rw [List.filter_cons_of_neg (by simpa using hnf), hRc, hQ]
  exact (List.map_congr_left (fun r hr => (hOf_old hs (popR_appendOnly s j q rest)
    (by rw [hrst]; exact List.mem_cons_of_mem _ hr)).symm))

end DirectedUST.Mullin
