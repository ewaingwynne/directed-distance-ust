module

public import DirectedUST.Infrastructure.Mullin.Generic.OrbCount
public import DirectedUST.Frozen.MullinMap.MData_phi
public import DirectedUST.Frozen.MullinMap.MData_IsMullin
public import DirectedUST.Infrastructure.Mullin.Procedure.Redirect
public import DirectedUST.Infrastructure.Mullin.Procedure.Chains

/-!
# The face-path invariant of the Mullin procedure (packet PR3)

`FaceInv m R L` says that `R ++ L` is the face cycle of `φ̂ = σ̂ ∘ α̂` through the corner `C²`:
it starts at `c2`, `R` is the part from `c2` to just before `c1` (the clockwise arc `restSeg`),
`L` is the arc `ba`; every half edge (fixed point of `α̂`) lies in `R`.  The four one-step lemmas
describe how this changes under the four kinds of step of the Mullin procedure.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {D : Type} [DecidableEq D]

structure FaceInv (m : MData D) (R L : List D) : Prop where
  head : R.head? = some m.c2
  nodup : (R ++ L).Nodup
  sub : ∀ x ∈ R ++ L, x ∈ m.dom
  chain : List.IsChain (fun a b => m.phi a = b) (R ++ L ++ [m.c2])
  fixedR : ∀ x ∈ m.dom, m.alp x = x → x ∈ R
  nofixL : ∀ x ∈ L, m.alp x ≠ x

theorem FaceInv.split {m : MData D} {R L : List D} (h : FaceInv m R L) (hp : PermOn m m.phi) :
    ∃ A x0, R ++ L = A ++ [x0] ∧ m.phi x0 = m.c2 ∧ (∀ a ∈ A, m.phi a ≠ m.c2) := by
  have hne : R ++ L ≠ [] := by
    intro h0
    have := h.head
    rw [List.append_eq_nil_iff] at h0
    rw [h0.1] at this; simp at this
  obtain ⟨A, x0, hA⟩ := (List.eq_nil_or_concat (R ++ L)).resolve_left hne
  rw [List.concat_eq_append] at hA
  have hch := h.chain
  rw [hA] at hch
  have hlast : m.phi x0 = m.c2 := fchain_last hch
  refine ⟨A, x0, hA, hlast, fun a ha hfa => ?_⟩
  have hnd := h.nodup
  rw [hA] at hnd
  have hsub := h.sub
  rw [hA] at hsub
  have hax : a = x0 := hp.2 a (hsub a (by simp [ha])) x0 (hsub x0 (by simp)) (hfa.trans hlast.symm)
  rw [List.nodup_append] at hnd
  exact hnd.2.2 a ha x0 (by simp) hax

/-- Common hypotheses of the one-corner surgeries: the dart `n` is fresh, and the rotation is
changed by redirecting the preimage of `c2` to `n`. -/
structure Corner (m m' : MData D) (n : D) : Prop where
  nmem : n ∉ m.dom
  sig_old : ∀ d ∈ m.dom, m'.sig d = redir m.sig m.c2 n d
  sig_n : m'.sig n = m.c2

theorem Corner.phi_old {m m' : MData D} {n : D} (hc : Corner m m' n) (hp : PermOn m m.alp)
    (halp : ∀ d ∈ m.dom, m'.alp d = m.alp d) {d : D} (hd : d ∈ m.dom) :
    m'.phi d = redir m.phi m.c2 n d := by
  have hne : ∀ x ∈ m.dom, x ≠ n := fun x hx h => hc.nmem (h ▸ hx)
  unfold MData.phi
  rw [halp d hd, hc.sig_old _ (hp.1 d hd), redir_old (hne _ (hp.1 d hd)), redir_old (hne d hd)]

theorem face_pushR {m m' : MData D} {R L : List D} {n : D} (hF : FaceInv m R L)
    (hnd : m.dom.Nodup) (hperm : PermOn m m.phi) (hc : Corner m m' n)
    (hdom : ∀ x, x ∈ m'.dom ↔ x ∈ m.dom ∨ x = n)
    (hpold : ∀ d ∈ m.dom, m'.phi d = redir m.phi m.c2 n d) (hpn : m'.phi n = m.c2)
    (halp : ∀ d ∈ m.dom, m'.alp d = m.alp d) (halpn : m'.alp n = n) (hc2 : m'.c2 = n) :
    FaceInv m' (n :: R) L := by
  have hne : ∀ x ∈ m.dom, x ≠ n := fun x hx h => hc.nmem (h ▸ hx)
  obtain ⟨A, x0, hA, hx0, hAne⟩ := hF.split hperm
  have hnotin : n ∉ R ++ L := fun h => hc.nmem (hF.sub n h)
  have hsubA : ∀ a ∈ A, a ∈ m.dom := fun a ha => hF.sub a (by rw [hA]; simp [ha])
  refine ⟨by simp [hc2], ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.cons_append, List.nodup_cons]
    exact ⟨hnotin, hF.nodup⟩
  · intro x hx
    rw [hdom]
    simp only [List.cons_append, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inr rfl
    · exact Or.inl (hF.sub x hx)
  · have hch : List.IsChain (fun a b => m.phi a = b) (A ++ [x0] ++ [m.c2]) := by
      have := hF.chain; rwa [hA] at this
    have hx0d : x0 ∈ m.dom := hF.sub x0 (by rw [hA]; simp)
    have hx0' : m'.phi x0 = n := by
      rw [hpold x0 hx0d, redir_old (hne x0 hx0d), if_pos hx0]
    have h1 := fchain_redirect (f' := m'.phi) (n := n) hch
      (fun a ha => by
        rw [hpold a (hsubA a ha), redir_old (hne a (hsubA a ha)), if_neg (hAne a ha)]) hx0'
    have h2 : List.IsChain (fun a b => m'.phi a = b) (n :: (A ++ [x0] ++ [n])) := by
      rw [List.isChain_cons]
      refine ⟨fun y hy => ?_, h1⟩
      have hhead : (A ++ [x0] ++ [n]).head? = some m.c2 := by
        have := hF.head
        have h3 : (R ++ L).head? = some m.c2 := by
          rcases R with _ | ⟨r, R'⟩
          · simp at this
          · simpa using this
        rw [hA] at h3
        cases A with
        | nil => simpa using h3
        | cons a A' => simpa using h3
      rw [hhead] at hy; cases hy; exact hpn
    rw [hc2]
    simpa [hA] using h2
  · intro x hx hfx
    rw [hdom] at hx
    rcases hx with hx | rfl
    · rw [halp x hx] at hfx
      exact List.mem_cons_of_mem _ (hF.fixedR x hx hfx)
    · exact List.mem_cons_self
  · intro x hx
    have hxd := hF.sub x (List.mem_append_right _ hx)
    rw [halp x hxd]
    exact hF.nofixL x hx

theorem FaceInv.head_C {m : MData D} {R L : List D} (hF : FaceInv m R L) :
    (R ++ L).head? = some m.c2 := by
  have := hF.head
  rcases R with _ | ⟨r, R'⟩
  · simp at this
  · simpa using this

theorem head_append_of {l l' : List D} {c : D} (h : l.head? = some c) :
    (l ++ l').head? = some c := by
  cases l with
  | nil => simp at h
  | cons a l => simpa using h

theorem face_pushL {m m' : MData D} {R L : List D} {n0 n1 : D} (hF : FaceInv m R L)
    (hperm : PermOn m m.phi) (hc : Corner m m' n0) (h1 : n1 ∉ m.dom) (h01 : n1 ≠ n0)
    (hdom : ∀ x, x ∈ m'.dom ↔ x ∈ m.dom ∨ x = n0 ∨ x = n1)
    (hpold : ∀ d ∈ m.dom, m'.phi d = redir m.phi m.c2 n0 d) (hpn0 : m'.phi n0 = n1)
    (hpn1 : m'.phi n1 = m.c2)
    (halp : ∀ d ∈ m.dom, m'.alp d = m.alp d) (halp0 : m'.alp n0 = n1) (halp1 : m'.alp n1 = n0)
    (hc2 : m'.c2 = n1) : FaceInv m' (n1 :: R) (L ++ [n0]) := by
  have hne : ∀ x ∈ m.dom, x ≠ n0 := fun x hx h => hc.nmem (h ▸ hx)
  obtain ⟨A, x0, hA, hx0, hAne⟩ := hF.split hperm
  have hsubA : ∀ a ∈ A, a ∈ m.dom := fun a ha => hF.sub a (by rw [hA]; simp [ha])
  have hnot0 : n0 ∉ R ++ L := fun h => hc.nmem (hF.sub n0 h)
  have hnot1 : n1 ∉ R ++ L := fun h => h1 (hF.sub n1 h)
  refine ⟨by simp [hc2], ?_, ?_, ?_, ?_, ?_⟩
  · have : (n1 :: R) ++ (L ++ [n0]) = n1 :: ((R ++ L) ++ [n0]) := by simp
    rw [this, List.nodup_cons, List.nodup_append]
    refine ⟨?_, hF.nodup, by simp, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨⟨fun h => hnot1 (List.mem_append_left _ h), fun h => hnot1 (List.mem_append_right _ h)⟩, h01⟩
    · intro a ha b hb hab
      simp only [List.mem_singleton] at hb
      subst hb; exact hnot0 (hab ▸ ha)
  · intro x hx
    rw [hdom]
    simp only [List.cons_append, List.append_assoc, List.mem_cons, List.mem_append,
      List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | hx | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (hF.sub x (List.mem_append_left _ hx))
    · exact Or.inl (hF.sub x (List.mem_append_right _ hx))
    · exact Or.inr (Or.inl rfl)
  · have hch : List.IsChain (fun a b => m.phi a = b) (A ++ [x0] ++ [m.c2]) := by
      have := hF.chain; rwa [hA] at this
    have hx0d : x0 ∈ m.dom := hF.sub x0 (by rw [hA]; simp)
    have hx0' : m'.phi x0 = n0 := by
      rw [hpold x0 hx0d, redir_old (hne x0 hx0d), if_pos hx0]
    have h2 := fchain_redirect (f' := m'.phi) (n := n0) hch
      (fun a ha => by
        rw [hpold a (hsubA a ha), redir_old (hne a (hsubA a ha)), if_neg (hAne a ha)]) hx0'
    have h3 := fchain_snoc (A := A ++ [x0]) (x := n0) (y := n1) (by simpa using h2) hpn0
    have hhead : (A ++ [x0] ++ [n0, n1]).head? = some m.c2 := by
      apply head_append_of
      rw [← hA]; exact hF.head_C
    have h4 : List.IsChain (fun a b => m'.phi a = b) (n1 :: (A ++ [x0] ++ [n0, n1])) := by
      rw [List.isChain_cons]
      refine ⟨fun y hy => ?_, by simpa using h3⟩
      rw [hhead] at hy; cases hy; exact hpn1
    have : (n1 :: R) ++ (L ++ [n0]) ++ [n1] = n1 :: ((R ++ L) ++ [n0, n1]) := by simp
    rw [hc2, this, hA]
    simpa using h4
  · intro x hx hfx
    rw [hdom] at hx
    rcases hx with hx | rfl | rfl
    · rw [halp x hx] at hfx
      exact List.mem_cons_of_mem _ (hF.fixedR x hx hfx)
    · rw [halp0] at hfx; exact absurd hfx h01
    · rw [halp1] at hfx; exact absurd hfx.symm h01
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · have hxd := hF.sub x (List.mem_append_right _ hx)
      rw [halp x hxd]
      exact hF.nofixL x hx
    · rw [halp0]; exact h01

theorem face_popL {m m' : MData D} {R L L' : List D} {x : D} (hF : FaceInv m R L)
    (hL : L = L' ++ [x]) (hdom : ∀ y, y ∈ m'.dom ↔ y ∈ m.dom)
    (hphi : ∀ d ∈ m.dom, m'.phi d = m.phi d) (halp : ∀ d ∈ m.dom, m'.alp d = m.alp d)
    (hc2 : m'.c2 = x) : FaceInv m' (x :: R) L' := by
  subst hL
  have hnd := hF.nodup
  have hsub := hF.sub
  have hperm : (R ++ (L' ++ [x])).Perm (x :: (R ++ L')) := by
    have h1 : (R ++ (L' ++ [x])).Perm ((R ++ L') ++ [x]) := by simp
    exact h1.trans (List.perm_append_singleton x (R ++ L'))
  refine ⟨by simp [hc2], ?_, ?_, ?_, ?_, ?_⟩
  · have := hperm.nodup_iff.1 hnd
    simpa using this
  · intro y hy
    rw [hdom]
    apply hsub
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton] at hy ⊢
    tauto
  · have hch : List.IsChain (fun a b => m.phi a = b) (R ++ L' ++ [x] ++ [m.c2]) := by
      have := hF.chain; simpa using this
    have hc : (R ++ L' ++ [x]).head? = some m.c2 := by
      have := hF.head_C; simpa using this
    have h1 := fchain_rotate hch hc
    have h2 : List.IsChain (fun a b => m'.phi a = b) (x :: (R ++ L' ++ [x])) := by
      refine fchain_congr_mem h1 ?_
      intro a ha b hb hab
      rw [hphi a, hab]
      apply hsub
      simp only [List.mem_cons, List.mem_append, List.mem_singleton] at ha ⊢
      tauto
    rw [hc2]
    simpa using h2
  · intro y hy hfy
    rw [hdom] at hy
    rw [halp y hy] at hfy
    exact List.mem_cons_of_mem _ (hF.fixedR y hy hfy)
  · intro y hy
    have hyd : y ∈ m.dom := hsub y (by simp [hy])
    rw [halp y hyd]
    exact hF.nofixL y (by simp [hy])

theorem face_popR {m m' : MData D} {P Q L : List D} {h n : D}
    (hF : FaceInv m (P ++ h :: Q) L) (hc : Corner m m' n)
    (hPfix : ∀ a ∈ P, m.alp a ≠ a) (hh : m.alp h = h)
    (hdom : ∀ x, x ∈ m'.dom ↔ x ∈ m.dom ∨ x = n)
    (halp : ∀ d ∈ m.dom, d ≠ h → m'.alp d = m.alp d) (halph : m'.alp h = n)
    (halpn : m'.alp n = h) (hpal : PermOn m m.alp) (hc2 : m'.c2 = n)
    (hperm : PermOn m m.phi) : FaceInv m' (n :: Q) L := by
  have hne : ∀ x ∈ m.dom, x ≠ n := fun x hx h => hc.nmem (h ▸ hx)
  have hndC := hF.nodup
  have hsub := hF.sub
  have hhd : h ∈ m.dom := hsub h (by simp)
  obtain ⟨A, x0, hA, hx0, hAne⟩ := hF.split hperm
  have hsubA : ∀ a ∈ A, a ∈ m.dom := fun a ha => hsub a (by rw [hA]; simp [ha])
  set fm := redir m.phi m.c2 n with hfm
  have hphi_old : ∀ d ∈ m.dom, d ≠ h → m'.phi d = fm d := by
    intro d hd hdh
    unfold MData.phi
    rw [halp d hd hdh, hc.sig_old _ (hpal.1 d hd)]
    rw [hfm, redir_old (hne _ (hpal.1 d hd)), redir_old (hne d hd)]
    rfl
  have hphi_h : m'.phi h = m.c2 := by
    unfold MData.phi; rw [halph]; exact hc.sig_n
  have hphi_n : m'.phi n = fm h := by
    unfold MData.phi
    rw [halpn, hc.sig_old h hhd, hfm, redir_old (hne _ hhd), redir_old (hne _ hhd)]
    unfold MData.phi; rw [hh]
  have hnotin : n ∉ (P ++ h :: Q) ++ L := fun h' => hc.nmem (hsub n h')
  have hAeq : A ++ [x0] = P ++ h :: (Q ++ L) := by rw [← hA]; simp
  have hch : List.IsChain (fun a b => m.phi a = b) (A ++ [x0] ++ [m.c2]) := by
    have := hF.chain; rwa [hA] at this
  have hx0d : x0 ∈ m.dom := hsub x0 (by rw [hA]; simp)
  have hx0' : fm x0 = n := by
    rw [hfm, redir_old (hne x0 hx0d), if_pos hx0]
  have h1 := fchain_redirect (f' := fm) (n := n) hch
    (fun a ha => by
      rw [hfm, redir_old (hne a (hsubA a ha)), if_neg (hAne a ha)]) hx0'
  have h2 := fchain_snoc (A := A ++ [x0]) (x := n) (y := m.c2) (by simpa using h1)
    (by rw [hfm]; exact redir_new _ _ _)
  have hhead : (P ++ [h]).head? = some m.c2 := by
    have := hF.head
    cases P with
    | nil => simpa using this
    | cons a P' => simpa using this
  have hnd2 : (P ++ h :: (Q ++ L)).Nodup := by simpa using hndC
  have hnh : ∀ a ∈ P ++ (Q ++ L), a ≠ h := by
    intro a ha hah
    subst hah
    rw [List.nodup_append] at hnd2
    rcases List.mem_append.1 ha with ha | ha
    · exact hnd2.2.2 a ha a (by simp) rfl
    · have := hnd2.2.1
      rw [List.nodup_cons] at this
      exact this.1 ha
  have hPd : ∀ a ∈ P, a ∈ m.dom := fun a ha => hsub a (by simp [ha])
  have hQLd : ∀ a ∈ Q ++ L, a ∈ m.dom := fun a ha => hsub a (by
    simp only [List.mem_append] at ha ⊢; tauto)
  have hswap := fchain_swap (f := fm) (f' := m'.phi) (P := P) (Q := Q ++ L) (h := h) (n := n)
    (c := m.c2) (by rw [← hAeq]; simpa using h2) hhead
    (fun a ha => hphi_old a (hPd a ha) (hnh a (by simp [ha])))
    (fun a ha => hphi_old a (hQLd a ha) (hnh a (by simp [ha]))) hphi_h hphi_n
  have hndQL : (Q ++ L).Nodup := by
    rw [List.nodup_append] at hnd2
    have := hnd2.2.1
    rw [List.nodup_cons] at this
    exact this.2
  refine ⟨by simp [hc2], ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.cons_append, List.nodup_cons]
    refine ⟨fun h' => hc.nmem (hQLd n h'), hndQL⟩
  · intro y hy
    rw [hdom]
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | hy | hy
    · exact Or.inr rfl
    · exact Or.inl (hQLd y (List.mem_append_left _ hy))
    · exact Or.inl (hQLd y (List.mem_append_right _ hy))
  · rw [hc2]
    simpa using hswap.2
  · intro y hy hfy
    rw [hdom] at hy
    rcases hy with hy | rfl
    · by_cases hyh : y = h
      · subst hyh; rw [halph] at hfy; exact absurd hfy.symm (hne _ hy)
      · rw [halp y hy hyh] at hfy
        have := hF.fixedR y hy hfy
        simp only [List.mem_append, List.mem_cons] at this
        rcases this with hyP | hyh' | hyQ
        · exact absurd hfy (hPfix y hyP)
        · exact absurd hyh' hyh
        · exact List.mem_cons_of_mem _ hyQ
    · rw [halpn] at hfy
      exact absurd hfy (hne h hhd)
  · intro y hy
    have hyd : y ∈ m.dom := hsub y (List.mem_append_right _ hy)
    have hyh : y ≠ h := hnh y (by simp [hy])
    rw [halp y hyd hyh]
    exact hF.nofixL y hy

end DirectedUST.Mullin
