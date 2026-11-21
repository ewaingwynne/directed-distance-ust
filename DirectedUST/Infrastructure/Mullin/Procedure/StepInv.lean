module

public import DirectedUST.Infrastructure.Mullin.Generic.Tree
public import DirectedUST.Infrastructure.Mullin.Procedure.FaceInv

/-!
# The abstract invariant of the Mullin procedure and its four one-step lemmas (packet PR3)

`MInv m R L` collects, for intrinsic data `m`, the laws of a rotation system, the Euler count
`V + F = E + 2`, the tree count `#T + 1 = V`, the connectivity of the tree and the face-path
invariant `FaceInv`.  The four lemmas `inv_pushL`, `inv_pushR`, `inv_popL`, `inv_popR` show that
the invariant is preserved by the four one-corner surgeries of the Mullin procedure.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {D : Type} [DecidableEq D]

/-- The number of darts that are not fixed by `α̂`. -/
def nfc (m : MData D) : ℕ := (m.dom.filter fun d => m.alp d ≠ d).length

/-- The number of tree darts. -/
def tcn (m : MData D) : ℕ := (m.dom.filter fun d => m.tree d).length

structure MInv (m : MData D) (R L : List D) : Prop where
  nodup : m.dom.Nodup
  permSig : PermOn m m.sig
  permAlp : PermOn m m.alp
  alpInv : ∀ d ∈ m.dom, m.alp (m.alp d) = d
  face : FaceInv m R L
  chi : ∃ e, nfc m = 2 * e ∧ m.orbCount m.sig + m.orbCount m.phi = e + 2
  tcnt : tcn m + 2 = 2 * m.orbCount m.sig
  c1mem : m.c1 ∈ m.dom
  tconn : ∀ d ∈ m.dom, TConn m m.c1 d

theorem permOn_of_invol {m : MData D} {f : D → D} (h : ∀ d ∈ m.dom, f d ∈ m.dom ∧ f (f d) = d) :
    PermOn m f :=
  ⟨fun d hd => (h d hd).1, fun d hd e he hh => by
    rw [← (h d hd).2, ← (h e he).2, hh]⟩

theorem permOn_phi_of {m : MData D} (hs : PermOn m m.sig) (ha : PermOn m m.alp) :
    PermOn m m.phi :=
  ⟨fun d hd => hs.1 _ (ha.1 d hd), fun d hd e he hh =>
    ha.2 d hd e he (hs.2 _ (ha.1 d hd) _ (ha.1 e he) hh)⟩

theorem MInv.c2_mem {m : MData D} {R L : List D} (h : MInv m R L) : m.c2 ∈ m.dom :=
  h.face.sub m.c2 (List.mem_of_mem_head? h.face.head_C)

/-! ### Counting lemmas -/

theorem length_filter_snoc {α : Type} (p : α → Bool) (l : List α) (x : α) :
    ((l ++ [x]).filter p).length = (l.filter p).length + if p x = true then 1 else 0 := by
  simp only [List.filter_append, List.length_append]
  by_cases h : p x = true <;> simp [h]

theorem length_filter_flip {α : Type} [DecidableEq α] (p p' : α → Bool) {l : List α}
    (hnd : l.Nodup) {h : α} (hh : h ∈ l) (hp : p h = false) (hp' : p' h = true)
    (hrest : ∀ x ∈ l, x ≠ h → p' x = p x) :
    (l.filter p').length = (l.filter p).length + 1 := by
  have hperm := List.perm_cons_erase hh
  rw [(hperm.filter p').length_eq, (hperm.filter p).length_eq]
  have hcongr : (l.erase h).filter p' = (l.erase h).filter p := by
    apply List.filter_congr
    intro x hx
    have := (List.Nodup.mem_erase_iff hnd).1 hx
    exact hrest x this.2 this.1
  simp [List.filter_cons, hp, hp', hcongr]

/-! ### Tree connectivity under a one-corner surgery -/

theorem tconn_transfer {m m' : MData D} {n : D} (hs : PermOn m m.sig)
    (halp : ∀ d ∈ m.dom, m.alp d ∈ m.dom)
    (hsig : ∀ d ∈ m.dom, m'.sig d = m.sig d ∨ (m'.sig d = n ∧ m'.sig n = m.sig d))
    (htree : ∀ d ∈ m.dom, m.tree d = true → m'.tree d = true ∧ m'.alp d = m.alp d)
    {x y : D} (h : TConn m x y) (hx : x ∈ m.dom) : y ∈ m.dom ∧ TConn m' x y := by
  induction h with
  | refl => exact ⟨hx, Relation.ReflTransGen.refl⟩
  | @tail b c _ hstep ih =>
    obtain ⟨hb, hr⟩ := ih
    rcases hstep with rfl | ⟨htb, rfl⟩
    · refine ⟨hs.1 b hb, ?_⟩
      rcases hsig b hb with h1 | ⟨h1, h2⟩
      · exact hr.tail (Or.inl h1.symm)
      · exact (hr.tail (Or.inl h1.symm)).tail (Or.inl h2.symm)
    · obtain ⟨h1, h2⟩ := htree b hb htb
      exact ⟨halp b hb, hr.tail (Or.inr ⟨h1, h2.symm⟩)⟩

theorem sig_cases_of_redir {m m' : MData D} {n : D} (hc : Corner m m' n) {d : D}
    (hd : d ∈ m.dom) : m'.sig d = m.sig d ∨ (m'.sig d = n ∧ m'.sig n = m.sig d) := by
  have hne : d ≠ n := fun h => hc.nmem (h ▸ hd)
  rw [hc.sig_old d hd, redir_old hne]
  by_cases h : m.sig d = m.c2
  · right; rw [if_pos h, hc.sig_n, h]; exact ⟨rfl, rfl⟩
  · left; rw [if_neg h]

/-! ### The left push -/

theorem inv_pushR {m m' : MData D} {R L : List D} {n : D} (hI : MInv m R L)
    (hdom : m'.dom.Perm (m.dom ++ [n])) (hc : Corner m m' n)
    (halp : ∀ d ∈ m.dom, m'.alp d = m.alp d) (halpn : m'.alp n = n)
    (htree : ∀ d ∈ m.dom, m'.tree d = m.tree d) (htreen : m'.tree n = false)
    (hc2 : m'.c2 = n)
    (hc1 : (L = [] → m.c1 = m.c2 ∧ m'.c1 = n) ∧ (L ≠ [] → m'.c1 = m.c1)) :
    MInv m' (n :: R) L := by
  have hne : ∀ x ∈ m.dom, x ≠ n := fun x hx h => hc.nmem (h ▸ hx)
  have hnd' : m'.dom.Nodup := hdom.nodup_iff.2 (by
    refine List.nodup_append.2 ⟨hI.nodup, List.nodup_singleton n, fun a ha b hb hab => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb; exact hc.nmem (hab ▸ ha))
  have hmem : ∀ x, x ∈ m'.dom ↔ x ∈ m.dom ∨ x = n := fun x => by
    rw [hdom.mem_iff]; simp
  have hperm : PermOn m m.phi := permOn_phi_of hI.permSig hI.permAlp
  have hpold : ∀ d ∈ m.dom, m'.phi d = redir m.phi m.c2 n d := fun d hd =>
    hc.phi_old hI.permAlp halp hd
  have hpn : m'.phi n = m.c2 := by
    unfold MData.phi; rw [halpn]; exact hc.sig_n
  obtain ⟨hsP, hsC, a, ha, hsa, hsa', -⟩ := redir_perm_perm hI.nodup hI.permSig hI.c2_mem
    hc.nmem hdom hc.sig_old hc.sig_n
  obtain ⟨hpP, hpC, -⟩ := redir_perm_perm hI.nodup hperm hI.c2_mem hc.nmem hdom hpold hpn
  have hAlp : ∀ d ∈ m'.dom, m'.alp d ∈ m'.dom ∧ m'.alp (m'.alp d) = d := by
    intro d hd
    rcases (hmem d).1 hd with hd | rfl
    · rw [halp d hd]
      have := hI.permAlp.1 d hd
      exact ⟨(hmem _).2 (Or.inl this), by rw [halp _ this]; exact hI.alpInv d hd⟩
    · rw [halpn, halpn]; exact ⟨hd, rfl⟩
  have hnfc : nfc m' = nfc m := by
    unfold nfc
    rw [(hdom.filter _).length_eq, length_filter_snoc]
    have : (m.dom.filter fun d => m'.alp d ≠ d) = m.dom.filter fun d => m.alp d ≠ d :=
      List.filter_congr (fun x hx => by simp [halp x hx])
    rw [this]; simp [halpn]
  have htcn : tcn m' = tcn m := by
    unfold tcn
    rw [(hdom.filter _).length_eq, length_filter_snoc]
    have : (m.dom.filter fun d => m'.tree d) = m.dom.filter fun d => m.tree d :=
      List.filter_congr (fun x hx => by simp [htree x hx])
    rw [this]; simp [htreen]
  refine ⟨hnd', hsP, permOn_of_invol hAlp, fun d hd => (hAlp d hd).2,
    face_pushR hI.face hI.nodup hperm hc hmem hpold hpn halp halpn hc2, ?_, ?_, ?_, ?_⟩
  · obtain ⟨e, he1, he2⟩ := hI.chi
    exact ⟨e, by rw [hnfc]; exact he1, by rw [hsC, hpC]; exact he2⟩
  · rw [htcn, hsC]; exact hI.tcnt
  · by_cases hL : L = []
    · rw [(hc1.1 hL).2]; exact (hmem n).2 (Or.inr rfl)
    · rw [hc1.2 hL]; exact (hmem _).2 (Or.inl hI.c1mem)
  · have htr : ∀ d ∈ m.dom, m.tree d = true → m'.tree d = true ∧ m'.alp d = m.alp d :=
      fun d hd h => ⟨by rw [htree d hd]; exact h, halp d hd⟩
    have hall : ∀ x ∈ m.dom, TConn m m.c1 x → TConn m' m.c1 x := fun x hx h =>
      (tconn_transfer hI.permSig hI.permAlp.1 (fun d hd => sig_cases_of_redir hc hd) htr h
        hI.c1mem).2
    intro d hd
    rcases (hmem d).1 hd with hd | rfl
    · by_cases hL : L = []
      · obtain ⟨h1, h2⟩ := hc1.1 hL
        rw [h2]
        have := hall d hd (hI.tconn d hd)
        rw [h1] at this
        exact Relation.ReflTransGen.head (Or.inl hc.sig_n.symm) this
      · rw [hc1.2 hL]
        exact hall d hd (hI.tconn d hd)
    · by_cases hL : L = []
      · rw [(hc1.1 hL).2]; exact Relation.ReflTransGen.refl
      · rw [hc1.2 hL]
        exact (hall a ha (hI.tconn a ha)).tail (Or.inl hsa'.symm)

/-! ### The left push (new edge) -/

theorem inv_pushL {m m' : MData D} {R L : List D} {n0 n1 : D} (hI : MInv m R L)
    (hdom : m'.dom.Perm (m.dom ++ [n0, n1])) (hc : Corner m m' n0) (h1 : n1 ∉ m.dom)
    (h01 : n1 ≠ n0) (hsig1 : m'.sig n1 = n1)
    (halp : ∀ d ∈ m.dom, m'.alp d = m.alp d) (halp0 : m'.alp n0 = n1) (halp1 : m'.alp n1 = n0)
    (htree : ∀ d ∈ m.dom, m'.tree d = m.tree d) (htree0 : m'.tree n0 = true)
    (htree1 : m'.tree n1 = true) (hc2 : m'.c2 = n1)
    (hc1 : (L = [] → m.c1 = m.c2 ∧ m'.c1 = n0) ∧ (L ≠ [] → m'.c1 = m.c1)) :
    MInv m' (n1 :: R) (L ++ [n0]) := by
  have hne : ∀ x ∈ m.dom, x ≠ n0 := fun x hx h => hc.nmem (h ▸ hx)
  have hne1 : ∀ x ∈ m.dom, x ≠ n1 := fun x hx h => h1 (h ▸ hx)
  have hdomnd : (m.dom ++ [n0, n1]).Nodup := by
    refine List.nodup_append.2 ⟨hI.nodup, ?_, fun a ha b hb hab => ?_⟩
    · simp [Ne.symm h01]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hc.nmem (hab ▸ ha)
      · exact h1 (hab ▸ ha)
  have hnd' : m'.dom.Nodup := hdom.nodup_iff.2 hdomnd
  have hmem : ∀ x, x ∈ m'.dom ↔ x ∈ m.dom ∨ x = n0 ∨ x = n1 := fun x => by
    rw [hdom.mem_iff]; simp
  have hperm : PermOn m m.phi := permOn_phi_of hI.permSig hI.permAlp
  have hpold : ∀ d ∈ m.dom, m'.phi d = redir m.phi m.c2 n0 d := fun d hd =>
    hc.phi_old hI.permAlp halp hd
  have hpn0 : m'.phi n0 = n1 := by unfold MData.phi; rw [halp0]; exact hsig1
  have hpn1 : m'.phi n1 = m.c2 := by unfold MData.phi; rw [halp1]; exact hc.sig_n
  -- the rotation: a fresh fixed point `n1`, then `n0` is inserted
  let m1 : MData D := { m' with dom := m.dom ++ [n1] }
  let f1 : D → D := fun d => if d = n1 then n1 else m.sig d
  have hold1 : ∀ d ∈ m.dom, f1 d = m.sig d := fun d hd => by simp [f1, hne1 d hd]
  have hf1 : PermOn m1 f1 := permOn_fresh_fixed (m' := m1) hI.permSig rfl h1 hold1 (by simp [f1])
  have hV1 : m1.orbCount f1 = m.orbCount m.sig + 1 :=
    orbCount_fresh_fixed (m' := m1) hI.nodup hI.permSig rfl h1 hold1 (by simp [f1])
  have hnd1 : m1.dom.Nodup := nodup_fresh hI.nodup h1 rfl
  have hn01 : n0 ∉ m1.dom := by
    simp only [m1, List.mem_append, List.mem_singleton, not_or]
    exact ⟨hc.nmem, fun h => h01 h.symm⟩
  have hdom1 : m'.dom.Perm (m1.dom ++ [n0]) := by
    refine hdom.trans ?_
    show (m.dom ++ [n0, n1]).Perm ((m.dom ++ [n1]) ++ [n0])
    simpa using List.Perm.append_left m.dom (List.Perm.swap n1 n0 [])
  have hc21 : m.c2 ∈ m1.dom := by
    show m.c2 ∈ m.dom ++ [n1]
    exact List.mem_append_left _ hI.c2_mem
  have hold1' : ∀ d ∈ m1.dom, m'.sig d = redir f1 m.c2 n0 d := by
    intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · rw [hc.sig_old d hd, redir_old (hne d hd), redir_old (hne d hd), hold1 d hd]
    · simp only [List.mem_singleton] at hd; subst hd
      have hf : f1 d = d := by simp [f1]
      have hn : d ≠ m.c2 := fun h => h1 (h ▸ hI.c2_mem)
      rw [hsig1, redir_old h01, hf, if_neg hn]
  obtain ⟨hsP, hsC, a, ha1, hsa, hsa', -⟩ := redir_perm_perm (m := m1) hnd1 hf1 hc21 hn01 hdom1
    hold1' hc.sig_n
  have ha : a ∈ m.dom := by
    rcases List.mem_append.1 ha1 with h | h
    · exact h
    · simp only [List.mem_singleton] at h; subst h
      simp only [f1, if_pos rfl] at hsa
      exact absurd (hsa ▸ hI.c2_mem) h1
  -- the face permutation: `n0` is inserted, then `n1` after it
  let mA : MData D := { m' with dom := m.dom ++ [n0] }
  let fm : D → D := redir m.phi m.c2 n0
  obtain ⟨hAP, hAC, -⟩ := redir_perm (m' := mA) (f' := fm) hI.nodup hperm hI.c2_mem hc.nmem rfl
    (fun d hd => rfl) (redir_new _ _ _)
  have hndA : mA.dom.Nodup := nodup_fresh hI.nodup hc.nmem rfl
  have h1A : n1 ∉ mA.dom := by
    simp only [mA, List.mem_append, List.mem_singleton, not_or]; exact ⟨h1, h01⟩
  let mB : MData D := { m' with dom := mA.dom ++ [n1] }
  have hBdom : m'.dom.Perm mB.dom := by
    refine hdom.trans ?_
    simp [mB, mA]
  have hBP : PermOn mB m'.phi := permOn_insert_after (m := mA) (m' := mB) hAP rfl h1A
    (by simp [mA]) (fun d hd hdn => by
      have hd' : d ∈ m.dom := by
        simp only [mA, List.mem_append, List.mem_singleton] at hd
        exact hd.resolve_right hdn
      rw [hpold d hd']) hpn0 (by rw [hpn1]; simp [fm, redir_new])
  have hBC : mB.orbCount m'.phi = mA.orbCount fm :=
    orbCount_insert_after (m := mA) (m' := mB) hndA hAP rfl h1A (by simp [mA])
      (fun d hd hdn => by
        have hd' : d ∈ m.dom := by
          simp only [mA, List.mem_append, List.mem_singleton] at hd
          exact hd.resolve_right hdn
        rw [hpold d hd']) hpn0 (by rw [hpn1]; simp [fm, redir_new])
  have hndB : mB.dom.Nodup := nodup_fresh hndA h1A rfl
  have hpPm : PermOn m' m'.phi := hBP.of_perm hBdom.symm
  have hpC : m'.orbCount m'.phi = m.orbCount m.phi :=
    (orbCount_perm hBdom.symm hndB hBP).trans (hBC.trans hAC)
  have hAlp : ∀ d ∈ m'.dom, m'.alp d ∈ m'.dom ∧ m'.alp (m'.alp d) = d := by
    intro d hd
    rcases (hmem d).1 hd with hd | rfl | rfl
    · rw [halp d hd]
      have := hI.permAlp.1 d hd
      exact ⟨(hmem _).2 (Or.inl this), by rw [halp _ this]; exact hI.alpInv d hd⟩
    · rw [halp0, halp1]; exact ⟨(hmem _).2 (Or.inr (Or.inr rfl)), rfl⟩
    · rw [halp1, halp0]; exact ⟨(hmem _).2 (Or.inr (Or.inl rfl)), rfl⟩
  have e : m.dom ++ [n0, n1] = (m.dom ++ [n0]) ++ [n1] := by simp
  have hnfc : nfc m' = nfc m + 2 := by
    unfold nfc
    rw [(hdom.filter _).length_eq, e, length_filter_snoc, length_filter_snoc]
    have : (m.dom.filter fun d => m'.alp d ≠ d) = m.dom.filter fun d => m.alp d ≠ d :=
      List.filter_congr (fun x hx => by simp [halp x hx])
    rw [this]; simp [halp0, halp1, h01, Ne.symm h01]
  have htcn : tcn m' = tcn m + 2 := by
    unfold tcn
    rw [(hdom.filter _).length_eq, e, length_filter_snoc, length_filter_snoc]
    have : (m.dom.filter fun d => m'.tree d) = m.dom.filter fun d => m.tree d :=
      List.filter_congr (fun x hx => by simp [htree x hx])
    rw [this]; simp [htree0, htree1]
  refine ⟨hnd', hsP, permOn_of_invol hAlp, fun d hd => (hAlp d hd).2,
    face_pushL hI.face hperm hc h1 h01 hmem hpold hpn0 hpn1 halp halp0 halp1 hc2, ?_, ?_, ?_, ?_⟩
  · obtain ⟨e', he1, he2⟩ := hI.chi
    exact ⟨e' + 1, by rw [hnfc]; omega, by rw [hsC, hV1, hpC]; omega⟩
  · rw [htcn, hsC, hV1]; have := hI.tcnt; omega
  · by_cases hL : L = []
    · rw [(hc1.1 hL).2]; exact (hmem n0).2 (Or.inr (Or.inl rfl))
    · rw [hc1.2 hL]; exact (hmem _).2 (Or.inl hI.c1mem)
  · have htr : ∀ d ∈ m.dom, m.tree d = true → m'.tree d = true ∧ m'.alp d = m.alp d :=
      fun d hd h => ⟨by rw [htree d hd]; exact h, halp d hd⟩
    have hall : ∀ x ∈ m.dom, TConn m m.c1 x → TConn m' m.c1 x := fun x hx h =>
      (tconn_transfer hI.permSig hI.permAlp.1 (fun d hd => sig_cases_of_redir hc hd) htr h
        hI.c1mem).2
    have hn1 : TConn m' n0 n1 := Relation.ReflTransGen.single (Or.inr ⟨htree0, halp0.symm⟩)
    intro d hd
    rcases (hmem d).1 hd with hd | rfl | rfl
    · by_cases hL : L = []
      · obtain ⟨h1', h2⟩ := hc1.1 hL
        rw [h2]
        have := hall d hd (hI.tconn d hd)
        rw [h1'] at this
        exact Relation.ReflTransGen.head (Or.inl hc.sig_n.symm) this
      · rw [hc1.2 hL]
        exact hall d hd (hI.tconn d hd)
    · by_cases hL : L = []
      · rw [(hc1.1 hL).2]; exact Relation.ReflTransGen.refl
      · rw [hc1.2 hL]
        exact (hall a ha (hI.tconn a ha)).tail (Or.inl hsa'.symm)
    · by_cases hL : L = []
      · rw [(hc1.1 hL).2]; exact hn1
      · rw [hc1.2 hL]
        exact ((hall a ha (hI.tconn a ha)).tail (Or.inl hsa'.symm)).trans hn1

/-! ### Popping the left stack: nothing but the corner changes -/

theorem inv_popL {m m' : MData D} {R L L' : List D} {x : D} (hI : MInv m R L)
    (hL : L = L' ++ [x]) (hdom : m'.dom = m.dom) (hsig : ∀ d ∈ m.dom, m'.sig d = m.sig d)
    (halp : ∀ d ∈ m.dom, m'.alp d = m.alp d) (htree : ∀ d ∈ m.dom, m'.tree d = m.tree d)
    (hc2 : m'.c2 = x) (hc1 : m'.c1 = m.c1) : MInv m' (x :: R) L' := by
  have hp : m.dom.Perm m'.dom := by rw [hdom]
  have hnd' : m'.dom.Nodup := hdom ▸ hI.nodup
  have hperm : PermOn m m.phi := permOn_phi_of hI.permSig hI.permAlp
  have hphi : ∀ d ∈ m.dom, m'.phi d = m.phi d := by
    intro d hd
    unfold MData.phi
    rw [halp d hd, hsig _ (hI.permAlp.1 d hd)]
  have hsP : PermOn m' m'.sig :=
    ((hI.permSig.congr_fun (fun d hd => (hsig d hd).symm)).of_perm hp)
  have hpP : PermOn m m'.phi := hperm.congr_fun (fun d hd => (hphi d hd).symm)
  have hsC : m'.orbCount m'.sig = m.orbCount m.sig := by
    rw [orbCount_dom_eq hdom]
    exact orbCount_congr_fun hI.nodup hI.permSig (fun d hd => (hsig d hd).symm)
  have hpC : m'.orbCount m'.phi = m.orbCount m.phi := by
    rw [orbCount_dom_eq hdom]
    exact orbCount_congr_fun hI.nodup hperm (fun d hd => (hphi d hd).symm)
  have hnfc : nfc m' = nfc m := by
    unfold nfc; rw [hdom]
    exact congrArg List.length (List.filter_congr (fun x hx => by simp [halp x hx]))
  have htcn : tcn m' = tcn m := by
    unfold tcn; rw [hdom]
    exact congrArg List.length (List.filter_congr (fun x hx => by simp [htree x hx]))
  have hAlp : ∀ d ∈ m'.dom, m'.alp d ∈ m'.dom ∧ m'.alp (m'.alp d) = d := by
    intro d hd
    rw [hdom] at hd
    have := hI.permAlp.1 d hd
    rw [halp d hd, halp _ this]
    exact ⟨hdom ▸ this, hI.alpInv d hd⟩
  refine ⟨hnd', hsP, permOn_of_invol hAlp, fun d hd => (hAlp d hd).2,
    face_popL hI.face hL (fun y => by rw [hdom]) hphi halp hc2, ?_, ?_, ?_, ?_⟩
  · obtain ⟨e, he1, he2⟩ := hI.chi
    exact ⟨e, by rw [hnfc]; exact he1, by rw [hsC, hpC]; exact he2⟩
  · rw [htcn, hsC]; exact hI.tcnt
  · rw [hc1, hdom]; exact hI.c1mem
  · have htr : ∀ d ∈ m.dom, m.tree d = true → m'.tree d = true ∧ m'.alp d = m.alp d :=
      fun d hd h => ⟨by rw [htree d hd]; exact h, halp d hd⟩
    intro d hd
    rw [hdom] at hd
    rw [hc1]
    exact (tconn_transfer (n := x) hI.permSig hI.permAlp.1 (fun d hd => Or.inl (hsig d hd)) htr
      (hI.tconn d hd) hI.c1mem).2

/-! ### Popping the right stack: a half edge is closed up -/

theorem inv_popR {m m' : MData D} {P Q L : List D} {h n : D} (hI : MInv m (P ++ h :: Q) L)
    (hdom : m'.dom.Perm (m.dom ++ [n])) (hc : Corner m m' n)
    (hPfix : ∀ a ∈ P, m.alp a ≠ a) (hh : m.alp h = h) (hth : m.tree h = false)
    (halp : ∀ d ∈ m.dom, d ≠ h → m'.alp d = m.alp d) (halph : m'.alp h = n)
    (halpn : m'.alp n = h)
    (htree : ∀ d ∈ m.dom, m'.tree d = m.tree d) (htreen : m'.tree n = false)
    (hc2 : m'.c2 = n)
    (hc1 : (L = [] → m.c1 = m.c2 ∧ m'.c1 = n) ∧ (L ≠ [] → m'.c1 = m.c1)) :
    MInv m' (n :: Q) L := by
  have hne : ∀ x ∈ m.dom, x ≠ n := fun x hx h => hc.nmem (h ▸ hx)
  have hhd : h ∈ m.dom := hI.face.sub h (by simp)
  have hhn : h ≠ n := hne h hhd
  have hdomnd : (m.dom ++ [n]).Nodup := by
    refine List.nodup_append.2 ⟨hI.nodup, List.nodup_singleton n, fun a ha b hb hab => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb; exact hc.nmem (hab ▸ ha)
  have hnd' : m'.dom.Nodup := hdom.nodup_iff.2 hdomnd
  have hmem : ∀ x, x ∈ m'.dom ↔ x ∈ m.dom ∨ x = n := fun x => by
    rw [hdom.mem_iff]; simp
  have hperm : PermOn m m.phi := permOn_phi_of hI.permSig hI.permAlp
  obtain ⟨hsP, hsC, a, ha, hsa, hsa', -⟩ := redir_perm_perm hI.nodup hI.permSig hI.c2_mem
    hc.nmem hdom hc.sig_old hc.sig_n
  -- the face permutation
  have halp' : ∀ d ∈ m.dom, d ≠ h → m'.phi d = redir m.phi m.c2 n d := by
    intro d hd hdh
    unfold MData.phi
    rw [halp d hd hdh, hc.sig_old _ (hI.permAlp.1 d hd), redir_old (hne _ (hI.permAlp.1 d hd)),
      redir_old (hne d hd)]
  have hphi_h : m'.phi h = m.c2 := by
    unfold MData.phi; rw [halph]; exact hc.sig_n
  have hphi_n : m'.phi n = redir m.phi m.c2 n h := by
    unfold MData.phi
    rw [halpn, hc.sig_old h hhd, redir_old (hne _ hhd), redir_old (hne _ hhd), hh]
  let mM : MData D := { m' with dom := m.dom ++ [n] }
  let fm : D → D := redir m.phi m.c2 n
  obtain ⟨hMP, hMC, -⟩ := redir_perm (m' := mM) (f' := fm) hI.nodup hperm hI.c2_mem hc.nmem rfl
    (fun d hd => rfl) (redir_new _ _ _)
  have hndM : mM.dom.Nodup := hdomnd
  -- `h` and `n` lie on one cycle of `fm`
  have hsame : ∃ k, fm^[k] h = n := by
    obtain ⟨A, x0, hA, hx0, hAne⟩ := hI.face.split hperm
    have hsubA : ∀ a ∈ A, a ∈ m.dom := fun a ha => hI.face.sub a (by rw [hA]; simp [ha])
    have hx0d : x0 ∈ m.dom := hI.face.sub x0 (by rw [hA]; simp)
    have hch : List.IsChain (fun a b => m.phi a = b) (A ++ [x0] ++ [m.c2]) := by
      have := hI.face.chain; rwa [hA] at this
    have h1 := fchain_redirect (f' := fm) (n := n) hch
      (fun a ha => by
        simp only [fm]
        rw [redir_old (hne a (hsubA a ha)), if_neg (hAne a ha)])
      (by simp only [fm]; rw [redir_old (hne x0 hx0d), if_pos hx0])
    have hAeq : A ++ [x0] = P ++ h :: (Q ++ L) := by
      have : (P ++ h :: Q) ++ L = A ++ [x0] := hA
      rw [← this]; simp
    rw [hAeq] at h1
    have h2 : List.IsChain (fun a b => fm a = b) (h :: ((Q ++ L) ++ [n])) := by
      have := List.IsChain.right_of_append (l₁ := P) (l₂ := h :: ((Q ++ L) ++ [n]))
        (by simpa using h1)
      exact this
    exact ⟨_, fchain_iter h2 (by rw [← List.cons_append, List.getLast?_append]; simp)⟩
  have hSdom : (mM.dom).Perm m'.dom := hdom.symm
  let mS : MData D := { m' with dom := m.dom ++ [n] }
  have hold : ∀ d ∈ mM.dom, d ≠ h → d ≠ n → m'.phi d = fm d := by
    intro d hd hdh hdn
    have hd' : d ∈ m.dom := by
      simp only [mM, List.mem_append, List.mem_singleton] at hd
      exact hd.resolve_right hdn
    exact halp' d hd' hdh
  have hMh : h ∈ mM.dom := List.mem_append_left _ hhd
  have hMn : n ∈ mM.dom := by simp [mM]
  have hfa : m'.phi h = fm n := by rw [hphi_h]; simp [fm, redir_new]
  have hfb : m'.phi n = fm h := hphi_n
  have hSP : PermOn mS m'.phi :=
    permOn_swap (m := mM) (m' := mS) hMP rfl hMh hMn hold hfa hfb
  have hSC : mS.orbCount m'.phi = mM.orbCount fm + 1 :=
    orbCount_swap_split (m := mM) (m' := mS) hndM hMP rfl hMh hMn hhn hold hfa hfb hsame
  have hpPm : PermOn m' m'.phi := hSP.of_perm hdom.symm
  have hpC : m'.orbCount m'.phi = m.orbCount m.phi + 1 := by
    rw [orbCount_perm (m := mS) (m' := m') hdom.symm hdomnd hSP, hSC, hMC]
  have hAlp : ∀ d ∈ m'.dom, m'.alp d ∈ m'.dom ∧ m'.alp (m'.alp d) = d := by
    intro d hd
    rcases (hmem d).1 hd with hd | rfl
    · by_cases hdh : d = h
      · subst hdh; rw [halph, halpn]; exact ⟨(hmem _).2 (Or.inr rfl), rfl⟩
      · rw [halp d hd hdh]
        have h1 := hI.permAlp.1 d hd
        have h2 : m.alp d ≠ h := fun e => hdh (by rw [← hI.alpInv d hd, e, hh])
        exact ⟨(hmem _).2 (Or.inl h1), by rw [halp _ h1 h2]; exact hI.alpInv d hd⟩
    · rw [halpn, halph]; exact ⟨(hmem _).2 (Or.inl hhd), rfl⟩
  have hnfc : nfc m' = nfc m + 2 := by
    unfold nfc
    rw [(hdom.filter _).length_eq, length_filter_snoc]
    have := length_filter_flip (fun d => decide (m.alp d ≠ d)) (fun d => decide (m'.alp d ≠ d))
      hI.nodup hhd (by simp [hh]) (by simp [halph, hhn.symm]) (fun x hx hxh => by simp [halp x hx hxh])
    rw [this]; simp [halpn, hhn]
  have htcn : tcn m' = tcn m := by
    unfold tcn
    rw [(hdom.filter _).length_eq, length_filter_snoc]
    have : (m.dom.filter fun d => m'.tree d) = m.dom.filter fun d => m.tree d :=
      List.filter_congr (fun x hx => by simp [htree x hx])
    rw [this]; simp [htreen]
  have hface : FaceInv m' (n :: Q) L :=
    face_popR hI.face hc hPfix hh hmem halp halph halpn hI.permAlp hc2 hperm
  refine ⟨hnd', hsP, permOn_of_invol hAlp, fun d hd => (hAlp d hd).2, hface, ?_, ?_, ?_, ?_⟩
  · obtain ⟨e, he1, he2⟩ := hI.chi
    exact ⟨e + 1, by rw [hnfc]; omega, by rw [hsC, hpC]; omega⟩
  · rw [htcn, hsC]; exact hI.tcnt
  · by_cases hL : L = []
    · rw [(hc1.1 hL).2]; exact (hmem n).2 (Or.inr rfl)
    · rw [hc1.2 hL]; exact (hmem _).2 (Or.inl hI.c1mem)
  · have htr : ∀ d ∈ m.dom, m.tree d = true → m'.tree d = true ∧ m'.alp d = m.alp d := by
      intro d hd hdt
      have hdh : d ≠ h := fun e => by rw [e, hth] at hdt; exact absurd hdt (by simp)
      exact ⟨by rw [htree d hd]; exact hdt, halp d hd hdh⟩
    have hall : ∀ x ∈ m.dom, TConn m m.c1 x → TConn m' m.c1 x := fun x hx h =>
      (tconn_transfer hI.permSig hI.permAlp.1 (fun d hd => sig_cases_of_redir hc hd) htr h
        hI.c1mem).2
    intro d hd
    rcases (hmem d).1 hd with hd | rfl
    · by_cases hL : L = []
      · obtain ⟨h1, h2⟩ := hc1.1 hL
        rw [h2]
        have := hall d hd (hI.tconn d hd)
        rw [h1] at this
        exact Relation.ReflTransGen.head (Or.inl hc.sig_n.symm) this
      · rw [hc1.2 hL]
        exact hall d hd (hI.tconn d hd)
    · by_cases hL : L = []
      · rw [(hc1.1 hL).2]; exact Relation.ReflTransGen.refl
      · rw [hc1.2 hL]
        exact (hall a ha (hI.tconn a ha)).tail (Or.inl hsa'.symm)

end DirectedUST.Mullin
