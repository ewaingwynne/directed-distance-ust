module

public import DirectedUST.Infrastructure.Mullin.Procedure.Size
public import DirectedUST.Infrastructure.Mullin.Procedure.SurgeryStep
public import DirectedUST.Infrastructure.Mullin.Generic.ContourCycle

/-!
# The contour of the Mullin map of a walk grows by one dart per step (packet PR4)

`contour_ofWalk_append`: for `xs ≠ []`,
`contour (ofWalk (xs ++ [x])) = contour (ofWalk xs) ++ [contourDart (ofWalk xs) x]`, where the
appended dart is `inl (2E)` for `e1` and the push of `n1`, `inr j` for `e2` and `n2`, and
`inl (dartRev p)` for the pop of the red top `p` of the left stack by `n1`.

The generic part (`contour_append_generic`, `contour_append_redir`, `contour_append_same`) is about
two intrinsic Mullin maps `m`, `m'` of sizes `n`, `n + 1` whose `cstep` agree except at the last
state of the contour; the four case lemmas `contour_pushL`, `contour_pushR`, `contour_popL`,
`contour_popR` read the hypotheses off the surgery lemmas of packet PR2.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

theorem iterList_succ_append {α : Type*} (f : α → α) (n : ℕ) (x : α) :
    iterList f (n + 1) x = iterList f n x ++ [f^[n] x] := by
  apply List.ext_getElem
  · simp [length_iterList]
  · intro i h1 h2
    simp only [length_iterList] at h1 h2
    rw [getElem_iterList]
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simpa [length_iterList] using hi), getElem_iterList]
    · have : i = n := by omega
      subst this
      rw [List.getElem_append_right (by simp [length_iterList])]
      simp [length_iterList]

theorem contour_append_generic {D : Type} [DecidableEq D] {m m' : MData D} (h : m.IsMullin)
    (h' : m'.IsMullin) (hsize : m'.size = m.size + 1)
    (hx0 : m'.sigInv m'.c1 = m.sigInv m.c1)
    (hstep : ∀ x ∈ m.dom, m.cstep x ≠ m.sigInv m.c2 → m'.cstep x = m.cstep x)
    {l : D} (hl : m.contour.getLast? = some l) :
    m'.contour = m.contour ++ [m'.cstep l] := by
  obtain ⟨k, hk1, hkN, hcont, hkt, hmin⟩ := contour_spec h
  have hlen : m.contour.length = k := by rw [hcont, length_iterList]
  have hlen' : m'.contour.length = k + 1 := by
    rw [IsMullin.contour_length h', hsize, ← IsMullin.contour_length h, hlen]
  obtain ⟨k', L', -, hk1', -, hcont', -⟩ := contour_data h'
  have hk' : k' = k + 1 := by
    rw [hcont', length_iterList] at hlen'; exact hlen'
  have hx0m : m.sigInv m.c1 ∈ m.dom := h.sigInv_mem h.c1_mem
  have hE : ∀ i < k, m'.cstep^[i] (m.sigInv m.c1) = m.cstep^[i] (m.sigInv m.c1) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      refine hstep _ (h.permOn_cstep.iterate_mem hx0m i) ?_
      rw [← Function.iterate_succ_apply' m.cstep i]
      exact hmin (i + 1) (by omega) hi
  have hl' : m.cstep^[k - 1] (m.sigInv m.c1) = l := by
    rw [hcont, List.getLast?_eq_getElem?, length_iterList, getElem?_iterList] at hl
    simpa [show k - 1 < k by omega] using hl
  rw [hcont', hk', iterList_succ_append, hx0, hcont]
  congr 1
  · apply List.ext_getElem
    · simp [length_iterList]
    · intro i h1 h2
      simp only [length_iterList] at h1 h2
      rw [getElem_iterList, getElem_iterList, hE i h1]
  · congr 1
    rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply', hE (k - 1) (by omega), hl']

theorem contour_getLast {D : Type} [DecidableEq D] {m : MData D} (h : m.IsMullin) :
    ∃ l, m.contour.getLast? = some l := by
  cases hc : m.contour.getLast? with
  | some l => exact ⟨l, rfl⟩
  | none =>
    exfalso
    have := IsMullin.contour_length h
    have h2 := IsMullin.size_pos h
    rw [List.getLast?_eq_none_iff] at hc
    rw [hc] at this; simp at this; omega

/-- `σ⁻¹ c₂` is the reverse of the last dart of `ba`. -/
theorem sigInv_c2_eq_alp_last {D : Type} [DecidableEq D] {m : MData D} (h : m.IsMullin) {b : D}
    (hb : m.baSeg.getLast? = some b) : m.sigInv m.c2 = m.alp b := by
  obtain ⟨L, hL, hLN, hba, hphiL, hne⟩ := ba_spec h
  rw [hba, List.getLast?_eq_getElem?, length_iterList, getElem?_iterList] at hb
  have hL1 : 1 ≤ L := by
    by_contra hh
    have : L = 0 := by omega
    simp [this] at hb
  have hbL : m.phi^[L - 1] m.c1 = b := by
    simpa [show L - 1 < L by omega] using hb
  have hbm : b ∈ m.dom := hbL ▸ h.permOn_phi.iterate_mem h.c1_mem _
  have : m.c2 = m.sig (m.alp b) := by
    rw [← hphiL, show L = (L - 1) + 1 by omega, Function.iterate_succ_apply', hbL]; rfl
  rw [this, h.sigInv_sig (h.alp_mem hbm)]

theorem ba_ne_nil_c1_ne {D : Type} [DecidableEq D] {m : MData D} (h : m.IsMullin)
    (hb : m.baSeg ≠ []) : m.c1 ≠ m.c2 := by
  obtain ⟨L, hL, hLN, hba, hphiL, hne⟩ := ba_spec h
  have : 0 < L := by
    rw [hL]; exact List.length_pos_iff.2 hb
  simpa using hne 0 this

/-- The contour after a corner surgery that redirects `σ` at `c₂` through a new dart `n`. -/
theorem contour_append_redir {D : Type} [DecidableEq D] {m m' : MData D} {n : D}
    (h : m.IsMullin) (h' : m'.IsMullin) (hsize : m'.size = m.size + 1)
    (hdom : ∀ x ∈ m.dom, x ∈ m'.dom) (hnn : n ∉ m.dom) (hn : n ∈ m'.dom)
    (htree : ∀ x ∈ m.dom, m'.tree x = m.tree x)
    (halp : ∀ x ∈ m.dom, m.tree x = true → m'.alp x = m.alp x)
    (hsig : ∀ d ∈ m.dom, m'.sig d = m.sig d ∨ (m.sig d = m.c2 ∧ m'.sig d = n))
    (hsn : m'.sig n = m.c2)
    (hb : m.baSeg = [] → m.c1 = m.c2 ∧ m'.c1 = n) (hb' : m.baSeg ≠ [] → m'.c1 = m.c1) :
    m'.contour = m.contour ++ [n] := by
  have hsigInv : ∀ y ∈ m.dom, y ≠ m.c2 → m'.sigInv y = m.sigInv y := by
    intro y hy hyc
    have hw := h.sigInv_mem hy
    have hws := h.sig_sigInv hy
    have : m'.sig (m.sigInv y) = y := by
      rcases hsig _ hw with e | ⟨e1, e2⟩
      · rw [e, hws]
      · exact absurd (hws ▸ e1) hyc
    have e := h'.sigInv_sig (hdom _ hw)
    rw [this] at e
    exact e
  have hc2 : m'.sigInv m.c2 = n := by
    rw [← hsn, h'.sigInv_sig hn]
  have hx0 : m'.sigInv m'.c1 = m.sigInv m.c1 := by
    by_cases hba : m.baSeg = []
    · obtain ⟨e1, e2⟩ := hb hba
      rw [e2, e1]
      set z := m.sigInv m.c2 with hz
      have hzm : z ∈ m.dom := h.sigInv_mem h.c2_mem
      have hsz : m.sig z = m.c2 := h.sig_sigInv h.c2_mem
      have : m'.sig z = n := by
        rcases hsig z hzm with e | ⟨-, e⟩
        · exfalso
          have h1 : m'.sigInv m.c2 = z := by rw [← hsz, ← e, h'.sigInv_sig (hdom _ hzm)]
          rw [hc2] at h1
          exact hnn (h1 ▸ hzm)
        · exact e
      rw [← this, h'.sigInv_sig (hdom _ hzm)]
    · rw [hb' hba]
      exact hsigInv _ h.c1_mem (ba_ne_nil_c1_ne h hba)
  have hcs : ∀ x ∈ m.dom, m'.cstep x = m'.sigInv (if m.tree x = true then m.alp x else x) := by
    intro x hx
    unfold MData.cstep
    rw [htree x hx]
    by_cases ht : m.tree x = true
    · simp [ht, halp x hx ht]
    · simp [ht]
  have hcs0 : ∀ x ∈ m.dom, m.cstep x = m.sigInv (if m.tree x = true then m.alp x else x) := by
    intro x hx
    unfold MData.cstep
    by_cases ht : m.tree x = true <;> simp [ht]
  have hy : ∀ x ∈ m.dom, (if m.tree x = true then m.alp x else x) ∈ m.dom := by
    intro x hx
    by_cases ht : m.tree x = true
    · simp [ht, h.alp_mem hx]
    · simp [ht, hx]
  obtain ⟨l, hl⟩ := contour_getLast h
  have hlm : l ∈ m.dom := IsMullin.contour_subset_dom h (List.mem_of_getLast? hl)
  have hlast : m.cstep l = m.sigInv m.c2 := IsMullin.contour_hend h l hl
  have hyl : (if m.tree l = true then m.alp l else l) = m.c2 := by
    have e1 := h.sig_sigInv (hy l hlm)
    have e2 := h.sig_sigInv h.c2_mem
    rw [hcs0 l hlm] at hlast
    rw [← e1, hlast, e2]
  have := contour_append_generic h h' hsize hx0 (fun x hx hne => by
    rw [hcs x hx, hcs0 x hx]
    rw [hcs0 x hx] at hne
    exact hsigInv _ (hy x hx) (fun e => hne (by rw [e]))) hl
  rw [this, hcs l hlm, hyl, hc2]

/-- The contour after a surgery that changes only `c₂` (and `alp` on non-tree darts). -/
theorem contour_append_same {D : Type} [DecidableEq D] {m m' : MData D}
    (h : m.IsMullin) (h' : m'.IsMullin) (hsize : m'.size = m.size + 1)
    (hdom : ∀ x ∈ m.dom, x ∈ m'.dom)
    (htree : ∀ x ∈ m.dom, m'.tree x = m.tree x)
    (halp : ∀ x ∈ m.dom, m.tree x = true → m'.alp x = m.alp x)
    (hsig : ∀ d ∈ m.dom, m'.sig d = m.sig d) (hc1 : m'.c1 = m.c1) :
    m'.contour = m.contour ++ [m.sigInv m.c2] := by
  have hsigInv : ∀ y ∈ m.dom, m'.sigInv y = m.sigInv y := by
    intro y hy
    have hw := h.sigInv_mem hy
    have hws := h.sig_sigInv hy
    have e := h'.sigInv_sig (hdom _ hw)
    rw [hsig _ hw, hws] at e
    exact e
  have hcs : ∀ x ∈ m.dom, m'.cstep x = m'.sigInv (if m.tree x = true then m.alp x else x) := by
    intro x hx
    unfold MData.cstep
    rw [htree x hx]
    by_cases ht : m.tree x = true
    · simp [ht, halp x hx ht]
    · simp [ht]
  have hcs0 : ∀ x ∈ m.dom, m.cstep x = m.sigInv (if m.tree x = true then m.alp x else x) := by
    intro x hx
    unfold MData.cstep
    by_cases ht : m.tree x = true <;> simp [ht]
  have hy : ∀ x ∈ m.dom, (if m.tree x = true then m.alp x else x) ∈ m.dom := by
    intro x hx
    by_cases ht : m.tree x = true
    · simp [ht, h.alp_mem hx]
    · simp [ht, hx]
  have hcc : ∀ x ∈ m.dom, m'.cstep x = m.cstep x := fun x hx => by
    rw [hcs x hx, hcs0 x hx, hsigInv _ (hy x hx)]
  obtain ⟨l, hl⟩ := contour_getLast h
  have hlm : l ∈ m.dom := IsMullin.contour_subset_dom h (List.mem_of_getLast? hl)
  have := contour_append_generic h h' hsize (by rw [hc1, hsigInv _ h.c1_mem])
    (fun x hx _ => hcc x hx) hl
  rw [this, hcc l hlm]
  exact congrArg (fun z => m.contour ++ [z]) (IsMullin.contour_hend h l hl)

variable {s : MullinTriangulation}

theorem contour_pushL (hs : WF s) (hE : 2 ≤ s.edges.length) {j : ℕ} (hj : j = s.tris.length + 1)
    {c : EdgeColor} (hc : c = .red ∨ (c = .yellow ∧ ∀ p ∈ s.lst.head?, s.dcol p ≠ .red))
    (h : s.toData.IsMullin) (h' : (s.pushL j c).toData.IsMullin)
    (hsize : (s.pushL j c).toData.size = s.toData.size + 1) :
    (s.pushL j c).toData.contour = s.toData.contour ++ [Sum.inl (2 * s.edges.length)] := by
  obtain ⟨hd0, hd1, halp, -, -, htree, -, -, hsig, hsn, -, -, hc1a, hc1b, -, -⟩ :=
    pushL_toData hs hE hj hc
  have hba := toData_baSeg hs hE
  refine contour_append_redir (n := Sum.inl (2 * s.edges.length)) h h' hsize ?_
    (inl_new_nmem hs le_rfl) ?_ htree (fun x hx _ => halp x hx) hsig hsn ?_ ?_
  · intro x hx; rw [hd1]; rw [hd0] at hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with hx | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inr hx
  · rw [hd1]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]
  · intro hb
    exact hc1a (by simpa [hba] using hb)
  · intro hb
    refine hc1b (fun hl => hb ?_)
    rw [hba, hl]; rfl

theorem contour_pushR (hs : WF s) (hE : 2 ≤ s.edges.length) {j : ℕ} (hj : j = s.tris.length + 1)
    {c : EdgeColor} (hc : c = .blue ∨ (c = .purple ∧ ∀ q ∈ s.rst.head?, s.dcol q ≠ .blue))
    (h : s.toData.IsMullin) (h' : (s.pushR j c).toData.IsMullin)
    (hsize : (s.pushR j c).toData.size = s.toData.size + 1) :
    (s.pushR j c).toData.contour = s.toData.contour ++ [Sum.inr j] := by
  obtain ⟨hd0, hd1, halp, -, htree, -, hsig, hsn, -, hc1a, hc1b, -, -⟩ :=
    pushR_toData hs hE hj hc
  have hba := toData_baSeg hs hE
  refine contour_append_redir (n := Sum.inr j) h h' hsize ?_
    (inr_new_nmem hs hj) ?_ htree (fun x hx _ => halp x hx) hsig hsn ?_ ?_
  · intro x hx; rw [hd1]; rw [hd0] at hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
  · rw [hd1]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true]
  · intro hb
    exact hc1a (by simpa [hba] using hb)
  · intro hb
    refine hc1b (fun hl => hb ?_)
    rw [hba, hl]; rfl

theorem contour_popR (hs : WF s) (hE : 2 ≤ s.edges.length) {j : ℕ} (hj : j = s.tris.length + 1)
    {q : ℕ} {rest : List ℕ} (hrst : s.rst = q :: rest) (hq : s.dcol q = .blue)
    (h : s.toData.IsMullin) (h' : (s.popR j q rest).toData.IsMullin)
    (hsize : (s.popR j q rest).toData.size = s.toData.size + 1) :
    (s.popR j q rest).toData.contour = s.toData.contour ++ [Sum.inr j] := by
  obtain ⟨hd0, hd1, hnone, hsome, htree, -, hsig, hsn, -, hc1a, hc1b, -, -, -⟩ :=
    popR_toData hs hE hj hrst hq
  obtain ⟨t', ht'⟩ := hs.rst_triOf (q := q) (by rw [hrst]; simp)
  obtain ⟨hmemh, hfixh, halph, halpn, halpo⟩ := hsome t' ht'
  have hba := toData_baSeg hs hE
  refine contour_append_redir (n := Sum.inr j) h h' hsize ?_
    (inr_new_nmem hs hj) ?_ htree ?_ hsig hsn ?_ ?_
  · intro x hx; rw [hd1]; rw [hd0] at hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
  · rw [hd1]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true]
  · intro x hx htx
    by_cases hxh : x = Sum.inr t'.birth
    · subst hxh
      exact absurd htx (by simp [MullinTriangulation.toData, MullinTriangulation.inT])
    · exact halpo x hx hxh
  · intro hb
    exact hc1a (by simpa [hba] using hb)
  · intro hb
    refine hc1b (fun hl => hb ?_)
    rw [hba, hl]; rfl

theorem contour_popL (hs : WF s) (hE : 2 ≤ s.edges.length) {j : ℕ} (hj : j = s.tris.length + 1)
    {p : ℕ} {rest : List ℕ} (hl : s.lst = p :: rest) (hp : s.dcol p = .red)
    (h : s.toData.IsMullin) (h' : (s.popL j p rest).toData.IsMullin)
    (hsize : (s.popL j p rest).toData.size = s.toData.size + 1) :
    (s.popL j p rest).toData.contour = s.toData.contour ++ [Sum.inl (dartRev p)] := by
  obtain ⟨hdom, halp, hsig, htree, hc1, -, -, -⟩ := popL_toData hs hE hj hl hp
  have hba := toData_baSeg hs hE
  have hlast : s.toData.baSeg.getLast? = some (Sum.inl p) := by
    rw [hba, hl]; simp
  have := contour_append_same h h' hsize (fun x hx => by rw [hdom]; exact hx) htree
    (fun x hx _ => halp x hx) hsig hc1
  rw [this, sigInv_c2_eq_alp_last h hlast]
  rfl

/-- The dart appended to the contour by step `x` (design §1.2): `inl (2E)` for `e1` and the push of
`n1`, `inr j` for `e2` and `n2`, and `inl (dartRev p)` for the pop of the red top `p` by `n1`. -/
def contourDart (s : MullinTriangulation) : Step → MDart
  | .e1 => Sum.inl (2 * s.edges.length)
  | .e2 => Sum.inr (s.tris.length + 1)
  | .n1 =>
    match s.lst with
    | p :: _ => if s.dcol p = .red then Sum.inl (dartRev p) else Sum.inl (2 * s.edges.length)
    | [] => Sum.inl (2 * s.edges.length)
  | .n2 => Sum.inr (s.tris.length + 1)

/-- **The contour grows by one dart per step** (stable name; consumed by INF-A4):
`contour m_{j+1} = contour m_j ++ [d_{j+1}]`. -/
theorem contour_ofWalk_append (xs : List Step) (x : Step) (hxs : xs ≠ []) :
    (MullinTriangulation.ofWalk (xs ++ [x])).toData.contour =
      (MullinTriangulation.ofWalk xs).toData.contour ++
        [contourDart (MullinTriangulation.ofWalk xs) x] := by
  obtain ⟨hs, hE, hj⟩ := ofWalk_step_hyps hxs
  have h := ofWalk_isMullin xs hxs
  have h' := ofWalk_isMullin (xs ++ [x]) (by simp)
  have hsz := ofWalk_size (xs ++ [x]) (by simp)
  have hsz0 := ofWalk_size xs hxs
  rw [ofWalk_append_singleton] at h' hsz ⊢
  generalize MullinTriangulation.ofWalk xs = s at *
  have hsize : (s.step (xs.length + 1) x).toData.size = s.toData.size + 1 := by
    rw [hsz, hsz0]; simp
  rcases step_cases s (xs.length + 1) x with ⟨rfl, hst⟩ | ⟨rfl, hst⟩ | ⟨rfl, p, rest, hl, hp, hst⟩ |
    ⟨rfl, hn, hst⟩ | ⟨rfl, q, rest, hr, hq, hst⟩ | ⟨rfl, hn, hst⟩
  · rw [hst] at h' hsize ⊢
    exact contour_pushL hs hE hj (Or.inl rfl) h h' hsize
  · rw [hst] at h' hsize ⊢
    have := contour_pushR hs hE hj (c := .blue) (Or.inl rfl) h h' hsize
    rw [this]; simp [contourDart, hj]
  · rw [hst] at h' hsize ⊢
    have := contour_popL hs hE hj hl hp h h' hsize
    rw [this]; simp [contourDart, hl, hp]
  · rw [hst] at h' hsize ⊢
    have := contour_pushL hs hE hj (c := .yellow) (Or.inr ⟨rfl, hn⟩) h h' hsize
    rw [this]
    cases hl : s.lst with
    | nil => simp [contourDart, hl]
    | cons p rest =>
      have : s.dcol p ≠ .red := hn p (by simp [hl])
      simp [contourDart, hl, this]
  · rw [hst] at h' hsize ⊢
    have := contour_popR hs hE hj hr hq h h' hsize
    rw [this]; simp [contourDart, hj]
  · rw [hst] at h' hsize ⊢
    have := contour_pushR hs hE hj (c := .purple) (Or.inr ⟨rfl, hn⟩) h h' hsize
    rw [this]; simp [contourDart, hj]

end DirectedUST.Mullin
