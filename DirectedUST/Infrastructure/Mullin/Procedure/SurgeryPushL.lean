module

public import DirectedUST.Infrastructure.Mullin.Procedure.SurgeryBasic
public import DirectedUST.Infrastructure.Mullin.Procedure.SurgeryChain

/-!
# One-step surgery for the left push (`e1` and `n1` yellow) (packet PR2)

`pushL_toData` is the literal step lemma for `s.pushL j c` with `c` red or yellow: the new darts are
named, `alp` and `tree` are unchanged on old darts, `sig` changes exactly on the old darts whose
probe chain crosses the corner `e0 = dartRev (top of the left stack)` (they are sent to the new
dart `inl (2E)`), and the new `c1`, `c2`, `vidx`, `ebar` are given.  `pushL_sig_top` names the
changed dart when the left stack is non-empty.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {s : MullinTriangulation}

theorem pushL_appendOnly (s : MullinTriangulation) (j : ℕ) (c : EdgeColor) :
    AppendOnly s (s.pushL j c)
      [⟨c, s.dtail s.act, s.vred.length, j⟩, ⟨.green, s.vred.length, s.dhead s.act, j⟩]
      ⟨s.act, 2 * (s.edges.length + 1) + 1, 2 * s.edges.length + 1, j⟩ :=
  ⟨rfl, rfl, ⟨[true], rfl⟩⟩

theorem pushL_edges_length (s : MullinTriangulation) (j : ℕ) (c : EdgeColor) :
    (s.pushL j c).edges.length = s.edges.length + 2 := by
  simp [MullinTriangulation.pushL]

theorem pushL_bdry {s : MullinTriangulation} (j : ℕ) (c : EdgeColor) {A : List ℕ}
    (hA : s.bdry = A ++ s.lst.headD 1 :: s.act :: s.rst) :
    (s.pushL j c).bdry = A ++ s.lst.headD 1 :: 2 * s.edges.length ::
      (2 * (s.edges.length + 1)) :: s.rst := by
  have h1 : [1] ++ s.lst.reverse = A ++ [s.lst.headD 1] := by
    unfold MullinTriangulation.bdry at hA
    have : ([1] ++ s.lst.reverse) ++ (s.act :: s.rst) = (A ++ [s.lst.headD 1]) ++ (s.act :: s.rst) := by
      simpa using hA
    exact List.append_cancel_right this
  unfold MullinTriangulation.bdry
  simp only [MullinTriangulation.pushL, List.reverse_cons]
  have : ([1] ++ (s.lst.reverse ++ [2 * s.edges.length]) ++ [2 * (s.edges.length + 1)] ++ s.rst) =
      (([1] ++ s.lst.reverse) ++ [2 * s.edges.length, 2 * (s.edges.length + 1)] ++ s.rst) := by simp
  rw [this, h1]; simp

/-- `phi` is unchanged by `pushL` away from the active dart and the top of the left stack. -/
theorem pushL_phi_old (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1) {c : EdgeColor}
    (hc : c = .red ∨ (c = .yellow ∧ ∀ p ∈ s.lst.head?, s.dcol p ≠ .red)) {d : ℕ}
    (hd : d < 2 * s.edges.length) (hz : d ≠ s.lst.headD 1) (ha : d ≠ s.act) :
    (s.pushL j c).phi d = s.phi d := by
  have hs' := pushL_wf hs hj hc
  obtain ⟨A, hA⟩ := hs.bdry_split
  have ho := pushL_appendOnly s j c
  cases ht : s.triOf d with
  | some t => exact ho.phi_old_tri ht
  | none =>
    have hb := (hs.triOf_eq_none_iff hd).1 ht
    have hT : d ∉ (⟨s.act, 2 * (s.edges.length + 1) + 1, 2 * s.edges.length + 1, j⟩ : TTri).darts := by
      simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, not_or]
      omega
    have ht' := ho.triOf_new_of_nmem ht hT
    unfold MullinTriangulation.phi
    rw [ht', ht]
    simp only
    have hn1 := hs.bdry_nodup
    have hn2 := hs'.bdry_nodup
    rw [pushL_bdry j c hA] at hn2 ⊢
    rw [hA] at hn1 ⊢
    have e1 : A ++ s.lst.headD 1 :: 2 * s.edges.length :: (2 * (s.edges.length + 1)) :: s.rst =
        A ++ s.lst.headD 1 :: [2 * s.edges.length, 2 * (s.edges.length + 1)] ++ s.rst := by simp
    have e2 : A ++ s.lst.headD 1 :: s.act :: s.rst = A ++ s.lst.headD 1 :: [s.act] ++ s.rst := by simp
    rw [e1] at hn2 ⊢
    rw [e2] at hn1 ⊢
    refine cycNext_splice hn1 hn2 ?_
    rw [hA] at hb
    simp only [List.mem_append, List.mem_cons] at hb ⊢
    tauto

/-- The face successor of the top of the left stack becomes the new red/yellow dart. -/
theorem pushL_phi_z0 (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1) {c : EdgeColor}
    (hc : c = .red ∨ (c = .yellow ∧ ∀ p ∈ s.lst.head?, s.dcol p ≠ .red)) :
    (s.pushL j c).phi (s.lst.headD 1) = 2 * s.edges.length := by
  have hs' := pushL_wf hs hj hc
  obtain ⟨A, hA⟩ := hs.bdry_split
  have hb' := pushL_bdry j c hA
  exact hs'.phi_bdry_cons (A := A) hb'

/-! ### Facts about the top `z0` of the left stack -/

theorem WF.lst_col (hs : WF s) : ∀ x ∈ s.lst, s.dcol x = .red ∨ s.dcol x = .yellow := by
  obtain ⟨c, d, h⟩ := hs.lcol
  intro x hx
  have : s.dcol x ∈ s.lst.map s.dcol := List.mem_map_of_mem hx
  rw [h] at this
  simp only [List.mem_append, List.mem_replicate] at this
  tauto

theorem WF.z0_lt (hs : WF s) : s.lst.headD 1 < 2 * s.edges.length := by
  apply hs.lst_one_lt
  cases hl : s.lst <;> simp

theorem WF.z0_ne_act (hs : WF s) : s.lst.headD 1 ≠ s.act := by
  have := hs.act_nmem
  cases hl : s.lst with
  | nil => simp; exact fun h => this.1 h.symm
  | cons p rest => simp; intro h; apply this.2.1; rw [hl]; simp [h]

theorem WF.dhead_z0 (hs : WF s) : s.dhead (s.lst.headD 1) = s.dtail s.act := by
  have h := hs.lchain
  cases hl : s.lst with
  | nil => rw [hl] at h; simpa using h
  | cons p rest =>
    rw [hl] at h
    simpa using (List.isChain_cons_cons.1 h).1

theorem WF.z0_tail_red (hs : WF s) : s.vred[s.dtail (dartRev (s.lst.headD 1))]! = true := by
  have : s.dtail (dartRev (s.lst.headD 1)) = s.dtail s.act := by
    rw [← hs.dhead_z0]; rfl
  rw [this]; exact hs.act_tail_red

/-- The dart `dartRev a` of the active edge is not the top of the left stack. -/
theorem WF.z0_ne_dartRev_act (hs : WF s) (hE : 2 ≤ s.edges.length) :
    s.lst.headD 1 ≠ dartRev s.act := by
  intro h
  have hact := hs.act_eq
  cases hl : s.lst with
  | nil =>
    rw [hl] at h
    simp only [List.headD_nil] at h
    unfold dartRev at h; split_ifs at h <;> omega
  | cons p rest =>
    rw [hl] at h
    simp only [List.headD_cons] at h
    have hp : p < 2 * s.edges.length := hs.lst_lt p (by rw [hl]; simp)
    have hc := hs.lst_col p (by rw [hl]; simp)
    have hry := hs.ry_dart hp hc
    have h1 : s.dtail p = s.dhead s.act := by rw [h]; rfl
    rw [h1, hs.act_head_blue] at hry
    simp at hry

/-! ### New darts of `pushL` -/

theorem pushL_new_dcol (s : MullinTriangulation) (j : ℕ) (c : EdgeColor) :
    (s.pushL j c).dcol (2 * s.edges.length) = c ∧ (s.pushL j c).dcol (2 * s.edges.length + 1) = c ∧
    (s.pushL j c).dcol (2 * s.edges.length + 2) = .green ∧
    (s.pushL j c).dcol (2 * s.edges.length + 3) = .green := by
  have h0 := new_dart0 s (s.pushL j c) ⟨c, s.dtail s.act, s.vred.length, j⟩
    [⟨.green, s.vred.length, s.dhead s.act, j⟩] rfl
  have h1 := new_dart1 s (s.pushL j c) ⟨c, s.dtail s.act, s.vred.length, j⟩
    ⟨.green, s.vred.length, s.dhead s.act, j⟩ [] rfl
  exact ⟨h0.1, h0.2.2.2.1, h1.1, h1.2.2.2.1⟩

theorem triOf_none_of_ge (hs : WF s) {d : ℕ} (hd : 2 * s.edges.length ≤ d) : s.triOf d = none := by
  cases h : s.triOf d with
  | none => rfl
  | some t =>
    obtain ⟨ht, hdt⟩ := triOf_mem h
    have := hs.tri_lt t ht d hdt
    omega

theorem pushL_nfStop_new (hs : WF s) (j : ℕ) {c : EdgeColor} (hc : c = .red ∨ c = .yellow) :
    (s.pushL j c).nfStop (2 * s.edges.length) = some (Sum.inl (2 * s.edges.length)) := by
  have ho := pushL_appendOnly s j c
  have h1 : (s.pushL j c).triOf (2 * s.edges.length) = none := by
    rw [ho.triOf_new_of_nmem (triOf_none_of_ge hs le_rfl)]
    simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, not_or]
    have := hs.act_lt
    omega
  have h2 : (s.pushL j c).isRY (2 * s.edges.length) = true := by
    simp [MullinTriangulation.isRY, (pushL_new_dcol s j c).1]
    tauto
  unfold MullinTriangulation.nfStop
  rw [h1]; simp [h2]

theorem WF.rotCW_e0 (hs : WF s) : s.rotCW (dartRev (s.lst.headD 1)) = s.act := by
  unfold MullinTriangulation.rotCW; rw [dartRev_dartRev]; exact hs.phi_z0

theorem WF.nfStop_act (hs : WF s) : s.nfStop s.act = none := by
  unfold MullinTriangulation.nfStop
  have hb : s.act ∈ s.bdry := by simp [MullinTriangulation.bdry]
  rw [(hs.triOf_eq_none_iff hs.act_lt).2 hb]
  have : s.isRY s.act = false := by simp [MullinTriangulation.isRY, hs.act_green]
  simp [this]

theorem WF.act_red_tail (hs : WF s) : s.vred[s.dtail s.act]! = true := hs.act_tail_red

/-- The chain lemma for `pushL`: every old probe chain either is unchanged or passes through
`e0 = dartRev (top of the left stack)`, in which case it now stops at the new dart `inl (2E)`. -/
theorem pushL_nextFrom (hs : WF s) (hE : 2 ≤ s.edges.length) {j : ℕ} (hj : j = s.tris.length + 1)
    {c : EdgeColor} (hc : c = .red ∨ (c = .yellow ∧ ∀ p ∈ s.lst.head?, s.dcol p ≠ .red)) {f : ℕ}
    (hf : f < 2 * s.edges.length) (hfr : s.vred[s.dtail f]! = true) :
    ((s.pushL j c).nextFrom f = s.nextFrom f ∧
      ¬ (f = dartRev (s.lst.headD 1) ∨ (s.nfStop (s.rotCW f) = none ∧
        s.rotCW f = dartRev (s.lst.headD 1)))) ∨
    ((f = dartRev (s.lst.headD 1) ∨ (s.nfStop (s.rotCW f) = none ∧
        s.rotCW f = dartRev (s.lst.headD 1))) ∧
      s.nextFrom f = s.endM ∧ (s.pushL j c).nextFrom f = Sum.inl (2 * s.edges.length)) := by
  have hc' : c = .red ∨ c = .yellow := by rcases hc with h | ⟨h, _⟩ <;> simp [h]
  have ho := pushL_appendOnly s j c
  have hz0 := hs.z0_lt
  have hE0 : dartRev (s.lst.headD 1) < 2 * s.edges.length := dartRev_lt hz0
  refine sig_chain hs hE hE0 hs.z0_tail_red hs.rotCW_e0 hs.nfStop_act ?_ ?_ hf hfr
  · intro g hg hgr hge
    have hdg : dartRev g < 2 * s.edges.length := dartRev_lt hg
    have hrg : (s.pushL j c).rotCW g = s.rotCW g := by
      unfold MullinTriangulation.rotCW
      refine pushL_phi_old hs hj hc hdg ?_ ?_
      · intro h; apply hge; rw [← dartRev_dartRev g, h]
      · intro h
        have h1 : s.dtail g = s.dhead s.act := by
          have : g = dartRev s.act := by rw [← dartRev_dartRev g, h]
          rw [this]; rfl
        rw [h1, hs.act_head_blue] at hgr; simp at hgr
    refine ⟨hrg, ?_⟩
    obtain ⟨hl1, -⟩ := hs.rotCW_spec hg
    refine ho.nfStop_old hs hl1 ?_
    simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      apply hge
      have := hs.phi_eq_act hdg (by unfold MullinTriangulation.rotCW at h; exact h)
      rw [← dartRev_dartRev g, this]
    · omega
    · omega
  · left
    have h1 : (s.pushL j c).rotCW (dartRev (s.lst.headD 1)) = 2 * s.edges.length := by
      unfold MullinTriangulation.rotCW; rw [dartRev_dartRev]; exact pushL_phi_z0 hs hj hc
    rw [h1]; exact pushL_nfStop_new hs j hc'

/-! ### `phi` on the new darts -/

theorem pushL_triOf_new (hs : WF s) (j : ℕ) (c : EdgeColor) {d : ℕ}
    (hd : d = 2 * s.edges.length + 3 ∨ d = 2 * s.edges.length + 1 ∨ d = s.act) :
    (s.pushL j c).triOf d = some ⟨s.act, 2 * (s.edges.length + 1) + 1, 2 * s.edges.length + 1, j⟩ := by
  have ho := pushL_appendOnly s j c
  have hact := hs.act_lt
  have hnone : s.triOf d = none := by
    rcases hd with h | h | h
    · exact triOf_none_of_ge hs (by omega)
    · exact triOf_none_of_ge hs (by omega)
    · subst h; exact (hs.triOf_eq_none_iff hact).2 (by simp [MullinTriangulation.bdry])
  refine ho.triOf_new_of_mem hnone ?_
  simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem pushL_phi_new (hs : WF s) (j : ℕ) (c : EdgeColor) :
    (s.pushL j c).phi (2 * s.edges.length + 3) = 2 * s.edges.length + 1 ∧
    (s.pushL j c).phi (2 * s.edges.length + 1) = s.act := by
  have hact := hs.act_lt
  constructor
  · unfold MullinTriangulation.phi
    rw [pushL_triOf_new hs j c (Or.inl rfl)]
    have h1 : (2 * s.edges.length + 3 == s.act) = false := by simp; omega
    have h2 : (2 * s.edges.length + 3 == 2 * (s.edges.length + 1) + 1) = true := by simp; omega
    simp [h1, h2]
  · unfold MullinTriangulation.phi
    rw [pushL_triOf_new hs j c (Or.inr (Or.inl rfl))]
    have h1 : (2 * s.edges.length + 1 == s.act) = false := by simp; omega
    have h2 : (2 * s.edges.length + 1 == 2 * (s.edges.length + 1) + 1) = false := by simp
    simp [h1, h2]

theorem pushL_phi_2E (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1) {c : EdgeColor}
    (hc : c = .red ∨ (c = .yellow ∧ ∀ p ∈ s.lst.head?, s.dcol p ≠ .red)) :
    (s.pushL j c).phi (2 * s.edges.length) = 2 * (s.edges.length + 1) := by
  have hs' := pushL_wf hs hj hc
  obtain ⟨A, hA⟩ := hs.bdry_split
  have hb' := pushL_bdry j c hA
  have e1 : A ++ s.lst.headD 1 :: 2 * s.edges.length :: (2 * (s.edges.length + 1)) :: s.rst =
      (A ++ [s.lst.headD 1]) ++ 2 * s.edges.length :: (2 * (s.edges.length + 1)) :: s.rst := by simp
  have ho := pushL_appendOnly s j c
  have hnone : (s.pushL j c).triOf (2 * s.edges.length) = none := by
    rw [ho.triOf_new_of_nmem (triOf_none_of_ge hs le_rfl)]
    simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, not_or]
    have := hs.act_lt
    omega
  unfold MullinTriangulation.phi
  rw [hnone]
  simp only
  rw [hb', e1]
  have := hs'.bdry_nodup
  rw [hb', e1] at this
  exact cycNext_cons_cons this

/-! ### The rotation `sig` -/

/-- Old darts keep their rotation image, except those whose probe chain passes through the corner
`e0`: these are sent to the new dart `inl (2E)` and had `endM` as their image. -/
theorem pushL_sig_old (hs : WF s) (hE : 2 ≤ s.edges.length) {j : ℕ} (hj : j = s.tris.length + 1)
    {c : EdgeColor} (hc : c = .red ∨ (c = .yellow ∧ ∀ p ∈ s.lst.head?, s.dcol p ≠ .red))
    {d : MDart} (hd : d ∈ s.mdarts) :
    (s.pushL j c).sig d = s.sig d ∨
      (s.sig d = s.endM ∧ (s.pushL j c).sig d = Sum.inl (2 * s.edges.length)) := by
  have ho := pushL_appendOnly s j c
  obtain ⟨hlt, hred⟩ := hs.srcOf_spec hd
  rw [sig_eq_nextFrom_src, sig_eq_nextFrom_src, ho.srcOf_old hs hd]
  rcases pushL_nextFrom hs hE hj hc hlt hred with ⟨h, -⟩ | ⟨-, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2⟩

/-- When the left stack is non-empty its top gives an old dart that is sent to the new dart. -/
theorem pushL_sig_top (hs : WF s) (hE : 2 ≤ s.edges.length) {j : ℕ} (hj : j = s.tris.length + 1)
    {c : EdgeColor} (hc : c = .red ∨ (c = .yellow ∧ ∀ p ∈ s.lst.head?, s.dcol p ≠ .red))
    {p : ℕ} {rest : List ℕ} (hl : s.lst = p :: rest) :
    Sum.inl (dartRev p) ∈ s.mdarts ∧ s.sig (Sum.inl (dartRev p)) = s.endM ∧
      (s.pushL j c).sig (Sum.inl (dartRev p)) = Sum.inl (2 * s.edges.length) := by
  have hz : s.lst.headD 1 = p := by simp [hl]
  have hp : p < 2 * s.edges.length := hs.lst_lt p (by rw [hl]; simp)
  have hpc := hs.lst_col p (by rw [hl]; simp)
  have hry : s.isRY (dartRev p) = true := by
    simp [MullinTriangulation.isRY, dcol_dartRev, hpc]
  have hmem : Sum.inl (dartRev p) ∈ s.mdarts := by
    unfold MullinTriangulation.mdarts
    rw [List.mem_append]; left
    exact List.mem_map.2 ⟨dartRev p, List.mem_filter.2 ⟨List.mem_range.2 (dartRev_lt hp), hry⟩, rfl⟩
  refine ⟨hmem, ?_⟩
  have := pushL_nextFrom hs hE hj hc (f := dartRev p) (dartRev_lt hp) (by
    have := hs.z0_tail_red; rwa [hz] at this)
  rw [hz] at this
  rcases this with ⟨-, hn⟩ | ⟨-, h1, h2⟩
  · exact absurd (Or.inl rfl) hn
  · exact ⟨h1, h2⟩

/-! ### Sig on the new darts of `pushL` -/

theorem pushL_vred_old (s : MullinTriangulation) (j : ℕ) (c : EdgeColor) {v : ℕ}
    (hv : v < s.vred.length) : (s.pushL j c).vred[v]! = s.vred[v]! := by
  have : (s.pushL j c).vred = s.vred ++ [true] := rfl
  rw [this]; exact wf_getElem!_append_left _ _ hv

theorem pushL_ng_T (hs : WF s) (j : ℕ) {c : EdgeColor} (hc : c = .red ∨ c = .yellow) :
    (s.pushL j c).ng ⟨s.act, 2 * (s.edges.length + 1) + 1, 2 * s.edges.length + 1, j⟩ =
      2 * s.edges.length + 1 := by
  have ho := pushL_appendOnly s j c
  obtain ⟨c0, c1, c2, c3⟩ := pushL_new_dcol s j c
  have hca : (s.pushL j c).dcol s.act = .green := by rw [ho.dcol_old hs.act_lt]; exact hs.act_green
  have hne : (c != EdgeColor.green) = true := by rcases hc with rfl | rfl <;> decide
  have e3 : 2 * (s.edges.length + 1) + 1 = 2 * s.edges.length + 3 := by omega
  unfold MullinTriangulation.ng
  simp only [TTri.darts, e3, List.find?_cons, hca, c3, c1, hne]
  simp

theorem pushL_isBlueTri_T (hs : WF s) (j : ℕ) {c : EdgeColor} (hc : c = .red ∨ c = .yellow) :
    (s.pushL j c).isBlueTri ⟨s.act, 2 * (s.edges.length + 1) + 1, 2 * s.edges.length + 1, j⟩ =
      false := by
  obtain ⟨c0, c1, c2, c3⟩ := pushL_new_dcol s j c
  unfold MullinTriangulation.isBlueTri
  rw [pushL_ng_T hs j hc]
  simp [MullinTriangulation.isRY, c1]
  tauto

theorem pushL_nfStop_act (hs : WF s) (j : ℕ) {c : EdgeColor} (hc : c = .red ∨ c = .yellow) :
    (s.pushL j c).nfStop s.act = none := by
  have ho := pushL_appendOnly s j c
  have : s.isRY s.act = false := by simp [MullinTriangulation.isRY, hs.act_green]
  unfold MullinTriangulation.nfStop
  simp only [pushL_triOf_new hs j c (Or.inr (Or.inr rfl)), pushL_isBlueTri_T hs j hc,
    ho.isRY_old hs.act_lt, this]
  simp

theorem pushL_sig_new_left (hs : WF s) (hE : 2 ≤ s.edges.length) {j : ℕ}
    (hj : j = s.tris.length + 1)
    {c : EdgeColor} (hc : c = .red ∨ (c = .yellow ∧ ∀ p ∈ s.lst.head?, s.dcol p ≠ .red)) :
    (s.pushL j c).sig (Sum.inl (2 * s.edges.length)) = s.endM := by
  have hc' : c = .red ∨ c = .yellow := by rcases hc with h | ⟨h, _⟩ <;> simp [h]
  have hs' := pushL_wf hs hj hc
  have ho := pushL_appendOnly s j c
  have hE' : 2 ≤ (s.pushL j c).edges.length := by rw [pushL_edges_length]; omega
  have hlt : 2 * s.edges.length < 2 * (s.pushL j c).edges.length := by
    rw [pushL_edges_length]; omega
  have hred : (s.pushL j c).vred[(s.pushL j c).dtail (2 * s.edges.length)]! = true := by
    have h0 := (new_dart0 s (s.pushL j c) ⟨c, s.dtail s.act, s.vred.length, j⟩
      [⟨.green, s.vred.length, s.dhead s.act, j⟩] rfl).2.1
    simp only at h0
    rw [h0, pushL_vred_old s j c (hs.dtail_lt hs.act_lt)]
    exact hs.act_tail_red
  have hrot : (s.pushL j c).rotCW (2 * s.edges.length) = s.act := by
    unfold MullinTriangulation.rotCW
    rw [dartRev_even]; exact (pushL_phi_new hs j c).2
  show (s.pushL j c).nextFrom (2 * s.edges.length) = s.nextFrom s.act
  rw [hs'.nextFrom_shift hE' hlt hred (by rw [hrot]; exact pushL_nfStop_act hs j hc'), hrot]
  rcases pushL_nextFrom hs hE hj hc hs.act_lt hs.act_red_tail with ⟨h, -⟩ | ⟨hh, -, -⟩
  · exact h
  · exact absurd hh (chain_not_hit_act hs hE hs.act_lt hs.act_red_tail
      (e0 := dartRev (s.lst.headD 1)) hs.rotCW_e0 hs.nfStop_act)

theorem pushL_nfStop_2E1 (hs : WF s) (j : ℕ) {c : EdgeColor} (hc : c = .red ∨ c = .yellow) :
    (s.pushL j c).nfStop (2 * s.edges.length + 1) = some (Sum.inl (2 * s.edges.length + 1)) := by
  obtain ⟨c0, c1, c2, c3⟩ := pushL_new_dcol s j c
  have hry : (s.pushL j c).isRY (2 * s.edges.length + 1) = true := by
    simp [MullinTriangulation.isRY, c1]; tauto
  unfold MullinTriangulation.nfStop
  simp only [pushL_triOf_new hs j c (Or.inr (Or.inl rfl)), pushL_isBlueTri_T hs j hc, hry]
  simp

theorem pushL_nfStop_2E2 (hs : WF s) (j : ℕ) (c : EdgeColor) :
    (s.pushL j c).nfStop (2 * s.edges.length + 2) = none := by
  have ho := pushL_appendOnly s j c
  obtain ⟨c0, c1, c2, c3⟩ := pushL_new_dcol s j c
  have hry : (s.pushL j c).isRY (2 * s.edges.length + 2) = false := by
    simp [MullinTriangulation.isRY, c2]
  have h1 : (s.pushL j c).triOf (2 * s.edges.length + 2) = none := by
    rw [ho.triOf_new_of_nmem (triOf_none_of_ge hs (by omega))]
    simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, not_or]
    have := hs.act_lt
    omega
  unfold MullinTriangulation.nfStop
  rw [h1]; simp [hry]

theorem pushL_sig_new_right (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1)
    {c : EdgeColor} (hc : c = .red ∨ (c = .yellow ∧ ∀ p ∈ s.lst.head?, s.dcol p ≠ .red)) :
    (s.pushL j c).sig (Sum.inl (2 * s.edges.length + 1)) = Sum.inl (2 * s.edges.length + 1) := by
  have hc' : c = .red ∨ c = .yellow := by rcases hc with h | ⟨h, _⟩ <;> simp [h]
  have r1 : (s.pushL j c).rotCW (2 * s.edges.length + 1) = 2 * (s.edges.length + 1) := by
    unfold MullinTriangulation.rotCW
    rw [dartRev_odd]; exact pushL_phi_2E hs hj hc
  have r2 : (s.pushL j c).rotCW (2 * (s.edges.length + 1)) = 2 * s.edges.length + 1 := by
    unfold MullinTriangulation.rotCW
    rw [dartRev_even, show 2 * (s.edges.length + 1) + 1 = 2 * s.edges.length + 3 by omega]
    exact (pushL_phi_new hs j c).1
  show (s.pushL j c).nextFrom (2 * s.edges.length + 1) = _
  have e2 : 2 * (s.edges.length + 1) = 2 * s.edges.length + 2 := by omega
  refine nextFrom_of_stop2 _ _ ?_ ?_
  · rw [r1, e2]; exact pushL_nfStop_2E2 hs j c
  · rw [r1, r2]; exact pushL_nfStop_2E1 hs j hc'

theorem pushL_endM (hs : WF s) (j : ℕ) {c : EdgeColor} (hc : c = .red ∨ c = .yellow) :
    (s.pushL j c).endM = Sum.inl (2 * s.edges.length + 1) := by
  have r : (s.pushL j c).rotCW (s.pushL j c).act = 2 * s.edges.length + 1 := by
    unfold MullinTriangulation.rotCW
    show (s.pushL j c).phi (dartRev (2 * (s.edges.length + 1))) = _
    rw [dartRev_even, show 2 * (s.edges.length + 1) + 1 = 2 * s.edges.length + 3 by omega]
    exact (pushL_phi_new hs j c).1
  exact nextFrom_of_stop1 _ _ (by rw [r]; exact pushL_nfStop_2E1 hs j hc)

/-! ### Darts, `alp`, tree, marks -/

theorem pushL_inlDarts (hs : WF s) (j : ℕ) {c : EdgeColor} (hc : c = .red ∨ c = .yellow) :
    inlDarts (s.pushL j c) =
      inlDarts s ++ [Sum.inl (2 * s.edges.length), Sum.inl (2 * s.edges.length + 1)] := by
  have ho := pushL_appendOnly s j c
  obtain ⟨c0, c1, c2, c3⟩ := pushL_new_dcol s j c
  unfold inlDarts
  rw [pushL_edges_length, show 2 * (s.edges.length + 2) = 2 * s.edges.length + 1 + 1 + 1 + 1 by omega]
  simp only [List.range_succ, List.filter_append, List.map_append]
  have hold : (List.range (2 * s.edges.length)).filter (fun d => (s.pushL j c).isRY d) =
      (List.range (2 * s.edges.length)).filter (fun d => s.isRY d) := by
    apply List.filter_congr
    intro d hd
    exact ho.isRY_old (List.mem_range.1 hd)
  rw [hold]
  have r0 : (s.pushL j c).isRY (2 * s.edges.length) = true := by
    simp [MullinTriangulation.isRY, c0]; tauto
  have r1 : (s.pushL j c).isRY (2 * s.edges.length + 1) = true := by
    simp [MullinTriangulation.isRY, c1]; tauto
  have r2 : (s.pushL j c).isRY (2 * s.edges.length + 2) = false := by
    simp [MullinTriangulation.isRY, c2]
  have r3 : (s.pushL j c).isRY (2 * s.edges.length + 3) = false := by
    simp [MullinTriangulation.isRY, c3]
  simp [r0, r1, r2, r3]

theorem pushL_inrDarts (hs : WF s) (j : ℕ) {c : EdgeColor} (hc : c = .red ∨ c = .yellow) :
    inrDarts (s.pushL j c) = inrDarts s := by
  have ho := pushL_appendOnly s j c
  unfold inrDarts
  rw [ho.tris, List.filter_append]
  have hT := pushL_isBlueTri_T hs j hc
  have : s.tris.filter (fun t => (s.pushL j c).isBlueTri t) = s.tris.filter (fun t => s.isBlueTri t) := by
    apply List.filter_congr
    intro t ht
    exact ho.isBlueTri_old hs ht
  rw [this]; simp [hT]

theorem pushL_mdarts (hs : WF s) (j : ℕ) {c : EdgeColor} (hc : c = .red ∨ c = .yellow) :
    (s.pushL j c).mdarts =
      inlDarts s ++ [Sum.inl (2 * s.edges.length), Sum.inl (2 * s.edges.length + 1)] ++
        inrDarts s := by
  rw [mdarts_eq, pushL_inlDarts hs j hc, pushL_inrDarts hs j hc]

theorem pushL_alp_old (hs : WF s) (j : ℕ) (c : EdgeColor)
    {d : MDart} (hd : d ∈ s.mdarts) : (s.pushL j c).alp d = s.alp d := by
  have ho := pushL_appendOnly s j c
  rcases mem_mdarts_cases hd with ⟨d0, rfl, -, -⟩ | ⟨t, ht, rfl, hb⟩
  · rfl
  · obtain ⟨h1, h2, hs3⟩ := hs.tri_birth_mem ht
    have hng := hs.ng_spec ht
    have hlt : dartRev (s.ng t) < 2 * s.edges.length := dartRev_lt (hs.tri_lt t ht _ hng.1)
    simp only [MullinTriangulation.alp]
    rw [ho.tri_old h1 h2, hs3, ho.ng_old hs ht]
    cases h : s.triOf (dartRev (s.ng t)) with
    | some t' => rw [ho.triOf_old h]
    | none =>
      have hne : dartRev (s.ng t) ∉ (⟨s.act, 2 * (s.edges.length + 1) + 1, 2 * s.edges.length + 1,
          j⟩ : TTri).darts := by
        simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨?_, by omega, by omega⟩
        intro h'
        apply hng.2.1
        have : s.ng t = dartRev s.act := by rw [← h', dartRev_dartRev]
        rw [this, dcol_dartRev]; exact hs.act_green
      rw [ho.triOf_new_of_nmem h hne]

theorem WF.rst_col (hs : WF s) : ∀ x ∈ s.rst, s.dcol x = .blue ∨ s.dcol x = .purple := by
  obtain ⟨c, d, h⟩ := hs.rcol
  intro x hx
  have : s.dcol x ∈ s.rst.map s.dcol := List.mem_map_of_mem hx
  rw [h] at this
  simp only [List.mem_append, List.mem_replicate] at this
  tauto

theorem pushL_inT_old (hs : WF s) (j : ℕ) (c : EdgeColor) {d : MDart} (hd : d ∈ s.mdarts) :
    (s.pushL j c).inT d = s.inT d := by
  have ho := pushL_appendOnly s j c
  rcases mem_mdarts_cases hd with ⟨d0, rfl, hlt, -⟩ | ⟨t, ht, rfl, -⟩
  · exact ho.isRY_old hlt
  · rfl

theorem pushL_inT_new (hs : WF s) (j : ℕ) {c : EdgeColor} (hc : c = .red ∨ c = .yellow) :
    (s.pushL j c).inT (Sum.inl (2 * s.edges.length)) = true ∧
    (s.pushL j c).inT (Sum.inl (2 * s.edges.length + 1)) = true := by
  obtain ⟨c0, c1, c2, c3⟩ := pushL_new_dcol s j c
  constructor <;> simp [MullinTriangulation.inT, MullinTriangulation.isRY, c0, c1] <;> tauto

theorem pushL_vidx (hs : WF s) (j : ℕ) (c : EdgeColor) :
    (s.pushL j c).vidx = s.vidx + (if c = .yellow then 1 else 0) := by
  have ho := pushL_appendOnly s j c
  unfold MullinTriangulation.vidx MullinTriangulation.lowerLeft
  have hl : (s.pushL j c).lst = 2 * s.edges.length :: s.lst := rfl
  rw [hl, List.reverse_cons, List.filter_append]
  have : s.lst.reverse.filter (fun d => (s.pushL j c).dcol d = .yellow) =
      s.lst.reverse.filter (fun d => s.dcol d = .yellow) := by
    apply List.filter_congr
    intro d hd
    rw [ho.dcol_old (hs.lst_lt d (List.mem_reverse.1 hd))]
  rw [this, List.length_append]
  have h0 := (pushL_new_dcol s j c).1
  have hf : ([2 * s.edges.length].filter fun d => decide ((s.pushL j c).dcol d = .yellow)).length =
      if c = .yellow then 1 else 0 := by
    simp only [List.filter_cons, List.filter_nil, h0]
    by_cases h : c = .yellow <;> simp [h]
  rw [hf]

theorem pushL_ebar (hs : WF s) (j : ℕ) (c : EdgeColor) : (s.pushL j c).ebar = s.ebar := by
  have ho := pushL_appendOnly s j c
  have hur : (s.pushL j c).upperRight = s.upperRight := by
    unfold MullinTriangulation.upperRight
    show s.rst.filter (fun d => (s.pushL j c).dcol d = .blue) = _
    apply List.filter_congr
    intro d hd
    rw [ho.dcol_old (hs.rst_lt d hd)]
  unfold MullinTriangulation.ebar
  rw [hur]
  cases hq : s.upperRight.getLast? with
  | none => rfl
  | some q =>
    simp only [Option.bind_some]
    have hqm : q ∈ s.rst := by
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hq
      have : q ∈ s.upperRight := by rw [hys]; simp
      exact (List.mem_filter.1 this).1
    have hqlt : dartRev q < 2 * s.edges.length := dartRev_lt (hs.rst_lt q hqm)
    cases h : s.triOf (dartRev q) with
    | some t' => rw [ho.triOf_old h]
    | none =>
      have hne : dartRev q ∉ (⟨s.act, 2 * (s.edges.length + 1) + 1, 2 * s.edges.length + 1,
          j⟩ : TTri).darts := by
        simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨?_, by omega, by omega⟩
        intro h'
        have : q = dartRev s.act := by rw [← h', dartRev_dartRev]
        have hc := hs.rst_col q hqm
        rw [this, dcol_dartRev, hs.act_green] at hc
        simp at hc
      rw [ho.triOf_new_of_nmem h hne]

theorem WF.one_nmem_lst (hs : WF s) : 1 ∉ s.lst := by
  have h := hs.bdry_nodup
  simp only [MullinTriangulation.bdry, List.cons_append, List.nil_append, List.nodup_cons] at h
  intro hm
  apply h.1
  simp [hm]

/-- The start corner: when the left stack is empty it coincides with the end corner and moves to
the new dart; otherwise it is unchanged. -/
theorem pushL_startM_nil (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1) {c : EdgeColor}
    (hc : c = .red ∨ (c = .yellow ∧ ∀ p ∈ s.lst.head?, s.dcol p ≠ .red)) (hl : s.lst = []) :
    s.startM = s.endM ∧ (s.pushL j c).startM = Sum.inl (2 * s.edges.length) := by
  have hc' : c = .red ∨ c = .yellow := by rcases hc with h | ⟨h, _⟩ <;> simp [h]
  have ho := pushL_appendOnly s j c
  constructor
  · unfold MullinTriangulation.startM MullinTriangulation.endM
    have h1 : s.phi 1 = s.act := by rw [hs.phi_one, hl]; simp
    have : s.isRY s.act = false := by simp [MullinTriangulation.isRY, hs.act_green]
    simp [h1, this]
  · unfold MullinTriangulation.startM
    have h1 : (s.pushL j c).phi 1 = 2 * s.edges.length := by
      have := pushL_phi_z0 hs hj hc
      rw [hl] at this; simpa using this
    have h2 : (s.pushL j c).isRY (2 * s.edges.length) = true := by
      simp [MullinTriangulation.isRY, (pushL_new_dcol s j c).1]; tauto
    simp [h1, h2]

theorem pushL_startM_cons (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1) {c : EdgeColor}
    (hc : c = .red ∨ (c = .yellow ∧ ∀ p ∈ s.lst.head?, s.dcol p ≠ .red)) {p : ℕ}
    {rest : List ℕ} (hl : s.lst = p :: rest) : (s.pushL j c).startM = s.startM := by
  have ho := pushL_appendOnly s j c
  have hE := hs.edges_pos
  have hphi : (s.pushL j c).phi 1 = s.phi 1 := by
    refine pushL_phi_old hs hj hc (by omega) ?_ ?_
    · rw [hl]; simp only [List.headD_cons]
      intro h; exact hs.one_nmem_lst (by rw [hl, h]; simp)
    · exact fun h => hs.act_nmem.1 h.symm
  have hq : ∃ q ∈ s.lst, s.phi 1 = q := by
    rw [hs.phi_one]
    cases hr : s.lst.reverse with
    | nil => rw [hl] at hr; simp at hr
    | cons q qs =>
      refine ⟨q, ?_, by simp⟩
      rw [← List.mem_reverse, hr]; simp
  obtain ⟨q, hqm, hq⟩ := hq
  have hqlt := hs.lst_lt q hqm
  have hqc := hs.lst_col q hqm
  have hry : s.isRY q = true := by simp [MullinTriangulation.isRY]; tauto
  have hry' : (s.pushL j c).isRY q = true := by rw [ho.isRY_old hqlt]; exact hry
  unfold MullinTriangulation.startM
  simp only [hphi, hq, hry, hry']
  simp

/-- **Step lemma for the left push** (cases `e1` and `n1` with a yellow push).  Writing `k` for the
number of edges of `s`, `m = s.toData` and `m' = (s.pushL j c).toData`: the new darts are
`inl (2k)` and `inl (2k+1)` (the new red/yellow edge, appended to the red/yellow part of `dom`);
`alp`, `tree` are unchanged on old darts; `sig` is unchanged on old darts except the darts whose
probe chain passes the corner at the old active dart, which are sent to `inl (2k)` (and had `c2`
as their old image); `sig (inl (2k)) = c2`, `sig (inl (2k+1))` is a fixed point, the new `c2` is
`inl (2k+1)`, the marked vertex index increases by one iff the new edge is yellow, `ebar` is
unchanged, and `c1` moves to `inl (2k)` exactly when the left stack was empty (in which case
`c1 = c2`). -/
theorem pushL_toData (hs : WF s) (hE : 2 ≤ s.edges.length) {j : ℕ} (hj : j = s.tris.length + 1)
    {c : EdgeColor} (hc : c = .red ∨ (c = .yellow ∧ ∀ p ∈ s.lst.head?, s.dcol p ≠ .red)) :
    s.toData.dom = inlDarts s ++ inrDarts s ∧
    (s.pushL j c).toData.dom =
      (inlDarts s ++ [Sum.inl (2 * s.edges.length), Sum.inl (2 * s.edges.length + 1)]) ++
        inrDarts s ∧
    (∀ d ∈ s.toData.dom, (s.pushL j c).toData.alp d = s.toData.alp d) ∧
    (s.pushL j c).toData.alp (Sum.inl (2 * s.edges.length)) = Sum.inl (2 * s.edges.length + 1) ∧
    (s.pushL j c).toData.alp (Sum.inl (2 * s.edges.length + 1)) = Sum.inl (2 * s.edges.length) ∧
    (∀ d ∈ s.toData.dom, (s.pushL j c).toData.tree d = s.toData.tree d) ∧
    (s.pushL j c).toData.tree (Sum.inl (2 * s.edges.length)) = true ∧
    (s.pushL j c).toData.tree (Sum.inl (2 * s.edges.length + 1)) = true ∧
    (∀ d ∈ s.toData.dom, (s.pushL j c).toData.sig d = s.toData.sig d ∨
      (s.toData.sig d = s.toData.c2 ∧
        (s.pushL j c).toData.sig d = Sum.inl (2 * s.edges.length))) ∧
    (s.pushL j c).toData.sig (Sum.inl (2 * s.edges.length)) = s.toData.c2 ∧
    (s.pushL j c).toData.sig (Sum.inl (2 * s.edges.length + 1)) =
      Sum.inl (2 * s.edges.length + 1) ∧
    (s.pushL j c).toData.c2 = Sum.inl (2 * s.edges.length + 1) ∧
    (s.lst = [] → s.toData.c1 = s.toData.c2 ∧
      (s.pushL j c).toData.c1 = Sum.inl (2 * s.edges.length)) ∧
    (s.lst ≠ [] → (s.pushL j c).toData.c1 = s.toData.c1) ∧
    (s.pushL j c).toData.vidx = s.toData.vidx + (if c = .yellow then 1 else 0) ∧
    (s.pushL j c).toData.ebar = s.toData.ebar := by
  have hc' : c = .red ∨ c = .yellow := by rcases hc with h | ⟨h, _⟩ <;> simp [h]
  refine ⟨mdarts_eq s, pushL_mdarts hs j hc', fun d hd => pushL_alp_old hs j c hd,
    congrArg Sum.inl (dartRev_even _), congrArg Sum.inl (dartRev_odd _),
    fun d hd => pushL_inT_old hs j c hd, (pushL_inT_new hs j hc').1, (pushL_inT_new hs j hc').2,
    fun d hd => pushL_sig_old hs hE hj hc hd, pushL_sig_new_left hs hE hj hc,
    pushL_sig_new_right hs hj hc, pushL_endM hs j hc', ?_, ?_, pushL_vidx hs j c,
    pushL_ebar hs j c⟩
  · intro hl; exact pushL_startM_nil hs hj hc hl
  · intro hl
    obtain ⟨p, rest, h⟩ := List.exists_cons_of_ne_nil hl
    exact pushL_startM_cons hs hj hc h

end DirectedUST.Mullin
