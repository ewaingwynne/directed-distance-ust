module

public import DirectedUST.Infrastructure.Mullin.Procedure.SurgeryPushR

/-!
# One-step surgery for the left pop (`n1` with a red top of the left stack) (packet PR2)

`popL_toData`: the Mullin map data is unchanged except that `c2` moves to the popped red dart.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {s : MullinTriangulation}

theorem popL_appendOnly (s : MullinTriangulation) (j p : ℕ) (rest : List ℕ) :
    AppendOnly s (s.popL j p rest) [⟨.green, s.dtail p, s.dhead s.act, j⟩]
      ⟨p, s.act, 2 * s.edges.length + 1, j⟩ :=
  ⟨rfl, rfl, ⟨[], by simp [MullinTriangulation.popL]⟩⟩

theorem popL_edges_length (s : MullinTriangulation) (j p : ℕ) (rest : List ℕ) :
    (s.popL j p rest).edges.length = s.edges.length + 1 := by
  simp [MullinTriangulation.popL]

/-- The boundary around the popped dart `p`: `bdry = B ++ z1 :: p :: act :: rst`. -/
theorem WF.bdry_split_pop (hs : WF s) {p : ℕ} {rest : List ℕ} (hl : s.lst = p :: rest) :
    ∃ B : List ℕ, s.bdry = B ++ rest.headD 1 :: p :: s.act :: s.rst := by
  unfold MullinTriangulation.bdry
  rw [hl]
  cases rest with
  | nil => exact ⟨[], by simp⟩
  | cons r rest' =>
    refine ⟨1 :: rest'.reverse, ?_⟩
    simp

theorem popL_bdry (j : ℕ) {p : ℕ} {rest B : List ℕ} (hl : s.lst = p :: rest)
    (hB : s.bdry = B ++ rest.headD 1 :: p :: s.act :: s.rst) :
    (s.popL j p rest).bdry = B ++ rest.headD 1 :: 2 * s.edges.length :: s.rst := by
  have h1 : [1] ++ rest.reverse = B ++ [rest.headD 1] := by
    unfold MullinTriangulation.bdry at hB
    rw [hl] at hB
    have : ([1] ++ rest.reverse) ++ (p :: s.act :: s.rst) =
        (B ++ [rest.headD 1]) ++ (p :: s.act :: s.rst) := by simpa using hB
    exact List.append_cancel_right this
  unfold MullinTriangulation.bdry
  simp only [MullinTriangulation.popL]
  have : ([1] ++ rest.reverse ++ [2 * s.edges.length] ++ s.rst) =
      (([1] ++ rest.reverse) ++ [2 * s.edges.length] ++ s.rst) := by simp
  rw [this, h1]; simp

theorem popL_phi_old (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1) {p : ℕ} {rest : List ℕ}
    (hl : s.lst = p :: rest) (hp : s.dcol p = .red) {d : ℕ} (hd : d < 2 * s.edges.length)
    (hz : d ≠ rest.headD 1) (ha : d ≠ s.act) : (s.popL j p rest).phi d = s.phi d := by
  have hs' := popL_wf hs hj hl hp
  obtain ⟨B, hB⟩ := hs.bdry_split_pop hl
  have ho := popL_appendOnly s j p rest
  cases ht : s.triOf d with
  | some t => exact ho.phi_old_tri ht
  | none =>
    have hb := (hs.triOf_eq_none_iff hd).1 ht
    by_cases hdp : d = p
    · subst hdp
      have h1 : (s.popL j d rest).triOf d = some ⟨d, s.act, 2 * s.edges.length + 1, j⟩ :=
        ho.triOf_new_of_mem ht (by simp [TTri.darts])
      rw [hs.phi_lst_head hl]
      unfold MullinTriangulation.phi; rw [h1]; simp
    · have hT : d ∉ (⟨p, s.act, 2 * s.edges.length + 1, j⟩ : TTri).darts := by
        simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, not_or]
        omega
      have ht' := ho.triOf_new_of_nmem ht hT
      unfold MullinTriangulation.phi
      rw [ht', ht]
      simp only
      have hn1 := hs.bdry_nodup
      have hn2 := hs'.bdry_nodup
      have hb' := popL_bdry j hl hB
      rw [hb'] at hn2 ⊢
      rw [hB] at hn1 ⊢
      have e1 : B ++ rest.headD 1 :: 2 * s.edges.length :: s.rst =
          B ++ rest.headD 1 :: [2 * s.edges.length] ++ s.rst := by simp
      have e2 : B ++ rest.headD 1 :: p :: s.act :: s.rst =
          B ++ rest.headD 1 :: [p, s.act] ++ s.rst := by simp
      rw [e1] at hn2 ⊢
      rw [e2] at hn1 ⊢
      refine cycNext_splice hn1 hn2 ?_
      rw [hB] at hb
      simp only [List.mem_append, List.mem_cons] at hb ⊢
      tauto

theorem popL_phi_z1 (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1) {p : ℕ} {rest : List ℕ}
    (hl : s.lst = p :: rest) (hp : s.dcol p = .red) :
    (s.popL j p rest).phi (rest.headD 1) = 2 * s.edges.length := by
  have hs' := popL_wf hs hj hl hp
  obtain ⟨B, hB⟩ := hs.bdry_split_pop hl
  exact hs'.phi_bdry_cons (A := B) (popL_bdry j hl hB)

theorem WF.phi_z1 (hs : WF s) {p : ℕ} {rest : List ℕ} (hl : s.lst = p :: rest) :
    s.phi (rest.headD 1) = p := by
  obtain ⟨B, hB⟩ := hs.bdry_split_pop hl
  exact hs.phi_bdry_cons hB

theorem WF.z1_lt (hs : WF s) {p : ℕ} {rest : List ℕ} (hl : s.lst = p :: rest) :
    rest.headD 1 < 2 * s.edges.length := by
  apply hs.lst_one_lt
  rw [hl]; cases rest <;> simp

theorem WF.dhead_z1 (hs : WF s) {p : ℕ} {rest : List ℕ} (hl : s.lst = p :: rest) :
    s.dhead (rest.headD 1) = s.dtail p := by
  have h := hs.lchain
  rw [hl] at h
  cases rest with
  | nil => simpa using (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 h).2).1
  | cons r rest' =>
    simpa using (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 h).2).1

theorem popL_new_dcol (s : MullinTriangulation) (j p : ℕ) (rest : List ℕ) :
    (s.popL j p rest).dcol (2 * s.edges.length) = .green ∧
    (s.popL j p rest).dcol (2 * s.edges.length + 1) = .green := by
  have h0 := new_dart0 s (s.popL j p rest) ⟨.green, s.dtail p, s.dhead s.act, j⟩ [] rfl
  exact ⟨h0.1, h0.2.2.2.1⟩

theorem popL_triOf_T (hs : WF s) (j : ℕ) {p : ℕ} {rest : List ℕ} (hl : s.lst = p :: rest) {d : ℕ}
    (hd : d = p ∨ d = s.act ∨ d = 2 * s.edges.length + 1) :
    (s.popL j p rest).triOf d = some ⟨p, s.act, 2 * s.edges.length + 1, j⟩ := by
  have ho := popL_appendOnly s j p rest
  have hp_lt : p < 2 * s.edges.length := hs.lst_lt p (by rw [hl]; simp)
  have hnone : s.triOf d = none := by
    rcases hd with h | h | h
    · subst h; exact (hs.triOf_eq_none_iff hp_lt).2 (by simp [MullinTriangulation.bdry, hl])
    · subst h; exact (hs.triOf_eq_none_iff hs.act_lt).2 (by simp [MullinTriangulation.bdry])
    · exact triOf_none_of_ge hs (by omega)
  refine ho.triOf_new_of_mem hnone ?_
  simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false]
  tauto

theorem popL_isBlueTri_T (hs : WF s) (j : ℕ) {p : ℕ} {rest : List ℕ} (hl : s.lst = p :: rest)
    (hp : s.dcol p = .red) :
    (s.popL j p rest).isBlueTri ⟨p, s.act, 2 * s.edges.length + 1, j⟩ = false := by
  have ho := popL_appendOnly s j p rest
  have hp_lt : p < 2 * s.edges.length := hs.lst_lt p (by rw [hl]; simp)
  have hcp : (s.popL j p rest).dcol p = .red := by rw [ho.dcol_old hp_lt]; exact hp
  have hca : (s.popL j p rest).dcol s.act = .green := by
    rw [ho.dcol_old hs.act_lt]; exact hs.act_green
  have hne : (EdgeColor.red != EdgeColor.green) = true := by decide
  unfold MullinTriangulation.isBlueTri MullinTriangulation.ng
  simp only [TTri.darts, List.find?_cons, hcp, hne]
  simp [MullinTriangulation.isRY, hcp]

theorem popL_nfStop_old (hs : WF s) (j : ℕ) {p : ℕ} {rest : List ℕ} (hl : s.lst = p :: rest)
    (hp : s.dcol p = .red) {d : ℕ} (hd : d < 2 * s.edges.length) :
    (s.popL j p rest).nfStop d = s.nfStop d := by
  have ho := popL_appendOnly s j p rest
  have hp_lt : p < 2 * s.edges.length := hs.lst_lt p (by rw [hl]; simp)
  by_cases hdT : d = p ∨ d = s.act
  · have hT := popL_isBlueTri_T hs j hl hp
    have hry : s.isRY d = (decide (d = p)) := by
      rcases hdT with rfl | rfl
      · simp [MullinTriangulation.isRY, hp]
      · have : s.act ≠ p := by
          intro h; apply hs.act_nmem.2.1; rw [h, hl]; simp
        simp [MullinTriangulation.isRY, hs.act_green, this]
    have hnone : s.triOf d = none := by
      rcases hdT with rfl | rfl
      · exact (hs.triOf_eq_none_iff hp_lt).2 (by simp [MullinTriangulation.bdry, hl])
      · exact (hs.triOf_eq_none_iff hs.act_lt).2 (by simp [MullinTriangulation.bdry])
    unfold MullinTriangulation.nfStop
    rw [popL_triOf_T hs j hl (by tauto), hnone]
    simp only [hT, ho.isRY_old hd, hry]
    simp
  · refine ho.nfStop_old hs hd ?_
    simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, not_or]
    push_neg at hdT
    refine ⟨hdT.1, hdT.2, by omega⟩

/-! ### The rotation `sig` -/

theorem popL_nfStop_p (hs : WF s) {p : ℕ} {rest : List ℕ} (hl : s.lst = p :: rest)
    (hp : s.dcol p = .red) : s.nfStop p = some (Sum.inl p) := by
  have hp_lt : p < 2 * s.edges.length := hs.lst_lt p (by rw [hl]; simp)
  unfold MullinTriangulation.nfStop
  rw [(hs.triOf_eq_none_iff hp_lt).2 (by simp [MullinTriangulation.bdry, hl])]
  simp [MullinTriangulation.isRY, hp]

theorem popL_nfStop_2E (hs : WF s) (j : ℕ) {p : ℕ} {rest : List ℕ} (hl : s.lst = p :: rest) :
    (s.popL j p rest).nfStop (2 * s.edges.length) = none := by
  have ho := popL_appendOnly s j p rest
  have hry : (s.popL j p rest).isRY (2 * s.edges.length) = false := by
    simp [MullinTriangulation.isRY, (popL_new_dcol s j p rest).1]
  have h1 : (s.popL j p rest).triOf (2 * s.edges.length) = none := by
    rw [ho.triOf_new_of_nmem (triOf_none_of_ge hs le_rfl)]
    simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, not_or]
    have := hs.act_lt
    have := hs.lst_lt p (by rw [hl]; simp)
    omega
  unfold MullinTriangulation.nfStop
  rw [h1]; simp [hry]

theorem popL_rot_2E (hs : WF s) (j : ℕ) {p : ℕ} {rest : List ℕ} (hl : s.lst = p :: rest) :
    (s.popL j p rest).rotCW (2 * s.edges.length) = p := by
  have hp_lt : p < 2 * s.edges.length := hs.lst_lt p (by rw [hl]; simp)
  unfold MullinTriangulation.rotCW
  rw [dartRev_even]
  unfold MullinTriangulation.phi
  rw [popL_triOf_T hs j hl (Or.inr (Or.inr rfl))]
  have h1 : (2 * s.edges.length + 1 == p) = false := by simp; omega
  have h2 : (2 * s.edges.length + 1 == s.act) = false := by simp; have := hs.act_lt; omega
  simp [h1, h2]

theorem popL_sig_old (hs : WF s) (hE : 2 ≤ s.edges.length) {j : ℕ} (hj : j = s.tris.length + 1)
    {p : ℕ} {rest : List ℕ} (hl : s.lst = p :: rest) (hp : s.dcol p = .red) {d : MDart}
    (hd : d ∈ s.mdarts) : (s.popL j p rest).sig d = s.sig d := by
  have hs' := popL_wf hs hj hl hp
  have ho := popL_appendOnly s j p rest
  have hE' : 2 ≤ (s.popL j p rest).edges.length := by rw [popL_edges_length]; omega
  have hz := hs.z1_lt hl
  have hp_lt : p < 2 * s.edges.length := hs.lst_lt p (by rw [hl]; simp)
  obtain ⟨hlt, hred⟩ := hs.srcOf_spec hd
  rw [sig_eq_nextFrom_src, sig_eq_nextFrom_src, ho.srcOf_old hs hd]
  have hbp := hs.ry_dart hp_lt (Or.inl hp)
  refine sig_chain_same hs hs' hE hE' (e0 := dartRev (rest.headD 1)) (r0 := p) (a' := 2 * s.edges.length)
    (X := Sum.inl p) ?_ (popL_nfStop_p hs hl hp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hlt hred
  · unfold MullinTriangulation.rotCW; rw [dartRev_dartRev]; exact hs.phi_z1 hl
  · intro g hg hgr hge
    have hdg : dartRev g < 2 * s.edges.length := dartRev_lt hg
    have hrg : (s.popL j p rest).rotCW g = s.rotCW g := by
      unfold MullinTriangulation.rotCW
      refine popL_phi_old hs hj hl hp hdg ?_ ?_
      · intro h; apply hge; rw [← dartRev_dartRev g, h]
      · intro h
        have h1 : s.dtail g = s.dhead s.act := by
          have : g = dartRev s.act := by rw [← dartRev_dartRev g, h]
          rw [this]; rfl
        rw [h1, hs.act_head_blue] at hgr; simp at hgr
    exact ⟨hrg, popL_nfStop_old hs j hl hp (hs.rotCW_spec hg).1⟩
  · intro f hf hfr
    rw [ho.dtail_old (by omega)]
    have : (s.popL j p rest).vred = s.vred := rfl
    rw [this]; exact hfr
  · intro f hf; rw [popL_edges_length]; omega
  · unfold MullinTriangulation.rotCW; rw [dartRev_dartRev]; exact popL_phi_z1 hs hj hl hp
  · exact popL_nfStop_2E hs j hl
  · exact popL_rot_2E hs j hl
  · rw [popL_nfStop_old hs j hl hp hp_lt]; exact popL_nfStop_p hs hl hp

theorem popL_endM (hs : WF s) (j : ℕ) {p : ℕ} {rest : List ℕ} (hl : s.lst = p :: rest)
    (hp : s.dcol p = .red) : (s.popL j p rest).endM = Sum.inl p := by
  have hp_lt : p < 2 * s.edges.length := hs.lst_lt p (by rw [hl]; simp)
  exact nextFrom_of_stop1 _ _ (by
    show (s.popL j p rest).nfStop ((s.popL j p rest).rotCW (2 * s.edges.length)) = _
    rw [popL_rot_2E hs j hl, popL_nfStop_old hs j hl hp hp_lt]; exact popL_nfStop_p hs hl hp)

/-! ### Darts, `alp`, `tree`, marks -/

theorem popL_inlDarts (hs : WF s) (j p : ℕ) (rest : List ℕ) :
    inlDarts (s.popL j p rest) = inlDarts s := by
  have ho := popL_appendOnly s j p rest
  obtain ⟨c0, c1⟩ := popL_new_dcol s j p rest
  unfold inlDarts
  rw [popL_edges_length, show 2 * (s.edges.length + 1) = 2 * s.edges.length + 1 + 1 by omega]
  simp only [List.range_succ, List.filter_append, List.map_append]
  have hold : (List.range (2 * s.edges.length)).filter (fun d => (s.popL j p rest).isRY d) =
      (List.range (2 * s.edges.length)).filter (fun d => s.isRY d) := by
    apply List.filter_congr
    intro d hd
    exact ho.isRY_old (List.mem_range.1 hd)
  rw [hold]
  have r0 : (s.popL j p rest).isRY (2 * s.edges.length) = false := by
    simp [MullinTriangulation.isRY, c0]
  have r1 : (s.popL j p rest).isRY (2 * s.edges.length + 1) = false := by
    simp [MullinTriangulation.isRY, c1]
  simp [r0, r1]

theorem popL_inrDarts (hs : WF s) (j : ℕ) {p : ℕ} {rest : List ℕ} (hl : s.lst = p :: rest)
    (hp : s.dcol p = .red) : inrDarts (s.popL j p rest) = inrDarts s := by
  have ho := popL_appendOnly s j p rest
  unfold inrDarts
  rw [ho.tris, List.filter_append]
  have hT := popL_isBlueTri_T hs j hl hp
  have : s.tris.filter (fun t => (s.popL j p rest).isBlueTri t) =
      s.tris.filter (fun t => s.isBlueTri t) := by
    apply List.filter_congr
    intro t ht
    exact ho.isBlueTri_old hs ht
  rw [this]; simp [hT]

theorem popL_inT_old (hs : WF s) (j p : ℕ) (rest : List ℕ) {d : MDart} (hd : d ∈ s.mdarts) :
    (s.popL j p rest).inT d = s.inT d := by
  have ho := popL_appendOnly s j p rest
  rcases mem_mdarts_cases hd with ⟨d0, rfl, hlt, -⟩ | ⟨t, ht, rfl, -⟩
  · exact ho.isRY_old hlt
  · rfl

theorem popL_alp_old (hs : WF s) (j : ℕ) {p : ℕ} {rest : List ℕ} (hl : s.lst = p :: rest)
    (hp : s.dcol p = .red) {d : MDart} (hd : d ∈ s.mdarts) :
    (s.popL j p rest).alp d = s.alp d := by
  have ho := popL_appendOnly s j p rest
  rcases mem_mdarts_cases hd with ⟨d0, rfl, -, -⟩ | ⟨t, ht, rfl, hb⟩
  · rfl
  · obtain ⟨h1, h2, hs3⟩ := hs.tri_birth_mem ht
    have hng := hs.ng_spec ht
    have hbs := hs.blue_tri_spec ht hb
    have hlt : dartRev (s.ng t) < 2 * s.edges.length := dartRev_lt (hs.tri_lt t ht _ hng.1)
    have e : (s.popL j p rest).alp (Sum.inr t.birth) =
        match (s.popL j p rest).triOf (dartRev (s.ng t)) with
        | some t' => Sum.inr t'.birth
        | none => Sum.inr t.birth := by
      simp only [MullinTriangulation.alp]
      rw [ho.tri_old h1 h2, hs3, ho.ng_old hs ht]
      rfl
    have e0 : s.alp (Sum.inr t.birth) =
        match s.triOf (dartRev (s.ng t)) with
        | some t' => Sum.inr t'.birth
        | none => Sum.inr t.birth := by
      simp only [MullinTriangulation.alp]
      rw [hs3]
      rfl
    rw [e, e0]
    cases h : s.triOf (dartRev (s.ng t)) with
    | some t' => rw [ho.triOf_old h]
    | none =>
      have hne : dartRev (s.ng t) ∉ (⟨p, s.act, 2 * s.edges.length + 1, j⟩ : TTri).darts := by
        simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨?_, ?_, by omega⟩
        · intro h'
          have : s.ng t = dartRev p := by rw [← h', dartRev_dartRev]
          have hc := hbs.2.2.2.2.2.1
          rw [this, dcol_dartRev, hp] at hc
          rcases hc with hc | hc <;> exact absurd hc (by decide)
        · intro h'
          apply hng.2.1
          have : s.ng t = dartRev s.act := by rw [← h', dartRev_dartRev]
          rw [this, dcol_dartRev]; exact hs.act_green
      rw [ho.triOf_new_of_nmem h hne]

theorem popL_vidx (hs : WF s) (j : ℕ) {p : ℕ} {rest : List ℕ} (hl : s.lst = p :: rest)
    (hp : s.dcol p = .red) : (s.popL j p rest).vidx = s.vidx := by
  have ho := popL_appendOnly s j p rest
  unfold MullinTriangulation.vidx MullinTriangulation.lowerLeft
  have hl' : (s.popL j p rest).lst = rest := rfl
  rw [hl', hl, List.reverse_cons, List.filter_append]
  have : rest.reverse.filter (fun d => (s.popL j p rest).dcol d = .yellow) =
      rest.reverse.filter (fun d => s.dcol d = .yellow) := by
    apply List.filter_congr
    intro d hd
    rw [ho.dcol_old (hs.lst_lt d (by rw [hl]; simp [List.mem_reverse.1 hd]))]
  rw [this]
  simp [hp]

theorem popL_startM (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1) {p : ℕ} {rest : List ℕ}
    (hl : s.lst = p :: rest) (hp : s.dcol p = .red) :
    (s.popL j p rest).startM = s.startM := by
  have ho := popL_appendOnly s j p rest
  have hE := hs.edges_pos
  have hp_lt : p < 2 * s.edges.length := hs.lst_lt p (by rw [hl]; simp)
  cases rest with
  | nil =>
    have h1 : s.phi 1 = p := by rw [hs.phi_one, hl]; simp
    have h2 : (s.popL j p []).phi 1 = 2 * s.edges.length := by
      have := popL_phi_z1 hs hj hl hp
      simpa using this
    have h3 : (s.popL j p []).isRY (2 * s.edges.length) = false := by
      simp [MullinTriangulation.isRY, (popL_new_dcol s j p []).1]
    have h4 : s.isRY p = true := by simp [MullinTriangulation.isRY, hp]
    unfold MullinTriangulation.startM
    simp only [h1, h2, h3, h4]
    simp only [Bool.false_eq_true, if_false, if_true]
    exact popL_endM hs j hl hp
  | cons r rest' =>
    have hphi : (s.popL j p (r :: rest')).phi 1 = s.phi 1 := by
      refine popL_phi_old hs hj hl hp (by omega) ?_ ?_
      · simp only [List.headD_cons]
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
    have hry' : (s.popL j p (r :: rest')).isRY q = true := by rw [ho.isRY_old hqlt]; exact hry
    unfold MullinTriangulation.startM
    simp only [hphi, hq, hry, hry']
    simp

theorem popL_ebar (hs : WF s) (j : ℕ) {p : ℕ} {rest : List ℕ} (hl : s.lst = p :: rest)
    (hp : s.dcol p = .red) : (s.popL j p rest).ebar = s.ebar := by
  have ho := popL_appendOnly s j p rest
  have hur : (s.popL j p rest).upperRight = s.upperRight := by
    unfold MullinTriangulation.upperRight
    show s.rst.filter (fun d => (s.popL j p rest).dcol d = .blue) = _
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
      have hcol : s.dcol (dartRev q) = .blue ∨ s.dcol (dartRev q) = .purple := by
        rw [dcol_dartRev]; exact hs.rst_col q hqm
      have hne : dartRev q ∉ (⟨p, s.act, 2 * s.edges.length + 1, j⟩ : TTri).darts := by
        simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨?_, ?_, by omega⟩
        · intro h'; rw [h', hp] at hcol; rcases hcol with h'' | h'' <;> exact absurd h'' (by decide)
        · intro h'; rw [h', hs.act_green] at hcol
          rcases hcol with h'' | h'' <;> exact absurd h'' (by decide)
      rw [ho.triOf_new_of_nmem h hne]

/-- **Step lemma for the left pop** (case `n1` with a red top `p` of the left stack): the Mullin map
data is unchanged (same darts, `alp`, `sig`, `tree`, `c1`, `vidx`, `ebar`) except that `c2` becomes
`inl p`. -/
theorem popL_toData (hs : WF s) (hE : 2 ≤ s.edges.length) {j : ℕ} (hj : j = s.tris.length + 1)
    {p : ℕ} {rest : List ℕ} (hl : s.lst = p :: rest) (hp : s.dcol p = .red) :
    (s.popL j p rest).toData.dom = s.toData.dom ∧
    (∀ d ∈ s.toData.dom, (s.popL j p rest).toData.alp d = s.toData.alp d) ∧
    (∀ d ∈ s.toData.dom, (s.popL j p rest).toData.sig d = s.toData.sig d) ∧
    (∀ d ∈ s.toData.dom, (s.popL j p rest).toData.tree d = s.toData.tree d) ∧
    (s.popL j p rest).toData.c1 = s.toData.c1 ∧
    (s.popL j p rest).toData.c2 = Sum.inl p ∧
    (s.popL j p rest).toData.vidx = s.toData.vidx ∧
    (s.popL j p rest).toData.ebar = s.toData.ebar := by
  refine ⟨?_, fun d hd => popL_alp_old hs j hl hp hd, fun d hd => popL_sig_old hs hE hj hl hp hd,
    fun d hd => popL_inT_old hs j p rest hd, popL_startM hs hj hl hp, popL_endM hs j hl hp,
    popL_vidx hs j hl hp, popL_ebar hs j hl hp⟩
  show (s.popL j p rest).mdarts = s.mdarts
  rw [mdarts_eq, mdarts_eq, popL_inlDarts hs, popL_inrDarts hs j hl hp]

end DirectedUST.Mullin
