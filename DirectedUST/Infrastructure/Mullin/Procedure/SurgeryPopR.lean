module

public import DirectedUST.Infrastructure.Mullin.Procedure.SurgeryPushL

/-!
# One-step surgery for the right pop (`n2` with a blue top of the right stack) (packet PR2)

`popR_toData` is the literal step lemma for `s.popR j q rest`: the only new dart is the half edge
`inr j`; at most one old `alp` entry changes (the half edge behind `q`, if any, is paired with
`inr j`); `sig` changes exactly on the old darts whose probe chain crosses the corner `e0`
(they go to `inr j`); `c2` becomes `inr j`.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {s : MullinTriangulation}

theorem popR_appendOnly (s : MullinTriangulation) (j q : ℕ) (rest : List ℕ) :
    AppendOnly s (s.popR j q rest) [⟨.green, s.dtail s.act, s.dhead q, j⟩]
      ⟨s.act, q, 2 * s.edges.length + 1, j⟩ :=
  ⟨rfl, rfl, ⟨[], by simp [MullinTriangulation.popR]⟩⟩

theorem popR_edges_length (s : MullinTriangulation) (j q : ℕ) (rest : List ℕ) :
    (s.popR j q rest).edges.length = s.edges.length + 1 := by
  simp [MullinTriangulation.popR]

theorem popR_bdry (j q : ℕ) {rest A : List ℕ} (hrst : s.rst = q :: rest)
    (hA : s.bdry = A ++ s.lst.headD 1 :: s.act :: s.rst) :
    (s.popR j q rest).bdry = A ++ s.lst.headD 1 :: 2 * s.edges.length :: rest := by
  have h1 : [1] ++ s.lst.reverse = A ++ [s.lst.headD 1] := by
    unfold MullinTriangulation.bdry at hA
    have : ([1] ++ s.lst.reverse) ++ (s.act :: s.rst) =
        (A ++ [s.lst.headD 1]) ++ (s.act :: s.rst) := by simpa using hA
    exact List.append_cancel_right this
  unfold MullinTriangulation.bdry
  simp only [MullinTriangulation.popR]
  have : ([1] ++ s.lst.reverse ++ [2 * s.edges.length] ++ rest) =
      (([1] ++ s.lst.reverse) ++ [2 * s.edges.length] ++ rest) := by simp
  rw [this, h1]; simp

/-- `phi` is unchanged by `popR` away from the top of the left stack and the popped dart `q`. -/
theorem popR_phi_old (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1) {q : ℕ} {rest : List ℕ}
    (hrst : s.rst = q :: rest) (hq : s.dcol q = .blue) {d : ℕ}
    (hd : d < 2 * s.edges.length) (hz : d ≠ s.lst.headD 1) (hq' : d ≠ q) :
    (s.popR j q rest).phi d = s.phi d := by
  have hs' := popR_wf hs hj hrst hq
  obtain ⟨A, hA⟩ := hs.bdry_split
  have ho := popR_appendOnly s j q rest
  have hA' : s.bdry = A ++ s.lst.headD 1 :: s.act :: q :: rest := by rw [hA, hrst]
  cases ht : s.triOf d with
  | some t => exact ho.phi_old_tri ht
  | none =>
    have hb := (hs.triOf_eq_none_iff hd).1 ht
    by_cases hda : d = s.act
    · subst hda
      have h1 : (s.popR j q rest).triOf s.act = some ⟨s.act, q, 2 * s.edges.length + 1, j⟩ :=
        ho.triOf_new_of_mem ht (by simp [TTri.darts])
      have h2 : s.phi s.act = q := by
        unfold MullinTriangulation.phi; rw [ht]; simp only
        rw [hA']
        have := hs.bdry_nodup; rw [hA'] at this
        have e : A ++ s.lst.headD 1 :: s.act :: q :: rest =
            (A ++ [s.lst.headD 1]) ++ s.act :: q :: rest := by simp
        rw [e] at this ⊢
        exact cycNext_cons_cons this
      rw [h2]
      unfold MullinTriangulation.phi; rw [h1]; simp
    · have hT : d ∉ (⟨s.act, q, 2 * s.edges.length + 1, j⟩ : TTri).darts := by
        simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, not_or]
        omega
      have ht' := ho.triOf_new_of_nmem ht hT
      unfold MullinTriangulation.phi
      rw [ht', ht]
      simp only
      have hn1 := hs.bdry_nodup
      have hn2 := hs'.bdry_nodup
      have hb' := popR_bdry j q hrst hA
      rw [hb'] at hn2 ⊢
      rw [hA'] at hn1 ⊢
      have e1 : A ++ s.lst.headD 1 :: 2 * s.edges.length :: rest =
          A ++ s.lst.headD 1 :: [2 * s.edges.length] ++ rest := by simp
      have e2 : A ++ s.lst.headD 1 :: s.act :: q :: rest =
          A ++ s.lst.headD 1 :: [s.act, q] ++ rest := by simp
      rw [e1] at hn2 ⊢
      rw [e2] at hn1 ⊢
      refine cycNext_splice hn1 hn2 ?_
      rw [hA'] at hb
      simp only [List.mem_append, List.mem_cons] at hb ⊢
      tauto

theorem popR_phi_z0 (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1) {q : ℕ} {rest : List ℕ}
    (hrst : s.rst = q :: rest) (hq : s.dcol q = .blue) :
    (s.popR j q rest).phi (s.lst.headD 1) = 2 * s.edges.length := by
  have hs' := popR_wf hs hj hrst hq
  obtain ⟨A, hA⟩ := hs.bdry_split
  exact hs'.phi_bdry_cons (A := A) (popR_bdry j q hrst hA)

/-! ### The new triangle -/

theorem popR_new_dcol (s : MullinTriangulation) (j q : ℕ) (rest : List ℕ) :
    (s.popR j q rest).dcol (2 * s.edges.length) = .green ∧
    (s.popR j q rest).dcol (2 * s.edges.length + 1) = .green := by
  have h0 := new_dart0 s (s.popR j q rest) ⟨.green, s.dtail s.act, s.dhead q, j⟩ [] rfl
  exact ⟨h0.1, h0.2.2.2.1⟩

theorem popR_triOf_T (hs : WF s) (j : ℕ) {q : ℕ} {rest : List ℕ} (hrst : s.rst = q :: rest) {d : ℕ}
    (hd : d = s.act ∨ d = q ∨ d = 2 * s.edges.length + 1) :
    (s.popR j q rest).triOf d = some ⟨s.act, q, 2 * s.edges.length + 1, j⟩ := by
  have ho := popR_appendOnly s j q rest
  have hq_lt : q < 2 * s.edges.length := hs.rst_lt q (by rw [hrst]; simp)
  have hnone : s.triOf d = none := by
    rcases hd with h | h | h
    · subst h; exact (hs.triOf_eq_none_iff hs.act_lt).2 (by simp [MullinTriangulation.bdry])
    · subst h; exact (hs.triOf_eq_none_iff hq_lt).2 (by simp [MullinTriangulation.bdry, hrst])
    · exact triOf_none_of_ge hs (by omega)
  refine ho.triOf_new_of_mem hnone ?_
  simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false]
  tauto

theorem popR_ng_T (hs : WF s) (j : ℕ) {q : ℕ} {rest : List ℕ} (hrst : s.rst = q :: rest)
    (hq : s.dcol q = .blue) :
    (s.popR j q rest).ng ⟨s.act, q, 2 * s.edges.length + 1, j⟩ = q := by
  have ho := popR_appendOnly s j q rest
  have hq_lt : q < 2 * s.edges.length := hs.rst_lt q (by rw [hrst]; simp)
  have hca : (s.popR j q rest).dcol s.act = .green := by
    rw [ho.dcol_old hs.act_lt]; exact hs.act_green
  have hcq : (s.popR j q rest).dcol q = .blue := by rw [ho.dcol_old hq_lt]; exact hq
  unfold MullinTriangulation.ng
  have hb : (EdgeColor.blue != EdgeColor.green) = true := by decide
  simp only [TTri.darts, List.find?_cons, hca, hcq, hb]
  simp

theorem popR_isBlueTri_T (hs : WF s) (j : ℕ) {q : ℕ} {rest : List ℕ} (hrst : s.rst = q :: rest)
    (hq : s.dcol q = .blue) :
    (s.popR j q rest).isBlueTri ⟨s.act, q, 2 * s.edges.length + 1, j⟩ = true := by
  have ho := popR_appendOnly s j q rest
  have hq_lt : q < 2 * s.edges.length := hs.rst_lt q (by rw [hrst]; simp)
  unfold MullinTriangulation.isBlueTri
  rw [popR_ng_T hs j hrst hq]
  simp [MullinTriangulation.isRY, ho.dcol_old hq_lt, hq]

theorem popR_nfStop_T (hs : WF s) (j : ℕ) {q : ℕ} {rest : List ℕ} (hrst : s.rst = q :: rest)
    (hq : s.dcol q = .blue) {d : ℕ} (hd : d = s.act ∨ d = q ∨ d = 2 * s.edges.length + 1) :
    (s.popR j q rest).nfStop d = some (Sum.inr j) := by
  unfold MullinTriangulation.nfStop
  simp only [popR_triOf_T hs j hrst hd, popR_isBlueTri_T hs j hrst hq]
  simp

theorem popR_nfStop_2E (hs : WF s) (j : ℕ) {q : ℕ} {rest : List ℕ} (hrst : s.rst = q :: rest) :
    (s.popR j q rest).nfStop (2 * s.edges.length) = none := by
  have ho := popR_appendOnly s j q rest
  have hry : (s.popR j q rest).isRY (2 * s.edges.length) = false := by
    simp [MullinTriangulation.isRY, (popR_new_dcol s j q rest).1]
  have h1 : (s.popR j q rest).triOf (2 * s.edges.length) = none := by
    rw [ho.triOf_new_of_nmem (triOf_none_of_ge hs le_rfl)]
    simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, not_or]
    have := hs.act_lt
    have := hs.rst_lt q (by rw [hrst]; simp)
    omega
  unfold MullinTriangulation.nfStop
  rw [h1]; simp [hry]

/-- The chain lemma for `popR`. -/
theorem popR_nextFrom (hs : WF s) (hE : 2 ≤ s.edges.length) {j : ℕ} (hj : j = s.tris.length + 1)
    {q : ℕ} {rest : List ℕ} (hrst : s.rst = q :: rest) (hq : s.dcol q = .blue) {f : ℕ}
    (hf : f < 2 * s.edges.length) (hfr : s.vred[s.dtail f]! = true) :
    ((s.popR j q rest).nextFrom f = s.nextFrom f ∧
      ¬ (f = dartRev (s.lst.headD 1) ∨ (s.nfStop (s.rotCW f) = none ∧
        s.rotCW f = dartRev (s.lst.headD 1)))) ∨
    ((f = dartRev (s.lst.headD 1) ∨ (s.nfStop (s.rotCW f) = none ∧
        s.rotCW f = dartRev (s.lst.headD 1))) ∧
      s.nextFrom f = s.endM ∧ (s.popR j q rest).nextFrom f = Sum.inr j) := by
  have ho := popR_appendOnly s j q rest
  have hz0 := hs.z0_lt
  have hE0 : dartRev (s.lst.headD 1) < 2 * s.edges.length := dartRev_lt hz0
  have hq_lt : q < 2 * s.edges.length := hs.rst_lt q (by rw [hrst]; simp)
  have hbp := hs.bp_dart hq_lt (Or.inl hq)
  refine sig_chain hs hE hE0 hs.z0_tail_red hs.rotCW_e0 hs.nfStop_act ?_ ?_ hf hfr
  · intro g hg hgr hge
    have hdg : dartRev g < 2 * s.edges.length := dartRev_lt hg
    have hrg : (s.popR j q rest).rotCW g = s.rotCW g := by
      unfold MullinTriangulation.rotCW
      refine popR_phi_old hs hj hrst hq hdg ?_ ?_
      · intro h; apply hge; rw [← dartRev_dartRev g, h]
      · intro h
        have h1 : s.dtail g = s.dhead q := by
          have : g = dartRev q := by rw [← dartRev_dartRev g, h]
          rw [this]; rfl
        rw [h1, hbp.2] at hgr; simp at hgr
    refine ⟨hrg, ?_⟩
    obtain ⟨hl1, hl2⟩ := hs.rotCW_spec hg
    refine ho.nfStop_old hs hl1 ?_
    simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      apply hge
      have := hs.phi_eq_act hdg (by unfold MullinTriangulation.rotCW at h; exact h)
      rw [← dartRev_dartRev g, this]
    · intro h
      have h3 : s.dtail g = s.dtail q := by rw [← hl2, h]
      rw [h3, hbp.1] at hgr; simp at hgr
    · omega
  · right
    have h1 : (s.popR j q rest).rotCW (dartRev (s.lst.headD 1)) = 2 * s.edges.length := by
      unfold MullinTriangulation.rotCW; rw [dartRev_dartRev]; exact popR_phi_z0 hs hj hrst hq
    have h2 : (s.popR j q rest).rotCW (2 * s.edges.length) = s.act := by
      unfold MullinTriangulation.rotCW
      rw [dartRev_even]
      unfold MullinTriangulation.phi
      rw [popR_triOf_T hs j hrst (Or.inr (Or.inr rfl))]
      have h1 : (2 * s.edges.length + 1 == s.act) = false := by simp; have := hs.act_lt; omega
      have h2 : (2 * s.edges.length + 1 == q) = false := by simp; omega
      simp [h1, h2]
    refine ⟨?_, ?_⟩
    · rw [h1]; exact popR_nfStop_2E hs j hrst
    · rw [h1, h2]; exact popR_nfStop_T hs j hrst hq (Or.inl rfl)

/-! ### The rotation `sig` -/

theorem popR_sig_old (hs : WF s) (hE : 2 ≤ s.edges.length) {j : ℕ} (hj : j = s.tris.length + 1)
    {q : ℕ} {rest : List ℕ} (hrst : s.rst = q :: rest) (hq : s.dcol q = .blue) {d : MDart}
    (hd : d ∈ s.mdarts) :
    (s.popR j q rest).sig d = s.sig d ∨
      (s.sig d = s.endM ∧ (s.popR j q rest).sig d = Sum.inr j) := by
  have ho := popR_appendOnly s j q rest
  obtain ⟨hlt, hred⟩ := hs.srcOf_spec hd
  rw [sig_eq_nextFrom_src, sig_eq_nextFrom_src, ho.srcOf_old hs hd]
  rcases popR_nextFrom hs hE hj hrst hq hlt hred with ⟨h, -⟩ | ⟨-, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2⟩

theorem popR_tri_new (s : MullinTriangulation) {j : ℕ} (hj : j = s.tris.length + 1) (q : ℕ)
    (rest : List ℕ) :
    (s.popR j q rest).tri j = ⟨s.act, q, 2 * s.edges.length + 1, j⟩ := by
  unfold MullinTriangulation.tri
  have : (s.popR j q rest).tris = s.tris ++ [⟨s.act, q, 2 * s.edges.length + 1, j⟩] := rfl
  rw [this, show j - 1 = s.tris.length by omega]
  simp

theorem popR_outD_T (hs : WF s) (j : ℕ) {q : ℕ} {rest : List ℕ} (hrst : s.rst = q :: rest)
    (hq : s.dcol q = .blue) :
    (s.popR j q rest).outD ⟨s.act, q, 2 * s.edges.length + 1, j⟩ = s.act := by
  have ho := popR_appendOnly s j q rest
  have hq_lt : q < 2 * s.edges.length := hs.rst_lt q (by rw [hrst]; simp)
  have hact := hs.act_lt
  have d1 : (s.popR j q rest).dtail s.act = s.dtail s.act := ho.dtail_old hact
  have d2 : (s.popR j q rest).dtail q = s.dtail q := ho.dtail_old hq_lt
  have d3 : (s.popR j q rest).dtail (2 * s.edges.length + 1) = s.dhead q :=
    (new_dart0 s (s.popR j q rest) ⟨.green, s.dtail s.act, s.dhead q, j⟩ [] rfl).2.2.2.2.1
  have hv : (s.popR j q rest).vred = s.vred := rfl
  have hred := hs.act_tail_red
  have hredV : (s.popR j q rest).redV ⟨s.act, q, 2 * s.edges.length + 1, j⟩ = s.dtail s.act := by
    unfold MullinTriangulation.redV
    simp only [TTri.darts, List.map_cons, List.map_nil, d1, d2, d3, hv, List.find?_cons, hred]
    simp
  unfold MullinTriangulation.outD
  rw [hredV]
  simp only [TTri.darts, List.find?_cons, d1]
  simp

theorem popR_sig_new (hs : WF s) (hE : 2 ≤ s.edges.length) {j : ℕ} (hj : j = s.tris.length + 1)
    {q : ℕ} {rest : List ℕ} (hrst : s.rst = q :: rest) (hq : s.dcol q = .blue) :
    (s.popR j q rest).sig (Sum.inr j) = s.endM := by
  rw [sig_eq_nextFrom_src]
  have : srcOf (s.popR j q rest) (Sum.inr j) = s.act := by
    simp only [srcOf]
    rw [popR_tri_new s hj, popR_outD_T hs j hrst hq]
  rw [this]
  show _ = s.nextFrom s.act
  rcases popR_nextFrom hs hE hj hrst hq hs.act_lt hs.act_red_tail with ⟨h, -⟩ | ⟨hh, -, -⟩
  · exact h
  · exact absurd hh (chain_not_hit_act hs hE hs.act_lt hs.act_red_tail
      (e0 := dartRev (s.lst.headD 1)) hs.rotCW_e0 hs.nfStop_act)

theorem popR_endM (hs : WF s) (j : ℕ) {q : ℕ} {rest : List ℕ} (hrst : s.rst = q :: rest)
    (hq : s.dcol q = .blue) : (s.popR j q rest).endM = Sum.inr j := by
  have r : (s.popR j q rest).rotCW (s.popR j q rest).act = s.act := by
    unfold MullinTriangulation.rotCW
    show (s.popR j q rest).phi (dartRev (2 * s.edges.length)) = _
    rw [dartRev_even]
    unfold MullinTriangulation.phi
    rw [popR_triOf_T hs j hrst (Or.inr (Or.inr rfl))]
    have h1 : (2 * s.edges.length + 1 == s.act) = false := by simp; have := hs.act_lt; omega
    have h2 : (2 * s.edges.length + 1 == q) = false := by
      have := hs.rst_lt q (by rw [hrst]; simp); simp; omega
    simp [h1, h2]
  exact nextFrom_of_stop1 _ _ (by rw [r]; exact popR_nfStop_T hs j hrst hq (Or.inl rfl))

/-! ### Darts, `alp` and `tree` -/

theorem popR_inlDarts (hs : WF s) (j q : ℕ) (rest : List ℕ) :
    inlDarts (s.popR j q rest) = inlDarts s := by
  have ho := popR_appendOnly s j q rest
  obtain ⟨c0, c1⟩ := popR_new_dcol s j q rest
  unfold inlDarts
  rw [popR_edges_length, show 2 * (s.edges.length + 1) = 2 * s.edges.length + 1 + 1 by omega]
  simp only [List.range_succ, List.filter_append, List.map_append]
  have hold : (List.range (2 * s.edges.length)).filter (fun d => (s.popR j q rest).isRY d) =
      (List.range (2 * s.edges.length)).filter (fun d => s.isRY d) := by
    apply List.filter_congr
    intro d hd
    exact ho.isRY_old (List.mem_range.1 hd)
  rw [hold]
  have r0 : (s.popR j q rest).isRY (2 * s.edges.length) = false := by
    simp [MullinTriangulation.isRY, c0]
  have r1 : (s.popR j q rest).isRY (2 * s.edges.length + 1) = false := by
    simp [MullinTriangulation.isRY, c1]
  simp [r0, r1]

theorem popR_inrDarts (hs : WF s) {j : ℕ} {q : ℕ} {rest : List ℕ} (hrst : s.rst = q :: rest)
    (hq : s.dcol q = .blue) :
    inrDarts (s.popR j q rest) = inrDarts s ++ [Sum.inr j] := by
  have ho := popR_appendOnly s j q rest
  unfold inrDarts
  rw [ho.tris, List.filter_append]
  have hT := popR_isBlueTri_T hs j hrst hq
  have : s.tris.filter (fun t => (s.popR j q rest).isBlueTri t) =
      s.tris.filter (fun t => s.isBlueTri t) := by
    apply List.filter_congr
    intro t ht
    exact ho.isBlueTri_old hs ht
  rw [this]; simp [hT]

theorem popR_mdarts (hs : WF s) {j : ℕ} {q : ℕ} {rest : List ℕ} (hrst : s.rst = q :: rest)
    (hq : s.dcol q = .blue) :
    (s.popR j q rest).mdarts = inlDarts s ++ (inrDarts s ++ [Sum.inr j]) := by
  rw [mdarts_eq, popR_inlDarts hs, popR_inrDarts hs hrst hq]

theorem popR_inT_old (hs : WF s) (j q : ℕ) (rest : List ℕ) {d : MDart} (hd : d ∈ s.mdarts) :
    (s.popR j q rest).inT d = s.inT d := by
  have ho := popR_appendOnly s j q rest
  rcases mem_mdarts_cases hd with ⟨d0, rfl, hlt, -⟩ | ⟨t, ht, rfl, -⟩
  · exact ho.isRY_old hlt
  · rfl

theorem popR_alp_new (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1) {q : ℕ} {rest : List ℕ}
    (hrst : s.rst = q :: rest) (hq : s.dcol q = .blue) :
    (s.popR j q rest).alp (Sum.inr j) =
      match s.triOf (dartRev q) with
      | some t' => Sum.inr t'.birth
      | none => Sum.inr j := by
  have ho := popR_appendOnly s j q rest
  have hq_lt : q < 2 * s.edges.length := hs.rst_lt q (by rw [hrst]; simp)
  simp only [MullinTriangulation.alp]
  rw [popR_tri_new s hj, popR_ng_T hs j hrst hq]
  cases h : s.triOf (dartRev q) with
  | some t' => rw [ho.triOf_old h]
  | none =>
    have hne : dartRev q ∉ (⟨s.act, q, 2 * s.edges.length + 1, j⟩ : TTri).darts := by
      simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨?_, dartRev_ne q, by have := dartRev_lt hq_lt; omega⟩
      intro h'
      have : s.dcol (dartRev q) = .blue := by rw [dcol_dartRev]; exact hq
      rw [h', hs.act_green] at this; exact absurd this (by decide)
    rw [ho.triOf_new_of_nmem h hne]

theorem popR_alp_old (hs : WF s) {j : ℕ} {q : ℕ} {rest : List ℕ} (hrst : s.rst = q :: rest)
    (hq : s.dcol q = .blue) {d : MDart} (hd : d ∈ s.mdarts) :
    (s.popR j q rest).alp d = s.alp d ∨
      (∃ t ∈ s.tris, d = Sum.inr t.birth ∧ s.ng t = dartRev q ∧ s.alp d = d ∧
        (s.popR j q rest).alp d = Sum.inr j) := by
  have ho := popR_appendOnly s j q rest
  have hq_lt : q < 2 * s.edges.length := hs.rst_lt q (by rw [hrst]; simp)
  have hqb : s.triOf q = none :=
    (hs.triOf_eq_none_iff hq_lt).2 (by simp [MullinTriangulation.bdry, hrst])
  rcases mem_mdarts_cases hd with ⟨d0, rfl, -, -⟩ | ⟨t, ht, rfl, hb⟩
  · exact Or.inl rfl
  · obtain ⟨h1, h2, hs3⟩ := hs.tri_birth_mem ht
    have hng := hs.ng_spec ht
    have hlt : dartRev (s.ng t) < 2 * s.edges.length := dartRev_lt (hs.tri_lt t ht _ hng.1)
    have e : (s.popR j q rest).alp (Sum.inr t.birth) =
        match (s.popR j q rest).triOf (dartRev (s.ng t)) with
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
    cases h : s.triOf (dartRev (s.ng t)) with
    | some t' => left; rw [e, e0, h, ho.triOf_old h]
    | none =>
      by_cases hnq : s.ng t = dartRev q
      · right
        refine ⟨t, ht, rfl, hnq, ?_, ?_⟩
        · rw [e0, h]
        · rw [e, hnq, dartRev_dartRev, popR_triOf_T hs j hrst (Or.inr (Or.inl rfl))]
      · left
        have hne : dartRev (s.ng t) ∉ (⟨s.act, q, 2 * s.edges.length + 1, j⟩ : TTri).darts := by
          simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, not_or]
          refine ⟨?_, ?_, by omega⟩
          · intro h'
            apply hng.2.1
            have : s.ng t = dartRev s.act := by rw [← h', dartRev_dartRev]
            rw [this, dcol_dartRev]; exact hs.act_green
          · intro h'
            apply hnq
            rw [← h', dartRev_dartRev]
        rw [e, e0, h, ho.triOf_new_of_nmem h hne]

theorem popR_alp_inr (hs : WF s) (j q : ℕ) (rest : List ℕ) {t : TTri} (ht : t ∈ s.tris) :
    (s.popR j q rest).alp (Sum.inr t.birth) =
      match (s.popR j q rest).triOf (dartRev (s.ng t)) with
      | some t' => Sum.inr t'.birth
      | none => Sum.inr t.birth := by
  have ho := popR_appendOnly s j q rest
  obtain ⟨h1, h2, hs3⟩ := hs.tri_birth_mem ht
  simp only [MullinTriangulation.alp]
  rw [ho.tri_old h1 h2, hs3, ho.ng_old hs ht]
  rfl

theorem popR_alp_partner (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1) {q : ℕ}
    {rest : List ℕ} (hrst : s.rst = q :: rest) (hq : s.dcol q = .blue) {t' : TTri}
    (h : s.triOf (dartRev q) = some t') :
    t' ∈ s.tris ∧ Sum.inr t'.birth ∈ s.mdarts ∧ s.alp (Sum.inr t'.birth) = Sum.inr t'.birth ∧
      (s.popR j q rest).alp (Sum.inr t'.birth) = Sum.inr j ∧
      (s.popR j q rest).alp (Sum.inr j) = Sum.inr t'.birth := by
  have hq_lt : q < 2 * s.edges.length := hs.rst_lt q (by rw [hrst]; simp)
  have hqb : s.triOf q = none :=
    (hs.triOf_eq_none_iff hq_lt).2 (by simp [MullinTriangulation.bdry, hrst])
  obtain ⟨ht', hdt⟩ := triOf_mem h
  have hcol : s.dcol (dartRev q) = .blue := by rw [dcol_dartRev]; exact hq
  have hng := hs.ng_spec ht'
  have hngq : s.ng t' = dartRev q :=
    (hng.2.2 _ hdt (by rw [hcol]; decide)).symm
  have hblue : s.isBlueTri t' = true := by
    unfold MullinTriangulation.isBlueTri
    rw [hngq]
    simp [MullinTriangulation.isRY, hcol]
  obtain ⟨h1, h2, hs3⟩ := hs.tri_birth_mem ht'
  refine ⟨ht', ?_, ?_, ?_, ?_⟩
  · unfold MullinTriangulation.mdarts
    rw [List.mem_append]; right
    exact List.mem_map.2 ⟨t', List.mem_filter.2 ⟨ht', hblue⟩, rfl⟩
  · simp only [MullinTriangulation.alp]
    rw [hs3, hngq, dartRev_dartRev, hqb]
  · rw [popR_alp_inr hs j q rest ht', hngq, dartRev_dartRev,
      popR_triOf_T hs j hrst (Or.inr (Or.inl rfl))]
  · rw [popR_alp_new hs hj hrst hq, h]

theorem popR_alp_noPartner (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1) {q : ℕ}
    {rest : List ℕ} (hrst : s.rst = q :: rest) (hq : s.dcol q = .blue)
    (h : s.triOf (dartRev q) = none) :
    (s.popR j q rest).alp (Sum.inr j) = Sum.inr j ∧
      ∀ d ∈ s.mdarts, (s.popR j q rest).alp d = s.alp d := by
  refine ⟨by rw [popR_alp_new hs hj hrst hq, h], fun d hd => ?_⟩
  rcases popR_alp_old hs hrst hq hd with h1 | ⟨t, ht, rfl, hng, -, -⟩
  · exact h1
  · exfalso
    have := (hs.ng_spec ht).1
    rw [hng] at this
    have := hs.triOf_eq_some ht this
    rw [h] at this; exact absurd this (by simp)

/-! ### Marks -/

/-- A boundary dart and its reverse are never both on the boundary (the boundary has more than two
darts as soon as the right stack is non-empty). -/
theorem WF.bdry_no_rev (hs : WF s) {d : ℕ} (hd : d ∈ s.bdry) (hr : dartRev d ∈ s.bdry)
    (hlen : 2 < s.bdry.length) : False := by
  obtain ⟨hc1, hc2⟩ := hs.cycNext_bdry hd
  obtain ⟨hc3, hc4⟩ := hs.cycNext_bdry hr
  have hinj : ∀ a ∈ s.bdry, ∀ b ∈ s.bdry, s.dtail a = s.dtail b → a = b := fun a ha b hb h =>
    List.inj_on_of_nodup_map hs.bdry_vert_nodup ha hb h
  have e1 : cycNext s.bdry d = dartRev d := hinj _ hc1 _ hr (by rw [hc2]; rfl)
  have e2 : cycNext s.bdry (dartRev d) = d := by
    have := hinj _ hc3 _ hd (by rw [hc4]; show s.dtail (dartRev (dartRev d)) = _; rw [dartRev_dartRev])
    exact this
  have := cycNext_two hs.bdry_nodup hd hr (dartRev_ne d).symm e1 e2
  omega

theorem WF.bdry_length (hs : WF s) :
    s.bdry.length = s.lst.length + s.rst.length + 2 := by
  simp [MullinTriangulation.bdry]; omega

theorem WF.dartRev_nmem_rst (hs : WF s) {q r : ℕ} {rest : List ℕ} (hrst : s.rst = q :: rest)
    (hr : r ∈ rest) : dartRev q ≠ r := by
  intro h
  have hq : q ∈ s.bdry := by simp [MullinTriangulation.bdry, hrst]
  have hr' : r ∈ s.bdry := by simp [MullinTriangulation.bdry, hrst, hr]
  refine hs.bdry_no_rev hq (by rw [h]; exact hr') ?_
  rw [hs.bdry_length, hrst]
  have := List.length_pos_of_mem hr
  simp

theorem WF.one_nmem_rst (hs : WF s) : 1 ∉ s.rst := by
  have h := hs.bdry_nodup
  simp only [MullinTriangulation.bdry, List.cons_append, List.nil_append, List.nodup_cons] at h
  intro hm
  apply h.1
  simp [hm]

theorem popR_vidx (hs : WF s) (j q : ℕ) (rest : List ℕ) :
    (s.popR j q rest).vidx = s.vidx := by
  have ho := popR_appendOnly s j q rest
  unfold MullinTriangulation.vidx MullinTriangulation.lowerLeft
  have : s.lst.reverse.filter (fun d => (s.popR j q rest).dcol d = .yellow) =
      s.lst.reverse.filter (fun d => s.dcol d = .yellow) := by
    apply List.filter_congr
    intro d hd
    rw [ho.dcol_old (hs.lst_lt d (List.mem_reverse.1 hd))]
  show (s.lst.reverse.filter fun d => (s.popR j q rest).dcol d = .yellow).length = _
  rw [this]

theorem popR_startM_nil (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1) {q : ℕ} {rest : List ℕ}
    (hrst : s.rst = q :: rest) (hq : s.dcol q = .blue) (hl : s.lst = []) :
    s.startM = s.endM ∧ (s.popR j q rest).startM = Sum.inr j := by
  have ho := popR_appendOnly s j q rest
  constructor
  · unfold MullinTriangulation.startM MullinTriangulation.endM
    have h1 : s.phi 1 = s.act := by rw [hs.phi_one, hl]; simp
    have : s.isRY s.act = false := by simp [MullinTriangulation.isRY, hs.act_green]
    simp [h1, this]
  · unfold MullinTriangulation.startM
    have h1 : (s.popR j q rest).phi 1 = 2 * s.edges.length := by
      have := popR_phi_z0 hs hj hrst hq
      rw [hl] at this; simpa using this
    have h2 : (s.popR j q rest).isRY (2 * s.edges.length) = false := by
      simp [MullinTriangulation.isRY, (popR_new_dcol s j q rest).1]
    simp only [h1, h2]
    exact popR_endM hs j hrst hq

theorem popR_startM_cons (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1) {q : ℕ} {rest : List ℕ}
    (hrst : s.rst = q :: rest) (hq : s.dcol q = .blue) {p : ℕ} {l : List ℕ}
    (hl : s.lst = p :: l) : (s.popR j q rest).startM = s.startM := by
  have ho := popR_appendOnly s j q rest
  have hE := hs.edges_pos
  have hphi : (s.popR j q rest).phi 1 = s.phi 1 := by
    refine popR_phi_old hs hj hrst hq (by omega) ?_ ?_
    · rw [hl]; simp only [List.headD_cons]
      intro h; exact hs.one_nmem_lst (by rw [hl, h]; simp)
    · intro h; exact hs.one_nmem_rst (by rw [hrst, h]; simp)
  have hq' : ∃ q' ∈ s.lst, s.phi 1 = q' := by
    rw [hs.phi_one]
    cases hr : s.lst.reverse with
    | nil => rw [hl] at hr; simp at hr
    | cons q' qs =>
      refine ⟨q', ?_, by simp⟩
      rw [← List.mem_reverse, hr]; simp
  obtain ⟨q', hqm, hq'⟩ := hq'
  have hqlt := hs.lst_lt q' hqm
  have hqc := hs.lst_col q' hqm
  have hry : s.isRY q' = true := by simp [MullinTriangulation.isRY]; tauto
  have hry' : (s.popR j q rest).isRY q' = true := by rw [ho.isRY_old hqlt]; exact hry
  unfold MullinTriangulation.startM
  simp only [hphi, hq', hry, hry']
  simp

theorem popR_ebar (hs : WF s) (j : ℕ) {q : ℕ} {rest : List ℕ} (hrst : s.rst = q :: rest)
    (hq : s.dcol q = .blue) :
    ((s.popR j q rest).upperRight = [] → (s.popR j q rest).ebar = none ∧
      s.ebar = (s.triOf (dartRev q)).map fun t => Sum.inr t.birth) ∧
    ((s.popR j q rest).upperRight ≠ [] → (s.popR j q rest).ebar = s.ebar) := by
  have ho := popR_appendOnly s j q rest
  have hur : (s.popR j q rest).upperRight = rest.filter (fun d => s.dcol d = .blue) := by
    unfold MullinTriangulation.upperRight
    show rest.filter (fun d => (s.popR j q rest).dcol d = .blue) = _
    apply List.filter_congr
    intro d hd
    have : d ∈ s.rst := by rw [hrst]; simp [hd]
    rw [ho.dcol_old (hs.rst_lt d this)]
  have hur0 : s.upperRight = q :: rest.filter (fun d => s.dcol d = .blue) := by
    unfold MullinTriangulation.upperRight
    rw [hrst, List.filter_cons_of_pos (by simpa using hq)]
  constructor
  · intro h0
    rw [hur] at h0
    refine ⟨?_, ?_⟩
    · unfold MullinTriangulation.ebar; rw [hur, h0]; rfl
    · unfold MullinTriangulation.ebar; rw [hur0, h0]; rfl
  · intro h0
    rw [hur] at h0
    obtain ⟨R0, r, hR⟩ := (List.eq_nil_or_concat' _).resolve_left h0
    have hrm : r ∈ rest := by
      have : r ∈ rest.filter (fun d => s.dcol d = .blue) := by rw [hR]; simp
      exact (List.mem_filter.1 this).1
    have hrc : s.dcol r = .blue := by
      have : r ∈ rest.filter (fun d => s.dcol d = .blue) := by rw [hR]; simp
      simpa using (List.mem_filter.1 this).2
    have hrlt : r < 2 * s.edges.length := hs.rst_lt r (by rw [hrst]; simp [hrm])
    have hrq : dartRev r ≠ q := by
      intro h'
      apply hs.dartRev_nmem_rst hrst hrm
      rw [← h', dartRev_dartRev]
    have g1 : (R0 ++ [r]).getLast? = some r := by rw [List.getLast?_append]; simp
    have g2 : (q :: (R0 ++ [r])).getLast? = some r := by
      rw [← List.cons_append, List.getLast?_append]; simp
    unfold MullinTriangulation.ebar
    rw [hur, hur0, hR, g1, g2]
    simp only [Option.bind_some]
    cases h : s.triOf (dartRev r) with
    | some t' => rw [ho.triOf_old h]
    | none =>
      have hne : dartRev r ∉ (⟨s.act, q, 2 * s.edges.length + 1, j⟩ : TTri).darts := by
        simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨?_, hrq, by have := dartRev_lt hrlt; omega⟩
        intro h'
        have : s.dcol (dartRev r) = .blue := by rw [dcol_dartRev]; exact hrc
        rw [h', hs.act_green] at this; exact absurd this (by decide)
      rw [ho.triOf_new_of_nmem h hne]

theorem popR_alp_others (hs : WF s) {j : ℕ} {q : ℕ} {rest : List ℕ} (hrst : s.rst = q :: rest)
    (hq : s.dcol q = .blue) {t' : TTri} (h : s.triOf (dartRev q) = some t') {d : MDart}
    (hd : d ∈ s.mdarts) (hne : d ≠ Sum.inr t'.birth) :
    (s.popR j q rest).alp d = s.alp d := by
  rcases popR_alp_old hs hrst hq hd with h1 | ⟨t, ht, rfl, hng, -, -⟩
  · exact h1
  · exfalso
    apply hne
    have := (hs.ng_spec ht).1
    rw [hng] at this
    obtain ⟨ht', hdt'⟩ := triOf_mem h
    rw [hs.tri_unique ht ht' this hdt']

/-- **Step lemma for the right pop** (case `n2` with a blue top of the right stack).  Writing `k`
for the number of edges of `s`, `m = s.toData`, `m' = (s.popR j q rest).toData`: the only new dart
is `inr j` (the half edge of the new blue triangle, appended to the half-edge part of `dom`).  If
the blue edge `q` had an interior triangle `t'` on its other side, the half edges `inr t'.birth`
and `inr j` are paired into a black edge (the one changed `alp` entry); otherwise `inr j` is a new
half edge and `alp` is unchanged.  `tree` is unchanged on old darts (and `false` on `inr j`).  `sig`
changes only on old darts whose probe chain passes the corner at the top `z0` of the left stack
(sent to `inr j`, old image `c2`); `sig (inr j) = c2` and the new `c2` is `inr j`.  `vidx` is
unchanged; `ebar` becomes `none` if `q` was the last blue dart of the right stack and is unchanged
otherwise (in the first case the old `ebar` is the half edge of the triangle behind `q`). -/
theorem popR_toData (hs : WF s) (hE : 2 ≤ s.edges.length) {j : ℕ} (hj : j = s.tris.length + 1)
    {q : ℕ} {rest : List ℕ} (hrst : s.rst = q :: rest) (hq : s.dcol q = .blue) :
    s.toData.dom = inlDarts s ++ inrDarts s ∧
    (s.popR j q rest).toData.dom = inlDarts s ++ (inrDarts s ++ [Sum.inr j]) ∧
    (s.triOf (dartRev q) = none →
      (s.popR j q rest).toData.alp (Sum.inr j) = Sum.inr j ∧
        ∀ d ∈ s.toData.dom, (s.popR j q rest).toData.alp d = s.toData.alp d) ∧
    (∀ t', s.triOf (dartRev q) = some t' →
      Sum.inr t'.birth ∈ s.toData.dom ∧
        s.toData.alp (Sum.inr t'.birth) = Sum.inr t'.birth ∧
        (s.popR j q rest).toData.alp (Sum.inr t'.birth) = Sum.inr j ∧
        (s.popR j q rest).toData.alp (Sum.inr j) = Sum.inr t'.birth ∧
        ∀ d ∈ s.toData.dom, d ≠ Sum.inr t'.birth →
          (s.popR j q rest).toData.alp d = s.toData.alp d) ∧
    (∀ d ∈ s.toData.dom, (s.popR j q rest).toData.tree d = s.toData.tree d) ∧
    (s.popR j q rest).toData.tree (Sum.inr j) = false ∧
    (∀ d ∈ s.toData.dom, (s.popR j q rest).toData.sig d = s.toData.sig d ∨
      (s.toData.sig d = s.toData.c2 ∧ (s.popR j q rest).toData.sig d = Sum.inr j)) ∧
    (s.popR j q rest).toData.sig (Sum.inr j) = s.toData.c2 ∧
    (s.popR j q rest).toData.c2 = Sum.inr j ∧
    (s.lst = [] → s.toData.c1 = s.toData.c2 ∧ (s.popR j q rest).toData.c1 = Sum.inr j) ∧
    (s.lst ≠ [] → (s.popR j q rest).toData.c1 = s.toData.c1) ∧
    (s.popR j q rest).toData.vidx = s.toData.vidx ∧
    ((s.popR j q rest).upperRight = [] → (s.popR j q rest).toData.ebar = none ∧
      s.toData.ebar = (s.triOf (dartRev q)).map fun t => Sum.inr t.birth) ∧
    ((s.popR j q rest).upperRight ≠ [] → (s.popR j q rest).toData.ebar = s.toData.ebar) := by
  refine ⟨mdarts_eq s, popR_mdarts hs hrst hq, fun h => popR_alp_noPartner hs hj hrst hq h,
    fun t' h => ?_, fun d hd => popR_inT_old hs j q rest hd, rfl,
    fun d hd => popR_sig_old hs hE hj hrst hq hd, popR_sig_new hs hE hj hrst hq,
    popR_endM hs j hrst hq, ?_, ?_, popR_vidx hs j q rest, (popR_ebar hs j hrst hq).1,
    (popR_ebar hs j hrst hq).2⟩
  · obtain ⟨-, hm, h1, h2, h3⟩ := popR_alp_partner hs hj hrst hq h
    exact ⟨hm, h1, h2, h3, fun d hd hne => popR_alp_others hs hrst hq h hd hne⟩
  · intro hl; exact popR_startM_nil hs hj hrst hq hl
  · intro hl
    obtain ⟨p, l, h⟩ := List.exists_cons_of_ne_nil hl
    exact popR_startM_cons hs hj hrst hq h

end DirectedUST.Mullin
