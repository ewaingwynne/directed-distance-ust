module

public import DirectedUST.Infrastructure.Mullin.Procedure.SurgeryPopR

/-!
# One-step surgery for the right push (`e2` and `n2` purple) (packet PR2)

`pushR_toData` is the literal step lemma for `s.pushR j c` with `c` blue or purple: the only new dart
is the half edge `inr j` of the new blue triangle (which is fixed by `alp`); `sig` changes exactly
on the old darts whose probe chain crosses the corner `e0` (they go to `inr j`); `c2` becomes
`inr j`; `ebar` becomes `inr j` exactly when the new edge is blue and there was no blue dart on
the boundary.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {s : MullinTriangulation}

theorem pushR_appendOnly (s : MullinTriangulation) (j : ℕ) (c : EdgeColor) :
    AppendOnly s (s.pushR j c)
      [⟨c, s.vred.length, s.dhead s.act, j⟩, ⟨.green, s.dtail s.act, s.vred.length, j⟩]
      ⟨s.act, 2 * s.edges.length + 1, 2 * (s.edges.length + 1) + 1, j⟩ :=
  ⟨rfl, rfl, ⟨[false], rfl⟩⟩

theorem pushR_edges_length (s : MullinTriangulation) (j : ℕ) (c : EdgeColor) :
    (s.pushR j c).edges.length = s.edges.length + 2 := by
  simp [MullinTriangulation.pushR]

theorem pushR_bdry {s : MullinTriangulation} (j : ℕ) (c : EdgeColor) {A : List ℕ}
    (hA : s.bdry = A ++ s.lst.headD 1 :: s.act :: s.rst) :
    (s.pushR j c).bdry = A ++ s.lst.headD 1 :: (2 * (s.edges.length + 1)) ::
      2 * s.edges.length :: s.rst := by
  have h1 : [1] ++ s.lst.reverse = A ++ [s.lst.headD 1] := by
    unfold MullinTriangulation.bdry at hA
    have : ([1] ++ s.lst.reverse) ++ (s.act :: s.rst) =
        (A ++ [s.lst.headD 1]) ++ (s.act :: s.rst) := by simpa using hA
    exact List.append_cancel_right this
  unfold MullinTriangulation.bdry
  simp only [MullinTriangulation.pushR]
  have : ([1] ++ s.lst.reverse ++ [2 * (s.edges.length + 1)] ++ (2 * s.edges.length :: s.rst)) =
      (([1] ++ s.lst.reverse) ++ [2 * (s.edges.length + 1), 2 * s.edges.length] ++ s.rst) := by
    simp
  rw [this, h1]; simp

theorem pushR_phi_old (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1) {c : EdgeColor}
    (hc : c = .blue ∨ (c = .purple ∧ ∀ q ∈ s.rst.head?, s.dcol q ≠ .blue)) {d : ℕ}
    (hd : d < 2 * s.edges.length) (hz : d ≠ s.lst.headD 1) (ha : d ≠ s.act) :
    (s.pushR j c).phi d = s.phi d := by
  have hs' := pushR_wf hs hj hc
  obtain ⟨A, hA⟩ := hs.bdry_split
  have ho := pushR_appendOnly s j c
  cases ht : s.triOf d with
  | some t => exact ho.phi_old_tri ht
  | none =>
    have hb := (hs.triOf_eq_none_iff hd).1 ht
    have hT : d ∉ (⟨s.act, 2 * s.edges.length + 1, 2 * (s.edges.length + 1) + 1, j⟩ :
        TTri).darts := by
      simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, not_or]
      omega
    have ht' := ho.triOf_new_of_nmem ht hT
    unfold MullinTriangulation.phi
    rw [ht', ht]
    simp only
    have hn1 := hs.bdry_nodup
    have hn2 := hs'.bdry_nodup
    rw [pushR_bdry j c hA] at hn2 ⊢
    rw [hA] at hn1 ⊢
    have e1 : A ++ s.lst.headD 1 :: (2 * (s.edges.length + 1)) :: 2 * s.edges.length :: s.rst =
        A ++ s.lst.headD 1 :: [2 * (s.edges.length + 1), 2 * s.edges.length] ++ s.rst := by simp
    have e2 : A ++ s.lst.headD 1 :: s.act :: s.rst = A ++ s.lst.headD 1 :: [s.act] ++ s.rst := by
      simp
    rw [e1] at hn2 ⊢
    rw [e2] at hn1 ⊢
    refine cycNext_splice hn1 hn2 ?_
    rw [hA] at hb
    simp only [List.mem_append, List.mem_cons] at hb ⊢
    tauto

theorem pushR_phi_z0 (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1) {c : EdgeColor}
    (hc : c = .blue ∨ (c = .purple ∧ ∀ q ∈ s.rst.head?, s.dcol q ≠ .blue)) :
    (s.pushR j c).phi (s.lst.headD 1) = 2 * (s.edges.length + 1) := by
  have hs' := pushR_wf hs hj hc
  obtain ⟨A, hA⟩ := hs.bdry_split
  exact hs'.phi_bdry_cons (A := A) (pushR_bdry j c hA)

/-! ### The new triangle -/

theorem pushR_new_dcol (s : MullinTriangulation) (j : ℕ) (c : EdgeColor) :
    (s.pushR j c).dcol (2 * s.edges.length) = c ∧ (s.pushR j c).dcol (2 * s.edges.length + 1) = c ∧
    (s.pushR j c).dcol (2 * s.edges.length + 2) = .green ∧
    (s.pushR j c).dcol (2 * s.edges.length + 3) = .green := by
  have h0 := new_dart0 s (s.pushR j c) ⟨c, s.vred.length, s.dhead s.act, j⟩
    [⟨.green, s.dtail s.act, s.vred.length, j⟩] rfl
  have h1 := new_dart1 s (s.pushR j c) ⟨c, s.vred.length, s.dhead s.act, j⟩
    ⟨.green, s.dtail s.act, s.vred.length, j⟩ [] rfl
  exact ⟨h0.1, h0.2.2.2.1, h1.1, h1.2.2.2.1⟩

theorem pushR_triOf_T (hs : WF s) (j : ℕ) (c : EdgeColor) {d : ℕ}
    (hd : d = s.act ∨ d = 2 * s.edges.length + 1 ∨ d = 2 * s.edges.length + 3) :
    (s.pushR j c).triOf d =
      some ⟨s.act, 2 * s.edges.length + 1, 2 * (s.edges.length + 1) + 1, j⟩ := by
  have ho := pushR_appendOnly s j c
  have hact := hs.act_lt
  have hnone : s.triOf d = none := by
    rcases hd with h | h | h
    · subst h; exact (hs.triOf_eq_none_iff hact).2 (by simp [MullinTriangulation.bdry])
    · exact triOf_none_of_ge hs (by omega)
    · exact triOf_none_of_ge hs (by omega)
  refine ho.triOf_new_of_mem hnone ?_
  simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem pushR_ng_T (hs : WF s) (j : ℕ) {c : EdgeColor} (hc : c = .blue ∨ c = .purple) :
    (s.pushR j c).ng ⟨s.act, 2 * s.edges.length + 1, 2 * (s.edges.length + 1) + 1, j⟩ =
      2 * s.edges.length + 1 := by
  have ho := pushR_appendOnly s j c
  obtain ⟨c0, c1, c2, c3⟩ := pushR_new_dcol s j c
  have hca : (s.pushR j c).dcol s.act = .green := by rw [ho.dcol_old hs.act_lt]; exact hs.act_green
  have hne : (c != EdgeColor.green) = true := by rcases hc with rfl | rfl <;> decide
  unfold MullinTriangulation.ng
  simp only [TTri.darts, List.find?_cons, hca, c1, hne]
  simp

theorem pushR_isBlueTri_T (hs : WF s) (j : ℕ) {c : EdgeColor} (hc : c = .blue ∨ c = .purple) :
    (s.pushR j c).isBlueTri
      ⟨s.act, 2 * s.edges.length + 1, 2 * (s.edges.length + 1) + 1, j⟩ = true := by
  obtain ⟨c0, c1, c2, c3⟩ := pushR_new_dcol s j c
  unfold MullinTriangulation.isBlueTri
  rw [pushR_ng_T hs j hc]
  simp [MullinTriangulation.isRY, c1]
  rcases hc with rfl | rfl <;> decide

theorem pushR_nfStop_T (hs : WF s) (j : ℕ) {c : EdgeColor} (hc : c = .blue ∨ c = .purple) {d : ℕ}
    (hd : d = s.act ∨ d = 2 * s.edges.length + 1 ∨ d = 2 * s.edges.length + 3) :
    (s.pushR j c).nfStop d = some (Sum.inr j) := by
  unfold MullinTriangulation.nfStop
  simp only [pushR_triOf_T hs j c hd, pushR_isBlueTri_T hs j hc]
  simp

theorem pushR_nfStop_2E2 (hs : WF s) (j : ℕ) (c : EdgeColor) :
    (s.pushR j c).nfStop (2 * s.edges.length + 2) = none := by
  have ho := pushR_appendOnly s j c
  obtain ⟨c0, c1, c2, c3⟩ := pushR_new_dcol s j c
  have hry : (s.pushR j c).isRY (2 * s.edges.length + 2) = false := by
    simp [MullinTriangulation.isRY, c2]
  have h1 : (s.pushR j c).triOf (2 * s.edges.length + 2) = none := by
    rw [ho.triOf_new_of_nmem (triOf_none_of_ge hs (by omega))]
    simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, not_or]
    have := hs.act_lt
    omega
  unfold MullinTriangulation.nfStop
  rw [h1]; simp [hry]

theorem pushR_rot_2E2 (hs : WF s) (j : ℕ) (c : EdgeColor) :
    (s.pushR j c).rotCW (2 * s.edges.length + 2) = s.act := by
  unfold MullinTriangulation.rotCW
  rw [show 2 * s.edges.length + 2 = 2 * (s.edges.length + 1) by omega, dartRev_even,
    show 2 * (s.edges.length + 1) + 1 = 2 * s.edges.length + 3 by omega]
  unfold MullinTriangulation.phi
  rw [pushR_triOf_T hs j c (Or.inr (Or.inr rfl))]
  have h1 : (2 * s.edges.length + 3 == s.act) = false := by simp; have := hs.act_lt; omega
  have h2 : (2 * s.edges.length + 3 == 2 * s.edges.length + 1) = false := by simp
  have h3 : (2 * s.edges.length + 3 == 2 * (s.edges.length + 1) + 1) = true := by simp; omega
  simp [h1, h2, h3]


/-- The chain lemma for `pushR`. -/
theorem pushR_nextFrom (hs : WF s) (hE : 2 ≤ s.edges.length) {j : ℕ} (hj : j = s.tris.length + 1)
    {c : EdgeColor} (hc : c = .blue ∨ (c = .purple ∧ ∀ q ∈ s.rst.head?, s.dcol q ≠ .blue))
    {f : ℕ} (hf : f < 2 * s.edges.length) (hfr : s.vred[s.dtail f]! = true) :
    ((s.pushR j c).nextFrom f = s.nextFrom f ∧
      ¬ (f = dartRev (s.lst.headD 1) ∨ (s.nfStop (s.rotCW f) = none ∧
        s.rotCW f = dartRev (s.lst.headD 1)))) ∨
    ((f = dartRev (s.lst.headD 1) ∨ (s.nfStop (s.rotCW f) = none ∧
        s.rotCW f = dartRev (s.lst.headD 1))) ∧
      s.nextFrom f = s.endM ∧ (s.pushR j c).nextFrom f = Sum.inr j) := by
  have hc' : c = .blue ∨ c = .purple := by rcases hc with h | ⟨h, _⟩ <;> simp [h]
  have ho := pushR_appendOnly s j c
  have hz0 := hs.z0_lt
  have hE0 : dartRev (s.lst.headD 1) < 2 * s.edges.length := dartRev_lt hz0
  refine sig_chain hs hE hE0 hs.z0_tail_red hs.rotCW_e0 hs.nfStop_act ?_ ?_ hf hfr
  · intro g hg hgr hge
    have hdg : dartRev g < 2 * s.edges.length := dartRev_lt hg
    have hrg : (s.pushR j c).rotCW g = s.rotCW g := by
      unfold MullinTriangulation.rotCW
      refine pushR_phi_old hs hj hc hdg ?_ ?_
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
  · right
    refine ⟨?_, ?_⟩
    · rw [show (s.pushR j c).rotCW (dartRev (s.lst.headD 1)) = 2 * s.edges.length + 2 by
        unfold MullinTriangulation.rotCW; rw [dartRev_dartRev, pushR_phi_z0 hs hj hc]; omega]
      exact pushR_nfStop_2E2 hs j c
    · rw [show (s.pushR j c).rotCW (dartRev (s.lst.headD 1)) = 2 * s.edges.length + 2 by
        unfold MullinTriangulation.rotCW; rw [dartRev_dartRev, pushR_phi_z0 hs hj hc]; omega,
        pushR_rot_2E2 hs j c]
      exact pushR_nfStop_T hs j hc' (Or.inl rfl)

/-! ### The rotation `sig` -/

theorem pushR_sig_old (hs : WF s) (hE : 2 ≤ s.edges.length) {j : ℕ} (hj : j = s.tris.length + 1)
    {c : EdgeColor} (hc : c = .blue ∨ (c = .purple ∧ ∀ q ∈ s.rst.head?, s.dcol q ≠ .blue))
    {d : MDart} (hd : d ∈ s.mdarts) :
    (s.pushR j c).sig d = s.sig d ∨ (s.sig d = s.endM ∧ (s.pushR j c).sig d = Sum.inr j) := by
  have ho := pushR_appendOnly s j c
  obtain ⟨hlt, hred⟩ := hs.srcOf_spec hd
  rw [sig_eq_nextFrom_src, sig_eq_nextFrom_src, ho.srcOf_old hs hd]
  rcases pushR_nextFrom hs hE hj hc hlt hred with ⟨h, -⟩ | ⟨-, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2⟩

theorem pushR_tri_new (s : MullinTriangulation) {j : ℕ} (hj : j = s.tris.length + 1)
    (c : EdgeColor) :
    (s.pushR j c).tri j = ⟨s.act, 2 * s.edges.length + 1, 2 * (s.edges.length + 1) + 1, j⟩ := by
  unfold MullinTriangulation.tri
  have : (s.pushR j c).tris =
      s.tris ++ [⟨s.act, 2 * s.edges.length + 1, 2 * (s.edges.length + 1) + 1, j⟩] := rfl
  rw [this, show j - 1 = s.tris.length by omega]
  simp

theorem pushR_outD_T (hs : WF s) (j : ℕ) (c : EdgeColor) :
    (s.pushR j c).outD ⟨s.act, 2 * s.edges.length + 1, 2 * (s.edges.length + 1) + 1, j⟩ =
      s.act := by
  have ho := pushR_appendOnly s j c
  have hact := hs.act_lt
  have d1 : (s.pushR j c).dtail s.act = s.dtail s.act := ho.dtail_old hact
  have hu := hs.dtail_lt hact
  have hv := hs.dhead_lt hact
  have d2 : (s.pushR j c).dtail (2 * s.edges.length + 1) = s.dhead s.act :=
    (new_dart0 s (s.pushR j c) ⟨c, s.vred.length, s.dhead s.act, j⟩
      [⟨.green, s.dtail s.act, s.vred.length, j⟩] rfl).2.2.2.2.1
  have d3 : (s.pushR j c).dtail (2 * (s.edges.length + 1) + 1) = s.vred.length := by
    have := (new_dart1 s (s.pushR j c) ⟨c, s.vred.length, s.dhead s.act, j⟩
      ⟨.green, s.dtail s.act, s.vred.length, j⟩ [] rfl).2.2.2.2.1
    rw [show 2 * (s.edges.length + 1) + 1 = 2 * s.edges.length + 3 by omega]; exact this
  have hvr : (s.pushR j c).vred = s.vred ++ [false] := rfl
  have hred : (s.pushR j c).vred[s.dtail s.act]! = true := by
    rw [hvr, wf_getElem!_append_left _ _ hu]; exact hs.act_tail_red
  have hredV : (s.pushR j c).redV
      ⟨s.act, 2 * s.edges.length + 1, 2 * (s.edges.length + 1) + 1, j⟩ = s.dtail s.act := by
    unfold MullinTriangulation.redV
    simp only [TTri.darts, List.map_cons, List.map_nil, d1, d2, d3, List.find?_cons, hred]
    simp
  unfold MullinTriangulation.outD
  rw [hredV]
  simp only [TTri.darts, List.find?_cons, d1]
  simp

theorem pushR_sig_new (hs : WF s) (hE : 2 ≤ s.edges.length) {j : ℕ} (hj : j = s.tris.length + 1)
    {c : EdgeColor} (hc : c = .blue ∨ (c = .purple ∧ ∀ q ∈ s.rst.head?, s.dcol q ≠ .blue)) :
    (s.pushR j c).sig (Sum.inr j) = s.endM := by
  rw [sig_eq_nextFrom_src]
  have : srcOf (s.pushR j c) (Sum.inr j) = s.act := by
    simp only [srcOf]
    rw [pushR_tri_new s hj, pushR_outD_T hs j c]
  rw [this]
  show _ = s.nextFrom s.act
  rcases pushR_nextFrom hs hE hj hc hs.act_lt hs.act_red_tail with ⟨h, -⟩ | ⟨hh, -, -⟩
  · exact h
  · exact absurd hh (chain_not_hit_act hs hE hs.act_lt hs.act_red_tail
      (e0 := dartRev (s.lst.headD 1)) hs.rotCW_e0 hs.nfStop_act)

theorem pushR_endM (hs : WF s) (j : ℕ) {c : EdgeColor} (hc : c = .blue ∨ c = .purple) :
    (s.pushR j c).endM = Sum.inr j := by
  have r : (s.pushR j c).rotCW (s.pushR j c).act = s.act := by
    show (s.pushR j c).rotCW (2 * (s.edges.length + 1)) = _
    rw [show 2 * (s.edges.length + 1) = 2 * s.edges.length + 2 by omega]
    exact pushR_rot_2E2 hs j c
  exact nextFrom_of_stop1 _ _ (by rw [r]; exact pushR_nfStop_T hs j hc (Or.inl rfl))


/-! ### Darts, `alp`, tree, marks -/

theorem pushR_inlDarts (hs : WF s) (j : ℕ) {c : EdgeColor} (hc : c = .blue ∨ c = .purple) :
    inlDarts (s.pushR j c) = inlDarts s := by
  have ho := pushR_appendOnly s j c
  obtain ⟨c0, c1, c2, c3⟩ := pushR_new_dcol s j c
  unfold inlDarts
  rw [pushR_edges_length, show 2 * (s.edges.length + 2) = 2 * s.edges.length + 1 + 1 + 1 + 1 by omega]
  simp only [List.range_succ, List.filter_append, List.map_append]
  have hold : (List.range (2 * s.edges.length)).filter (fun d => (s.pushR j c).isRY d) =
      (List.range (2 * s.edges.length)).filter (fun d => s.isRY d) := by
    apply List.filter_congr
    intro d hd
    exact ho.isRY_old (List.mem_range.1 hd)
  rw [hold]
  have hnb : c ≠ .red ∧ c ≠ .yellow := by rcases hc with rfl | rfl <;> decide
  have r0 : (s.pushR j c).isRY (2 * s.edges.length) = false := by
    simp [MullinTriangulation.isRY, c0, hnb.1, hnb.2]
  have r1 : (s.pushR j c).isRY (2 * s.edges.length + 1) = false := by
    simp [MullinTriangulation.isRY, c1, hnb.1, hnb.2]
  have r2 : (s.pushR j c).isRY (2 * s.edges.length + 2) = false := by
    simp [MullinTriangulation.isRY, c2]
  have r3 : (s.pushR j c).isRY (2 * s.edges.length + 3) = false := by
    simp [MullinTriangulation.isRY, c3]
  simp [r0, r1, r2, r3]

theorem pushR_inrDarts (hs : WF s) (j : ℕ) {c : EdgeColor} (hc : c = .blue ∨ c = .purple) :
    inrDarts (s.pushR j c) = inrDarts s ++ [Sum.inr j] := by
  have ho := pushR_appendOnly s j c
  unfold inrDarts
  rw [ho.tris, List.filter_append]
  have hT := pushR_isBlueTri_T hs j hc
  have : s.tris.filter (fun t => (s.pushR j c).isBlueTri t) =
      s.tris.filter (fun t => s.isBlueTri t) := by
    apply List.filter_congr
    intro t ht
    exact ho.isBlueTri_old hs ht
  rw [this]; simp [hT]

theorem pushR_mdarts (hs : WF s) (j : ℕ) {c : EdgeColor} (hc : c = .blue ∨ c = .purple) :
    (s.pushR j c).mdarts = inlDarts s ++ (inrDarts s ++ [Sum.inr j]) := by
  rw [mdarts_eq, pushR_inlDarts hs j hc, pushR_inrDarts hs j hc]

theorem pushR_inT_old (hs : WF s) (j : ℕ) (c : EdgeColor) {d : MDart} (hd : d ∈ s.mdarts) :
    (s.pushR j c).inT d = s.inT d := by
  have ho := pushR_appendOnly s j c
  rcases mem_mdarts_cases hd with ⟨d0, rfl, hlt, -⟩ | ⟨t, ht, rfl, -⟩
  · exact ho.isRY_old hlt
  · rfl

theorem pushR_alp_new (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1) {c : EdgeColor}
    (hc : c = .blue ∨ c = .purple) : (s.pushR j c).alp (Sum.inr j) = Sum.inr j := by
  have ho := pushR_appendOnly s j c
  simp only [MullinTriangulation.alp]
  rw [pushR_tri_new s hj, pushR_ng_T hs j hc, dartRev_odd]
  have : (s.pushR j c).triOf (2 * s.edges.length) = none := by
    rw [ho.triOf_new_of_nmem (triOf_none_of_ge hs le_rfl)]
    simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, not_or]
    have := hs.act_lt
    omega
  rw [this]

theorem pushR_alp_old (hs : WF s) (j : ℕ) (c : EdgeColor) {d : MDart} (hd : d ∈ s.mdarts) :
    (s.pushR j c).alp d = s.alp d := by
  have ho := pushR_appendOnly s j c
  rcases mem_mdarts_cases hd with ⟨d0, rfl, -, -⟩ | ⟨t, ht, rfl, hb⟩
  · rfl
  · obtain ⟨h1, h2, hs3⟩ := hs.tri_birth_mem ht
    have hng := hs.ng_spec ht
    have hlt : dartRev (s.ng t) < 2 * s.edges.length := dartRev_lt (hs.tri_lt t ht _ hng.1)
    have e : (s.pushR j c).alp (Sum.inr t.birth) =
        match (s.pushR j c).triOf (dartRev (s.ng t)) with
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
      have hne : dartRev (s.ng t) ∉ (⟨s.act, 2 * s.edges.length + 1,
          2 * (s.edges.length + 1) + 1, j⟩ : TTri).darts := by
        simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨?_, by omega, by omega⟩
        intro h'
        apply hng.2.1
        have : s.ng t = dartRev s.act := by rw [← h', dartRev_dartRev]
        rw [this, dcol_dartRev]; exact hs.act_green
      rw [ho.triOf_new_of_nmem h hne]

theorem pushR_vidx (hs : WF s) (j : ℕ) (c : EdgeColor) : (s.pushR j c).vidx = s.vidx := by
  have ho := pushR_appendOnly s j c
  unfold MullinTriangulation.vidx MullinTriangulation.lowerLeft
  have : s.lst.reverse.filter (fun d => (s.pushR j c).dcol d = .yellow) =
      s.lst.reverse.filter (fun d => s.dcol d = .yellow) := by
    apply List.filter_congr
    intro d hd
    rw [ho.dcol_old (hs.lst_lt d (List.mem_reverse.1 hd))]
  show (s.lst.reverse.filter fun d => (s.pushR j c).dcol d = .yellow).length = _
  rw [this]

theorem pushR_startM_nil (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1) {c : EdgeColor}
    (hc : c = .blue ∨ (c = .purple ∧ ∀ q ∈ s.rst.head?, s.dcol q ≠ .blue)) (hl : s.lst = []) :
    s.startM = s.endM ∧ (s.pushR j c).startM = Sum.inr j := by
  have hc' : c = .blue ∨ c = .purple := by rcases hc with h | ⟨h, _⟩ <;> simp [h]
  constructor
  · unfold MullinTriangulation.startM MullinTriangulation.endM
    have h1 : s.phi 1 = s.act := by rw [hs.phi_one, hl]; simp
    have : s.isRY s.act = false := by simp [MullinTriangulation.isRY, hs.act_green]
    simp [h1, this]
  · unfold MullinTriangulation.startM
    have h1 : (s.pushR j c).phi 1 = 2 * (s.edges.length + 1) := by
      have := pushR_phi_z0 hs hj hc
      rw [hl] at this; simpa using this
    have h2 : (s.pushR j c).isRY (2 * (s.edges.length + 1)) = false := by
      have := (pushR_new_dcol s j c).2.2.1
      rw [show 2 * (s.edges.length + 1) = 2 * s.edges.length + 2 by omega]
      simp [MullinTriangulation.isRY, this]
    simp only [h1, h2]
    exact pushR_endM hs j hc'

theorem pushR_startM_cons (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1) {c : EdgeColor}
    (hc : c = .blue ∨ (c = .purple ∧ ∀ q ∈ s.rst.head?, s.dcol q ≠ .blue)) {p : ℕ}
    {rest : List ℕ} (hl : s.lst = p :: rest) : (s.pushR j c).startM = s.startM := by
  have ho := pushR_appendOnly s j c
  have hE := hs.edges_pos
  have hphi : (s.pushR j c).phi 1 = s.phi 1 := by
    refine pushR_phi_old hs hj hc (by omega) ?_ ?_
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
  have hry' : (s.pushR j c).isRY q = true := by rw [ho.isRY_old hqlt]; exact hry
  unfold MullinTriangulation.startM
  simp only [hphi, hq, hry, hry']
  simp


theorem pushR_triOf_rev (hs : WF s) (j : ℕ) (c : EdgeColor) {r : ℕ} (hr : r ∈ s.rst) :
    (s.pushR j c).triOf (dartRev r) = s.triOf (dartRev r) := by
  have ho := pushR_appendOnly s j c
  have hrlt := hs.rst_lt r hr
  cases h : s.triOf (dartRev r) with
  | some t' => exact ho.triOf_old h
  | none =>
    have hne : dartRev r ∉ (⟨s.act, 2 * s.edges.length + 1, 2 * (s.edges.length + 1) + 1, j⟩ :
        TTri).darts := by
      simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨?_, by have := dartRev_lt hrlt; omega, by have := dartRev_lt hrlt; omega⟩
      intro h'
      have hcol : s.dcol (dartRev r) = .blue ∨ s.dcol (dartRev r) = .purple := by
        rw [dcol_dartRev]; exact hs.rst_col r hr
      rw [h', hs.act_green] at hcol
      rcases hcol with h'' | h'' <;> exact absurd h'' (by decide)
    exact ho.triOf_new_of_nmem h hne

theorem pushR_ebar (hs : WF s) (j : ℕ) (c : EdgeColor) (hc : c = .blue ∨ c = .purple) :
    (s.pushR j c).ebar =
      if c = .blue ∧ s.upperRight = [] then some (Sum.inr j) else s.ebar := by
  have ho := pushR_appendOnly s j c
  obtain ⟨c0, c1, c2, c3⟩ := pushR_new_dcol s j c
  have hrst : (s.pushR j c).rst = 2 * s.edges.length :: s.rst := rfl
  have hur : (s.pushR j c).upperRight = (if c = .blue then [2 * s.edges.length] else []) ++
      s.upperRight := by
    unfold MullinTriangulation.upperRight
    rw [hrst, List.filter_cons]
    have : s.rst.filter (fun d => (s.pushR j c).dcol d = .blue) =
        s.rst.filter (fun d => s.dcol d = .blue) := by
      apply List.filter_congr
      intro d hd
      rw [ho.dcol_old (hs.rst_lt d hd)]
    rw [this, c0]
    by_cases h : c = .blue <;> simp [h]
  have key : ∀ r ∈ s.upperRight, (s.pushR j c).triOf (dartRev r) = s.triOf (dartRev r) :=
    fun r hr => pushR_triOf_rev hs j c (List.mem_filter.1 hr).1
  have h2 : (s.pushR j c).triOf (dartRev (2 * s.edges.length)) = some
      ⟨s.act, 2 * s.edges.length + 1, 2 * (s.edges.length + 1) + 1, j⟩ := by
    rw [dartRev_even]; exact pushR_triOf_T hs j c (Or.inr (Or.inl rfl))
  unfold MullinTriangulation.ebar
  rw [hur]
  generalize s.upperRight = U at key ⊢
  by_cases hb : c = .blue
  · rw [if_pos hb]
    by_cases hu : U = []
    · subst hu
      rw [if_pos ⟨hb, rfl⟩]
      simp only [List.append_nil, List.getLast?_singleton, Option.bind_some, h2, Option.map_some]
    · rw [if_neg (by tauto)]
      obtain ⟨R0, r', hR⟩ := (List.eq_nil_or_concat' _).resolve_left hu
      have hr' : r' ∈ U := by rw [hR]; simp
      have g1 : U.getLast? = some r' := by rw [hR, List.getLast?_append]; simp
      have g2 : ([2 * s.edges.length] ++ U).getLast? = some r' := by
        rw [List.getLast?_append, g1]; simp
      rw [g2, g1]
      simp only [Option.bind_some, key r' hr']
  · rw [if_neg hb, if_neg (by tauto)]
    simp only [List.nil_append]
    cases hg : U.getLast? with
    | none => rfl
    | some r =>
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hg
      have : r ∈ U := by rw [hys]; simp
      simp only [Option.bind_some, key r this]

/-- **Step lemma for the right push** (cases `e2`, and `n2` with a purple push).  With
`m = s.toData` and `m' = (s.pushR j c).toData` (`c` blue or purple): the only new dart is the half
edge `inr j` (appended to the half-edge part of `dom`), fixed by `alp`; `alp` and `tree` are
unchanged on old darts; `sig` changes only on old darts whose probe chain passes the corner at
the top `z0` of the left stack (sent to `inr j`, old image `c2`); `sig (inr j) = c2`; the new `c2` is
`inr j`; `c1` moves to `inr j` exactly when the left stack was empty (then `c1 = c2`); `vidx` is
unchanged; `ebar` becomes `inr j` iff the new edge is blue and there was no blue dart on the
boundary, and is unchanged otherwise. -/
theorem pushR_toData (hs : WF s) (hE : 2 ≤ s.edges.length) {j : ℕ} (hj : j = s.tris.length + 1)
    {c : EdgeColor} (hc : c = .blue ∨ (c = .purple ∧ ∀ q ∈ s.rst.head?, s.dcol q ≠ .blue)) :
    s.toData.dom = inlDarts s ++ inrDarts s ∧
    (s.pushR j c).toData.dom = inlDarts s ++ (inrDarts s ++ [Sum.inr j]) ∧
    (∀ d ∈ s.toData.dom, (s.pushR j c).toData.alp d = s.toData.alp d) ∧
    (s.pushR j c).toData.alp (Sum.inr j) = Sum.inr j ∧
    (∀ d ∈ s.toData.dom, (s.pushR j c).toData.tree d = s.toData.tree d) ∧
    (s.pushR j c).toData.tree (Sum.inr j) = false ∧
    (∀ d ∈ s.toData.dom, (s.pushR j c).toData.sig d = s.toData.sig d ∨
      (s.toData.sig d = s.toData.c2 ∧ (s.pushR j c).toData.sig d = Sum.inr j)) ∧
    (s.pushR j c).toData.sig (Sum.inr j) = s.toData.c2 ∧
    (s.pushR j c).toData.c2 = Sum.inr j ∧
    (s.lst = [] → s.toData.c1 = s.toData.c2 ∧ (s.pushR j c).toData.c1 = Sum.inr j) ∧
    (s.lst ≠ [] → (s.pushR j c).toData.c1 = s.toData.c1) ∧
    (s.pushR j c).toData.vidx = s.toData.vidx ∧
    (s.pushR j c).toData.ebar =
      (if c = .blue ∧ s.upperRight = [] then some (Sum.inr j) else s.toData.ebar) := by
  have hc' : c = .blue ∨ c = .purple := by rcases hc with h | ⟨h, _⟩ <;> simp [h]
  refine ⟨mdarts_eq s, pushR_mdarts hs j hc', fun d hd => pushR_alp_old hs j c hd,
    pushR_alp_new hs hj hc', fun d hd => pushR_inT_old hs j c hd, rfl,
    fun d hd => pushR_sig_old hs hE hj hc hd, pushR_sig_new hs hE hj hc, pushR_endM hs j hc',
    ?_, ?_, pushR_vidx hs j c, pushR_ebar hs j c hc'⟩
  · intro hl; exact pushR_startM_nil hs hj hc hl
  · intro hl
    obtain ⟨p, rest, h⟩ := List.exists_cons_of_ne_nil hl
    exact pushR_startM_cons hs hj hc h

end DirectedUST.Mullin
