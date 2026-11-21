module

public import DirectedUST.Infrastructure.Mullin.Infinite.Prefix
public import DirectedUST.Infrastructure.Mullin.Procedure.Lookup
public import DirectedUST.Infrastructure.Mullin.Procedure.Stacks

/-!
# The invariant `CutInv` of Lemma 3.2 (packet INF-A2)

`CutInv xs zs` is the invariant of the Mullin procedure after a critical stage `xs`, for the later
stage `xs ++ zs`, proved by induction on `zs` through the six cases of one step
(`cutInv_append`).  It records that, after a critical stage, everything created later is attached
to the old part only through the cut vertex `u` (`IsNewOrCut`).

Deviation from the design (Appendix D): the clause `alp_old` is restricted to `1 ≤ j`.  For
`j = 0` the junk value `tri 0 = tris[0]!` is the first triangle of the later stage, and the clause
is false for `xs = []` (`xs = []`, `zs = [e2, n2]`: `alp (inr 0)` pairs the first two triangles in
the later stage but is a fixed point for `t_0`); the index `0` is never the birth of a triangle.
-/

@[expose] public section

open DirectedUST

namespace DirectedUST.Mullin

/-- "new" vertex ids and the cut vertex: the only vertices through which stage `s` and the later
stages communicate. -/
def IsNewOrCut (s : MullinTriangulation) (v : ℕ) : Prop := v = s.u ∨ s.vred.length ≤ v

/-! ### Stability of old data under appending edges and triangles -/

section Ext

variable {T T' : MullinTriangulation}

theorem dcol_ext {E : List TEdge} (h : T'.edges = T.edges ++ E) {d : ℕ} (hd : d < 2 * T.edges.length) :
    T'.dcol d = T.dcol d := dcol_of_edges_append T T' E h (by omega)

theorem dtail_ext {E : List TEdge} (h : T'.edges = T.edges ++ E) {d : ℕ} (hd : d < 2 * T.edges.length) :
    T'.dtail d = T.dtail d := dtail_of_edges_append T T' E h (by omega)

theorem dhead_ext {E : List TEdge} (h : T'.edges = T.edges ++ E) {d : ℕ} (hd : d < 2 * T.edges.length) :
    T'.dhead d = T.dhead d := dhead_of_edges_append T T' E h (by omega)

theorem vred_ext {V : List Bool} (hV : T'.vred = T.vred ++ V) {v : ℕ} (hv : v < T.vred.length) :
    T'.vred[v]! = T.vred[v]! := by
  rw [hV]; exact wf_getElem!_append_left _ _ hv

theorem ng_ext (hT : WF T) {E : List TEdge} (h : T'.edges = T.edges ++ E) {tr : TTri}
    (htr : tr ∈ T.tris) : T'.ng tr = T.ng tr := by
  have hl := hT.tri_lt tr htr
  have h1 := dcol_ext h (hl tr.d1 (by simp [TTri.darts]))
  have h2 := dcol_ext h (hl tr.d2 (by simp [TTri.darts]))
  have h3 := dcol_ext h (hl tr.d3 (by simp [TTri.darts]))
  simp only [MullinTriangulation.ng, TTri.darts, List.find?_cons, List.find?_nil, h1, h2, h3]

theorem redV_ext (hT : WF T) {E : List TEdge} {V : List Bool} (h : T'.edges = T.edges ++ E)
    (hV : T'.vred = T.vred ++ V) {tr : TTri} (htr : tr ∈ T.tris) : T'.redV tr = T.redV tr := by
  have hl := hT.tri_lt tr htr
  have key : ∀ d ∈ tr.darts, T'.dtail d = T.dtail d ∧ T'.vred[T.dtail d]! = T.vred[T.dtail d]! := by
    intro d hd
    have hd' := hl d hd
    have e1 := dtail_ext h hd'
    refine ⟨e1, ?_⟩
    exact vred_ext hV (hT.dtail_lt hd')
  have k1 := key tr.d1 (by simp [TTri.darts])
  have k2 := key tr.d2 (by simp [TTri.darts])
  have k3 := key tr.d3 (by simp [TTri.darts])
  simp only [MullinTriangulation.redV, TTri.darts, List.map, List.find?_cons, List.find?_nil, k1.1, k2.1, k3.1, k1.2, k2.2, k3.2]

theorem tri_ext {N : List TTri} (hN : T'.tris = T.tris ++ N) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j ≤ T.tris.length) : T'.tri j = T.tri j := by
  unfold MullinTriangulation.tri
  rw [hN]
  exact wf_getElem!_append_left _ _ (by omega)

theorem triOf_ext_of_not_mem {N : List TTri} (hN : T'.tris = T.tris ++ N) {d : ℕ}
    (hnew : ∀ tr ∈ N, d ∉ tr.darts) : T'.triOf d = T.triOf d := by
  unfold MullinTriangulation.triOf
  rw [hN, List.find?_append]
  have : N.find? (fun t => d == t.d1 || d == t.d2 || d == t.d3) = none := by
    rw [List.find?_eq_none]
    intro tr htr
    have := hnew tr htr
    simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false] at this
    simp only [Bool.or_eq_true, beq_iff_eq, not_or]
    tauto
  rw [this]; simp

theorem redV_of_first {tr : TTri} (h : T.vred[T.dtail tr.d1]! = true) :
    T.redV tr = T.dtail tr.d1 := by
  simp only [MullinTriangulation.redV, TTri.darts, List.map, List.find?_cons, h]
  rfl

theorem ng_of_third {tr : TTri} (h1 : T.dcol tr.d1 = .green) (h2 : T.dcol tr.d2 = .green)
    (h3 : T.dcol tr.d3 ≠ .green) : T.ng tr = tr.d3 := by
  have h3' : (T.dcol tr.d3 != EdgeColor.green) = true := by simpa using h3
  simp only [MullinTriangulation.ng, TTri.darts, List.find?_cons, h1, h2, h3',
    bne_self_eq_false]
  rfl

theorem ng_of_second {tr : TTri} (h1 : T.dcol tr.d1 = .green) (h2 : T.dcol tr.d2 ≠ .green) :
    T.ng tr = tr.d2 := by
  have h2' : (T.dcol tr.d2 != EdgeColor.green) = true := by simpa using h2
  simp only [MullinTriangulation.ng, TTri.darts, List.find?_cons, h1, h2',
    bne_self_eq_false]
  rfl

theorem ng_of_first {tr : TTri} (h1 : T.dcol tr.d1 ≠ .green) : T.ng tr = tr.d1 := by
  have h1' : (T.dcol tr.d1 != EdgeColor.green) = true := by simpa using h1
  simp only [MullinTriangulation.ng, TTri.darts, List.find?_cons, h1']
  rfl

end Ext

/-! ### The invariant, with its internal bookkeeping fields -/

/-- The invariant between a (critical) stage `s` and a later stage `T`, with the extra
bookkeeping fields `edges_pre`, `tris_pre`, `vred_pre`, `tris_ng_new` that make the induction
go through. -/
structure CutInvT (s T : MullinTriangulation) : Prop where
  lst_suffix : ∃ Rs, T.lst = Rs ++ s.lst ∧ (∀ d ∈ Rs, 2 * s.edges.length ≤ d) ∧
    ∀ d ∈ Rs, IsNewOrCut s (T.dtail d) ∧ IsNewOrCut s (T.dhead d)
  rst_suffix : ∃ Rs, T.rst = Rs ++ s.rst ∧ ∀ d ∈ Rs, 2 * s.edges.length ≤ d
  edges_new : ∀ e ∈ T.edges.drop s.edges.length, (e.col = .red ∨ e.col = .yellow) →
    IsNewOrCut s e.tail ∧ IsNewOrCut s e.head
  tris_new : ∀ t ∈ T.tris.drop s.tris.length, IsNewOrCut s (T.redV t)
  active_new : IsNewOrCut s T.u
  alp_old : ∀ j, 1 ≤ j → j ≤ s.tris.length → ∀ j', T.alp (.inr j) = .inr j' →
    s.alp (.inr j) = .inr j'
  edges_pre : ∃ E, T.edges = s.edges ++ E
  tris_pre : ∃ N, T.tris = s.tris ++ N
  vred_pre : s.vred <+: T.vred
  tris_ng_new : ∀ t ∈ T.tris.drop s.tris.length, 2 * s.edges.length ≤ T.ng t

theorem CutInvT.refl {s : MullinTriangulation} : CutInvT s s where
  lst_suffix := ⟨[], rfl, by simp, by simp⟩
  rst_suffix := ⟨[], rfl, by simp⟩
  edges_new := by simp
  tris_new := by simp
  active_new := Or.inl rfl
  alp_old := fun _ _ _ _ h => h
  edges_pre := ⟨[], by simp⟩
  tris_pre := ⟨[], by simp⟩
  vred_pre := List.prefix_refl _
  tris_ng_new := by simp

/-- Old half edges are not re-paired by a step whose new triangle only uses the active dart and
new dart ids. -/
theorem alp_inr_ext {s T T' : MullinTriangulation} {E : List TEdge} {nt : TTri}
    (hs : WF s) (hT : WF T) (hI : CutInvT s T)
    (hE : T'.edges = T.edges ++ E) (hN : T'.tris = T.tris ++ [nt])
    (hnt : ∀ d ∈ nt.darts, d = T.act ∨ 2 * s.edges.length ≤ d)
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ s.tris.length) : T'.alp (.inr j) = T.alp (.inr j) := by
  obtain ⟨E0, hE0⟩ := hI.edges_pre
  obtain ⟨N0, hN0⟩ := hI.tris_pre
  have hjT : j ≤ T.tris.length := by rw [hN0, List.length_append]; omega
  have hts : T.tri j = s.tri j := tri_ext hN0 hj1 hj
  have hmem : s.tri j ∈ s.tris := (hs.tri_mem hj1 hj).1
  obtain ⟨hng1, hng2, -⟩ := hs.ng_spec hmem
  have hlt : s.ng (s.tri j) < 2 * s.edges.length := hs.tri_lt _ hmem _ hng1
  have hngT : T.ng (s.tri j) = s.ng (s.tri j) := ng_ext hs hE0 hmem
  have hsT : 2 * s.edges.length ≤ 2 * T.edges.length := by
    rw [hE0, List.length_append]; omega
  have hdc : T.dcol (s.ng (s.tri j)) = s.dcol (s.ng (s.tri j)) := dcol_ext hE0 hlt
  have hmemT : T.tri j ∈ T.tris := (hT.tri_mem hj1 hjT).1
  have he0lt : dartRev (s.ng (s.tri j)) < 2 * s.edges.length := dartRev_lt hlt
  have hnotin : dartRev (s.ng (s.tri j)) ∉ nt.darts := by
    intro hd
    rcases hnt _ hd with h | h
    · have h1 : T.dcol (dartRev (s.ng (s.tri j))) = .green := by rw [h]; exact hT.act_green
      rw [dcol_dartRev, hdc] at h1
      exact hng2 h1
    · omega
  simp only [MullinTriangulation.alp]
  rw [tri_ext hN hj1 hjT, hts, ng_ext hT hE (hts ▸ hmemT), hngT,
    triOf_ext_of_not_mem hN (fun tr htr => by
      rw [List.mem_singleton] at htr; subst htr; exact hnotin)]

/-- Generic bookkeeping for a step that appends edges `E`, vertices `V` and one triangle `nt`. -/
theorem CutInvT.extend {s T T' : MullinTriangulation} {E : List TEdge} {V : List Bool} {nt : TTri}
    (hs : WF s) (hT : WF T) (hI : CutInvT s T)
    (hE : T'.edges = T.edges ++ E) (hV : T'.vred = T.vred ++ V) (hN : T'.tris = T.tris ++ [nt])
    (hlst : ∃ Rs, T'.lst = Rs ++ s.lst ∧ (∀ d ∈ Rs, 2 * s.edges.length ≤ d) ∧
      ∀ d ∈ Rs, IsNewOrCut s (T'.dtail d) ∧ IsNewOrCut s (T'.dhead d))
    (hrst : ∃ Rs, T'.rst = Rs ++ s.rst ∧ ∀ d ∈ Rs, 2 * s.edges.length ≤ d)
    (hact : IsNewOrCut s T'.u)
    (hEnew : ∀ e ∈ E, (e.col = .red ∨ e.col = .yellow) → IsNewOrCut s e.tail ∧ IsNewOrCut s e.head)
    (hredV : IsNewOrCut s (T'.redV nt)) (hng : 2 * s.edges.length ≤ T'.ng nt)
    (hnt : ∀ d ∈ nt.darts, d = T.act ∨ 2 * s.edges.length ≤ d) : CutInvT s T' := by
  obtain ⟨E0, hE0⟩ := hI.edges_pre
  obtain ⟨N0, hN0⟩ := hI.tris_pre
  have hle1 : s.edges.length ≤ T.edges.length := by rw [hE0, List.length_append]; omega
  have hle2 : s.tris.length ≤ T.tris.length := by rw [hN0, List.length_append]; omega
  refine ⟨hlst, hrst, ?_, ?_, hact, ?_, ⟨E0 ++ E, by rw [hE, hE0, List.append_assoc]⟩,
    ⟨N0 ++ [nt], by rw [hN, hN0, List.append_assoc]⟩, hI.vred_pre.trans ⟨V, hV.symm⟩, ?_⟩
  · intro e he hc
    rw [hE, List.drop_append_of_le_length hle1, List.mem_append] at he
    rcases he with he | he
    · exact hI.edges_new e he hc
    · exact hEnew e he hc
  · intro tr htr
    rw [hN, List.drop_append_of_le_length hle2, List.mem_append] at htr
    rcases htr with htr | htr
    · rw [redV_ext hT hE hV (List.mem_of_mem_drop htr)]
      exact hI.tris_new tr htr
    · rw [List.mem_singleton] at htr; subst htr; exact hredV
  · intro j hj1 hj j' h
    rw [alp_inr_ext hs hT hI hE hN hnt hj1 hj] at h
    exact hI.alp_old j hj1 hj j' h
  · intro tr htr
    rw [hN, List.drop_append_of_le_length hle2, List.mem_append] at htr
    rcases htr with htr | htr
    · rw [ng_ext hT hE (List.mem_of_mem_drop htr)]
      exact hI.tris_ng_new tr htr
    · rw [List.mem_singleton] at htr; subst htr; exact hng

/-! ### The four operations -/

section Ops

variable {s T : MullinTriangulation}

theorem cutInvT_pushL (hs : WF s) (hT : WF T) (hI : CutInvT s T) (j : ℕ) {c : EdgeColor}
    (hc : c = .red ∨ c = .yellow) : CutInvT s (T.pushL j c) := by
  obtain ⟨E0, hE0⟩ := hI.edges_pre
  have hle1 : s.edges.length ≤ T.edges.length := by rw [hE0, List.length_append]; omega
  have hE : (T.pushL j c).edges = T.edges ++ [⟨c, T.dtail T.act, T.vred.length, j⟩,
      ⟨.green, T.vred.length, T.dhead T.act, j⟩] := rfl
  have hV : (T.pushL j c).vred = T.vred ++ [true] := rfl
  have hN : (T.pushL j c).tris = T.tris ++ [⟨T.act, 2 * (T.edges.length + 1) + 1,
      2 * T.edges.length + 1, j⟩] := rfl
  obtain ⟨n00, n01, n02, n03, n04, n05⟩ := new_dart0 T (T.pushL j c) _ _ hE
  obtain ⟨n10, n11, n12, n13, n14, n15⟩ := new_dart1 T (T.pushL j c) _ _ _ hE
  have hlen : s.vred.length ≤ T.vred.length := hI.vred_pre.length_le
  have hu : IsNewOrCut s (T.dtail T.act) := hI.active_new
  have hactlt := hT.act_lt
  have hdt : (T.pushL j c).dtail T.act = T.dtail T.act := dtail_ext hE hactlt
  have hred : (T.pushL j c).vred[T.dtail T.act]! = true := by
    rw [vred_ext hV (hT.dtail_lt hactlt)]; exact hT.act_tail_red
  have h3 : 2 * (T.edges.length + 1) + 1 = 2 * T.edges.length + 3 := by omega
  have hcg : c ≠ .green := by rcases hc with rfl | rfl <;> decide
  have hpred : (T.pushL j c).vred[(T.pushL j c).dtail T.act]! = true := by rw [hdt]; exact hred
  refine CutInvT.extend hs hT hI hE hV hN ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨Rs, hRs, hRs1, hRs2⟩ := hI.lst_suffix
    refine ⟨2 * T.edges.length :: Rs, by show 2 * T.edges.length :: T.lst = _; rw [hRs]; rfl, ?_, ?_⟩
    · intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · omega
      · exact hRs1 d hd
    · intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact ⟨by rw [n01]; exact hu, Or.inr (by rw [n02]; exact hlen)⟩
      · have hlt := hT.lst_lt d (by rw [hRs]; exact List.mem_append_left _ hd)
        rw [dtail_ext hE hlt, dhead_ext hE hlt]
        exact hRs2 d hd
  · exact hI.rst_suffix
  · show IsNewOrCut s ((T.pushL j c).dtail (2 * (T.edges.length + 1)))
    rw [show 2 * (T.edges.length + 1) = 2 * T.edges.length + 2 by omega, n11]
    exact Or.inr hlen
  · intro e he hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨hu, Or.inr hlen⟩
    · simp at hc'
  · rw [redV_of_first (T := T.pushL j c) (tr := ⟨T.act, 2 * (T.edges.length + 1) + 1,
      2 * T.edges.length + 1, j⟩) hpred]
    show IsNewOrCut s ((T.pushL j c).dtail T.act)
    rw [hdt]; exact hu
  · have h1 : (T.pushL j c).dcol T.act = .green := by rw [dcol_ext hE hactlt]; exact hT.act_green
    have h2 : (T.pushL j c).dcol (2 * (T.edges.length + 1) + 1) = .green := by rw [h3]; exact n13
    have h3' : (T.pushL j c).dcol (2 * T.edges.length + 1) ≠ .green := by rw [n03]; exact hcg
    rw [ng_of_third (T := T.pushL j c) (tr := ⟨T.act, 2 * (T.edges.length + 1) + 1,
      2 * T.edges.length + 1, j⟩) h1 h2 h3']
    show 2 * s.edges.length ≤ 2 * T.edges.length + 1
    omega
  · intro d hd
    simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)

theorem cutInvT_pushR (hs : WF s) (hT : WF T) (hI : CutInvT s T) (j : ℕ) {c : EdgeColor}
    (hc : c = .blue ∨ c = .purple) : CutInvT s (T.pushR j c) := by
  obtain ⟨E0, hE0⟩ := hI.edges_pre
  have hle1 : s.edges.length ≤ T.edges.length := by rw [hE0, List.length_append]; omega
  have hE : (T.pushR j c).edges = T.edges ++ [⟨c, T.vred.length, T.dhead T.act, j⟩,
      ⟨.green, T.dtail T.act, T.vred.length, j⟩] := rfl
  have hV : (T.pushR j c).vred = T.vred ++ [false] := rfl
  have hN : (T.pushR j c).tris = T.tris ++ [⟨T.act, 2 * T.edges.length + 1,
      2 * (T.edges.length + 1) + 1, j⟩] := rfl
  obtain ⟨n00, n01, n02, n03, n04, n05⟩ := new_dart0 T (T.pushR j c) _ _ hE
  obtain ⟨n10, n11, n12, n13, n14, n15⟩ := new_dart1 T (T.pushR j c) _ _ _ hE
  have hu : IsNewOrCut s (T.dtail T.act) := hI.active_new
  have hactlt := hT.act_lt
  have hdt : (T.pushR j c).dtail T.act = T.dtail T.act := dtail_ext hE hactlt
  have hred : (T.pushR j c).vred[T.dtail T.act]! = true := by
    rw [vred_ext hV (hT.dtail_lt hactlt)]; exact hT.act_tail_red
  have hcg : c ≠ .green := by rcases hc with rfl | rfl <;> decide
  have hpred : (T.pushR j c).vred[(T.pushR j c).dtail T.act]! = true := by rw [hdt]; exact hred
  refine CutInvT.extend hs hT hI hE hV hN ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨Rs, hRs, hRs1, hRs2⟩ := hI.lst_suffix
    refine ⟨Rs, hRs, hRs1, fun d hd => ?_⟩
    have hlt := hT.lst_lt d (by rw [hRs]; exact List.mem_append_left _ hd)
    rw [dtail_ext hE hlt, dhead_ext hE hlt]
    exact hRs2 d hd
  · obtain ⟨Rs, hRs, hRs1⟩ := hI.rst_suffix
    refine ⟨2 * T.edges.length :: Rs, by show 2 * T.edges.length :: T.rst = _; rw [hRs]; rfl, ?_⟩
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · omega
    · exact hRs1 d hd
  · show IsNewOrCut s ((T.pushR j c).dtail (2 * (T.edges.length + 1)))
    rw [show 2 * (T.edges.length + 1) = 2 * T.edges.length + 2 by omega, n11]
    exact hu
  · intro e he hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · rcases hc with h | h <;> simp [h] at hc'
    · simp at hc'
  · rw [redV_of_first (T := T.pushR j c) (tr := ⟨T.act, 2 * T.edges.length + 1,
      2 * (T.edges.length + 1) + 1, j⟩) hpred]
    show IsNewOrCut s ((T.pushR j c).dtail T.act)
    rw [hdt]; exact hu
  · have h1 : (T.pushR j c).dcol T.act = .green := by rw [dcol_ext hE hactlt]; exact hT.act_green
    have h2 : (T.pushR j c).dcol (2 * T.edges.length + 1) ≠ .green := by rw [n03]; exact hcg
    rw [ng_of_second (T := T.pushR j c) (tr := ⟨T.act, 2 * T.edges.length + 1,
      2 * (T.edges.length + 1) + 1, j⟩) h1 h2]
    show 2 * s.edges.length ≤ 2 * T.edges.length + 1
    omega
  · intro d hd
    simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)

theorem cutInvT_popL (hs : WF s) (hT : WF T) (hI : CutInvT s T)
    (hcs : ∀ d ∈ s.lst, s.dcol d = .yellow) (j : ℕ) {p : ℕ} {rest : List ℕ}
    (hl : T.lst = p :: rest) (hp : T.dcol p = .red) : CutInvT s (T.popL j p rest) := by
  obtain ⟨E0, hE0⟩ := hI.edges_pre
  have hle1 : s.edges.length ≤ T.edges.length := by rw [hE0, List.length_append]; omega
  have hE : (T.popL j p rest).edges = T.edges ++ [⟨.green, T.dtail p, T.dhead T.act, j⟩] := rfl
  have hV : (T.popL j p rest).vred = T.vred ++ [] := by simp [MullinTriangulation.popL]
  have hN : (T.popL j p rest).tris = T.tris ++ [⟨p, T.act, 2 * T.edges.length + 1, j⟩] := rfl
  obtain ⟨n00, n01, n02, n03, n04, n05⟩ := new_dart0 T (T.popL j p rest) _ _ hE
  have hactlt := hT.act_lt
  obtain ⟨Rs, hRs, hRs1, hRs2⟩ := hI.lst_suffix
  have hpmem : p ∈ T.lst := by rw [hl]; exact List.mem_cons_self
  have hplt := hT.lst_lt p hpmem
  have hpdt : (T.popL j p rest).dtail p = T.dtail p := dtail_ext hE hplt
  -- the stack `T.lst` has a new dart on top, by criticality of `s`
  obtain ⟨Rs0, hRs0⟩ : ∃ Rs0, Rs = p :: Rs0 := by
    cases Rs with
    | nil =>
      exfalso
      have hps : p ∈ s.lst := by rw [hRs] at hpmem; simpa using hpmem
      have h1 := hcs p hps
      have h2 : T.dcol p = s.dcol p := dcol_ext hE0 (hs.lst_lt p hps)
      rw [h2, h1] at hp
      exact absurd hp (by decide)
    | cons a Rs0 =>
      refine ⟨Rs0, ?_⟩
      rw [hRs] at hl
      simp only [List.cons_append, List.cons.injEq] at hl
      rw [hl.1]
  subst hRs0
  have hpR : p ∈ p :: Rs0 := List.mem_cons_self
  have hrest : rest = Rs0 ++ s.lst := by
    rw [hRs] at hl
    simp only [List.cons_append, List.cons.injEq] at hl
    exact hl.2.symm
  have hpred : (T.popL j p rest).vred[(T.popL j p rest).dtail p]! = true := by
    rw [hpdt]
    rw [vred_ext hV (hT.dtail_lt hplt)]
    exact (hT.ry_dart hplt (Or.inl hp)).1
  refine CutInvT.extend hs hT hI hE hV hN ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨Rs0, by show rest = _; exact hrest, fun d hd => hRs1 d (List.mem_cons_of_mem _ hd), ?_⟩
    intro d hd
    have hdR : d ∈ p :: Rs0 := List.mem_cons_of_mem _ hd
    have hlt := hT.lst_lt d (by rw [hRs]; exact List.mem_append_left _ hdR)
    rw [dtail_ext hE hlt, dhead_ext hE hlt]
    exact hRs2 d hdR
  · exact hI.rst_suffix
  · show IsNewOrCut s ((T.popL j p rest).dtail (2 * T.edges.length))
    rw [n01]
    show IsNewOrCut s (T.dtail p)
    exact (hRs2 p hpR).1
  · intro e he hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    simp at hc'
  · rw [redV_of_first (T := T.popL j p rest) (tr := ⟨p, T.act, 2 * T.edges.length + 1, j⟩) hpred]
    show IsNewOrCut s ((T.popL j p rest).dtail p)
    rw [hpdt]; exact (hRs2 p hpR).1
  · have h1 : (T.popL j p rest).dcol p ≠ .green := by
      rw [dcol_ext hE hplt, hp]; decide
    rw [ng_of_first (T := T.popL j p rest) (tr := ⟨p, T.act, 2 * T.edges.length + 1, j⟩) h1]
    exact hRs1 p hpR
  · intro d hd
    simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact Or.inr (hRs1 _ hpR)
    · exact Or.inl rfl
    · exact Or.inr (by omega)

theorem cutInvT_popR (hs : WF s) (hT : WF T) (hI : CutInvT s T)
    (hcs : ∀ d ∈ s.rst, s.dcol d = .purple) (j : ℕ) {q : ℕ} {rest : List ℕ}
    (hl : T.rst = q :: rest) (hq : T.dcol q = .blue) : CutInvT s (T.popR j q rest) := by
  obtain ⟨E0, hE0⟩ := hI.edges_pre
  have hle1 : s.edges.length ≤ T.edges.length := by rw [hE0, List.length_append]; omega
  have hE : (T.popR j q rest).edges = T.edges ++ [⟨.green, T.dtail T.act, T.dhead q, j⟩] := rfl
  have hV : (T.popR j q rest).vred = T.vred ++ [] := by simp [MullinTriangulation.popR]
  have hN : (T.popR j q rest).tris = T.tris ++ [⟨T.act, q, 2 * T.edges.length + 1, j⟩] := rfl
  obtain ⟨n00, n01, n02, n03, n04, n05⟩ := new_dart0 T (T.popR j q rest) _ _ hE
  have hu : IsNewOrCut s (T.dtail T.act) := hI.active_new
  have hactlt := hT.act_lt
  have hdt : (T.popR j q rest).dtail T.act = T.dtail T.act := dtail_ext hE hactlt
  have hred : (T.popR j q rest).vred[T.dtail T.act]! = true := by
    rw [vred_ext hV (hT.dtail_lt hactlt)]; exact hT.act_tail_red
  obtain ⟨Rs, hRs, hRs1⟩ := hI.rst_suffix
  have hqmem : q ∈ T.rst := by rw [hl]; exact List.mem_cons_self
  have hqlt := hT.rst_lt q hqmem
  obtain ⟨Rs0, hRs0⟩ : ∃ Rs0, Rs = q :: Rs0 := by
    cases Rs with
    | nil =>
      exfalso
      have hqs : q ∈ s.rst := by rw [hRs] at hqmem; simpa using hqmem
      have h1 := hcs q hqs
      have h2 : T.dcol q = s.dcol q := dcol_ext hE0 (hs.rst_lt q hqs)
      rw [h2, h1] at hq
      exact absurd hq (by decide)
    | cons a Rs0 =>
      refine ⟨Rs0, ?_⟩
      rw [hRs] at hl
      simp only [List.cons_append, List.cons.injEq] at hl
      rw [hl.1]
  subst hRs0
  have hqR : q ∈ q :: Rs0 := List.mem_cons_self
  have hrest : rest = Rs0 ++ s.rst := by
    rw [hRs] at hl
    simp only [List.cons_append, List.cons.injEq] at hl
    exact hl.2.symm
  refine CutInvT.extend hs hT hI hE hV hN ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨Rl, hRl, hRl1, hRl2⟩ := hI.lst_suffix
    refine ⟨Rl, hRl, hRl1, fun d hd => ?_⟩
    have hlt := hT.lst_lt d (by rw [hRl]; exact List.mem_append_left _ hd)
    rw [dtail_ext hE hlt, dhead_ext hE hlt]
    exact hRl2 d hd
  · exact ⟨Rs0, by show rest = _; exact hrest, fun d hd => hRs1 d (List.mem_cons_of_mem _ hd)⟩
  · show IsNewOrCut s ((T.popR j q rest).dtail (2 * T.edges.length))
    rw [n01]
    exact hu
  · intro e he hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    simp at hc'
  · rw [redV_of_first (T := T.popR j q rest) (tr := ⟨T.act, q, 2 * T.edges.length + 1, j⟩)
      (by show (T.popR j q rest).vred[(T.popR j q rest).dtail T.act]! = true
          rw [hdt]; exact hred)]
    show IsNewOrCut s ((T.popR j q rest).dtail T.act)
    rw [hdt]; exact hu
  · have h1 : (T.popR j q rest).dcol T.act = .green := by rw [dcol_ext hE hactlt]; exact hT.act_green
    have h2 : (T.popR j q rest).dcol q ≠ .green := by
      rw [dcol_ext hE hqlt, hq]; decide
    rw [ng_of_second (T := T.popR j q rest) (tr := ⟨T.act, q, 2 * T.edges.length + 1, j⟩) h1 h2]
    exact hRs1 q hqR
  · intro d hd
    simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (hRs1 _ hqR)
    · exact Or.inr (by omega)

/-- One step preserves the invariant (the six cases of `MullinTriangulation.step`). -/
theorem cutInvT_step (hs : WF s) (hT : WF T) (hI : CutInvT s T)
    (hcs : ∀ d ∈ s.lst, s.dcol d = .yellow) (hcs' : ∀ d ∈ s.rst, s.dcol d = .purple)
    (j : ℕ) (x : Step) : CutInvT s (T.step j x) := by
  cases x
  · exact cutInvT_pushL hs hT hI j (Or.inl rfl)
  · exact cutInvT_pushR hs hT hI j (Or.inl rfl)
  · simp only [MullinTriangulation.step]
    split
    · rename_i p rest hl
      split_ifs with hp
      · exact cutInvT_popL hs hT hI hcs j hl hp
      · exact cutInvT_pushL hs hT hI j (Or.inr rfl)
    · exact cutInvT_pushL hs hT hI j (Or.inr rfl)
  · simp only [MullinTriangulation.step]
    split
    · rename_i q rest hl
      split_ifs with hq
      · exact cutInvT_popR hs hT hI hcs' j hl hq
      · exact cutInvT_pushR hs hT hI j (Or.inr rfl)
    · exact cutInvT_pushR hs hT hI j (Or.inr rfl)

end Ops

/-- The invariant holds for every later stage of a critical stage. -/
theorem cutInvT_append (xs zs : List Step)
    (hc : ∀ d ∈ (MullinTriangulation.ofWalk xs).lst, (MullinTriangulation.ofWalk xs).dcol d = .yellow)
    (hc' : ∀ d ∈ (MullinTriangulation.ofWalk xs).rst, (MullinTriangulation.ofWalk xs).dcol d = .purple) :
    CutInvT (MullinTriangulation.ofWalk xs) (MullinTriangulation.ofWalk (xs ++ zs)) := by
  induction zs using List.reverseRecOn with
  | nil => simpa using (CutInvT.refl : CutInvT (MullinTriangulation.ofWalk xs) _)
  | append_singleton zs x ih =>
    rw [← List.append_assoc, ofWalk_append_singleton]
    exact cutInvT_step (ofWalk_wf xs) (ofWalk_wf _) ih hc hc' _ x

/-! ### The invariant `CutInv` (Appendix D) -/

/-- Strong invariant of the procedure after a critical stage `xs`, for the later stage `xs ++ zs`
(the induction is on `zs`).  (1) the left stack is `Rs ++ lst_s` with the new darts `Rs` having both
endpoints new-or-cut, similarly `rst` (with no endpoint clause: the endpoints of new `rst` darts are
blue vertices, old or new); (2) all red/yellow edges created after `xs` have both endpoints
new-or-cut; (3) the red vertex of every triangle born after `xs` is new-or-cut; (4) the active
edge's tail `u` is new-or-cut; (5) the half edge of an old triangle is paired in the later stage only
as in the old stage. -/
structure CutInv (xs zs : List Step) : Prop where
  lst_suffix : ∃ Rs, (MullinTriangulation.ofWalk (xs ++ zs)).lst = Rs ++ (MullinTriangulation.ofWalk xs).lst ∧
    (∀ d ∈ Rs, 2 * (MullinTriangulation.ofWalk xs).edges.length ≤ d) ∧
    ∀ d ∈ Rs, IsNewOrCut (MullinTriangulation.ofWalk xs) ((MullinTriangulation.ofWalk (xs ++ zs)).dtail d) ∧
      IsNewOrCut (MullinTriangulation.ofWalk xs) ((MullinTriangulation.ofWalk (xs ++ zs)).dhead d)
  rst_suffix : ∃ Rs, (MullinTriangulation.ofWalk (xs ++ zs)).rst = Rs ++ (MullinTriangulation.ofWalk xs).rst ∧
    ∀ d ∈ Rs, 2 * (MullinTriangulation.ofWalk xs).edges.length ≤ d
  edges_new : ∀ e ∈ (MullinTriangulation.ofWalk (xs ++ zs)).edges.drop (MullinTriangulation.ofWalk xs).edges.length,
    (e.col = .red ∨ e.col = .yellow) →
      IsNewOrCut (MullinTriangulation.ofWalk xs) e.tail ∧ IsNewOrCut (MullinTriangulation.ofWalk xs) e.head
  tris_new : ∀ t ∈ (MullinTriangulation.ofWalk (xs ++ zs)).tris.drop (MullinTriangulation.ofWalk xs).tris.length,
    IsNewOrCut (MullinTriangulation.ofWalk xs) ((MullinTriangulation.ofWalk (xs ++ zs)).redV t)
  active_new : IsNewOrCut (MullinTriangulation.ofWalk xs) (MullinTriangulation.ofWalk (xs ++ zs)).u
  /-- the old half edges: no unpaired blue/purple triangle of `xs` is paired later.  (`1 ≤ j`: the
  index `0` is not the birth of a triangle, and the clause is false for it, see the module docstring.) -/
  alp_old : ∀ j, 1 ≤ j → j ≤ xs.length → ∀ j', (MullinTriangulation.ofWalk (xs ++ zs)).alp (.inr j) = .inr j' →
    (MullinTriangulation.ofWalk xs).alp (.inr j) = .inr j'

/-- Appendix D: the invariant holds for every later stage of a critical stage `xs`. -/
theorem cutInv_append (xs zs : List Step)
    (hc : ∀ d ∈ (MullinTriangulation.ofWalk xs).lst, (MullinTriangulation.ofWalk xs).dcol d = .yellow)
    (hc' : ∀ d ∈ (MullinTriangulation.ofWalk xs).rst, (MullinTriangulation.ofWalk xs).dcol d = .purple) :
    CutInv xs zs := by
  have h := cutInvT_append xs zs hc hc'
  refine ⟨h.lst_suffix, h.rst_suffix, h.edges_new, h.tris_new, h.active_new, ?_⟩
  intro j hj1 hj j' hj'
  exact h.alp_old j hj1 (by rw [tris_length_ofWalk]; exact hj) j' hj'

end DirectedUST.Mullin
