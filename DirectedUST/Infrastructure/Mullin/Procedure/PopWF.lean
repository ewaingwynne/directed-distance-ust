module

public import DirectedUST.Infrastructure.Mullin.Procedure.PushWF

/-!
# `WF` is preserved by the pop steps; `step_wf` and `ofWalk_wf`

`popL_wf` (case `(-1,0)`(i)) and `popR_wf` (case `(0,-1)`(i)) of Definition 2.1
(`paper.txt:L792-860`), then the six-case `step_wf` and `ofWalk_wf`.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

theorem popL_wf {s : MullinTriangulation} (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1)
    {p : ℕ} {rest : List ℕ} (hlst : s.lst = p :: rest) (hp : s.dcol p = .red) :
    WF (s.popL j p rest) := by
  have hE := hs.edges_pos
  have hact := hs.act_eq
  have hp_lt : p < 2 * s.edges.length := hs.lst_lt p (by rw [hlst]; simp)
  have hp_ry := hs.ry_dart hp_lt (Or.inl hp)
  have e' : (s.popL j p rest).edges = s.edges ++ [⟨.green, s.dtail p, s.dhead s.act, j⟩] := rfl
  have v' : (s.popL j p rest).vred = s.vred := rfl
  have t' : (s.popL j p rest).tris = s.tris ++ [⟨p, s.act, 2 * s.edges.length + 1, j⟩] := rfl
  have a' : (s.popL j p rest).act = 2 * s.edges.length := rfl
  have l' : (s.popL j p rest).lst = rest := rfl
  have r' : (s.popL j p rest).rst = s.rst := rfl
  have hold_col : ∀ d, d < 2 * s.edges.length → (s.popL j p rest).dcol d = s.dcol d := fun d hd =>
    dcol_of_edges_append s _ _ e' (by omega)
  have hold_tail : ∀ d, d < 2 * s.edges.length → (s.popL j p rest).dtail d = s.dtail d :=
    fun d hd => dtail_of_edges_append s _ _ e' (by omega)
  have hold_head : ∀ d, d < 2 * s.edges.length → (s.popL j p rest).dhead d = s.dhead d :=
    fun d hd => dhead_of_edges_append s _ _ e' (by omega)
  obtain ⟨n00, n01, n02, n03, n04, n05⟩ := new_dart0 s (s.popL j p rest)
    ⟨.green, s.dtail p, s.dhead s.act, j⟩ [] e'
  simp only at n00 n01 n02 n03 n04 n05
  have hu_lt := hs.dtail_lt hs.act_lt
  have hv_lt := hs.dhead_lt hs.act_lt
  have hv_blue := hs.act_head_blue
  have hx_lt := hs.dtail_lt hp_lt
  have hrel : s.dhead p = s.dtail s.act := by
    have := hs.lchain
    rw [hlst, List.cons_append] at this
    exact (List.isChain_cons_cons.1 this).1
  obtain ⟨hna1, hnal, hnar⟩ := hs.act_nmem
  have hbd0 : s.bdry = ([1] ++ rest.reverse) ++ [p, s.act] ++ s.rst := by
    simp [MullinTriangulation.bdry, hlst]
  have hbd : (s.popL j p rest).bdry = ([1] ++ rest.reverse) ++ [2 * s.edges.length] ++ s.rst := by
    simp [MullinTriangulation.bdry, l', a', r']
  have hA_lt : ∀ y ∈ [1] ++ rest.reverse, y < 2 * s.edges.length := by
    intro y hy; simp at hy
    rcases hy with rfl | hy
    · omega
    · exact hs.lst_lt y (by rw [hlst]; simp [hy])
  have hflat_lt : ∀ a ∈ s.tris.flatMap TTri.darts, a < 2 * s.edges.length := by
    intro a ha
    rw [List.mem_flatMap] at ha
    obtain ⟨t, ht, hd⟩ := ha
    exact hs.tri_lt t ht a hd
  have hp_bd : p ∈ s.bdry := by simp [mem_bdry_iff, hlst]
  have hact_not : s.act ∉ s.tris.flatMap TTri.darts :=
    (hs.bdry_iff s.act hs.act_lt).1 (by simp [mem_bdry_iff])
  have hp_not : p ∉ s.tris.flatMap TTri.darts := (hs.bdry_iff p hp_lt).1 hp_bd
  constructor
  · rw [e', List.getElem?_append_left hE]; exact hs.edge0
  · intro e he
    rw [e'] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [v']
    rcases he with he | rfl
    · exact hs.edge_lt e he
    · simp only
      refine ⟨hx_lt, hv_lt, ?_⟩
      intro h
      have h1 := hp_ry.1
      rw [h, hv_blue] at h1
      simp at h1
  · intro e he hg
    rw [e'] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [v']
    rcases he with he | rfl
    · exact hs.edge_green e he hg
    · simp only
      exact ⟨hp_ry.1, hv_blue⟩
  · intro e he hg
    rw [e'] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [v']
    rcases he with he | rfl
    · exact hs.edge_ry e he hg
    · simp only at hg; rcases hg with hg | hg <;> exact absurd hg (by decide)
  · intro e he hg
    rw [e'] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [v']
    rcases he with he | rfl
    · exact hs.edge_bp e he hg
    · simp only at hg; rcases hg with hg | hg <;> exact absurd hg (by decide)
  · rw [a', e']; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · rw [a', n00]
  · rw [t', List.map_append, List.length_append, List.length_singleton, List.range'_concat,
      hs.tris_birth, hj]
    simp [add_comm]
  · intro t ht d hd
    rw [t', List.mem_append] at ht
    rw [e']
    simp only [List.length_append, List.length_cons, List.length_nil]
    rcases ht with ht | ht
    · have := hs.tri_lt t ht d hd; omega
    · simp only [List.mem_singleton] at ht
      subst ht
      simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false] at hd
      have := hs.act_lt
      omega
  · intro t ht
    rw [t', List.mem_append] at ht
    rcases ht with ht | ht
    · have hl := hs.tri_lt t ht
      have h1 := hl t.d1 (by simp [TTri.darts])
      have h2 := hl t.d2 (by simp [TTri.darts])
      have h3 := hl t.d3 (by simp [TTri.darts])
      rw [hold_head _ h1, hold_head _ h2, hold_head _ h3, hold_tail _ h1, hold_tail _ h2,
        hold_tail _ h3]
      exact hs.tri_close t ht
    · simp only [List.mem_singleton] at ht
      subst ht
      simp only
      rw [hold_head _ hp_lt, hold_head _ hs.act_lt, hold_tail _ hs.act_lt, hold_tail _ hp_lt,
        n04, n05]
      exact ⟨hrel, rfl, rfl⟩
  · intro t ht
    rw [t', List.mem_append] at ht
    rcases ht with ht | ht
    · have hl := hs.tri_lt t ht
      have : t.darts.filter (fun d => (s.popL j p rest).dcol d != .green) =
          t.darts.filter (fun d => s.dcol d != .green) :=
        List.filter_congr (fun d hd => by rw [hold_col d (hl d hd)])
      rw [this]; exact hs.tri_ng t ht
    · simp only [List.mem_singleton] at ht
      subst ht
      simp only [TTri.darts]
      have hrg : (EdgeColor.red != EdgeColor.green) = true := by decide
      simp [List.filter, hold_col _ hs.act_lt, hold_col _ hp_lt, hs.act_green, n03, hp, hrg]
  · rw [t', List.flatMap_append, List.nodup_append]
    refine ⟨hs.tri_nodup, ?_, ?_⟩
    · have := hs.act_lt
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, TTri.darts]
      have hpa : p ≠ s.act := fun h => hnal (by rw [← h, hlst]; simp)
      simp [hpa]; omega
    · intro a ha b hb hab
      subst hab
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, TTri.darts,
        List.mem_cons, List.not_mem_nil, or_false] at hb
      have := hflat_lt a ha
      rcases hb with rfl | rfl | rfl
      · exact hp_not ha
      · exact hact_not ha
      · omega
  · intro d hd
    rw [l'] at hd
    rw [e']; simp only [List.length_append, List.length_cons, List.length_nil]
    have := hs.lst_lt d (by rw [hlst]; simp [hd]); omega
  · intro d hd
    rw [r'] at hd
    rw [e']; simp only [List.length_append, List.length_cons, List.length_nil]
    have := hs.rst_lt d hd; omega
  · -- bdry_nodup
    rw [hbd]
    refine wf_nodup_replace (M := [p, s.act]) (by rw [← hbd0]; exact hs.bdry_nodup) (by simp) ?_
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    constructor
    · intro hA; have := hA_lt _ hA; omega
    · intro hB; have := hs.rst_lt _ hB; omega
  · -- bdry_vert_nodup
    have hold := hs.bdry_vert_nodup
    rw [hbd0, List.map_append, List.map_append] at hold
    rw [hbd, List.map_append, List.map_append,
      List.map_congr_left (fun x hx => hold_tail x (hA_lt x hx)),
      List.map_congr_left (fun x hx => hold_tail x (hs.rst_lt x hx))]
    simp only [List.map_cons, List.map_nil] at hold ⊢
    rw [n01]
    refine List.Nodup.sublist ?_ hold
    exact ((List.Sublist.refl _).append (List.Sublist.cons_cons _ (List.nil_sublist _))).append
      (List.Sublist.refl _)
  · -- lchain
    rw [a', l']
    obtain ⟨x0, L0, hL⟩ : ∃ x0 L0, rest ++ [1] = x0 :: L0 := by cases rest <;> simp
    have hold := hs.lchain
    rw [hlst, List.cons_append, hL] at hold
    have hlt : ∀ x ∈ x0 :: L0, x < 2 * s.edges.length := by
      rw [← hL]
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact hs.lst_lt x (by rw [hlst]; simp [hx])
      · simp at hx; omega
    have hrel2 := (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 hold).2).1
    rw [hL]
    refine wf_chain_drop hold ?_ (wf_congL hold_head hold_tail hlt)
    · show (s.popL j p rest).dhead x0 = (s.popL j p rest).dtail _
      rw [n01, hold_head _ (hlt x0 (by simp))]; exact hrel2
  · -- rchain
    rw [a', r']
    obtain ⟨x0, L0, hL⟩ : ∃ x0 L0, s.rst ++ [1] = x0 :: L0 := by cases s.rst <;> simp
    have hold := hs.rchain
    rw [hL] at hold
    have hlt := hs.rst_one_lt
    rw [hL] at hlt
    have hrel := (List.isChain_cons_cons.1 hold).1
    rw [hL]
    refine wf_chain_swap hold ?_ (wf_congR hold_head hold_tail hlt)
    · show (s.popL j p rest).dhead _ = (s.popL j p rest).dtail x0
      rw [n02, hold_tail _ (hlt x0 (by simp))]; exact hrel
  · -- lcol
    obtain ⟨c0, d0, h0⟩ := hs.lcol
    have hmap : rest.map (s.popL j p rest).dcol = rest.map s.dcol :=
      List.map_congr_left (fun x hx => hold_col x (hs.lst_lt x (by rw [hlst]; simp [hx])))
    rw [l', hmap]
    rw [hlst, List.map_cons, hp] at h0
    cases c0 with
    | zero =>
      cases d0 with
      | zero => simp at h0
      | succ d1 => simp [List.replicate_succ] at h0
    | succ c1 =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h0
      exact ⟨c1, d0, h0⟩
  · -- rcol
    have hmap : s.rst.map (s.popL j p rest).dcol = s.rst.map s.dcol :=
      List.map_congr_left (fun x hx => hold_col x (hs.rst_lt x hx))
    rw [r', hmap]; exact hs.rcol
  · -- bdry_iff
    intro d hd
    rw [e'] at hd
    simp only [List.length_append, List.length_cons, List.length_nil] at hd
    have hnl : ∀ d, 2 * s.edges.length ≤ d → d ∉ s.lst := fun d hd h => by
      have := hs.lst_lt d h; omega
    have hnr : ∀ d, 2 * s.edges.length ≤ d → d ∉ s.rst := fun d hd h => by
      have := hs.rst_lt d h; omega
    have hnf : ∀ d, 2 * s.edges.length ≤ d → d ∉ s.tris.flatMap TTri.darts := fun d hd h => by
      have := hflat_lt d h; omega
    have hpA : p ∉ [1] ++ rest.reverse ∧ p ∉ s.rst := wf_nodup_mid (A := [1] ++ rest.reverse)
      (M := [p, s.act]) (B := s.rst) (by rw [← hbd0]; exact hs.bdry_nodup) p (by simp)
    have hpa : p ≠ s.act := fun h => hnal (by rw [← h, hlst]; simp)
    have hp1 : p ≠ 1 := fun h => hpA.1 (by simp [h])
    have hpr : p ∉ rest := fun h => hpA.1 (by simp [h])
    have hal := hs.act_lt
    rw [t', mem_bdry_iff, l', a', r', List.flatMap_append]
    simp only [List.mem_cons, List.mem_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, TTri.darts, List.not_mem_nil, or_false, not_or]
    by_cases hlt : d < 2 * s.edges.length
    · have old := hs.bdry_iff d hlt
      rw [mem_bdry_iff, hlst] at old
      by_cases hdp : d = p
      · have hp2 : p ≠ 2 * s.edges.length := by omega
        simp [hdp, hp1, hpr, hpA.2, hpa, hp2]
      · by_cases hda : d = s.act
        · have ha2 : s.act ≠ 2 * s.edges.length := by omega
          have hpl : s.act ∉ rest := fun h => hnal (by rw [hlst]; simp [h])
          simp [hda, hact_not, hnar, hna1, ha2, hpl, hpa.symm]
        · have h1 : d ≠ 2 * s.edges.length := by omega
          have h2 : d ≠ 2 * s.edges.length + 1 := by omega
          simp only [h1, h2, hda, hdp, false_or, or_false, not_false_eq_true, and_true]
          rw [← not_iff_not] at old ⊢
          simp only [List.mem_cons, not_not, hdp, hda] at old
          simp [hdp, hda] at old ⊢
          tauto
    · have hge : 2 * s.edges.length ≤ d := by omega
      have hd1 : d ≠ 1 := by have := hs.edges_pos; omega
      have hda : d ≠ s.act := by omega
      have hdp : d ≠ p := by omega
      have h1 := hnl d hge
      have h2 := hnr d hge
      have h3 : ∀ x ∈ s.tris, d ∉ x.darts := fun x hx h => hnf d hge
        (List.mem_flatMap.2 ⟨x, hx, h⟩)
      have h5 : d ∉ rest := fun h => h1 (by rw [hlst]; simp [h])
      have h6 : s.edges ≠ [] := by have := hs.edges_pos; intro h; simp [h] at this
      rcases (by omega : d = 2 * s.edges.length ∨ d = 2 * s.edges.length + 1) with rfl | rfl <;>
        simp [hd1, hda, hdp, h1, h2, h3, h5, h6] <;> exact h3

theorem popR_wf {s : MullinTriangulation} (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1)
    {q : ℕ} {rest : List ℕ} (hrst : s.rst = q :: rest) (hq : s.dcol q = .blue) :
    WF (s.popR j q rest) := by
  have hE := hs.edges_pos
  have hact := hs.act_eq
  have hq_lt : q < 2 * s.edges.length := hs.rst_lt q (by rw [hrst]; simp)
  have hq_bp := hs.bp_dart hq_lt (Or.inl hq)
  have e' : (s.popR j q rest).edges = s.edges ++ [⟨.green, s.dtail s.act, s.dhead q, j⟩] := rfl
  have v' : (s.popR j q rest).vred = s.vred := rfl
  have t' : (s.popR j q rest).tris = s.tris ++ [⟨s.act, q, 2 * s.edges.length + 1, j⟩] := rfl
  have a' : (s.popR j q rest).act = 2 * s.edges.length := rfl
  have l' : (s.popR j q rest).lst = s.lst := rfl
  have r' : (s.popR j q rest).rst = rest := rfl
  have hold_col : ∀ d, d < 2 * s.edges.length → (s.popR j q rest).dcol d = s.dcol d := fun d hd =>
    dcol_of_edges_append s _ _ e' (by omega)
  have hold_tail : ∀ d, d < 2 * s.edges.length → (s.popR j q rest).dtail d = s.dtail d :=
    fun d hd => dtail_of_edges_append s _ _ e' (by omega)
  have hold_head : ∀ d, d < 2 * s.edges.length → (s.popR j q rest).dhead d = s.dhead d :=
    fun d hd => dhead_of_edges_append s _ _ e' (by omega)
  obtain ⟨n00, n01, n02, n03, n04, n05⟩ := new_dart0 s (s.popR j q rest)
    ⟨.green, s.dtail s.act, s.dhead q, j⟩ [] e'
  simp only at n00 n01 n02 n03 n04 n05
  have hu_lt := hs.dtail_lt hs.act_lt
  have hu_red := hs.act_tail_red
  have hy_lt := hs.dhead_lt hq_lt
  have hrel : s.dhead s.act = s.dtail q := by
    have := hs.rchain
    rw [hrst, List.cons_append] at this
    exact (List.isChain_cons_cons.1 this).1
  obtain ⟨hna1, hnal, hnar⟩ := hs.act_nmem
  have hbd0 : s.bdry = ([1] ++ s.lst.reverse) ++ [s.act, q] ++ rest := by
    simp [MullinTriangulation.bdry, hrst]
  have hbd : (s.popR j q rest).bdry = ([1] ++ s.lst.reverse) ++ [2 * s.edges.length] ++ rest := by
    simp [MullinTriangulation.bdry, l', a', r']
  have hA_lt : ∀ y ∈ [1] ++ s.lst.reverse, y < 2 * s.edges.length := by
    intro y hy; simp at hy
    rcases hy with rfl | hy
    · omega
    · exact hs.lst_lt y hy
  have hB_lt : ∀ y ∈ rest, y < 2 * s.edges.length := fun y hy =>
    hs.rst_lt y (by rw [hrst]; simp [hy])
  have hflat_lt : ∀ a ∈ s.tris.flatMap TTri.darts, a < 2 * s.edges.length := by
    intro a ha
    rw [List.mem_flatMap] at ha
    obtain ⟨t, ht, hd⟩ := ha
    exact hs.tri_lt t ht a hd
  have hq_bd : q ∈ s.bdry := by simp [mem_bdry_iff, hrst]
  have hact_not : s.act ∉ s.tris.flatMap TTri.darts :=
    (hs.bdry_iff s.act hs.act_lt).1 (by simp [mem_bdry_iff])
  have hq_not : q ∉ s.tris.flatMap TTri.darts := (hs.bdry_iff q hq_lt).1 hq_bd
  constructor
  · rw [e', List.getElem?_append_left hE]; exact hs.edge0
  · intro e he
    rw [e'] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [v']
    rcases he with he | rfl
    · exact hs.edge_lt e he
    · simp only
      refine ⟨hu_lt, hy_lt, ?_⟩
      intro h
      rw [h] at hu_red
      rw [hu_red] at hq_bp
      simp at hq_bp
  · intro e he hg
    rw [e'] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [v']
    rcases he with he | rfl
    · exact hs.edge_green e he hg
    · simp only
      exact ⟨hu_red, hq_bp.2⟩
  · intro e he hg
    rw [e'] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [v']
    rcases he with he | rfl
    · exact hs.edge_ry e he hg
    · simp only at hg; rcases hg with hg | hg <;> exact absurd hg (by decide)
  · intro e he hg
    rw [e'] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [v']
    rcases he with he | rfl
    · exact hs.edge_bp e he hg
    · simp only at hg; rcases hg with hg | hg <;> exact absurd hg (by decide)
  · rw [a', e']; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · rw [a', n00]
  · rw [t', List.map_append, List.length_append, List.length_singleton, List.range'_concat,
      hs.tris_birth, hj]
    simp [add_comm]
  · intro t ht d hd
    rw [t', List.mem_append] at ht
    rw [e']
    simp only [List.length_append, List.length_cons, List.length_nil]
    rcases ht with ht | ht
    · have := hs.tri_lt t ht d hd; omega
    · simp only [List.mem_singleton] at ht
      subst ht
      simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false] at hd
      have := hs.act_lt
      omega
  · intro t ht
    rw [t', List.mem_append] at ht
    rcases ht with ht | ht
    · have hl := hs.tri_lt t ht
      have h1 := hl t.d1 (by simp [TTri.darts])
      have h2 := hl t.d2 (by simp [TTri.darts])
      have h3 := hl t.d3 (by simp [TTri.darts])
      rw [hold_head _ h1, hold_head _ h2, hold_head _ h3, hold_tail _ h1, hold_tail _ h2,
        hold_tail _ h3]
      exact hs.tri_close t ht
    · simp only [List.mem_singleton] at ht
      subst ht
      simp only
      rw [hold_head _ hs.act_lt, hold_head _ hq_lt, hold_tail _ hs.act_lt, hold_tail _ hq_lt,
        n04, n05]
      exact ⟨hrel, rfl, rfl⟩
  · intro t ht
    rw [t', List.mem_append] at ht
    rcases ht with ht | ht
    · have hl := hs.tri_lt t ht
      have : t.darts.filter (fun d => (s.popR j q rest).dcol d != .green) =
          t.darts.filter (fun d => s.dcol d != .green) :=
        List.filter_congr (fun d hd => by rw [hold_col d (hl d hd)])
      rw [this]; exact hs.tri_ng t ht
    · simp only [List.mem_singleton] at ht
      subst ht
      simp only [TTri.darts]
      have hrg : (EdgeColor.blue != EdgeColor.green) = true := by decide
      simp [List.filter, hold_col _ hs.act_lt, hold_col _ hq_lt, hs.act_green, n03, hq, hrg]
  · rw [t', List.flatMap_append, List.nodup_append]
    refine ⟨hs.tri_nodup, ?_, ?_⟩
    · have := hs.act_lt
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, TTri.darts]
      have hqa : s.act ≠ q := fun h => hnar (by rw [h, hrst]; simp)
      simp [hqa]; omega
    · intro a ha b hb hab
      subst hab
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, TTri.darts,
        List.mem_cons, List.not_mem_nil, or_false] at hb
      have := hflat_lt a ha
      rcases hb with rfl | rfl | rfl
      · exact hact_not ha
      · exact hq_not ha
      · omega
  · intro d hd
    rw [l'] at hd
    rw [e']; simp only [List.length_append, List.length_cons, List.length_nil]
    have := hs.lst_lt d hd; omega
  · intro d hd
    rw [r'] at hd
    rw [e']; simp only [List.length_append, List.length_cons, List.length_nil]
    have := hB_lt d hd; omega
  · -- bdry_nodup
    rw [hbd]
    refine wf_nodup_replace (M := [s.act, q]) (by rw [← hbd0]; exact hs.bdry_nodup) (by simp) ?_
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    constructor
    · intro hA; have := hA_lt _ hA; omega
    · intro hB; have := hB_lt _ hB; omega
  · -- bdry_vert_nodup
    have hold := hs.bdry_vert_nodup
    rw [hbd0, List.map_append, List.map_append] at hold
    rw [hbd, List.map_append, List.map_append,
      List.map_congr_left (fun x hx => hold_tail x (hA_lt x hx)),
      List.map_congr_left (fun x hx => hold_tail x (hB_lt x hx))]
    simp only [List.map_cons, List.map_nil] at hold ⊢
    rw [n01]
    refine List.Nodup.sublist ?_ hold
    exact ((List.Sublist.refl _).append (List.Sublist.cons_cons _ (List.nil_sublist _))).append
      (List.Sublist.refl _)
  · -- lchain
    rw [a', l']
    obtain ⟨x0, L0, hL⟩ : ∃ x0 L0, s.lst ++ [1] = x0 :: L0 := by cases s.lst <;> simp
    have hold := hs.lchain
    rw [hL] at hold
    have hlt := hs.lst_one_lt
    rw [hL] at hlt
    have hrel := (List.isChain_cons_cons.1 hold).1
    rw [hL]
    refine wf_chain_swap hold ?_ (wf_congL hold_head hold_tail hlt)
    · show (s.popR j q rest).dhead x0 = (s.popR j q rest).dtail _
      rw [n01, hold_head _ (hlt x0 (by simp))]; exact hrel
  · -- rchain
    rw [a', r']
    obtain ⟨x0, L0, hL⟩ : ∃ x0 L0, rest ++ [1] = x0 :: L0 := by cases rest <;> simp
    have hold := hs.rchain
    rw [hrst, List.cons_append, hL] at hold
    have hlt : ∀ x ∈ x0 :: L0, x < 2 * s.edges.length := by
      rw [← hL]
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact hB_lt x hx
      · simp at hx; omega
    have hrel2 := (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 hold).2).1
    rw [hL]
    refine wf_chain_drop hold ?_ (wf_congR hold_head hold_tail hlt)
    · show (s.popR j q rest).dhead _ = (s.popR j q rest).dtail x0
      rw [n02, hold_tail _ (hlt x0 (by simp))]; exact hrel2
  · -- lcol
    have hmap : s.lst.map (s.popR j q rest).dcol = s.lst.map s.dcol :=
      List.map_congr_left (fun x hx => hold_col x (hs.lst_lt x hx))
    rw [l', hmap]; exact hs.lcol
  · -- rcol
    obtain ⟨c0, d0, h0⟩ := hs.rcol
    have hmap : rest.map (s.popR j q rest).dcol = rest.map s.dcol :=
      List.map_congr_left (fun x hx => hold_col x (hB_lt x hx))
    rw [r', hmap]
    rw [hrst, List.map_cons, hq] at h0
    cases c0 with
    | zero =>
      cases d0 with
      | zero => simp at h0
      | succ d1 => simp [List.replicate_succ] at h0
    | succ c1 =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h0
      exact ⟨c1, d0, h0⟩
  · -- bdry_iff
    intro d hd
    rw [e'] at hd
    simp only [List.length_append, List.length_cons, List.length_nil] at hd
    have hnl : ∀ d, 2 * s.edges.length ≤ d → d ∉ s.lst := fun d hd h => by
      have := hs.lst_lt d h; omega
    have hnr : ∀ d, 2 * s.edges.length ≤ d → d ∉ rest := fun d hd h => by
      have := hB_lt d h; omega
    have hnf : ∀ d, 2 * s.edges.length ≤ d → d ∉ s.tris.flatMap TTri.darts := fun d hd h => by
      have := hflat_lt d h; omega
    have hqA : q ∉ [1] ++ s.lst.reverse ∧ q ∉ rest := wf_nodup_mid (A := [1] ++ s.lst.reverse)
      (M := [s.act, q]) (B := rest) (by rw [← hbd0]; exact hs.bdry_nodup) q (by simp)
    have hqa : q ≠ s.act := fun h => hnar (by rw [← h, hrst]; simp)
    have hq1 : q ≠ 1 := fun h => hqA.1 (by simp [h])
    have hql : q ∉ s.lst := fun h => hqA.1 (by simp [h])
    have hal := hs.act_lt
    rw [t', mem_bdry_iff, l', a', r', List.flatMap_append]
    simp only [List.mem_cons, List.mem_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, TTri.darts, List.not_mem_nil, or_false, not_or]
    by_cases hlt : d < 2 * s.edges.length
    · have old := hs.bdry_iff d hlt
      rw [mem_bdry_iff, hrst] at old
      by_cases hdq : d = q
      · have hq2 : q ≠ 2 * s.edges.length := by omega
        simp [hdq, hq1, hql, hqA.2, hqa, hq2]
      · by_cases hda : d = s.act
        · have ha2 : s.act ≠ 2 * s.edges.length := by omega
          have hpl : s.act ∉ rest := fun h => hnar (by rw [hrst]; simp [h])
          simp [hda, hact_not, hnal, hna1, ha2, hpl, hqa.symm]
        · have h1 : d ≠ 2 * s.edges.length := by omega
          have h2 : d ≠ 2 * s.edges.length + 1 := by omega
          simp only [h1, h2, hda, hdq, false_or, not_false_eq_true, and_true]
          rw [← not_iff_not] at old ⊢
          simp only [List.mem_cons, not_not, hdq, hda] at old
          simp [hdq, hda] at old ⊢
          tauto
    · have hge : 2 * s.edges.length ≤ d := by omega
      have hd1 : d ≠ 1 := by have := hs.edges_pos; omega
      have hda : d ≠ s.act := by omega
      have hdq : d ≠ q := by omega
      have h1 := hnl d hge
      have h2 := hnr d hge
      have h3 : ∀ x ∈ s.tris, d ∉ x.darts := fun x hx h => hnf d hge
        (List.mem_flatMap.2 ⟨x, hx, h⟩)
      have h6 : s.edges ≠ [] := by have := hs.edges_pos; intro h; simp [h] at this
      rcases (by omega : d = 2 * s.edges.length ∨ d = 2 * s.edges.length + 1) with rfl | rfl <;>
        simp [hd1, hda, hdq, h1, h2, h3, h6] <;> exact h3


/-! ### The step and the walk -/

theorem tris_length_step (s : MullinTriangulation) (j : ℕ) (x : Step) :
    (s.step j x).tris.length = s.tris.length + 1 := by
  cases x
  · simp [MullinTriangulation.step, MullinTriangulation.pushL]
  · simp [MullinTriangulation.step, MullinTriangulation.pushR]
  · simp only [MullinTriangulation.step]
    split
    · split_ifs <;> simp [MullinTriangulation.popL, MullinTriangulation.pushL]
    · simp [MullinTriangulation.pushL]
  · simp only [MullinTriangulation.step]
    split
    · split_ifs <;> simp [MullinTriangulation.popR, MullinTriangulation.pushR]
    · simp [MullinTriangulation.pushR]

/-- One step of the Mullin procedure preserves the well-formedness invariant. -/
theorem step_wf {s : MullinTriangulation} (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1)
    (x : Step) : WF (s.step j x) := by
  cases x
  · exact pushL_wf hs hj (Or.inl rfl)
  · exact pushR_wf hs hj (Or.inl rfl)
  · simp only [MullinTriangulation.step]
    split
    · rename_i p rest hl
      split_ifs with hp
      · exact popL_wf hs hj hl hp
      · refine pushL_wf hs hj (Or.inr ⟨rfl, ?_⟩)
        intro p' hp'
        rw [hl] at hp'
        simp at hp'
        subst hp'
        exact hp
    · rename_i hl
      refine pushL_wf hs hj (Or.inr ⟨rfl, ?_⟩)
      intro p' hp'
      rw [hl] at hp'
      simp at hp'
  · simp only [MullinTriangulation.step]
    split
    · rename_i q rest hl
      split_ifs with hq
      · exact popR_wf hs hj hl hq
      · refine pushR_wf hs hj (Or.inr ⟨rfl, ?_⟩)
        intro q' hq'
        rw [hl] at hq'
        simp at hq'
        subst hq'
        exact hq
    · rename_i hl
      refine pushR_wf hs hj (Or.inr ⟨rfl, ?_⟩)
      intro q' hq'
      rw [hl] at hq'
      simp at hq'

theorem ofWalk_foldl_snd (xs : List Step) (t : MullinTriangulation) (k : ℕ) :
    (xs.foldl (fun (p : MullinTriangulation × ℕ) x => (p.1.step (p.2 + 1) x, p.2 + 1))
      (t, k)).2 = k + xs.length := by
  induction xs generalizing t k with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih]; simp; omega

theorem ofWalk_nil : MullinTriangulation.ofWalk [] = MullinTriangulation.init := rfl

theorem ofWalk_append_singleton (xs : List Step) (x : Step) :
    MullinTriangulation.ofWalk (xs ++ [x]) =
      (MullinTriangulation.ofWalk xs).step (xs.length + 1) x := by
  unfold MullinTriangulation.ofWalk
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  have := ofWalk_foldl_snd xs MullinTriangulation.init 0
  rw [this]
  simp

theorem tris_length_ofWalk (xs : List Step) :
    (MullinTriangulation.ofWalk xs).tris.length = xs.length := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [ofWalk_append_singleton, tris_length_step, ih]; simp

/-- The Mullin triangulation of any walk is well formed. -/
theorem ofWalk_wf (xs : List Step) : WF (MullinTriangulation.ofWalk xs) := by
  induction xs using List.reverseRecOn with
  | nil => exact init_wf
  | append_singleton xs x ih =>
    rw [ofWalk_append_singleton]
    exact step_wf ih (by rw [tris_length_ofWalk]) x

end DirectedUST.Mullin
