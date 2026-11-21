module

public import DirectedUST.Infrastructure.Mullin.Procedure.WF

/-!
# `WF` is preserved by the push steps

`pushL_wf` (cases `(1,0)`, `(-1,0)`(ii)) and `pushR_wf` (cases `(0,1)`, `(0,-1)`(ii)) of
Definition 2.1 (`paper.txt:L792-860`).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

theorem pushL_wf {s : MullinTriangulation} (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1)
    {c : EdgeColor} (hc : c = .red ∨ (c = .yellow ∧ ∀ p ∈ s.lst.head?, s.dcol p ≠ .red)) :
    WF (s.pushL j c) := by
  have hE := hs.edges_pos
  have hact := hs.act_eq
  have hc' : c = .red ∨ c = .yellow := by rcases hc with h | ⟨h, _⟩ <;> simp [h]
  have hcg : c ≠ .green := by rcases hc' with rfl | rfl <;> decide
  have e' : (s.pushL j c).edges = s.edges ++ [⟨c, s.dtail s.act, s.vred.length, j⟩,
      ⟨.green, s.vred.length, s.dhead s.act, j⟩] := rfl
  have v' : (s.pushL j c).vred = s.vred ++ [true] := rfl
  have t' : (s.pushL j c).tris = s.tris ++ [⟨s.act, 2 * (s.edges.length + 1) + 1,
      2 * s.edges.length + 1, j⟩] := rfl
  have a' : (s.pushL j c).act = 2 * (s.edges.length + 1) := rfl
  have l' : (s.pushL j c).lst = (2 * s.edges.length) :: s.lst := rfl
  have r' : (s.pushL j c).rst = s.rst := rfl
  have hold_col : ∀ d, d < 2 * s.edges.length → (s.pushL j c).dcol d = s.dcol d := fun d hd =>
    dcol_of_edges_append s _ _ e' (by omega)
  have hold_tail : ∀ d, d < 2 * s.edges.length → (s.pushL j c).dtail d = s.dtail d := fun d hd =>
    dtail_of_edges_append s _ _ e' (by omega)
  have hold_head : ∀ d, d < 2 * s.edges.length → (s.pushL j c).dhead d = s.dhead d := fun d hd =>
    dhead_of_edges_append s _ _ e' (by omega)
  obtain ⟨n00, n01, n02, n03, n04, n05⟩ := new_dart0 s (s.pushL j c)
    ⟨c, s.dtail s.act, s.vred.length, j⟩ [⟨.green, s.vred.length, s.dhead s.act, j⟩] e'
  obtain ⟨n10, n11, n12, n13, n14, n15⟩ := new_dart1 s (s.pushL j c)
    ⟨c, s.dtail s.act, s.vred.length, j⟩ ⟨.green, s.vred.length, s.dhead s.act, j⟩ [] e'
  simp only at n00 n01 n02 n03 n04 n05 n10 n11 n12 n13 n14 n15
  have e3 : 2 * (s.edges.length + 1) + 1 = 2 * s.edges.length + 3 := by omega
  have e2 : 2 * (s.edges.length + 1) = 2 * s.edges.length + 2 := by omega
  have hvred_old : ∀ x, x < s.vred.length → (s.vred ++ [true])[x]! = s.vred[x]! :=
    fun x hx => wf_getElem!_append_left _ _ hx
  have hvnew : (s.vred ++ [true])[s.vred.length]! = true := by simp
  have hu_lt := hs.dtail_lt hs.act_lt
  have hv_lt := hs.dhead_lt hs.act_lt
  have hu_red := hs.act_tail_red
  have hv_blue := hs.act_head_blue
  constructor
  · rw [e', List.getElem?_append_left hE]; exact hs.edge0
  · intro e he
    rw [e'] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [v']
    simp only [List.length_append, List.length_singleton]
    rcases he with he | rfl | rfl
    · have := hs.edge_lt e he; omega
    · simp only; omega
    · simp only; omega
  · intro e he hg
    rw [e'] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [v']
    rcases he with he | rfl | rfl
    · have := hs.edge_lt e he
      rw [hvred_old _ this.1, hvred_old _ this.2.1]
      exact hs.edge_green e he hg
    · exact absurd hg hcg
    · simp only
      rw [hvnew, hvred_old _ hv_lt]; exact ⟨rfl, hv_blue⟩
  · intro e he hg
    rw [e'] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [v']
    rcases he with he | rfl | rfl
    · have := hs.edge_lt e he
      rw [hvred_old _ this.1, hvred_old _ this.2.1]
      exact hs.edge_ry e he hg
    · simp only
      rw [hvnew, hvred_old _ hu_lt]; exact ⟨hu_red, rfl⟩
    · simp only at hg; rcases hg with hg | hg <;> exact absurd hg (by decide)
  · intro e he hg
    rw [e'] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [v']
    rcases he with he | rfl | rfl
    · have := hs.edge_lt e he
      rw [hvred_old _ this.1, hvred_old _ this.2.1]
      exact hs.edge_bp e he hg
    · simp only at hg; rcases hg with hg | hg <;> rcases hc' with hc | hc <;> rw [hc] at hg <;>
        exact absurd hg (by decide)
    · simp only at hg; rcases hg with hg | hg <;> exact absurd hg (by decide)
  · rw [a', e']; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · rw [a', e2, n10]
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
      rw [e3, hold_head _ hs.act_lt, hold_tail _ hs.act_lt, n14, n15, n04, n05]
      exact ⟨rfl, rfl, rfl⟩
  · intro t ht
    rw [t', List.mem_append] at ht
    rcases ht with ht | ht
    · have hl := hs.tri_lt t ht
      have : t.darts.filter (fun d => (s.pushL j c).dcol d != .green) =
          t.darts.filter (fun d => s.dcol d != .green) :=
        List.filter_congr (fun d hd => by rw [hold_col d (hl d hd)])
      rw [this]; exact hs.tri_ng t ht
    · simp only [List.mem_singleton] at ht
      subst ht
      simp only [TTri.darts]
      rw [e3]
      have hcg' : (c != EdgeColor.green) = true := bne_iff_ne.2 hcg
      simp [List.filter, hold_col _ hs.act_lt, hs.act_green, n13, n03, hcg']
  · have hflat_lt : ∀ a ∈ s.tris.flatMap TTri.darts, a < 2 * s.edges.length := by
      intro a ha
      rw [List.mem_flatMap] at ha
      obtain ⟨t, ht, hd⟩ := ha
      exact hs.tri_lt t ht a hd
    have hact_not : s.act ∉ s.tris.flatMap TTri.darts :=
      (hs.bdry_iff s.act hs.act_lt).1 (by simp [mem_bdry_iff])
    rw [t', List.flatMap_append, List.nodup_append]
    refine ⟨hs.tri_nodup, ?_, ?_⟩
    · have := hs.act_lt
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, TTri.darts]
      simp [e3]; omega
    · intro a ha b hb hab
      subst hab
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, TTri.darts,
        List.mem_cons, List.not_mem_nil, or_false] at hb
      have := hflat_lt a ha
      rcases hb with rfl | rfl | rfl
      · exact hact_not ha
      · omega
      · omega
  · intro d hd
    rw [l'] at hd
    rw [e']; simp only [List.length_append, List.length_cons, List.length_nil]
    rcases List.mem_cons.1 hd with rfl | hd
    · omega
    · have := hs.lst_lt d hd; omega
  · intro d hd
    rw [r'] at hd
    rw [e']; simp only [List.length_append, List.length_cons, List.length_nil]
    have := hs.rst_lt d hd; omega
  · -- bdry_nodup
    have hb : (s.pushL j c).bdry = ([1] ++ s.lst.reverse) ++ [2 * s.edges.length,
        2 * s.edges.length + 2] ++ s.rst := by
      simp [MullinTriangulation.bdry, l', a', r', e2]
    have hb0 : s.bdry = ([1] ++ s.lst.reverse) ++ [s.act] ++ s.rst := rfl
    rw [hb]
    refine wf_nodup_replace (M := [s.act]) (by rw [← hb0]; exact hs.bdry_nodup) ?_ ?_
    · simp
    · intro x hx
      have h1 : ∀ y ∈ [1] ++ s.lst.reverse, y < 2 * s.edges.length := by
        intro y hy; simp at hy
        rcases hy with rfl | hy
        · omega
        · exact hs.lst_lt y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      constructor
      · intro hA; have := h1 x hA; omega
      · intro hB; have := hs.rst_lt x hB; omega
  · -- bdry_vert_nodup
    have hb : (s.pushL j c).bdry = ([1] ++ s.lst.reverse) ++ [2 * s.edges.length,
        2 * s.edges.length + 2] ++ s.rst := by
      simp [MullinTriangulation.bdry, l', a', r', e2]
    have hb0 : s.bdry = ([1] ++ s.lst.reverse) ++ [s.act] ++ s.rst := rfl
    have h1 : ∀ y ∈ [1] ++ s.lst.reverse, y < 2 * s.edges.length := by
      intro y hy; simp at hy
      rcases hy with rfl | hy
      · omega
      · exact hs.lst_lt y hy
    have hold := hs.bdry_vert_nodup
    rw [hb0, List.map_append, List.map_append] at hold
    rw [hb, List.map_append, List.map_append,
      List.map_congr_left (fun x hx => hold_tail x (h1 x hx)),
      List.map_congr_left (fun x hx => hold_tail x (hs.rst_lt x hx))]
    simp only [List.map_cons, List.map_nil] at hold ⊢
    rw [n01, n11]
    refine wf_nodup_replace (M := [s.dtail s.act]) hold ?_ ?_
    · simp
      exact (ne_of_lt hu_lt)
    · have hmid := wf_nodup_mid hold
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hmid _ (by simp)
      · constructor
        · intro hA
          rw [List.mem_map] at hA
          obtain ⟨y, hy, hyx⟩ := hA
          have := hs.dtail_lt (h1 y hy); omega
        · intro hB
          rw [List.mem_map] at hB
          obtain ⟨y, hy, hyx⟩ := hB
          have := hs.dtail_lt (hs.rst_lt y hy); omega
  · -- lchain
    rw [a', l']
    obtain ⟨x0, L0, hL⟩ : ∃ x0 L0, s.lst ++ [1] = x0 :: L0 := by cases s.lst <;> simp
    have hold := hs.lchain
    rw [hL] at hold
    have hlt := hs.lst_one_lt
    rw [hL] at hlt
    have hrel := (List.isChain_cons_cons.1 hold).1
    rw [List.cons_append, hL]
    refine wf_chain_insert hold ?_ ?_ (wf_congL hold_head hold_tail hlt)
    · show (s.pushL j c).dhead _ = (s.pushL j c).dtail _
      rw [e2, n02, n11]
    · show (s.pushL j c).dhead x0 = (s.pushL j c).dtail _
      rw [hold_head _ (hlt x0 (by simp)), n01, hrel]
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
    · show (s.pushL j c).dhead _ = (s.pushL j c).dtail _
      rw [e2, n12, hold_tail _ (hlt x0 (by simp))]; exact hrel
  · -- lcol
    obtain ⟨c0, d0, h0⟩ := hs.lcol
    have hmap : s.lst.map (s.pushL j c).dcol = s.lst.map s.dcol :=
      List.map_congr_left (fun x hx => hold_col x (hs.lst_lt x hx))
    rw [l', List.map_cons, hmap, n00, h0]
    rcases hc with rfl | ⟨rfl, hnr⟩
    · exact ⟨c0 + 1, d0, by simp [List.replicate_succ]⟩
    · have : c0 = 0 := by
        by_contra hne
        obtain ⟨c1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
        cases hl : s.lst with
        | nil => simp [hl] at h0
        | cons p l =>
          simp only [hl, List.map_cons, List.replicate_succ, List.cons_append,
            List.cons.injEq] at h0
          exact hnr p (by rw [hl]; rfl) h0.1
      subst this
      exact ⟨0, d0 + 1, by simp [List.replicate_succ]⟩
  · -- rcol
    obtain ⟨c0, d0, h0⟩ := hs.rcol
    have hmap : s.rst.map (s.pushL j c).dcol = s.rst.map s.dcol :=
      List.map_congr_left (fun x hx => hold_col x (hs.rst_lt x hx))
    rw [r', hmap]; exact ⟨c0, d0, h0⟩
  · -- bdry_iff
    intro d hd
    rw [e'] at hd
    simp only [List.length_append, List.length_cons, List.length_nil] at hd
    have hnl : ∀ d, 2 * s.edges.length ≤ d → d ∉ s.lst := fun d hd h => by
      have := hs.lst_lt d h; omega
    have hnr : ∀ d, 2 * s.edges.length ≤ d → d ∉ s.rst := fun d hd h => by
      have := hs.rst_lt d h; omega
    have hnf : ∀ d, 2 * s.edges.length ≤ d → d ∉ s.tris.flatMap TTri.darts := fun d hd h => by
      rw [List.mem_flatMap] at h
      obtain ⟨t, ht, h⟩ := h
      have := hs.tri_lt t ht d h; omega
    have hact_not : s.act ∉ s.tris.flatMap TTri.darts :=
      (hs.bdry_iff s.act hs.act_lt).1 (by simp [mem_bdry_iff])
    obtain ⟨hna1, hnal, hnar⟩ := hs.act_nmem
    have hal := hs.act_lt
    rw [t', mem_bdry_iff, l', a', r', List.flatMap_append, e3, e2]
    simp only [List.mem_cons, List.mem_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, TTri.darts, List.not_mem_nil, or_false, not_or]
    by_cases hlt : d < 2 * s.edges.length
    · have old := hs.bdry_iff d hlt
      rw [mem_bdry_iff] at old
      by_cases hda : d = s.act
      · subst hda
        simp only [hna1, hnal, hnar, hact_not, true_or, or_true, not_true_eq_false]
        simp [hact_not]
        omega
      · have h1 : d ≠ 2 * s.edges.length := by omega
        have h2 : d ≠ 2 * s.edges.length + 1 := by omega
        have h3 : d ≠ 2 * s.edges.length + 2 := by omega
        have h4 : d ≠ 2 * s.edges.length + 3 := by omega
        simp only [h1, h2, h3, h4, hda, false_or, or_false, not_false_eq_true, and_true]
        rw [← old]
        simp [hda]
    · have hge : 2 * s.edges.length ≤ d := by omega
      have hd1 : d ≠ 1 := by have := hs.edges_pos; omega
      have hda : d ≠ s.act := by have := hs.act_lt; omega
      have h1 := hnl d hge
      have h2 := hnr d hge
      have h3 : ∀ x ∈ s.tris, d ∉ x.darts := fun x hx h => hnf d hge
        (List.mem_flatMap.2 ⟨x, hx, h⟩)
      have h4 : d ≠ s.act := hda
      have h5 : s.edges ≠ [] := by have := hs.edges_pos; intro h; simp [h] at this
      rcases (by omega : d = 2 * s.edges.length ∨ d = 2 * s.edges.length + 1 ∨
          d = 2 * s.edges.length + 2 ∨ d = 2 * s.edges.length + 3) with rfl | rfl | rfl | rfl <;>
        simp [hd1, h1, h2, h3, h4, h5] <;> exact h3

theorem pushR_wf {s : MullinTriangulation} (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1)
    {c : EdgeColor} (hc : c = .blue ∨ (c = .purple ∧ ∀ q ∈ s.rst.head?, s.dcol q ≠ .blue)) :
    WF (s.pushR j c) := by
  have hE := hs.edges_pos
  have hact := hs.act_eq
  have hc' : c = .blue ∨ c = .purple := by rcases hc with h | ⟨h, _⟩ <;> simp [h]
  have hcg : c ≠ .green := by rcases hc' with rfl | rfl <;> decide
  have e' : (s.pushR j c).edges = s.edges ++ [⟨c, s.vred.length, s.dhead s.act, j⟩,
      ⟨.green, s.dtail s.act, s.vred.length, j⟩] := rfl
  have v' : (s.pushR j c).vred = s.vred ++ [false] := rfl
  have t' : (s.pushR j c).tris = s.tris ++ [⟨s.act, 2 * s.edges.length + 1,
      2 * (s.edges.length + 1) + 1, j⟩] := rfl
  have a' : (s.pushR j c).act = 2 * (s.edges.length + 1) := rfl
  have l' : (s.pushR j c).lst = s.lst := rfl
  have r' : (s.pushR j c).rst = (2 * s.edges.length) :: s.rst := rfl
  have hold_col : ∀ d, d < 2 * s.edges.length → (s.pushR j c).dcol d = s.dcol d := fun d hd =>
    dcol_of_edges_append s _ _ e' (by omega)
  have hold_tail : ∀ d, d < 2 * s.edges.length → (s.pushR j c).dtail d = s.dtail d := fun d hd =>
    dtail_of_edges_append s _ _ e' (by omega)
  have hold_head : ∀ d, d < 2 * s.edges.length → (s.pushR j c).dhead d = s.dhead d := fun d hd =>
    dhead_of_edges_append s _ _ e' (by omega)
  obtain ⟨n00, n01, n02, n03, n04, n05⟩ := new_dart0 s (s.pushR j c)
    ⟨c, s.vred.length, s.dhead s.act, j⟩ [⟨.green, s.dtail s.act, s.vred.length, j⟩] e'
  obtain ⟨n10, n11, n12, n13, n14, n15⟩ := new_dart1 s (s.pushR j c)
    ⟨c, s.vred.length, s.dhead s.act, j⟩ ⟨.green, s.dtail s.act, s.vred.length, j⟩ [] e'
  simp only at n00 n01 n02 n03 n04 n05 n10 n11 n12 n13 n14 n15
  have e3 : 2 * (s.edges.length + 1) + 1 = 2 * s.edges.length + 3 := by omega
  have e2 : 2 * (s.edges.length + 1) = 2 * s.edges.length + 2 := by omega
  have hvred_old : ∀ x, x < s.vred.length → (s.vred ++ [false])[x]! = s.vred[x]! :=
    fun x hx => wf_getElem!_append_left _ _ hx
  have hvnew : (s.vred ++ [false])[s.vred.length]! = false := by simp
  have hu_lt := hs.dtail_lt hs.act_lt
  have hv_lt := hs.dhead_lt hs.act_lt
  have hu_red := hs.act_tail_red
  have hv_blue := hs.act_head_blue
  constructor
  · rw [e', List.getElem?_append_left hE]; exact hs.edge0
  · intro e he
    rw [e'] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [v']
    simp only [List.length_append, List.length_singleton]
    rcases he with he | rfl | rfl
    · have := hs.edge_lt e he; omega
    · simp only; omega
    · simp only; omega
  · intro e he hg
    rw [e'] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [v']
    rcases he with he | rfl | rfl
    · have := hs.edge_lt e he
      rw [hvred_old _ this.1, hvred_old _ this.2.1]
      exact hs.edge_green e he hg
    · exact absurd hg hcg
    · simp only
      rw [hvred_old _ hu_lt, hvnew]; exact ⟨hu_red, rfl⟩
  · intro e he hg
    rw [e'] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [v']
    rcases he with he | rfl | rfl
    · have := hs.edge_lt e he
      rw [hvred_old _ this.1, hvred_old _ this.2.1]
      exact hs.edge_ry e he hg
    · simp only at hg; rcases hg with hg | hg <;> rcases hc' with h | h <;> rw [h] at hg <;>
        exact absurd hg (by decide)
    · simp only at hg; rcases hg with hg | hg <;> exact absurd hg (by decide)
  · intro e he hg
    rw [e'] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [v']
    rcases he with he | rfl | rfl
    · have := hs.edge_lt e he
      rw [hvred_old _ this.1, hvred_old _ this.2.1]
      exact hs.edge_bp e he hg
    · simp only
      rw [hvnew, hvred_old _ hv_lt]; exact ⟨rfl, hv_blue⟩
    · simp only at hg; rcases hg with hg | hg <;> exact absurd hg (by decide)
  · rw [a', e']; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · rw [a', e2, n10]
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
      rw [e3, hold_head _ hs.act_lt, hold_tail _ hs.act_lt, n14, n15, n04, n05]
      exact ⟨rfl, rfl, rfl⟩
  · intro t ht
    rw [t', List.mem_append] at ht
    rcases ht with ht | ht
    · have hl := hs.tri_lt t ht
      have : t.darts.filter (fun d => (s.pushR j c).dcol d != .green) =
          t.darts.filter (fun d => s.dcol d != .green) :=
        List.filter_congr (fun d hd => by rw [hold_col d (hl d hd)])
      rw [this]; exact hs.tri_ng t ht
    · simp only [List.mem_singleton] at ht
      subst ht
      simp only [TTri.darts]
      rw [e3]
      have hcg' : (c != EdgeColor.green) = true := bne_iff_ne.2 hcg
      simp [List.filter, hold_col _ hs.act_lt, hs.act_green, n13, n03, hcg']
  · have hflat_lt : ∀ a ∈ s.tris.flatMap TTri.darts, a < 2 * s.edges.length := by
      intro a ha
      rw [List.mem_flatMap] at ha
      obtain ⟨t, ht, hd⟩ := ha
      exact hs.tri_lt t ht a hd
    have hact_not : s.act ∉ s.tris.flatMap TTri.darts :=
      (hs.bdry_iff s.act hs.act_lt).1 (by simp [mem_bdry_iff])
    rw [t', List.flatMap_append, List.nodup_append]
    refine ⟨hs.tri_nodup, ?_, ?_⟩
    · have := hs.act_lt
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, TTri.darts]
      simp [e3]; omega
    · intro a ha b hb hab
      subst hab
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, TTri.darts,
        List.mem_cons, List.not_mem_nil, or_false] at hb
      have := hflat_lt a ha
      rcases hb with rfl | rfl | rfl
      · exact hact_not ha
      · omega
      · omega
  · intro d hd
    rw [l'] at hd
    rw [e']; simp only [List.length_append, List.length_cons, List.length_nil]
    have := hs.lst_lt d hd; omega
  · intro d hd
    rw [r'] at hd
    rw [e']; simp only [List.length_append, List.length_cons, List.length_nil]
    rcases List.mem_cons.1 hd with rfl | hd
    · omega
    · have := hs.rst_lt d hd; omega
  · -- bdry_nodup
    have hb : (s.pushR j c).bdry = ([1] ++ s.lst.reverse) ++ [2 * s.edges.length + 2,
        2 * s.edges.length] ++ s.rst := by
      simp [MullinTriangulation.bdry, l', a', r', e2]
    have hb0 : s.bdry = ([1] ++ s.lst.reverse) ++ [s.act] ++ s.rst := rfl
    rw [hb]
    refine wf_nodup_replace (M := [s.act]) (by rw [← hb0]; exact hs.bdry_nodup) ?_ ?_
    · simp
    · intro x hx
      have h1 : ∀ y ∈ [1] ++ s.lst.reverse, y < 2 * s.edges.length := by
        intro y hy; simp at hy
        rcases hy with rfl | hy
        · omega
        · exact hs.lst_lt y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      constructor
      · intro hA; have := h1 x hA; omega
      · intro hB; have := hs.rst_lt x hB; omega
  · -- bdry_vert_nodup
    have hb : (s.pushR j c).bdry = ([1] ++ s.lst.reverse) ++ [2 * s.edges.length + 2,
        2 * s.edges.length] ++ s.rst := by
      simp [MullinTriangulation.bdry, l', a', r', e2]
    have hb0 : s.bdry = ([1] ++ s.lst.reverse) ++ [s.act] ++ s.rst := rfl
    have h1 : ∀ y ∈ [1] ++ s.lst.reverse, y < 2 * s.edges.length := by
      intro y hy; simp at hy
      rcases hy with rfl | hy
      · omega
      · exact hs.lst_lt y hy
    have hold := hs.bdry_vert_nodup
    rw [hb0, List.map_append, List.map_append] at hold
    rw [hb, List.map_append, List.map_append,
      List.map_congr_left (fun x hx => hold_tail x (h1 x hx)),
      List.map_congr_left (fun x hx => hold_tail x (hs.rst_lt x hx))]
    simp only [List.map_cons, List.map_nil] at hold ⊢
    rw [n11, n01]
    refine wf_nodup_replace (M := [s.dtail s.act]) hold ?_ ?_
    · simp
      exact (ne_of_lt hu_lt)
    · have hmid := wf_nodup_mid hold
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hmid _ (by simp)
      · constructor
        · intro hA
          rw [List.mem_map] at hA
          obtain ⟨y, hy, hyx⟩ := hA
          have := hs.dtail_lt (h1 y hy); omega
        · intro hB
          rw [List.mem_map] at hB
          obtain ⟨y, hy, hyx⟩ := hB
          have := hs.dtail_lt (hs.rst_lt y hy); omega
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
    · show (s.pushR j c).dhead x0 = (s.pushR j c).dtail _
      rw [e2, n11, hold_head _ (hlt x0 (by simp))]; exact hrel
  · -- rchain
    rw [a', r']
    obtain ⟨x0, L0, hL⟩ : ∃ x0 L0, s.rst ++ [1] = x0 :: L0 := by cases s.rst <;> simp
    have hold := hs.rchain
    rw [hL] at hold
    have hlt := hs.rst_one_lt
    rw [hL] at hlt
    have hrel := (List.isChain_cons_cons.1 hold).1
    rw [List.cons_append, hL]
    refine wf_chain_insert hold ?_ ?_ (wf_congR hold_head hold_tail hlt)
    · show (s.pushR j c).dhead _ = (s.pushR j c).dtail _
      rw [e2, n12, n01]
    · show (s.pushR j c).dhead _ = (s.pushR j c).dtail x0
      rw [n02, hold_tail _ (hlt x0 (by simp))]; exact hrel
  · -- lcol
    have hmap : s.lst.map (s.pushR j c).dcol = s.lst.map s.dcol :=
      List.map_congr_left (fun x hx => hold_col x (hs.lst_lt x hx))
    rw [l', hmap]; exact hs.lcol
  · -- rcol
    obtain ⟨c0, d0, h0⟩ := hs.rcol
    have hmap : s.rst.map (s.pushR j c).dcol = s.rst.map s.dcol :=
      List.map_congr_left (fun x hx => hold_col x (hs.rst_lt x hx))
    rw [r', List.map_cons, hmap, n00, h0]
    rcases hc with rfl | ⟨rfl, hnr⟩
    · exact ⟨c0 + 1, d0, by simp [List.replicate_succ]⟩
    · have : c0 = 0 := by
        by_contra hne
        obtain ⟨c1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
        cases hl : s.rst with
        | nil => simp [hl] at h0
        | cons p l =>
          simp only [hl, List.map_cons, List.replicate_succ, List.cons_append,
            List.cons.injEq] at h0
          exact hnr p (by rw [hl]; rfl) h0.1
      subst this
      exact ⟨0, d0 + 1, by simp [List.replicate_succ]⟩
  · -- bdry_iff
    intro d hd
    rw [e'] at hd
    simp only [List.length_append, List.length_cons, List.length_nil] at hd
    have hnl : ∀ d, 2 * s.edges.length ≤ d → d ∉ s.lst := fun d hd h => by
      have := hs.lst_lt d h; omega
    have hnr : ∀ d, 2 * s.edges.length ≤ d → d ∉ s.rst := fun d hd h => by
      have := hs.rst_lt d h; omega
    have hnf : ∀ d, 2 * s.edges.length ≤ d → d ∉ s.tris.flatMap TTri.darts := fun d hd h => by
      rw [List.mem_flatMap] at h
      obtain ⟨t, ht, h⟩ := h
      have := hs.tri_lt t ht d h; omega
    have hact_not : s.act ∉ s.tris.flatMap TTri.darts :=
      (hs.bdry_iff s.act hs.act_lt).1 (by simp [mem_bdry_iff])
    obtain ⟨hna1, hnal, hnar⟩ := hs.act_nmem
    have hal := hs.act_lt
    rw [t', mem_bdry_iff, l', a', r', List.flatMap_append, e3, e2]
    simp only [List.mem_cons, List.mem_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, TTri.darts, List.not_mem_nil, or_false, not_or]
    by_cases hlt : d < 2 * s.edges.length
    · have old := hs.bdry_iff d hlt
      rw [mem_bdry_iff] at old
      by_cases hda : d = s.act
      · subst hda
        simp only [hna1, hnal, hnar, hact_not, true_or, or_true, not_true_eq_false]
        simp [hact_not]
        omega
      · have h1 : d ≠ 2 * s.edges.length := by omega
        have h2 : d ≠ 2 * s.edges.length + 1 := by omega
        have h3 : d ≠ 2 * s.edges.length + 2 := by omega
        have h4 : d ≠ 2 * s.edges.length + 3 := by omega
        simp only [h1, h2, h3, h4, hda, false_or, or_false, not_false_eq_true, and_true]
        rw [← old]
        simp [hda]
    · have hge : 2 * s.edges.length ≤ d := by omega
      have hd1 : d ≠ 1 := by have := hs.edges_pos; omega
      have hda : d ≠ s.act := by have := hs.act_lt; omega
      have h1 := hnl d hge
      have h2 := hnr d hge
      have h3 : ∀ x ∈ s.tris, d ∉ x.darts := fun x hx h => hnf d hge
        (List.mem_flatMap.2 ⟨x, hx, h⟩)
      have h4 : d ≠ s.act := hda
      have h5 : s.edges ≠ [] := by have := hs.edges_pos; intro h; simp [h] at this
      rcases (by omega : d = 2 * s.edges.length ∨ d = 2 * s.edges.length + 1 ∨
          d = 2 * s.edges.length + 2 ∨ d = 2 * s.edges.length + 3) with rfl | rfl | rfl | rfl <;>
        simp [hd1, h1, h2, h3, h4, h5] <;> exact h3

end DirectedUST.Mullin
