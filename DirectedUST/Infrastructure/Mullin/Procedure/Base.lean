module

public import DirectedUST.Infrastructure.Mullin.Procedure.Bridge

/-!
# The first step of the Mullin procedure (packet PR3)

The invariant `CInv` for the four walks of length one.  (The surgery lemmas need two edges, so the
induction starts here.)
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

theorem base_left (s : MullinTriangulation) (hs : WF s) (hE : 2 ≤ s.edges.length)
    (hdom : s.toData.dom = [Sum.inl 2, Sum.inl 3])
    (hs2 : s.toData.sig (Sum.inl 2) = Sum.inl 2) (hs3 : s.toData.sig (Sum.inl 3) = Sum.inl 3)
    (ha2 : s.toData.alp (Sum.inl 2) = Sum.inl 3) (ha3 : s.toData.alp (Sum.inl 3) = Sum.inl 2)
    (ht2 : s.toData.tree (Sum.inl 2) = true) (ht3 : s.toData.tree (Sum.inl 3) = true)
    (hc1 : s.toData.c1 = Sum.inl 2) (hc2 : s.toData.c2 = Sum.inl 3)
    (hlst : s.lst = [2]) (hrst : s.rst = []) : CInv s := by
  have ha2' : s.alp (Sum.inl 2) = Sum.inl 3 := ha2
  have ha3' : s.alp (Sum.inl 3) = Sum.inl 2 := ha3
  have ht2' : s.inT (Sum.inl 2) = true := ht2
  have ht3' : s.inT (Sum.inl 3) = true := ht3
  have hp2 : s.toData.phi (Sum.inl 2) = Sum.inl 3 := by unfold MData.phi; rw [ha2, hs3]
  have hp3 : s.toData.phi (Sum.inl 3) = Sum.inl 2 := by unfold MData.phi; rw [ha3, hs2]
  have hL : Lof s = [Sum.inl 2] := by simp [Lof, hlst]
  refine ⟨hs, hE, [Sum.inl 3], ?_, by simp [hrst, ha3']⟩
  rw [hL]
  have hnd : s.toData.dom.Nodup := by rw [hdom]; decide
  have hV : s.toData.orbCount s.toData.sig = 2 := by
    have : s.toData.orbCount s.toData.sig = ([0, 1] : List ℕ).eraseDups.length := by
      simp [MData.orbCount, MData.orbKey, MData.orbit, iterList, hdom, hs2, hs3, List.range_succ]
    rw [this]; decide
  have hF : s.toData.orbCount s.toData.phi = 1 := by
    have : s.toData.orbCount s.toData.phi = ([0, 0] : List ℕ).eraseDups.length := by
      simp [MData.orbCount, MData.orbKey, MData.orbit, iterList, hdom, hp2, hp3, List.range_succ]
    rw [this]; decide
  refine ⟨hnd, hs.permOn_sig hE, hs.permOn_alp, fun d hd => (hs.alp_mem hd).2, ?_, ⟨1, ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · refine ⟨by simp [hc2], by decide, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [hdom]; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; tauto
    · have : [Sum.inl 3] ++ [Sum.inl 2] ++ [s.toData.c2] =
          [Sum.inl 3, Sum.inl 2, (Sum.inl 3 : MDart)] := by simp [hc2]
      rw [this]
      simp [List.isChain_cons_cons, hp2, hp3]
    · intro x hx hfx
      rw [hdom] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [ha2] at hfx; exact absurd hfx (by simp)
      · rw [ha3] at hfx; exact absurd hfx (by simp)
    · intro x hx
      simp only [List.mem_singleton] at hx; subst hx
      rw [ha2]; simp
  · unfold nfc; rw [hdom]; simp [ha2, ha3, ha2', ha3']
  · rw [hV, hF]
  · unfold tcn; rw [hdom, hV]; simp [ht2, ht3, ht2', ht3']
  · rw [hc1, hdom]; simp
  · intro d hd
    rw [hdom] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · rw [hc1]; exact Relation.ReflTransGen.refl
    · rw [hc1]
      exact Relation.ReflTransGen.single (Or.inr ⟨ht2, ha2.symm⟩)

theorem base_right (s : MullinTriangulation) (hs : WF s) (hE : 2 ≤ s.edges.length)
    (hdom : s.toData.dom = [Sum.inr 1])
    (hs1 : s.toData.sig (Sum.inr 1) = Sum.inr 1) (ha1 : s.toData.alp (Sum.inr 1) = Sum.inr 1)
    (ht1 : s.toData.tree (Sum.inr 1) = false)
    (hc1 : s.toData.c1 = Sum.inr 1) (hc2 : s.toData.c2 = Sum.inr 1)
    (hlst : s.lst = []) (hrst : s.rst = [2]) (hh : hOf s 2 = Sum.inr 1) : CInv s := by
  have ha1' : s.alp (Sum.inr 1) = Sum.inr 1 := ha1
  have ht1' : s.inT (Sum.inr 1) = false := ht1
  have hp1 : s.toData.phi (Sum.inr 1) = Sum.inr 1 := by unfold MData.phi; rw [ha1, hs1]
  have hL : Lof s = [] := by simp [Lof, hlst]
  refine ⟨hs, hE, [Sum.inr 1], ?_, ?_⟩
  swap
  · simp [hrst, hh, ha1']
  rw [hL]
  have hnd : s.toData.dom.Nodup := by rw [hdom]; decide
  have hV : s.toData.orbCount s.toData.sig = 1 := by
    have : s.toData.orbCount s.toData.sig = ([0] : List ℕ).eraseDups.length := by
      simp [MData.orbCount, MData.orbKey, MData.orbit, iterList, hdom, hs1, List.range_succ]
    rw [this]; decide
  have hF : s.toData.orbCount s.toData.phi = 1 := by
    have : s.toData.orbCount s.toData.phi = ([0] : List ℕ).eraseDups.length := by
      simp [MData.orbCount, MData.orbKey, MData.orbit, iterList, hdom, hp1, List.range_succ]
    rw [this]; decide
  refine ⟨hnd, hs.permOn_sig hE, hs.permOn_alp, fun d hd => (hs.alp_mem hd).2, ?_, ⟨0, ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · refine ⟨by simp [hc2], by decide, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [hdom]; simpa using hx
    · have : [Sum.inr 1] ++ ([] : List MDart) ++ [s.toData.c2] = [Sum.inr 1, (Sum.inr 1 : MDart)] := by
        simp [hc2]
      rw [this]
      simp [List.isChain_cons_cons, hp1]
    · intro x hx hfx; rw [hdom] at hx; simpa using hx
    · intro x hx; simp at hx
  · unfold nfc; rw [hdom]; simp [ha1, ha1']
  · rw [hV, hF]
  · unfold tcn; rw [hdom, hV]; simp [ht1, ht1']
  · rw [hc1, hdom]; simp
  · intro d hd
    rw [hdom] at hd
    simp only [List.mem_singleton] at hd
    subst hd
    rw [hc1]; exact Relation.ReflTransGen.refl

end DirectedUST.Mullin
