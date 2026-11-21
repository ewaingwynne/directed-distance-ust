module

public import DirectedUST.Infrastructure.Mullin.Orientation.Jordan
public import DirectedUST.Frozen.MullinMap.MData_orient

/-!
# Lemma 2.11: no clockwise directed simple cycle (packet TP2)

`no_cw_cycle`: a simple cycle all of whose darts are oriented (`∈ m.orient`) is not clockwise.
Following the paper: a simple cycle contains a non-tree dart (the tree is acyclic: even-cut
argument).  Let `i` be the first contour time at which a non-tree edge of `C` is crossed.  Up to
time `i` the dual walk `wf` crosses only edges off `C`, so the external face `wf 0 = fc c1` is
`FReach`-connected to `wf i`; and `wf i` is the right face of the dart `z = ctrX i` of `C`,
because the orientation orients the first crossing of every non-tree edge.  Hence the external
face is in `RHat`, contradicting `jordan_disjoint` when `C` is clockwise.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {D : Type} [DecidableEq D] {m : MData D}

/-- (used in Lemma 2.11 and Lemma 4.2) a cycle containing a dart whose left face is the external
face is clockwise -/
theorem isCW_of_left_face_ext (h : m.IsMullin) {C : List D} {x : D} (hx : x ∈ C)
    (hf : fc h x = fc h m.c1) : IsCW h C :=
  FReach.seed ⟨x, hx, hf⟩

/-- a simple cycle contains a non-tree dart -/
theorem IsSimpleCycle.exists_nt (h : m.IsMullin) {C : List D} (hC : IsSimpleCycle h C) :
    ∃ x ∈ C, x ∈ ntS m := by
  by_contra hall
  push Not at hall
  obtain ⟨x0, hx0⟩ : ∃ x, x ∈ C := List.exists_mem_of_ne_nil _ hC.ne_nil
  obtain ⟨hxd, hxne⟩ := hC.mem_dom x0 hx0
  have ht : m.tree x0 = true := by
    by_contra hf
    exact hall x0 hx0 (mem_ntS.2 ⟨hxd, by simpa using hf, hxne⟩)
  have := tree_cut_core h hC (mem_trS.2 ⟨hxd, ht⟩) 0 0 (fun x hx hn => absurd hn (hall x hx))
  have hz : wsum m C 0 0 = 0 := by
    unfold wsum
    rw [List.map_congr_left (g := fun _ => 0)]
    · simp
    · intro x _
      by_cases hx : x ∈ ntS m
      · simp [hx, wcross, cind_neg]
      · simp [hx]
  rw [hz, cind_pos (show OnC m C x0 from Or.inl hx0)] at this
  exact absurd this (by decide)

theorem orient_nt_lt {x : D} (hx : x ∈ m.orient) (ht : m.tree x = false) :
    p1 m x < p2 m x := by
  unfold MData.orient at hx
  rw [List.mem_filter] at hx
  have := hx.2
  simp only [ht, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.2

/-- **Lemma 2.11.**  A simple cycle all of whose darts are oriented is not clockwise. -/
theorem no_cw_cycle (h : m.IsMullin) {C : List D} (hC : IsSimpleCycle h C)
    (hE : ∀ x ∈ C, x ∈ m.orient) : ¬ IsCW h C := by
  classical
  intro hcw
  have hex : ∃ i, i < m.contour.length ∧ ctrX m i ∈ ntS m ∧ OnC m C (ctrX m i) := by
    obtain ⟨x, hx, hxn⟩ := hC.exists_nt h
    obtain ⟨c1, c2, e1, -⟩ := nt_pos h hxn
    exact ⟨p1 m x, c1, by rw [e1]; exact hxn, by rw [e1]; exact Or.inl hx⟩
  obtain ⟨hik, hzS, hzC⟩ := Nat.find_spec hex
  have hmin : ∀ r, r < Nat.find hex →
      ¬ (r < m.contour.length ∧ ctrX m r ∈ ntS m ∧ OnC m C (ctrX m r)) :=
    fun r hr => Nat.find_min hex hr
  generalize Nat.find hex = i at hik hzS hzC hmin
  have hzd : ctrX m i ∈ m.dom := ctrX_mem h i
  have hp1 : p1 m (ctrX m i) = i := idx_eq_of_ctrX h hik rfl
  -- the dart `z = ctrX i` is on `C`
  have hzCC : ctrX m i ∈ C := by
    by_contra hzn
    have haz : m.alp (ctrX m i) ∈ C := by
      rcases hzC with h1 | h1
      · exact absurd h1 hzn
      · exact h1
    have hat : m.tree (m.alp (ctrX m i)) = false :=
      (Recon.tree_alp m h hzd).trans (mem_ntS.1 hzS).2.1
    have hlt := orient_nt_lt (hE _ haz) hat
    rw [p1_alp, p2_alp h hzd, hp1] at hlt
    obtain ⟨c1, c2, e1, e2, -⟩ := nt_pos h hzS
    rw [hp1] at c1 e1
    have hq : p2 m (ctrX m i) < m.contour.length := c2
    refine hmin (p2 m (ctrX m i)) hlt ⟨hq, ?_, ?_⟩
    · rw [e2]; exact alp_mem_ntS h hzS
    · rw [e2]; exact Or.inl haz
  let S : Set (Fc h) := {g | ∃ x ∈ C, fc h (m.alp x) = g}
  have hwi : FReach h C S (wf h i) := FReach.seed ⟨ctrX m i, hzCC, rfl⟩
  have back : ∀ d, d ≤ i → FReach h C S (wf h (i - d)) := by
    intro d
    induction d with
    | zero => intro _; simpa using hwi
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      obtain ⟨t, htdef⟩ : ∃ t, t = i - (d + 1) := ⟨_, rfl⟩
      have ht : t < i := by omega
      have hts : i - d = t + 1 := by omega
      rw [hts] at hprev
      rw [← htdef]
      by_cases hnt : m.tree (ctrX m t) = false ∧ m.alp (ctrX m t) ≠ ctrX m t
      · have hwS : ctrX m t ∈ ntS m := mem_ntS.2 ⟨ctrX_mem h t, hnt.1, hnt.2⟩
        have hnon : ¬ OnC m C (ctrX m t) := fun hon => hmin t ht ⟨by omega, hwS, hon⟩
        exact FReach.step (ctrX m t) hprev (ctrX_mem h t) (by rw [wf_succ_nt h hnt.1])
          (fun e => hnon (Or.inl e)) (fun e => hnon (Or.inr e))
      · rw [wf_E_nonnt h hnt]; exact hprev
  have h0 := back i le_rfl
  rw [Nat.sub_self, wf_zero] at h0
  exact Set.disjoint_left.1 (jordan_disjoint h hC) hcw h0

end DirectedUST.Mullin
