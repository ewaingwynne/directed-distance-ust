module

public import DirectedUST.Infrastructure.Mullin.Infinite.Monotone
public import DirectedUST.Infrastructure.Mullin.Infinite.CutPaths

/-!
# One step of the orientation `E_{0,n}` (packet TP4)

For `xs ≠ []` and a step `x`, the oriented darts of the Mullin map of `xs ++ [x]` are exactly the
oriented darts of `xs` together with the single dart `newDart (ofWalk xs) x` (`mem_orientation_snoc`):
the new red/yellow dart of a left push, the reverse of the popped red edge of a left pop, and the
earlier of the two paired black darts of a right pop; nothing for `e2` and for a purple push.

The proof first gives an explicit criterion for membership of a red/yellow dart (`OrL`: tree dart
that lies on the left stack or whose reverse does not) and of a black dart (`OrR`: paired and met
before its partner by the contour), and then runs through the six cases of `step_cases`.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

theorem orientation_eq (xs : List Step) :
    orientation xs = (MullinTriangulation.ofWalk xs).toData.orient := rfl

theorem mem_mdarts_inl {s : MullinTriangulation} {d : ℕ} :
    Sum.inl d ∈ s.mdarts ↔ d < 2 * s.edges.length ∧ s.isRY d = true := by
  unfold MullinTriangulation.mdarts
  simp [List.mem_append, List.mem_map, List.mem_filter, List.mem_range]

theorem mem_orientation_inl (xs : List Step) (d : ℕ) :
    Sum.inl d ∈ orientation xs ↔
      (d < 2 * (MullinTriangulation.ofWalk xs).edges.length ∧
        (MullinTriangulation.ofWalk xs).isRY d = true) ∧
      (d ∈ (MullinTriangulation.ofWalk xs).lst ∨
        dartRev d ∉ (MullinTriangulation.ofWalk xs).lst) := by
  rw [orientation_eq]
  unfold MData.orient
  simp only [List.mem_filter, ofWalk_baSeg]
  set s := MullinTriangulation.ofWalk xs
  have h1 : s.toData.dom = s.mdarts := rfl
  have h2 : s.toData.tree (Sum.inl d) = s.isRY d := rfl
  have h3 : s.toData.alp (Sum.inl d) = Sum.inl (dartRev d) := rfl
  rw [h1, mem_mdarts_inl, h2, h3]
  by_cases hry : s.isRY d = true
  · simp [hry]
  · simp [hry]

theorem mem_mdarts_inr {s : MullinTriangulation} {j : ℕ} :
    Sum.inr j ∈ s.mdarts ↔ ∃ t ∈ s.tris, t.birth = j ∧ s.isBlueTri t = true := by
  unfold MullinTriangulation.mdarts
  simp only [List.mem_append, List.mem_map, List.mem_filter, reduceCtorEq, Sum.inr.injEq, and_false,
    exists_false, false_or]
  exact ⟨fun ⟨a, ⟨h1, h2⟩, h3⟩ => ⟨a, h1, h3, h2⟩, fun ⟨a, h1, h3, h2⟩ => ⟨a, ⟨h1, h2⟩, h3⟩⟩

theorem mem_orientation_inr (xs : List Step) (j : ℕ) :
    Sum.inr j ∈ orientation xs ↔
      Sum.inr j ∈ (MullinTriangulation.ofWalk xs).mdarts ∧
      (MullinTriangulation.ofWalk xs).alp (Sum.inr j) ≠ Sum.inr j ∧
      (MullinTriangulation.ofWalk xs).toData.contour.idxOf (Sum.inr j) <
        (MullinTriangulation.ofWalk xs).toData.contour.idxOf
          ((MullinTriangulation.ofWalk xs).alp (Sum.inr j)) := by
  rw [orientation_eq]
  unfold MData.orient
  simp only [List.mem_filter]
  set s := MullinTriangulation.ofWalk xs
  have h2 : s.toData.tree (Sum.inr j) = false := rfl
  have h3 : s.toData.alp (Sum.inr j) = s.alp (Sum.inr j) := rfl
  have h1 : s.toData.dom = s.mdarts := rfl
  rw [h1, h2, h3]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, ne_eq]
  first | exact Iff.rfl | (convert Iff.rfl)

/-- comparing indices after appending an element `e` that is neither compared element. -/
theorem idxOf_lt_snoc_iff {α : Type*} [BEq α] [LawfulBEq α] (c : List α) (e a b : α) (ha : a ≠ e)
    (hb : b ≠ e) : (c ++ [e]).idxOf a < (c ++ [e]).idxOf b ↔ c.idxOf a < c.idxOf b := by
  have ha' : a ∉ [e] := by simpa using ha
  have hb' : b ∉ [e] := by simpa using hb
  have e1 : ([e] : List α).idxOf a = 1 := by simpa using List.idxOf_of_notMem ha'
  have e2 : ([e] : List α).idxOf b = 1 := by simpa using List.idxOf_of_notMem hb'
  by_cases h1 : a ∈ c <;> by_cases h2 : b ∈ c
  · rw [List.idxOf_append_of_mem h1, List.idxOf_append_of_mem h2]
  · rw [List.idxOf_append_of_mem h1, List.idxOf_append_of_notMem h2, List.idxOf_of_notMem h2, e2]
    have := List.idxOf_lt_length_of_mem h1
    omega
  · rw [List.idxOf_append_of_notMem h1, List.idxOf_append_of_mem h2, List.idxOf_of_notMem h1, e1]
    have := List.idxOf_lt_length_of_mem h2
    omega
  · rw [List.idxOf_append_of_notMem h1, List.idxOf_append_of_notMem h2, List.idxOf_of_notMem h1,
      List.idxOf_of_notMem h2, e1, e2]
    omega


/-- the oriented inl-dart predicate of the stage `s`: `d` is a tree dart which lies on the left stack
or whose reverse does not. -/
def OrL (s : MullinTriangulation) (d : ℕ) : Prop :=
  (d < 2 * s.edges.length ∧ s.isRY d = true) ∧ (d ∈ s.lst ∨ dartRev d ∉ s.lst)

theorem mem_orientation_inl' (xs : List Step) (d : ℕ) :
    Sum.inl d ∈ orientation xs ↔ OrL (MullinTriangulation.ofWalk xs) d :=
  mem_orientation_inl xs d

section OrLSteps

variable {s : MullinTriangulation}

theorem isRY_iff_dcol (s : MullinTriangulation) (d : ℕ) :
    s.isRY d = true ↔ (s.dcol d = .red ∨ s.dcol d = .yellow) := by
  simp [MullinTriangulation.isRY]

theorem orL_pushL (hs : WF s) (j : ℕ) {c : EdgeColor} (hc : c = .red ∨ c = .yellow) (d : ℕ) :
    OrL (s.pushL j c) d ↔ OrL s d ∨ d = 2 * s.edges.length := by
  have ho := pushL_appendOnly s j c
  obtain ⟨c0, -, -, c1, -, -⟩ := new_dart0 s (s.pushL j c) _ _ ho.edges
  obtain ⟨c2, -, -, c3, -, -⟩ := new_dart1 s (s.pushL j c) _ _ [] ho.edges
  have hE : (s.pushL j c).edges.length = s.edges.length + 2 := by simp [ho.edges]
  have hlst : (s.pushL j c).lst = 2 * s.edges.length :: s.lst := rfl
  unfold OrL
  rw [hE, hlst]
  by_cases h1 : d < 2 * s.edges.length
  · have h1' := dartRev_lt h1
    have e1 : (s.pushL j c).isRY d = s.isRY d := ho.isRY_old h1
    have hne : d ≠ 2 * s.edges.length := by omega
    have hne' : dartRev d ≠ 2 * s.edges.length := by
      have := dartRev_lt h1; omega
    simp [e1, h1, hne, hne', List.mem_cons, show d < 2 * (s.edges.length + 2) by omega]
  · have hc' : (s.pushL j c).isRY (2 * s.edges.length) = true := by
      rw [isRY_iff_dcol, c0]; exact hc
    have hc'' : (s.pushL j c).isRY (2 * s.edges.length + 1) = true := by
      rw [isRY_iff_dcol, c1]; exact hc
    have g2 : (s.pushL j c).isRY (2 * s.edges.length + 2) = false := by
      simp [MullinTriangulation.isRY, c2]
    have g3 : (s.pushL j c).isRY (2 * s.edges.length + 3) = false := by
      simp [MullinTriangulation.isRY, c3]
    have h1n : ¬ d < 2 * s.edges.length := h1
    have hlt : ∀ q ∈ s.lst, q < 2 * s.edges.length := hs.lst_lt
    by_cases d0 : d = 2 * s.edges.length
    · subst d0
      simp [hc']
    · by_cases d1 : d = 2 * s.edges.length + 1
      · subst d1
        have : 2 * s.edges.length + 1 ∉ s.lst := fun h => by have := hlt _ h; omega
        simp [hc'', dartRev_odd, this]
      · by_cases d2 : d = 2 * s.edges.length + 2
        · subst d2; simp [g2]
        · by_cases d3 : d = 2 * s.edges.length + 3
          · subst d3; simp [g3]
          · have : ¬ d < 2 * (s.edges.length + 2) := by omega
            simp [this, h1n, d0]



theorem orL_pushR (hs : WF s) (j : ℕ) {c : EdgeColor} (hc : c = .blue ∨ c = .purple) (d : ℕ) :
    OrL (s.pushR j c) d ↔ OrL s d := by
  have ho := pushR_appendOnly s j c
  obtain ⟨c0, -, -, c1, -, -⟩ := new_dart0 s (s.pushR j c) _ _ ho.edges
  obtain ⟨c2, -, -, c3, -, -⟩ := new_dart1 s (s.pushR j c) _ _ [] ho.edges
  have hE : (s.pushR j c).edges.length = s.edges.length + 2 := by simp [ho.edges]
  have hlst : (s.pushR j c).lst = s.lst := rfl
  unfold OrL
  rw [hE, hlst]
  by_cases h1 : d < 2 * s.edges.length
  · have e1 : (s.pushR j c).isRY d = s.isRY d := ho.isRY_old h1
    simp [e1, h1, show d < 2 * (s.edges.length + 2) by omega]
  · have hn : (s.pushR j c).isRY d = false → ¬ (d < 2 * (s.edges.length + 2) ∧ (s.pushR j c).isRY d = true) := by
      intro h; simp [h]
    have key : (s.pushR j c).isRY d = false ∨ ¬ d < 2 * (s.edges.length + 2) := by
      by_cases d0 : d = 2 * s.edges.length
      · subst d0; left
        simp only [MullinTriangulation.isRY, c0, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        rcases hc with rfl | rfl <;> simp
      · by_cases d1 : d = 2 * s.edges.length + 1
        · subst d1; left
          simp only [MullinTriangulation.isRY, c1, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
          rcases hc with rfl | rfl <;> simp
        · by_cases d2 : d = 2 * s.edges.length + 2
          · subst d2; left; simp [MullinTriangulation.isRY, c2]
          · by_cases d3 : d = 2 * s.edges.length + 3
            · subst d3; left; simp [MullinTriangulation.isRY, c3]
            · right; omega
    have lhs : ¬ ((d < 2 * (s.edges.length + 2) ∧ (s.pushR j c).isRY d = true) ∧
        (d ∈ s.lst ∨ dartRev d ∉ s.lst)) := by
      rintro ⟨⟨h1', h2'⟩, -⟩
      rcases key with k | k
      · rw [k] at h2'; exact absurd h2' (by simp)
      · exact k h1'
    have rhs : ¬ ((d < 2 * s.edges.length ∧ s.isRY d = true) ∧ (d ∈ s.lst ∨ dartRev d ∉ s.lst)) := by
      rintro ⟨⟨h1', -⟩, -⟩; exact h1 h1'
    exact iff_of_false lhs rhs

theorem orL_popR (hs : WF s) (j q : ℕ) (rest : List ℕ) (d : ℕ) :
    OrL (s.popR j q rest) d ↔ OrL s d := by
  have ho := popR_appendOnly s j q rest
  obtain ⟨c0, -, -, c1, -, -⟩ := new_dart0 s (s.popR j q rest) _ _ ho.edges
  have hE : (s.popR j q rest).edges.length = s.edges.length + 1 := by simp [ho.edges]
  have hlst : (s.popR j q rest).lst = s.lst := rfl
  unfold OrL
  rw [hE, hlst]
  by_cases h1 : d < 2 * s.edges.length
  · have e1 : (s.popR j q rest).isRY d = s.isRY d := ho.isRY_old h1
    simp [e1, h1, show d < 2 * (s.edges.length + 1) by omega]
  · have key : (s.popR j q rest).isRY d = false ∨ ¬ d < 2 * (s.edges.length + 1) := by
      by_cases d0 : d = 2 * s.edges.length
      · subst d0; left; simp [MullinTriangulation.isRY, c0]
      · by_cases d1 : d = 2 * s.edges.length + 1
        · subst d1; left; simp [MullinTriangulation.isRY, c1]
        · right; omega
    have lhs : ¬ ((d < 2 * (s.edges.length + 1) ∧ (s.popR j q rest).isRY d = true) ∧
        (d ∈ s.lst ∨ dartRev d ∉ s.lst)) := by
      rintro ⟨⟨h1', h2'⟩, -⟩
      rcases key with k | k
      · rw [k] at h2'; exact absurd h2' (by simp)
      · exact k h1'
    have rhs : ¬ ((d < 2 * s.edges.length ∧ s.isRY d = true) ∧ (d ∈ s.lst ∨ dartRev d ∉ s.lst)) := by
      rintro ⟨⟨h1', -⟩, -⟩; exact h1 h1'
    exact iff_of_false lhs rhs

theorem lst_nodup (hs : WF s) : s.lst.Nodup := by
  have := hs.bdry_nodup
  simp only [MullinTriangulation.bdry, List.cons_append, List.nil_append, List.nodup_cons,
    List.nodup_append] at this
  exact List.nodup_reverse.1 this.2.1.1

theorem orL_popL (hs : WF s) (j : ℕ) {p : ℕ} {rest : List ℕ} (hl : s.lst = p :: rest)
    (hp : s.dcol p = .red) (d : ℕ) :
    OrL (s.popL j p rest) d ↔ OrL s d ∨ d = dartRev p := by
  have ho := popL_appendOnly s j p rest
  obtain ⟨c0, -, -, c1, -, -⟩ := new_dart0 s (s.popL j p rest) _ _ ho.edges
  have hE : (s.popL j p rest).edges.length = s.edges.length + 1 := by simp [ho.edges]
  have hlst : (s.popL j p rest).lst = rest := rfl
  have hnd : (p :: rest).Nodup := hl ▸ lst_nodup hs
  have hpr : p ∉ rest := (List.nodup_cons.1 hnd).1
  have hpl : p < 2 * s.edges.length := hs.lst_lt p (by rw [hl]; simp)
  have hrevr : dartRev p ∉ rest := by
    intro h
    have hb1 : p ∈ s.bdry := hs.mem_lst_bdry (by rw [hl]; simp)
    have hb2 : dartRev p ∈ s.bdry := hs.mem_lst_bdry (by rw [hl]; simp [h])
    refine hs.bdry_no_rev hb1 hb2 ?_
    rw [hs.bdry_length, hl]
    have := List.length_pos_of_mem h
    simp
  have hrp : dartRev p < 2 * s.edges.length := dartRev_lt hpl
  have hR : s.isRY (dartRev p) = true := by
    rw [isRY_iff_dcol, dcol_dartRev, hp]; exact Or.inl rfl
  unfold OrL
  rw [hE, hlst, hl]
  by_cases h1 : d < 2 * s.edges.length
  · have e1 : (s.popL j p rest).isRY d = s.isRY d := ho.isRY_old h1
    rw [e1]
    have h2 : d < 2 * (s.edges.length + 1) := by omega
    have f3 : dartRev d = p ↔ d = dartRev p := by
      constructor
      · intro h; rw [← h, dartRev_dartRev]
      · intro h; rw [h, dartRev_dartRev]
    have f4 : d = p → d ≠ dartRev p := fun h h' => dartRev_ne p (h'.symm.trans h)
    have f5 : d = p → d ∉ rest := fun h => h ▸ hpr
    have f6 : d = p → dartRev d ∉ rest := fun h => h ▸ hrevr
    have f7 : d = dartRev p → d ∉ rest := fun h => h ▸ hrevr
    have f8 : d = dartRev p → dartRev d ∉ rest := fun h => by
      rw [h, dartRev_dartRev]; exact hpr
    have f9 : d = dartRev p → s.isRY d = true := fun h => h ▸ hR
    simp only [List.mem_cons, h1, h2, true_and]
    rw [f3]
    by_cases a : d = p
    · refine ⟨fun h => Or.inl ⟨h.1, Or.inl (Or.inl a)⟩, fun h => ?_⟩
      rcases h with h | h
      · exact ⟨h.1, Or.inr (f6 a)⟩
      · exact absurd h (f4 a)
    · by_cases b : d = dartRev p
      · exact ⟨fun _ => Or.inr b, fun _ => ⟨f9 b, Or.inr (f8 b)⟩⟩
      · constructor
        · rintro ⟨hR', h⟩
          left
          refine ⟨hR', ?_⟩
          rcases h with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr (by rintro (h' | h'); exact b h'; exact h h')
        · rintro (⟨hR', h⟩ | h)
          · refine ⟨hR', ?_⟩
            rcases h with (h | h) | h
            · exact absurd h a
            · exact Or.inl h
            · exact Or.inr (fun h' => h (Or.inr h'))
          · exact absurd h b
  · have g : d ≠ dartRev p := fun h => h1 (h ▸ hrp)
    have hn : (s.popL j p rest).isRY d = false ∨ ¬ d < 2 * (s.edges.length + 1) := by
      by_cases d0 : d = 2 * s.edges.length
      · subst d0; left; simp [MullinTriangulation.isRY, c0]
      · by_cases d1 : d = 2 * s.edges.length + 1
        · subst d1; left; simp [MullinTriangulation.isRY, c1]
        · right; omega
    have lhs : ¬ ((d < 2 * (s.edges.length + 1) ∧ (s.popL j p rest).isRY d = true) ∧
        (d ∈ rest ∨ dartRev d ∉ rest)) := by
      rintro ⟨⟨h1', h2'⟩, -⟩
      rcases hn with k | k
      · rw [k] at h2'; exact absurd h2' (by simp)
      · exact k h1'
    have rhs : ¬ (((d < 2 * s.edges.length ∧ s.isRY d = true) ∧
        (d ∈ p :: rest ∨ dartRev d ∉ p :: rest)) ∨ d = dartRev p) := by
      rintro (⟨⟨h1', -⟩, -⟩ | h)
      · exact h1 h1'
      · exact g h
    exact iff_of_false lhs rhs

end OrLSteps

/-! ### The dart that becomes oriented at a step -/

/-- The dart that becomes oriented at the step `x` from the stage `s`: the new red/yellow dart for a
push, the reverse of the popped red edge for a left pop, and the earlier of the two paired black
darts for a right pop; nothing for `e2` and for a purple push. -/
def newDart (s : MullinTriangulation) : Step → Option MDart
  | .e1 => some (Sum.inl (2 * s.edges.length))
  | .e2 => none
  | .n1 =>
    match s.lst with
    | p :: _ =>
      if s.dcol p = .red then some (Sum.inl (dartRev p)) else some (Sum.inl (2 * s.edges.length))
    | [] => some (Sum.inl (2 * s.edges.length))
  | .n2 =>
    match s.rst with
    | q :: _ =>
      if s.dcol q = .blue then (s.triOf (dartRev q)).map fun t => Sum.inr t.birth else none
    | [] => none

theorem inr_ne_contourDart_inl {s : MullinTriangulation} {x : Step} {d : ℕ} {b : ℕ}
    (h : contourDart s x = Sum.inl d) : (Sum.inr b : MDart) ≠ contourDart s x := by
  rw [h]; exact Sum.inr_ne_inl


theorem contour_single_inr (s : MullinTriangulation) {x : Step} (hx : s = MullinTriangulation.ofWalk [x])
    (hd : s.toData.dom = [Sum.inr 1]) : (Sum.inr 1 : MDart) ∈ s.toData.contour := by
  subst hx
  have hM := ofWalk_isMullin [x] (by simp)
  have hsz := ofWalk_size [x] (by simp)
  have hl := IsMullin.contour_length hM
  rw [hsz] at hl
  obtain ⟨d, hd'⟩ := List.length_eq_one_iff.1 (by simpa using hl)
  have := IsMullin.contour_subset_dom hM (d := d) (by rw [hd']; simp)
  rw [hd'] at *
  have hd0 : (MullinTriangulation.ofWalk [x]).toData.dom = [Sum.inr 1] := hd
  rw [hd0] at this
  simp only [List.mem_singleton] at this
  simp [this]

/-- every black dart of a stage lies in its contour (it is visited at the step that created it) -/
theorem inr_mem_contour (xs : List Step) (hxs : xs ≠ []) {b : ℕ}
    (hb : (Sum.inr b : MDart) ∈ (MullinTriangulation.ofWalk xs).mdarts) :
    (Sum.inr b : MDart) ∈ (MullinTriangulation.ofWalk xs).toData.contour := by
  induction xs using List.reverseRecOn with
  | nil => exact absurd rfl hxs
  | append_singleton xs x ih =>
    by_cases hxs' : xs = []
    · subst hxs'
      simp only [List.nil_append] at hb ⊢
      cases x
      · have := ofWalk_single_e1.1
        change (Sum.inr b : MDart) ∈ (MullinTriangulation.ofWalk [Step.e1]).toData.dom at hb
        rw [this] at hb; simp at hb
      · have := ofWalk_single_e2.1
        change (Sum.inr b : MDart) ∈ (MullinTriangulation.ofWalk [Step.e2]).toData.dom at hb
        rw [this] at hb
        simp only [List.mem_singleton, Sum.inr.injEq] at hb
        subst hb
        exact contour_single_inr (MullinTriangulation.ofWalk [Step.e2]) (x := Step.e2) rfl
          ofWalk_single_e2.1
      · have := ofWalk_single_n1.1
        change (Sum.inr b : MDart) ∈ (MullinTriangulation.ofWalk [Step.n1]).toData.dom at hb
        rw [this] at hb; simp at hb
      · have := ofWalk_single_n2.1
        change (Sum.inr b : MDart) ∈ (MullinTriangulation.ofWalk [Step.n2]).toData.dom at hb
        rw [this] at hb
        simp only [List.mem_singleton, Sum.inr.injEq] at hb
        subst hb
        exact contour_single_inr (MullinTriangulation.ofWalk [Step.n2]) (x := Step.n2) rfl
          ofWalk_single_n2.1
    · obtain ⟨hs, hE, hj⟩ := ofWalk_step_hyps hxs'
      have hcont := contour_ofWalk_append xs x hxs'
      rw [hcont, List.mem_append]
      rw [ofWalk_append_singleton] at hb
      by_cases hold : (Sum.inr b : MDart) ∈ (MullinTriangulation.ofWalk xs).mdarts
      · exact Or.inl (ih hxs' hold)
      · right
        have hold' : (Sum.inr b : MDart) ∉ (MullinTriangulation.ofWalk xs).toData.dom := hold
        rcases step_cases (MullinTriangulation.ofWalk xs) (xs.length + 1) x with
          ⟨rfl, hst⟩ | ⟨rfl, hst⟩ | ⟨rfl, p, rest, hl, hp, hst⟩ | ⟨rfl, hn, hst⟩ |
          ⟨rfl, q, rest, hr, hq, hst⟩ | ⟨rfl, hn, hst⟩
        · exfalso; rw [hst] at hb
          obtain ⟨h0, h1, -⟩ := pushL_toData hs hE hj (c := .red) (Or.inl rfl)
          have hb' : (Sum.inr b : MDart) ∈ ((MullinTriangulation.ofWalk xs).pushL (xs.length + 1) .red).toData.dom := hb
          rw [h1] at hb'
          rw [h0] at hold'
          simp [inlDarts, List.mem_append] at hb' hold'
          exact hold' hb'
        · rw [hst] at hb
          obtain ⟨h0, h1, -⟩ := pushR_toData hs hE hj (c := .blue) (Or.inl rfl)
          have hb' : (Sum.inr b : MDart) ∈ ((MullinTriangulation.ofWalk xs).pushR (xs.length + 1) .blue).toData.dom := hb
          rw [h1] at hb'
          rw [h0] at hold'
          simp [inlDarts, List.mem_append] at hb' hold'
          have : b = xs.length + 1 := by
            rcases hb' with h | h
            · exact absurd h hold'
            · exact h
          subst this
          simp [contourDart, hj]
        · exfalso; rw [hst] at hb
          obtain ⟨h0, -⟩ := popL_toData hs hE hj hl hp
          have hb' : (Sum.inr b : MDart) ∈ ((MullinTriangulation.ofWalk xs).popL (xs.length + 1) p rest).toData.dom := hb
          rw [h0] at hb'
          exact hold' hb'
        · exfalso; rw [hst] at hb
          obtain ⟨h0, h1, -⟩ := pushL_toData hs hE hj (c := .yellow) (Or.inr ⟨rfl, hn⟩)
          have hb' : (Sum.inr b : MDart) ∈ ((MullinTriangulation.ofWalk xs).pushL (xs.length + 1) .yellow).toData.dom := hb
          rw [h1] at hb'
          rw [h0] at hold'
          simp [inlDarts, List.mem_append] at hb' hold'
          exact hold' hb'
        · rw [hst] at hb
          obtain ⟨h0, h1, -⟩ := popR_toData hs hE hj hr hq
          have hb' : (Sum.inr b : MDart) ∈ ((MullinTriangulation.ofWalk xs).popR (xs.length + 1) q rest).toData.dom := hb
          rw [h1] at hb'
          rw [h0] at hold'
          simp [inlDarts, List.mem_append] at hb' hold'
          have : b = xs.length + 1 := by
            rcases hb' with h | h
            · exact absurd h hold'
            · exact h
          subst this
          simp [contourDart, hj]
        · rw [hst] at hb
          obtain ⟨h0, h1, -⟩ := pushR_toData hs hE hj (c := .purple) (Or.inr ⟨rfl, hn⟩)
          have hb' : (Sum.inr b : MDart) ∈ ((MullinTriangulation.ofWalk xs).pushR (xs.length + 1) .purple).toData.dom := hb
          rw [h1] at hb'
          rw [h0] at hold'
          simp [inlDarts, List.mem_append] at hb' hold'
          have : b = xs.length + 1 := by
            rcases hb' with h | h
            · exact absurd h hold'
            · exact h
          subst this
          simp [contourDart, hj]


/-- Right-hand side of the black-dart criterion, as a predicate on a stage and a contour. -/
def OrR (s : MullinTriangulation) (c : List MDart) (b : ℕ) : Prop :=
  (Sum.inr b : MDart) ∈ s.mdarts ∧ s.alp (Sum.inr b) ≠ Sum.inr b ∧
    c.idxOf (Sum.inr b) < c.idxOf (s.alp (Sum.inr b))

theorem orR_iff_of_old {s s' : MullinTriangulation} {c : List MDart} {e : MDart} {b : ℕ}
    (hb : (Sum.inr b : MDart) ∈ s.mdarts) (hb' : (Sum.inr b : MDart) ∈ s'.mdarts)
    (hal : s'.alp (Sum.inr b) = s.alp (Sum.inr b)) (he : (Sum.inr b : MDart) ≠ e)
    (he' : s.alp (Sum.inr b) ≠ e) : OrR s' (c ++ [e]) b ↔ OrR s c b := by
  unfold OrR
  rw [hal]
  refine ⟨fun h => ⟨hb, h.2.1, ?_⟩, fun h => ⟨hb', h.2.1, ?_⟩⟩
  · exact (idxOf_lt_snoc_iff c e _ _ he he').1 h.2.2
  · exact (idxOf_lt_snoc_iff c e _ _ he he').2 h.2.2

theorem orR_snoc_inl {s s' : MullinTriangulation} {c : List MDart} {e : MDart} {N : Option MDart}
    {b : ℕ} (he : ∃ d, e = Sum.inl d)
    (hdom : (Sum.inr b : MDart) ∈ s'.mdarts ↔ (Sum.inr b : MDart) ∈ s.mdarts)
    (hal : (Sum.inr b : MDart) ∈ s.mdarts → s'.alp (Sum.inr b) = s.alp (Sum.inr b))
    (hN : N ≠ some (Sum.inr b)) : OrR s' (c ++ [e]) b ↔ OrR s c b ∨ N = some (Sum.inr b) := by
  rw [or_iff_left hN]
  by_cases hb : (Sum.inr b : MDart) ∈ s.mdarts
  · obtain ⟨b', hb'⟩ := alp_inr_eq s b
    obtain ⟨d, rfl⟩ := he
    exact orR_iff_of_old hb (hdom.2 hb) (hal hb) (by simp) (by rw [hb']; simp)
  · constructor
    · intro h; exact absurd (hdom.1 h.1) hb
    · intro h; exact absurd h.1 hb

theorem orR_snoc_push {s s' : MullinTriangulation} {c : List MDart} {j0 b : ℕ} {N : Option MDart}
    (hs : WF s) (hnn : (Sum.inr j0 : MDart) ∉ s.mdarts)
    (hdom : (Sum.inr b : MDart) ∈ s'.mdarts ↔ ((Sum.inr b : MDart) ∈ s.mdarts ∨ b = j0))
    (hal : (Sum.inr b : MDart) ∈ s.mdarts → s'.alp (Sum.inr b) = s.alp (Sum.inr b))
    (hnew : b = j0 → s'.alp (Sum.inr j0) = Sum.inr j0)
    (hN : N = none) : OrR s' (c ++ [Sum.inr j0]) b ↔ OrR s c b ∨ N = some (Sum.inr b) := by
  rw [hN]
  simp only [reduceCtorEq, or_false]
  by_cases hb : (Sum.inr b : MDart) ∈ s.mdarts
  · have hne : b ≠ j0 := fun h => hnn (h ▸ hb)
    refine orR_iff_of_old hb (hdom.2 (Or.inl hb)) (hal hb) (by simp [hne]) ?_
    intro h
    have h2 := (hs.alp_mem hb).1
    rw [h] at h2
    exact hnn h2
  · by_cases hb2 : b = j0
    · subst hb2
      constructor
      · rintro ⟨-, h, -⟩; exact absurd (hnew rfl) h
      · intro h; exact absurd h.1 hb
    · constructor
      · intro h
        rcases hdom.1 h.1 with h' | h'
        · exact absurd h' hb
        · exact absurd h' hb2
      · intro h; exact absurd h.1 hb

/-- Black darts: the keystone for the step lemma, for a nonempty walk. -/
theorem mem_orientation_inr_snoc (xs : List Step) (hxs : xs ≠ []) (x : Step) (b : ℕ) :
    (Sum.inr b : MDart) ∈ orientation (xs ++ [x]) ↔
      (Sum.inr b : MDart) ∈ orientation xs ∨
        newDart (MullinTriangulation.ofWalk xs) x = some (Sum.inr b) := by
  obtain ⟨hs, hE, hj⟩ := ofWalk_step_hyps hxs
  have hcont := contour_ofWalk_append xs x hxs
  have hst0 := ofWalk_append_singleton xs x
  rw [mem_orientation_inr, mem_orientation_inr, hcont, hst0]
  set s := MullinTriangulation.ofWalk xs with hsdef
  have hM := ofWalk_isMullin xs hxs
  have hcsub : ∀ d ∈ s.toData.contour, d ∈ s.mdarts := fun d hd => IsMullin.contour_subset_dom hM hd
  have hOR : ∀ {c : List MDart} {s' : MullinTriangulation}, ((Sum.inr b : MDart) ∈ s'.mdarts ∧
      s'.alp (Sum.inr b) ≠ Sum.inr b ∧ c.idxOf (Sum.inr b) < c.idxOf (s'.alp (Sum.inr b))) ↔
      OrR s' c b := fun {_ _} => Iff.rfl
  rw [hOR, hOR]
  rcases step_cases s (xs.length + 1) x with ⟨rfl, hst⟩ | ⟨rfl, hst⟩ | ⟨rfl, p, rest, hl, hp, hst⟩ |
    ⟨rfl, hn, hst⟩ | ⟨rfl, q, rest, hr, hq, hst⟩ | ⟨rfl, hn, hst⟩
  · rw [hst]
    obtain ⟨h0, h1, halp, -⟩ := pushL_toData hs hE hj (c := .red) (Or.inl rfl)
    refine orR_snoc_inl ⟨_, rfl⟩ ?_ (fun hb => halp _ hb) (by simp [newDart])
    change (Sum.inr b : MDart) ∈ (s.pushL (xs.length + 1) .red).toData.dom ↔
      (Sum.inr b : MDart) ∈ s.toData.dom
    rw [h1, h0]; simp [inlDarts, List.mem_append]
  · rw [hst]
    obtain ⟨h0, h1, halp, hnw, -⟩ := pushR_toData hs hE hj (c := .blue) (Or.inl rfl)
    have e : contourDart s .e2 = Sum.inr (xs.length + 1) := by unfold contourDart; rw [← hj]
    rw [e]
    refine orR_snoc_push hs (inr_new_nmem hs hj) ?_ (fun hb => halp _ hb) (fun h => h ▸ hnw) rfl
    change (Sum.inr b : MDart) ∈ (s.pushR (xs.length + 1) .blue).toData.dom ↔
      (Sum.inr b : MDart) ∈ s.toData.dom ∨ _
    rw [h1, h0]; simp [inlDarts, List.mem_append]
  · rw [hst]
    obtain ⟨h0, halp, -⟩ := popL_toData hs hE hj hl hp
    refine orR_snoc_inl ⟨dartRev p, by simp [contourDart, hl, hp]⟩ ?_ (fun hb => halp _ hb)
      (by simp [newDart, hl, hp])
    change (Sum.inr b : MDart) ∈ (s.popL (xs.length + 1) p rest).toData.dom ↔
      (Sum.inr b : MDart) ∈ s.toData.dom
    rw [h0]
  · rw [hst]
    obtain ⟨h0, h1, halp, -⟩ := pushL_toData hs hE hj (c := .yellow) (Or.inr ⟨rfl, hn⟩)
    have hce : ∃ d, contourDart s .n1 = Sum.inl d := by
      cases hl : s.lst with
      | nil => exact ⟨2 * s.edges.length, by simp [contourDart, hl]⟩
      | cons p rest =>
        have : s.dcol p ≠ .red := hn p (by simp [hl])
        exact ⟨2 * s.edges.length, by simp [contourDart, hl, this]⟩
    have hnew : newDart s .n1 ≠ some (Sum.inr b) := by
      cases hl : s.lst with
      | nil => simp [newDart, hl]
      | cons p rest =>
        have : s.dcol p ≠ .red := hn p (by simp [hl])
        simp [newDart, hl, this]
    refine orR_snoc_inl hce ?_ (fun hb => halp _ hb) hnew
    change (Sum.inr b : MDart) ∈ (s.pushL (xs.length + 1) .yellow).toData.dom ↔
      (Sum.inr b : MDart) ∈ s.toData.dom
    rw [h1, h0]; simp [inlDarts, List.mem_append]
  · rw [hst]
    obtain ⟨h0, h1, hnone, hsome, -⟩ := popR_toData hs hE hj hr hq
    obtain ⟨t', ht'⟩ := hs.rst_triOf (q := q) (by rw [hr]; simp)
    obtain ⟨hmemb, hfix, halph0, halpn0, hrest⟩ := hsome t' ht'
    have halph : (s.popR (xs.length + 1) q rest).alp (Sum.inr t'.birth) = Sum.inr (xs.length + 1) :=
      halph0
    have halpn : (s.popR (xs.length + 1) q rest).alp (Sum.inr (xs.length + 1)) = Sum.inr t'.birth :=
      halpn0
    have hnn : (Sum.inr (xs.length + 1) : MDart) ∉ s.mdarts := inr_new_nmem hs hj
    have hnew : newDart s .n2 = some (Sum.inr t'.birth) := by simp [newDart, hr, hq, ht']
    have e : contourDart s .n2 = Sum.inr (xs.length + 1) := by unfold contourDart; rw [← hj]
    have hdom : (Sum.inr b : MDart) ∈ (s.popR (xs.length + 1) q rest).mdarts ↔
        ((Sum.inr b : MDart) ∈ s.mdarts ∨ b = xs.length + 1) := by
      change (Sum.inr b : MDart) ∈ (s.popR (xs.length + 1) q rest).toData.dom ↔
        (Sum.inr b : MDart) ∈ s.toData.dom ∨ _
      rw [h1, h0]; simp [inlDarts, List.mem_append]
    have hbirth : t'.birth < xs.length + 1 := by
      have := (hs.tri_birth_mem (triOf_mem ht').1).2.1
      omega
    have hbc : (Sum.inr t'.birth : MDart) ∈ s.toData.contour := inr_mem_contour xs hxs hmemb
    have hjc : (Sum.inr (xs.length + 1) : MDart) ∉ s.toData.contour := fun h => hnn (hcsub _ h)
    rw [e, hnew]
    by_cases hbt : b = t'.birth
    · subst hbt
      have h1' : OrR (s.popR (xs.length + 1) q rest) (s.toData.contour ++ [Sum.inr (xs.length + 1)])
          t'.birth := by
        refine ⟨hdom.2 (Or.inl hmemb), ?_, ?_⟩
        · rw [halph]; intro h; have := Sum.inr.inj h; omega
        · rw [halph, List.idxOf_append_of_mem hbc, List.idxOf_append_of_notMem hjc]
          have := List.idxOf_lt_length_of_mem hbc
          simp only [List.idxOf_cons_self]
          omega
      exact iff_of_true h1' (Or.inr rfl)
    · by_cases hbj : b = xs.length + 1
      · subst hbj
        have h1' : ¬ OrR (s.popR (xs.length + 1) q rest)
            (s.toData.contour ++ [Sum.inr (xs.length + 1)]) (xs.length + 1) := by
          rintro ⟨-, -, h⟩
          rw [halpn, List.idxOf_append_of_notMem hjc, List.idxOf_append_of_mem hbc] at h
          have := List.idxOf_lt_length_of_mem hbc
          omega
        have h2 : ¬ OrR s s.toData.contour (xs.length + 1) := fun h => hnn h.1
        have h3 : (some (Sum.inr t'.birth) : Option MDart) ≠ some (Sum.inr (xs.length + 1)) := by
          simp only [ne_eq, Option.some.injEq, Sum.inr.injEq]; omega
        exact iff_of_false h1' (by tauto)
      · have hn' : (some (Sum.inr t'.birth) : Option MDart) ≠ some (Sum.inr b) := by
          simp only [ne_eq, Option.some.injEq, Sum.inr.injEq]; exact fun h => hbt h.symm
        rw [or_iff_left hn']
        by_cases hb : (Sum.inr b : MDart) ∈ s.mdarts
        · refine orR_iff_of_old hb (hdom.2 (Or.inl hb)) (hrest _ hb (by simpa using hbt))
            (by simp [hbj]) ?_
          intro h
          have h2 := (hs.alp_mem hb).1
          rw [h] at h2
          exact hnn h2
        · constructor
          · intro h
            rcases hdom.1 h.1 with h' | h'
            · exact absurd h' hb
            · exact absurd h' hbj
          · intro h; exact absurd h.1 hb
  · rw [hst]
    obtain ⟨h0, h1, halp, hnw, -⟩ := pushR_toData hs hE hj (c := .purple) (Or.inr ⟨rfl, hn⟩)
    have e : contourDart s .n2 = Sum.inr (xs.length + 1) := by unfold contourDart; rw [← hj]
    have hnew : newDart s .n2 = none := by
      cases hr : s.rst with
      | nil => simp [newDart, hr]
      | cons q rest =>
        have : s.dcol q ≠ .blue := hn q (by simp [hr])
        simp [newDart, hr, this]
    rw [e]
    refine orR_snoc_push hs (inr_new_nmem hs hj) ?_ (fun hb => halp _ hb) (fun h => h ▸ hnw) hnew
    change (Sum.inr b : MDart) ∈ (s.pushR (xs.length + 1) .purple).toData.dom ↔
      (Sum.inr b : MDart) ∈ s.toData.dom ∨ _
    rw [h1, h0]; simp [inlDarts, List.mem_append]


/-- Red/yellow darts: the keystone of the step lemma (valid for every walk). -/
theorem mem_orientation_inl_snoc (xs : List Step) (x : Step) (d : ℕ) :
    (Sum.inl d : MDart) ∈ orientation (xs ++ [x]) ↔
      (Sum.inl d : MDart) ∈ orientation xs ∨
        newDart (MullinTriangulation.ofWalk xs) x = some (Sum.inl d) := by
  have hs := ofWalk_wf xs
  have hst0 := ofWalk_append_singleton xs x
  rw [mem_orientation_inl', mem_orientation_inl', hst0]
  set s := MullinTriangulation.ofWalk xs with hsdef
  rcases step_cases s (xs.length + 1) x with ⟨rfl, hst⟩ | ⟨rfl, hst⟩ | ⟨rfl, p, rest, hl, hp, hst⟩ |
    ⟨rfl, hn, hst⟩ | ⟨rfl, q, rest, hr, hq, hst⟩ | ⟨rfl, hn, hst⟩
  · rw [hst, orL_pushL hs _ (Or.inl rfl)]
    simp [newDart, eq_comm]
  · rw [hst, orL_pushR hs _ (Or.inl rfl)]
    simp [newDart]
  · rw [hst, orL_popL hs _ hl hp]
    simp [newDart, hl, hp, eq_comm]
  · rw [hst, orL_pushL hs _ (Or.inr rfl)]
    cases hl : s.lst with
    | nil => simp [newDart, hl, eq_comm]
    | cons p rest =>
      have : s.dcol p ≠ .red := hn p (by simp [hl])
      simp [newDart, hl, this, eq_comm]
  · rw [hst, orL_popR hs _ _ _]
    obtain ⟨t', ht'⟩ := hs.rst_triOf (q := q) (by rw [hr]; simp)
    simp [newDart, hr, hq, ht']
  · rw [hst, orL_pushR hs _ (Or.inr rfl)]
    cases hr : s.rst with
    | nil => simp [newDart, hr]
    | cons q rest =>
      have : s.dcol q ≠ .blue := hn q (by simp [hr])
      simp [newDart, hr, this]

theorem inr_not_mem_orientation_single (x : Step) (b : ℕ) :
    (Sum.inr b : MDart) ∉ orientation [x] := by
  rw [mem_orientation_inr]
  rintro ⟨hb, hne, -⟩
  cases x
  · have := ofWalk_single_e1.1
    change (Sum.inr b : MDart) ∈ (MullinTriangulation.ofWalk [Step.e1]).toData.dom at hb
    rw [this] at hb; simp at hb
  · have h1 := ofWalk_single_e2.1
    have h2 := ofWalk_single_e2.2.2.1
    change (Sum.inr b : MDart) ∈ (MullinTriangulation.ofWalk [Step.e2]).toData.dom at hb
    rw [h1] at hb h2
    simp only [List.mem_singleton, Sum.inr.injEq] at hb
    subst hb
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h2
    exact hne h2
  · have := ofWalk_single_n1.1
    change (Sum.inr b : MDart) ∈ (MullinTriangulation.ofWalk [Step.n1]).toData.dom at hb
    rw [this] at hb; simp at hb
  · have h1 := ofWalk_single_n2.1
    have h2 := ofWalk_single_n2.2.2.1
    change (Sum.inr b : MDart) ∈ (MullinTriangulation.ofWalk [Step.n2]).toData.dom at hb
    rw [h1] at hb h2
    simp only [List.mem_singleton, Sum.inr.injEq] at hb
    subst hb
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h2
    exact hne h2

/-- **One step of the orientation.**  The oriented darts of `xs ++ [x]` are those of `xs` and the
single new dart `newDart (ofWalk xs) x`. -/
theorem mem_orientation_snoc (xs : List Step) (x : Step) (d : MDart) :
    d ∈ orientation (xs ++ [x]) ↔
      d ∈ orientation xs ∨ newDart (MullinTriangulation.ofWalk xs) x = some d := by
  cases d with
  | inl d => exact mem_orientation_inl_snoc xs x d
  | inr b =>
    by_cases hxs : xs = []
    · subst hxs
      have h1 := inr_not_mem_orientation_single x b
      have h2 : newDart (MullinTriangulation.ofWalk []) x ≠ some (Sum.inr b) := by
        cases x <;> simp [newDart, MullinTriangulation.ofWalk, MullinTriangulation.init]
      simp only [List.nil_append]
      rw [orientation_nil]
      simp [h1, h2]
    · exact mem_orientation_inr_snoc xs hxs x b

end DirectedUST.Mullin
