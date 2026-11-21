module

public import DirectedUST.Infrastructure.Mullin.Procedure.Lookup

/-!
# Boundary stacks of the Mullin procedure and Lemma 2.3 (packet P1)

* `lemma_2_3` (`lem:2.3`, `paper.txt:L943-955`): the left stack of `ofWalk xs` is
  `red^c yellow^d` with `c = L(n) - min L`, `d = - min L`, and the right stack is
  `blue^c purple^d` with `c = R(n) - min R`, `d = - min R`; hence the four boundary arcs
  `#∂_{LL}`, `#∂_{LR}`, `#∂_{UL}`, `#∂_{UR}` have lengths `-min L`, `-min R`, `L(n) - min L`,
  `R(n) - min R`.  The running minima are `walkMinL`, `walkMinR`.
* The part of the stack dictionary of the design that is a statement about `ofWalk` alone:
  `toData_vidx`, `toData_c2`, `toData_dom`, `ofWalk_vidx`.  The identification of
  `toData.baSeg` and `toData.halves` with the stacks needs the surgery lemma (`nextFrom` along
  the boundary corners), which is the content of packet P2 and is not proved here.
-/

@[expose] public section

open DirectedUST

namespace DirectedUST.Mullin

/-! ### Walk positions -/

/-- one increment of the walk position -/
def posStep (p : ℤ × ℤ) (x : Step) : ℤ × ℤ := (p.1 + x.vec.1, p.2 + x.vec.2)

theorem listWalkAt_eq_foldl (xs : List Step) (j : ℕ) :
    listWalkAt xs j = (xs.take j).foldl posStep (0, 0) := by
  unfold listWalkAt walkPos
  simp [List.getLastD_eq_getLast?, List.getLast?_scanl]
  rfl

theorem listWalkAt_snoc_le (xs : List Step) (x : Step) {j : ℕ} (hj : j ≤ xs.length) :
    listWalkAt (xs ++ [x]) j = listWalkAt xs j := by
  rw [listWalkAt_eq_foldl, listWalkAt_eq_foldl, List.take_append_of_le_length hj]

theorem listWalkAt_snoc_succ (xs : List Step) (x : Step) :
    listWalkAt (xs ++ [x]) (xs.length + 1) = posStep (listWalkAt xs xs.length) x := by
  rw [listWalkAt_eq_foldl, listWalkAt_eq_foldl]
  have h1 : (xs ++ [x]).take (xs.length + 1) = xs ++ [x] := List.take_of_length_le (by simp)
  rw [h1, List.take_length, List.foldl_append]
  rfl

theorem inf'_range_succ (f : ℕ → ℤ) (n : ℕ) :
    (Finset.range (n + 2)).inf' ⟨0, by simp⟩ f =
      min ((Finset.range (n + 1)).inf' ⟨0, by simp⟩ f) (f (n + 1)) := by
  apply le_antisymm
  · refine le_min (Finset.inf'_mono f (fun b hb => ?_) _) (Finset.inf'_le f (by simp))
    simp at hb ⊢; omega
  · refine Finset.le_inf' _ _ (fun b hb => ?_)
    simp only [Finset.mem_range] at hb
    by_cases h : b < n + 1
    · exact le_trans (min_le_left _ _) (Finset.inf'_le f (by simpa using h))
    · have : b = n + 1 := by omega
      rw [this]; exact min_le_right _ _

/-! ### Stack invariants -/

/-- The colour pattern `a^c b^d` of a boundary stack with `c = Ln - mn` and `d = -mn`, where `Ln`
is the current value of a coordinate of the walk and `mn` its running minimum. -/
def StackInv (a b : EdgeColor) (m : List EdgeColor) (Ln mn : ℤ) : Prop :=
  ∃ c d : ℕ, m = List.replicate c a ++ List.replicate d b ∧ (c : ℤ) = Ln - mn ∧ (d : ℤ) = -mn

theorem StackInv.le {a b : EdgeColor} {m : List EdgeColor} {Ln mn : ℤ} (h : StackInv a b m Ln mn) :
    mn ≤ Ln := by
  obtain ⟨c, d, -, h1, -⟩ := h
  omega

theorem StackInv.stay {a b : EdgeColor} {m : List EdgeColor} {Ln mn : ℤ}
    (h : StackInv a b m Ln mn) : StackInv a b m Ln (min mn Ln) := by
  rw [min_eq_left h.le]; exact h

theorem StackInv.push_up {a b : EdgeColor} {m : List EdgeColor} {Ln mn : ℤ}
    (h : StackInv a b m Ln mn) : StackInv a b (a :: m) (Ln + 1) (min mn (Ln + 1)) := by
  have := h.le
  rw [min_eq_left (by omega)]
  obtain ⟨c, d, rfl, h1, h2⟩ := h
  exact ⟨c + 1, d, by simp [List.replicate_succ], by omega, h2⟩

theorem StackInv.pop {a b : EdgeColor} {m m' : List EdgeColor} {Ln mn : ℤ} (hab : a ≠ b)
    (h : StackInv a b m Ln mn) (hm : m = a :: m') : StackInv a b m' (Ln - 1) (min mn (Ln - 1)) := by
  obtain ⟨c, d, rfl, h1, h2⟩ := h
  cases c with
  | zero =>
    cases d with
    | zero => simp at hm
    | succ d => simp [List.replicate_succ] at hm; exact absurd hm.1.symm hab
  | succ c =>
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at hm
    subst hm
    rw [min_eq_left (by push_cast at h1; omega)]
    exact ⟨c, d, rfl, by push_cast at h1; omega, h2⟩

theorem StackInv.push_down {a b : EdgeColor} {m : List EdgeColor} {Ln mn : ℤ}
    (h : StackInv a b m Ln mn) (hm : ∀ x ∈ m.head?, x ≠ a) :
    StackInv a b (b :: m) (Ln - 1) (min mn (Ln - 1)) := by
  obtain ⟨c, d, rfl, h1, h2⟩ := h
  cases c with
  | zero =>
    have hc : (0 : ℤ) = Ln - mn := by simpa using h1
    rw [show min mn (Ln - 1) = Ln - 1 by omega]
    exact ⟨0, d + 1, by simp [List.replicate_succ], by omega, by omega⟩
  | succ c =>
    exfalso
    exact hm a (by simp [List.replicate_succ]) rfl

/-! ### The stacks after one step -/

theorem map_dcol_of_edges_append (s s' : MullinTriangulation) (new : List TEdge)
    (h : s'.edges = s.edges ++ new) {l : List ℕ} (hl : ∀ d ∈ l, d < 2 * s.edges.length) :
    l.map s'.dcol = l.map s.dcol :=
  List.map_congr_left (fun x hx => dcol_of_edges_append s s' new h (by have := hl x hx; omega))

theorem WF.pushL_maps {s : MullinTriangulation} (hs : WF s) (j : ℕ) (c : EdgeColor) :
    (s.pushL j c).lst.map (s.pushL j c).dcol = c :: s.lst.map s.dcol ∧
    (s.pushL j c).rst.map (s.pushL j c).dcol = s.rst.map s.dcol := by
  have e' : (s.pushL j c).edges = s.edges ++ [⟨c, s.dtail s.act, s.vred.length, j⟩,
      ⟨.green, s.vred.length, s.dhead s.act, j⟩] := rfl
  obtain ⟨n00, -⟩ := new_dart0 s (s.pushL j c) _ _ e'
  refine ⟨?_, map_dcol_of_edges_append s _ _ e' hs.rst_lt⟩
  rw [show (s.pushL j c).lst = 2 * s.edges.length :: s.lst from rfl, List.map_cons, n00,
    map_dcol_of_edges_append s _ _ e' hs.lst_lt]

theorem WF.pushR_maps {s : MullinTriangulation} (hs : WF s) (j : ℕ) (c : EdgeColor) :
    (s.pushR j c).lst.map (s.pushR j c).dcol = s.lst.map s.dcol ∧
    (s.pushR j c).rst.map (s.pushR j c).dcol = c :: s.rst.map s.dcol := by
  have e' : (s.pushR j c).edges = s.edges ++ [⟨c, s.vred.length, s.dhead s.act, j⟩,
      ⟨.green, s.dtail s.act, s.vred.length, j⟩] := rfl
  obtain ⟨n00, -⟩ := new_dart0 s (s.pushR j c) _ _ e'
  refine ⟨map_dcol_of_edges_append s _ _ e' hs.lst_lt, ?_⟩
  rw [show (s.pushR j c).rst = 2 * s.edges.length :: s.rst from rfl, List.map_cons, n00,
    map_dcol_of_edges_append s _ _ e' hs.rst_lt]

theorem WF.popL_maps {s : MullinTriangulation} (hs : WF s) (j p : ℕ) (rest : List ℕ)
    (hl : s.lst = p :: rest) :
    (s.popL j p rest).lst.map (s.popL j p rest).dcol = rest.map s.dcol ∧
    (s.popL j p rest).rst.map (s.popL j p rest).dcol = s.rst.map s.dcol := by
  have e' : (s.popL j p rest).edges = s.edges ++ [⟨.green, s.dtail p, s.dhead s.act, j⟩] := rfl
  refine ⟨?_, map_dcol_of_edges_append s _ _ e' hs.rst_lt⟩
  exact map_dcol_of_edges_append s _ _ e' (l := rest) (fun d hd => hs.lst_lt d (by rw [hl]; simp [hd]))

theorem WF.popR_maps {s : MullinTriangulation} (hs : WF s) (j q : ℕ) (rest : List ℕ)
    (hr : s.rst = q :: rest) :
    (s.popR j q rest).lst.map (s.popR j q rest).dcol = s.lst.map s.dcol ∧
    (s.popR j q rest).rst.map (s.popR j q rest).dcol = rest.map s.dcol := by
  have e' : (s.popR j q rest).edges = s.edges ++ [⟨.green, s.dtail s.act, s.dhead q, j⟩] := rfl
  refine ⟨map_dcol_of_edges_append s _ _ e' hs.lst_lt, ?_⟩
  exact map_dcol_of_edges_append s _ _ e' (l := rest) (fun d hd => hs.rst_lt d (by rw [hr]; simp [hd]))

/-! ### Running minima -/

/-- The running minimum `min_{0 ≤ j ≤ n} L(j)` of the first coordinate of the walk `xs`. -/
def walkMinL (xs : List Step) : ℤ :=
  (Finset.range (xs.length + 1)).inf' ⟨0, by simp⟩ (fun j => (listWalkAt xs j).1)

/-- The running minimum `min_{0 ≤ j ≤ n} R(j)` of the second coordinate of the walk `xs`. -/
def walkMinR (xs : List Step) : ℤ :=
  (Finset.range (xs.length + 1)).inf' ⟨0, by simp⟩ (fun j => (listWalkAt xs j).2)

theorem walkMinL_snoc (xs : List Step) (x : Step) :
    walkMinL (xs ++ [x]) = min (walkMinL xs) ((listWalkAt xs xs.length).1 + x.vec.1) := by
  unfold walkMinL
  simp only [List.length_append, List.length_singleton]
  rw [inf'_range_succ (fun j => (listWalkAt (xs ++ [x]) j).1) xs.length]
  have h1 : (Finset.range (xs.length + 1)).inf' ⟨0, by simp⟩
      (fun j => (listWalkAt (xs ++ [x]) j).1) =
      (Finset.range (xs.length + 1)).inf' ⟨0, by simp⟩ (fun j => (listWalkAt xs j).1) := by
    refine Finset.inf'_congr ⟨0, by simp⟩ rfl (fun j hj => ?_)
    simp only [Finset.mem_range] at hj
    rw [listWalkAt_snoc_le xs x (by omega)]
  rw [h1, listWalkAt_snoc_succ]
  rfl

theorem walkMinR_snoc (xs : List Step) (x : Step) :
    walkMinR (xs ++ [x]) = min (walkMinR xs) ((listWalkAt xs xs.length).2 + x.vec.2) := by
  unfold walkMinR
  simp only [List.length_append, List.length_singleton]
  rw [inf'_range_succ (fun j => (listWalkAt (xs ++ [x]) j).2) xs.length]
  have h1 : (Finset.range (xs.length + 1)).inf' ⟨0, by simp⟩
      (fun j => (listWalkAt (xs ++ [x]) j).2) =
      (Finset.range (xs.length + 1)).inf' ⟨0, by simp⟩ (fun j => (listWalkAt xs j).2) := by
    refine Finset.inf'_congr ⟨0, by simp⟩ rfl (fun j hj => ?_)
    simp only [Finset.mem_range] at hj
    rw [listWalkAt_snoc_le xs x (by omega)]
  rw [h1, listWalkAt_snoc_succ]
  rfl

theorem listWalkAt_snoc_length_fst (xs : List Step) (x : Step) :
    (listWalkAt (xs ++ [x]) (xs ++ [x]).length).1 = (listWalkAt xs xs.length).1 + x.vec.1 := by
  simp only [List.length_append, List.length_singleton]
  rw [listWalkAt_snoc_succ]; rfl

theorem listWalkAt_snoc_length_snd (xs : List Step) (x : Step) :
    (listWalkAt (xs ++ [x]) (xs ++ [x]).length).2 = (listWalkAt xs xs.length).2 + x.vec.2 := by
  simp only [List.length_append, List.length_singleton]
  rw [listWalkAt_snoc_succ]; rfl

theorem walkMinL_nil : walkMinL [] = 0 := by
  simp [walkMinL, listWalkAt_eq_foldl]

theorem walkMinR_nil : walkMinR [] = 0 := by
  simp [walkMinR, listWalkAt_eq_foldl]

theorem listWalkAt_nil_length : listWalkAt [] ([] : List Step).length = (0, 0) := by
  simp [listWalkAt_eq_foldl]

/-- The left stack is `red^c yellow^d` with `c = L(n) - min L` and `d = - min L`. -/
theorem ofWalk_lst_inv (xs : List Step) :
    StackInv .red .yellow ((MullinTriangulation.ofWalk xs).lst.map
      (MullinTriangulation.ofWalk xs).dcol) (listWalkAt xs xs.length).1 (walkMinL xs) := by
  induction xs using List.reverseRecOn with
  | nil =>
    rw [walkMinL_nil, listWalkAt_nil_length]
    exact ⟨0, 0, rfl, by simp, by simp⟩
  | append_singleton xs x ih =>
    have hs := ofWalk_wf xs
    rw [ofWalk_append_singleton, walkMinL_snoc, listWalkAt_snoc_length_fst]
    generalize hS : MullinTriangulation.ofWalk xs = s at *
    generalize xs.length + 1 = j
    cases x with
    | e1 =>
      have := ih.push_up
      simp only [Step.vec] at this ⊢
      show StackInv .red .yellow ((s.pushL j .red).lst.map (s.pushL j .red).dcol) _ _
      rw [(hs.pushL_maps j .red).1]
      exact this
    | e2 =>
      simp only [Step.vec, add_zero]
      show StackInv .red .yellow ((s.pushR j .blue).lst.map (s.pushR j .blue).dcol) _ _
      rw [(hs.pushR_maps j .blue).1]
      exact ih.stay
    | n1 =>
      simp only [Step.vec] at ⊢
      simp only [MullinTriangulation.step]
      cases hl : s.lst with
      | nil =>
        simp only
        rw [(hs.pushL_maps j .yellow).1, hl]
        rw [hl] at ih
        exact ih.push_down (by simp)
      | cons p rest =>
        simp only
        by_cases hp : s.dcol p = .red
        · simp only [hp, ↓reduceIte]
          rw [(hs.popL_maps j p rest hl).1]
          rw [hl] at ih
          refine ih.pop (by decide) ?_
          simp [hp]
        · simp only [hp, ↓reduceIte]
          rw [(hs.pushL_maps j .yellow).1, hl]
          rw [hl] at ih
          exact ih.push_down (by simpa using hp)
    | n2 =>
      simp only [Step.vec, add_zero]
      simp only [MullinTriangulation.step]
      cases hr : s.rst with
      | nil =>
        simp only
        rw [(hs.pushR_maps j .purple).1]
        exact ih.stay
      | cons q rest =>
        simp only
        by_cases hq : s.dcol q = .blue
        · simp only [hq, ↓reduceIte]
          rw [(hs.popR_maps j q rest hr).1]
          exact ih.stay
        · simp only [hq, ↓reduceIte]
          rw [(hs.pushR_maps j .purple).1]
          exact ih.stay

/-- The right stack is `blue^c purple^d` with `c = R(n) - min R` and `d = - min R`. -/
theorem ofWalk_rst_inv (xs : List Step) :
    StackInv .blue .purple ((MullinTriangulation.ofWalk xs).rst.map
      (MullinTriangulation.ofWalk xs).dcol) (listWalkAt xs xs.length).2 (walkMinR xs) := by
  induction xs using List.reverseRecOn with
  | nil =>
    rw [walkMinR_nil, listWalkAt_nil_length]
    exact ⟨0, 0, rfl, by simp, by simp⟩
  | append_singleton xs x ih =>
    have hs := ofWalk_wf xs
    rw [ofWalk_append_singleton, walkMinR_snoc, listWalkAt_snoc_length_snd]
    generalize hS : MullinTriangulation.ofWalk xs = s at *
    generalize xs.length + 1 = j
    cases x with
    | e1 =>
      simp only [Step.vec, add_zero]
      show StackInv .blue .purple ((s.pushL j .red).rst.map (s.pushL j .red).dcol) _ _
      rw [(hs.pushL_maps j .red).2]
      exact ih.stay
    | e2 =>
      have := ih.push_up
      simp only [Step.vec] at this ⊢
      show StackInv .blue .purple ((s.pushR j .blue).rst.map (s.pushR j .blue).dcol) _ _
      rw [(hs.pushR_maps j .blue).2]
      exact this
    | n1 =>
      simp only [Step.vec, add_zero]
      simp only [MullinTriangulation.step]
      cases hl : s.lst with
      | nil =>
        simp only
        rw [(hs.pushL_maps j .yellow).2]
        exact ih.stay
      | cons p rest =>
        simp only
        by_cases hp : s.dcol p = .red
        · simp only [hp, ↓reduceIte]
          rw [(hs.popL_maps j p rest hl).2]
          exact ih.stay
        · simp only [hp, ↓reduceIte]
          rw [(hs.pushL_maps j .yellow).2]
          exact ih.stay
    | n2 =>
      simp only [Step.vec] at ⊢
      simp only [MullinTriangulation.step]
      cases hr : s.rst with
      | nil =>
        simp only
        rw [(hs.pushR_maps j .purple).2, hr]
        rw [hr] at ih
        exact ih.push_down (by simp)
      | cons q rest =>
        simp only
        by_cases hq : s.dcol q = .blue
        · simp only [hq, ↓reduceIte]
          rw [(hs.popR_maps j q rest hr).2]
          rw [hr] at ih
          refine ih.pop (by decide) ?_
          simp [hq]
        · simp only [hq, ↓reduceIte]
          rw [(hs.pushR_maps j .purple).2, hr]
          rw [hr] at ih
          exact ih.push_down (by simpa using hq)

theorem length_filter_dcol (s : MullinTriangulation) (l : List ℕ) (c : EdgeColor) :
    (l.filter fun d => s.dcol d = c).length = (l.map s.dcol).count c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : s.dcol a = c
    · simp [List.filter, List.count_cons, h, ih]
    · simp [List.filter, List.count_cons, h, ih]

theorem StackInv.count_fst {a b : EdgeColor} {m : List EdgeColor} {Ln mn : ℤ} (hab : a ≠ b)
    (h : StackInv a b m Ln mn) : (m.count a : ℤ) = Ln - mn := by
  obtain ⟨c, d, rfl, h1, h2⟩ := h
  have hba : b ≠ a := hab.symm
  simp [List.count_append, List.count_replicate, hab, hba, h1]

theorem StackInv.count_snd {a b : EdgeColor} {m : List EdgeColor} {Ln mn : ℤ} (hab : a ≠ b)
    (h : StackInv a b m Ln mn) : (m.count b : ℤ) = -mn := by
  obtain ⟨c, d, rfl, h1, h2⟩ := h
  have hba : b ≠ a := hab.symm
  simp [List.count_append, List.count_replicate, hab, hba, h2]

/-- **Lemma 2.3** (`lem:2.3`, `paper.txt:L943-955`): the lengths of the yellow (lower-left),
purple (lower-right), red (upper-left) and blue (upper-right) boundary arcs of the Mullin
triangulation `t_n` of the walk `Z = (L, R)` are `-min L`, `-min R`, `L(n) - min L`,
`R(n) - min R`. -/
theorem lemma_2_3 (xs : List Step) :
    (((MullinTriangulation.ofWalk xs).lowerLeft.length : ℕ) : ℤ) = -walkMinL xs ∧
    ((((MullinTriangulation.ofWalk xs).rst.filter
      fun d => (MullinTriangulation.ofWalk xs).dcol d = .purple).length : ℕ) : ℤ) = -walkMinR xs ∧
    ((((MullinTriangulation.ofWalk xs).lst.filter
      fun d => (MullinTriangulation.ofWalk xs).dcol d = .red).length : ℕ) : ℤ) =
        (listWalkAt xs xs.length).1 - walkMinL xs ∧
    (((MullinTriangulation.ofWalk xs).upperRight.length : ℕ) : ℤ) =
        (listWalkAt xs xs.length).2 - walkMinR xs := by
  have hl := ofWalk_lst_inv xs
  have hr := ofWalk_rst_inv xs
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold MullinTriangulation.lowerLeft
    rw [List.filter_reverse, List.length_reverse, length_filter_dcol]
    exact (hl.count_snd (by decide))
  · rw [length_filter_dcol]
    exact (hr.count_snd (by decide))
  · rw [length_filter_dcol]
    exact (hl.count_fst (by decide))
  · unfold MullinTriangulation.upperRight
    rw [length_filter_dcol]
    exact (hr.count_fst (by decide))

/-! ### The data of `toData` that does not depend on the surgery lemma -/

theorem toData_vidx (s : MullinTriangulation) : s.toData.vidx = s.lowerLeft.length := rfl

theorem toData_c2 (s : MullinTriangulation) : s.toData.c2 = s.endM := rfl

theorem toData_dom (s : MullinTriangulation) : s.toData.dom = s.mdarts := rfl

/-- `vidx` of the Mullin map of a walk is `- min L` (Lemma 2.3, yellow arc). -/
theorem ofWalk_vidx (xs : List Step) :
    (((MullinTriangulation.ofWalk xs).toData.vidx : ℕ) : ℤ) = -walkMinL xs :=
  (lemma_2_3 xs).1

end DirectedUST.Mullin
