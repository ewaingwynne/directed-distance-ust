module

public import DirectedUST.Infrastructure.Mullin.Procedure.Contour
public import DirectedUST.Infrastructure.Mullin.Procedure.EncodingWalk
public import DirectedUST.Infrastructure.Mullin.Procedure.SurgeryDict
public import DirectedUST.Frozen.MullinMap.Orientation
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_headM
public import DirectedUST.Infrastructure.Mullin.Infinite.Prefix

/-!
# Orientation monotonicity across prefixes (packet INF-A4)

`step_facts` collects what one step of the Mullin procedure does to the old darts (domain, tree
indicator, `alp` away from fixed points, `tailM`, left stack).  `orient_step_mono` is the abstract
statement that an oriented dart of a Mullin map stays oriented in an append-only extension whose
contour grows by one dart and whose boundary arc only gains new darts (all old tree darts keep
their orientation because `alp` never maps a boundary dart into the boundary).  The four theorems
`orientation_prefix_mono`, `tailM_prefix_stable`, `headM_prefix_stable`, `arr_prefix_mono` follow by
induction on the prefix length.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {s s' : MullinTriangulation}

theorem AppendOnly.tailM_old {new : List TEdge} {T : TTri} (hs : WF s) (ho : AppendOnly s s' new T)
    {d : MDart} (hd : d ∈ s.mdarts) : s'.tailM d = s.tailM d := by
  rcases mem_mdarts_cases hd with ⟨d0, rfl, hlt, -⟩ | ⟨t, ht, rfl, -⟩
  · simp only [MullinTriangulation.tailM]
    exact ho.dtail_old hlt
  · obtain ⟨h1, h2, h3⟩ := hs.tri_birth_mem ht
    simp only [MullinTriangulation.tailM]
    rw [ho.tri_old h1 h2, h3, ho.redV_old hs ht]

/-- One-step facts for the Mullin procedure, in the form consumed by the orientation lemmas. -/
theorem step_facts (hs : WF s) (hE : 2 ≤ s.edges.length) {j : ℕ} (hj : j = s.tris.length + 1)
    (x : Step) :
    (∀ d ∈ s.mdarts, d ∈ (s.step j x).mdarts) ∧
    (∀ d ∈ s.mdarts, (s.step j x).toData.tree d = s.toData.tree d) ∧
    (∀ d ∈ s.mdarts, s.toData.alp d ≠ d → (s.step j x).toData.alp d = s.toData.alp d) ∧
    (∀ d ∈ s.mdarts, (s.step j x).tailM d = s.tailM d) ∧
    (∀ q ∈ (s.step j x).lst, q ∈ s.lst ∨ 2 * s.edges.length ≤ q) := by
  rcases step_cases s j x with ⟨rfl, hst⟩ | ⟨rfl, hst⟩ | ⟨rfl, p, rest, hl, hp, hst⟩ |
    ⟨rfl, hn, hst⟩ | ⟨rfl, q, rest, hr, hq, hst⟩ | ⟨rfl, hn, hst⟩
  · rw [hst]
    obtain ⟨h0, h1, ha, -, -, ht, -⟩ := pushL_toData hs hE hj (c := .red) (Or.inl rfl)
    refine ⟨fun d h => ?_, ht, fun d h _ => ha d h,
      fun d h => (pushL_appendOnly s j .red).tailM_old hs h, ?_⟩
    · have h' : d ∈ s.toData.dom := h
      rw [h0] at h'
      show d ∈ (s.pushL j .red).toData.dom
      rw [h1]; simp only [List.mem_append] at h' ⊢; tauto
    · intro q hq
      simp only [MullinTriangulation.pushL, List.mem_cons] at hq
      rcases hq with rfl | hq
      · right; exact le_refl _
      · left; exact hq
  · rw [hst]
    obtain ⟨h0, h1, ha, -, ht, -⟩ := pushR_toData hs hE hj (c := .blue) (Or.inl rfl)
    refine ⟨fun d h => ?_, ht, fun d h _ => ha d h,
      fun d h => (pushR_appendOnly s j .blue).tailM_old hs h, ?_⟩
    · have h' : d ∈ s.toData.dom := h
      rw [h0] at h'
      show d ∈ (s.pushR j .blue).toData.dom
      rw [h1]; simp only [List.mem_append] at h' ⊢; tauto
    · intro q hq; left; simpa [MullinTriangulation.pushR] using hq
  · rw [hst]
    obtain ⟨h0, ha, -, ht, -⟩ := popL_toData hs hE hj hl hp
    refine ⟨fun d h => ?_, ht, fun d h _ => ha d h,
      fun d h => (popL_appendOnly s j p rest).tailM_old hs h, ?_⟩
    · show d ∈ (s.popL j p rest).toData.dom
      rw [h0]; exact h
    · intro q hq; left
      simp only [MullinTriangulation.popL] at hq
      rw [hl]; exact List.mem_cons_of_mem _ hq
  · rw [hst]
    obtain ⟨h0, h1, ha, -, -, ht, -⟩ := pushL_toData hs hE hj (c := .yellow) (Or.inr ⟨rfl, hn⟩)
    refine ⟨fun d h => ?_, ht, fun d h _ => ha d h,
      fun d h => (pushL_appendOnly s j .yellow).tailM_old hs h, ?_⟩
    · have h' : d ∈ s.toData.dom := h
      rw [h0] at h'
      show d ∈ (s.pushL j .yellow).toData.dom
      rw [h1]; simp only [List.mem_append] at h' ⊢; tauto
    · intro q hq
      simp only [MullinTriangulation.pushL, List.mem_cons] at hq
      rcases hq with rfl | hq
      · right; exact le_refl _
      · left; exact hq
  · rw [hst]
    obtain ⟨h0, h1, hn0, hs1, ht, -⟩ := popR_toData hs hE hj hr hq
    refine ⟨fun d h => ?_, ht, fun d h hne => ?_,
      fun d h => (popR_appendOnly s j q rest).tailM_old hs h, ?_⟩
    · have h' : d ∈ s.toData.dom := h
      rw [h0] at h'
      show d ∈ (s.popR j q rest).toData.dom
      rw [h1]; simp only [List.mem_append] at h' ⊢; tauto
    · cases htr : s.triOf (dartRev q) with
      | none => exact (hn0 htr).2 d h
      | some t' =>
        obtain ⟨-, hfix, -, -, hrest⟩ := hs1 t' htr
        by_cases hd : d = Sum.inr t'.birth
        · exact absurd (hd ▸ hfix) hne
        · exact hrest d h hd
    · intro q' hq'; left; simpa [MullinTriangulation.popR] using hq'
  · rw [hst]
    obtain ⟨h0, h1, ha, -, ht, -⟩ := pushR_toData hs hE hj (c := .purple) (Or.inr ⟨rfl, hn⟩)
    refine ⟨fun d h => ?_, ht, fun d h _ => ha d h,
      fun d h => (pushR_appendOnly s j .purple).tailM_old hs h, ?_⟩
    · have h' : d ∈ s.toData.dom := h
      rw [h0] at h'
      show d ∈ (s.pushR j .purple).toData.dom
      rw [h1]; simp only [List.mem_append] at h' ⊢; tauto
    · intro q hq; left; simpa [MullinTriangulation.pushR] using hq


/-- Abstract one-step monotonicity of the orientation `MData.orient`: an oriented dart stays oriented
and keeps its edge partner. -/
theorem orient_step_mono {D : Type} [DecidableEq D] {m m' : MData D} (hM : m.IsMullin) {e : D}
    (hdom : ∀ d ∈ m.dom, d ∈ m'.dom) (htree : ∀ d ∈ m.dom, m'.tree d = m.tree d)
    (halp : ∀ d ∈ m.dom, m.alp d ≠ d → m'.alp d = m.alp d)
    (hc : m'.contour = m.contour ++ [e]) (hba : ∀ b ∈ m'.baSeg, b ∈ m.baSeg ∨ b ∉ m.dom)
    {d : D} (hd : d ∈ m.orient) : d ∈ m'.orient ∧ m'.alp d = m.alp d := by
  simp only [MData.orient, List.mem_filter] at hd
  obtain ⟨hdd, hP⟩ := hd
  have hald : m.alp d ∈ m.dom := hM.alp_mem hdd
  have hne : m.alp d ≠ d := by
    by_cases ht : m.tree d = true
    · exact hM.alp_ne_of_tree hdd ht
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hP
      simpa using (Bool.and_eq_true_iff.1 hP).1
  have hal : m'.alp d = m.alp d := halp d hdd hne
  refine ⟨?_, hal⟩
  simp only [MData.orient, List.mem_filter]
  refine ⟨hdom d hdd, ?_⟩
  rw [hal, htree d hdd, hc]
  by_cases ht : m.tree d = true
  · simp only [ht, ↓reduceIte] at hP ⊢
    have hP' : d ∈ m.baSeg ∨ m.alp d ∉ m.baSeg := by simpa using hP
    suffices h : d ∈ m'.baSeg ∨ m.alp d ∉ m'.baSeg by simpa using h
    by_cases hb : d ∈ m'.baSeg
    · exact Or.inl hb
    · right
      intro hb'
      rcases hba _ hb' with h1 | h1
      · rcases hP' with h2 | h2
        · exact alp_ba_ne_ba hM h2 h1 rfl
        · exact h2 h1
      · exact h1 hald
  · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hP ⊢
    have hlt := (Bool.and_eq_true_iff.1 hP).2
    have hlt' : List.idxOf d m.contour < List.idxOf (m.alp d) m.contour := by simpa using hlt
    have hdc : d ∈ m.contour := by
      by_contra hn
      have := List.idxOf_of_notMem hn
      have := List.idxOf_le_length (a := m.alp d) (l := m.contour)
      omega
    have hlen := List.idxOf_lt_length_of_mem hdc
    rw [Bool.and_eq_true_iff]
    refine ⟨by simpa using hne, ?_⟩
    rw [List.idxOf_append_of_mem hdc]
    by_cases hac : m.alp d ∈ m.contour
    · rw [List.idxOf_append_of_mem hac]; simpa using hlt'
    · rw [List.idxOf_append_of_notMem hac]; simp; omega

theorem orientation_nil : orientation [] = [] := by
  decide

/-- One step of the prefix: an oriented dart stays oriented and keeps its tail and head. -/
theorem orientation_snoc_stable (xs : List Step) (x : Step) {d : MDart}
    (hd : d ∈ orientation xs) :
    d ∈ orientation (xs ++ [x]) ∧
      (MullinTriangulation.ofWalk (xs ++ [x])).tailM d = (MullinTriangulation.ofWalk xs).tailM d ∧
      (MullinTriangulation.ofWalk (xs ++ [x])).headM d = (MullinTriangulation.ofWalk xs).headM d := by
  by_cases hxs : xs = []
  · subst hxs
    rw [orientation_nil] at hd
    exact absurd hd (by simp)
  obtain ⟨hs, hE, hj⟩ := ofWalk_step_hyps hxs
  have hM := ofWalk_isMullin xs hxs
  have hcont := contour_ofWalk_append xs x hxs
  have hba := ofWalk_baSeg xs
  have hba' := ofWalk_baSeg (xs ++ [x])
  rw [ofWalk_append_singleton] at hcont hba'
  obtain ⟨hdom, htree, halp, htail, hlst⟩ := step_facts hs hE hj x
  have hmd : d ∈ (MullinTriangulation.ofWalk xs).toData.orient := hd
  have hdd : d ∈ (MullinTriangulation.ofWalk xs).mdarts := by
    exact (List.mem_filter.1 hmd).1
  have hbaf : ∀ b ∈ ((MullinTriangulation.ofWalk xs).step (xs.length + 1) x).toData.baSeg,
      b ∈ (MullinTriangulation.ofWalk xs).toData.baSeg ∨
        b ∉ (MullinTriangulation.ofWalk xs).toData.dom := by
    intro b hb
    rw [hba'] at hb
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
    rcases hlst q (List.mem_reverse.1 hq) with h | h
    · left; rw [hba]; exact List.mem_map.2 ⟨q, List.mem_reverse.2 h, rfl⟩
    · right
      intro hmem
      rcases mem_mdarts_cases hmem with ⟨e, he, hlt, -⟩ | ⟨t, -, he, -⟩
      · cases he; omega
      · cases he
  obtain ⟨h1, h2⟩ := orient_step_mono hM (fun d h => hdom d h) (fun d h => htree d h) halp hcont hbaf hmd
  have h1' : d ∈ orientation (xs ++ [x]) := by
    unfold orientation; rw [ofWalk_append_singleton]; exact h1
  rw [ofWalk_append_singleton]
  refine ⟨h1', htail d hdd, ?_⟩
  unfold MullinTriangulation.headM
  have : ((MullinTriangulation.ofWalk xs).step (xs.length + 1) x).alp d =
      (MullinTriangulation.ofWalk xs).alp d := h2
  rw [this]
  exact htail _ (hM.alp_mem hdd)

theorem orientation_prefix_stable (Z : ℕ → Step) {m n : ℕ} (h : m ≤ n) {x : MDart}
    (hx : x ∈ orientation (prefixList Z m)) :
    x ∈ orientation (prefixList Z n) ∧
      (MullinTriangulation.ofWalk (prefixList Z n)).tailM x =
        (MullinTriangulation.ofWalk (prefixList Z m)).tailM x ∧
      (MullinTriangulation.ofWalk (prefixList Z n)).headM x =
        (MullinTriangulation.ofWalk (prefixList Z m)).headM x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact ⟨hx, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih (Nat.le_add_right _ _)
    obtain ⟨g1, g2, g3⟩ := orientation_snoc_stable (prefixList Z (m + k)) (Z (m + k)) h1
    rw [← Nat.add_assoc, prefixList_succ]
    exact ⟨g1, g2.trans h2, g3.trans h3⟩

theorem orientation_prefix_mono (Z : ℕ → Step) {m n : ℕ} (h : m ≤ n) {x : MDart}
    (hx : x ∈ orientation (prefixList Z m)) : x ∈ orientation (prefixList Z n) :=
  (orientation_prefix_stable Z h hx).1

theorem tailM_prefix_stable (Z : ℕ → Step) {m n : ℕ} (h : m ≤ n) {x : MDart}
    (hx : x ∈ orientation (prefixList Z m)) :
    (MullinTriangulation.ofWalk (prefixList Z n)).tailM x =
      (MullinTriangulation.ofWalk (prefixList Z m)).tailM x :=
  (orientation_prefix_stable Z h hx).2.1

theorem headM_prefix_stable (Z : ℕ → Step) {m n : ℕ} (h : m ≤ n) {x : MDart}
    (hx : x ∈ orientation (prefixList Z m)) :
    (MullinTriangulation.ofWalk (prefixList Z n)).headM x =
      (MullinTriangulation.ofWalk (prefixList Z m)).headM x :=
  (orientation_prefix_stable Z h hx).2.2

theorem arr_prefix_mono (Z : ℕ → Step) {m n : ℕ} (h : m ≤ n) {a b : ℕ}
    (hab : Arr (prefixList Z m) a b) : Arr (prefixList Z n) a b := by
  obtain ⟨x, hx, ha, hb⟩ := hab
  obtain ⟨h1, h2, h3⟩ := orientation_prefix_stable Z h hx
  exact ⟨x, h1, h2.trans ha, h3.trans hb⟩

end DirectedUST.Mullin
