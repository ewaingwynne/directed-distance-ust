module

public import DirectedUST.Infrastructure.Mullin.Orientation.IncreasingCut
public import DirectedUST.Infrastructure.Mullin.Generic.Laws
public import DirectedUST.Infrastructure.Mullin.Generic.Tree

/-!
# The boundary vertices of `m_n` in time form: dictionaries (i), (ii) of packet TP6b

Lemma 2.13 (`Increasing.lean`) is stated for start times (`IsStartTime`) and target vertices
(`TimeTarget`).  This file proves that the frozen vertex sets `lowerVertices`/`upperVertices` of
the Mullin triangulation of a walk consist of such times, by stack invariants proved along the
procedure (`ofWalk_append_singleton`, `step_cases`):

* `ofWalk_rstInv`: the blue darts of the right stack, from the top (index `i`), are the half edges
  of unmatched `e2` steps `t` (`IsOpenAt`, `R(t) = R(n) - i`), and the purple darts are the half
  edges of unmatched `n2` steps (`RecordLowR`), with tails `u_t`;
* `ofWalk_redInv`: the red darts of the left stack, from the top, join the vertices `u_s`, `u_{s'}`
  for future-minimum times of `L` (`FutMin`) at the levels `L(n) - i - 1`, `L(n) - i`;
* `lowerRight_recordLowR` (dictionary (i)): `x ∈ lowerRight ⇒ tailM x = u_c`, `RecordLowR c`;
* `upperVertices_timeTarget` (dictionary (ii)): `v ∈ upperVertices ⇒ TimeTarget v`;
  the numerical check on all 21 845 walks of length `≤ 7` found no exception (the sets even agree).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST DirectedUST.Internal

theorem uAt_snoc_length (xs : List Step) (x : Step) :
    uAt (xs ++ [x]) (xs.length + 1) = (MullinTriangulation.ofWalk (xs ++ [x])).u := by
  have := uAt_length (xs ++ [x])
  simpa using this

/-- `s` is a time after which `L` never goes below `L(s)` (up to the end of the walk). -/
def FutMin (xs : List Step) (s : ℕ) : Prop :=
  s ≤ xs.length ∧ ∀ t, s ≤ t → t ≤ xs.length → Lpos xs s ≤ Lpos xs t

theorem FutMin.last (xs : List Step) : FutMin xs xs.length :=
  ⟨le_rfl, fun t h1 h2 => by rw [show t = xs.length by omega]⟩

theorem FutMin.le_end {xs : List Step} {s : ℕ} (h : FutMin xs s) : Lpos xs s ≤ Lpos xs xs.length :=
  h.2 _ h.1 le_rfl

theorem FutMin.snoc {xs : List Step} {s : ℕ} (h : FutMin xs s) (x : Step)
    (hle : Lpos xs s ≤ Lpos xs xs.length + x.vec.1) : FutMin (xs ++ [x]) s := by
  have h0 := h.1
  refine ⟨by simp; omega, fun t h1 h2 => ?_⟩
  simp only [List.length_append, List.length_singleton] at h2
  rw [Lpos_snoc_le xs x h.1]
  rcases Nat.lt_or_ge t (xs.length + 1) with h3 | h3
  · rw [Lpos_snoc_le xs x (by omega)]; exact h.2 t h1 (by omega)
  · rw [show t = xs.length + 1 by omega, Lpos_snoc_succ]; exact hle

theorem FutMin.snoc_last (xs : List Step) (x : Step) : FutMin (xs ++ [x]) (xs ++ [x]).length :=
  FutMin.last _

theorem old_dart_facts {s s' : MullinTriangulation} {new : List TEdge} {T : TTri}
    (ho : AppendOnly s s' new T) {d : ℕ} (hd : d < 2 * s.edges.length) :
    s'.dcol d = s.dcol d ∧ s'.dtail d = s.dtail d ∧ s'.dhead d = s.dhead d :=
  ⟨ho.dcol_old hd, ho.dtail_old hd, ho.dtail_old (dartRev_lt hd)⟩

/-- The red darts of the left stack, from the top: their endpoints are `u_s`, `u_{s'}` for
future-minimum times `s`, `s'` of `L` at the levels `L(n) - i - 1`, `L(n) - i`. -/
def RedInv (xs : List Step) : Prop :=
  ∀ (i : ℕ) (d : ℕ), (MullinTriangulation.ofWalk xs).lst[i]? = some d →
    (MullinTriangulation.ofWalk xs).dcol d = .red →
    ∃ s s', FutMin xs s ∧ FutMin xs s' ∧ Lpos xs s + ((i : ℤ) + 1) = Lpos xs xs.length ∧
      Lpos xs s' + (i : ℤ) = Lpos xs xs.length ∧
      (MullinTriangulation.ofWalk xs).dtail d = uAt xs s ∧
      (MullinTriangulation.ofWalk xs).dhead d = uAt xs s'

/-- Red-arc invariant, steps that do not change the left stack. -/
theorem redInv_same {xs : List Step} {x : Step} (ih : RedInv xs) {new : List TEdge} {T : TTri}
    (ho : AppendOnly (MullinTriangulation.ofWalk xs) (MullinTriangulation.ofWalk (xs ++ [x])) new T)
    (hl : (MullinTriangulation.ofWalk (xs ++ [x])).lst = (MullinTriangulation.ofWalk xs).lst)
    (hx : x.vec.1 = 0) : RedInv (xs ++ [x]) := by
  intro i d hd hcol
  have hs := ofWalk_wf xs
  rw [hl] at hd
  have hmem : d ∈ (MullinTriangulation.ofWalk xs).lst := List.mem_of_getElem? hd
  have hlt := hs.lst_lt d hmem
  obtain ⟨c1, c2, c3⟩ := old_dart_facts ho hlt
  rw [c1] at hcol
  obtain ⟨s0, s1, h0, h1, e0, e1, t0, t1⟩ := ih i d hd hcol
  have hLn := Lpos_snoc_succ xs x
  simp only [List.length_append, List.length_singleton]
  refine ⟨s0, s1, h0.snoc x (by rw [hx]; have := h0.le_end; omega),
    h1.snoc x (by rw [hx]; have := h1.le_end; omega), ?_, ?_, ?_, ?_⟩
  · rw [Lpos_snoc_le xs x h0.1, hLn, hx]; omega
  · rw [Lpos_snoc_le xs x h1.1, hLn, hx]; omega
  · rw [c2, t0, uAt_snoc_le xs x h0.1]
  · rw [c3, t1, uAt_snoc_le xs x h1.1]

theorem ofWalk_redInv (xs : List Step) : RedInv xs := by
  induction xs using List.reverseRecOn with
  | nil => intro i d hd; simp [ofWalk_nil, init_lst] at hd
  | append_singleton xs x ih =>
    have hs := ofWalk_wf xs
    have hj : xs.length + 1 = (MullinTriangulation.ofWalk xs).tris.length + 1 := by
      rw [tris_length_ofWalk]
    have hLn := Lpos_snoc_succ xs x
    have hu : uAt xs xs.length = (MullinTriangulation.ofWalk xs).u := uAt_length xs
    have hu' := uAt_snoc_length xs x
    have hst0 := ofWalk_append_singleton xs x
    obtain ⟨new, T, ho⟩ := step_appendOnly (MullinTriangulation.ofWalk xs) (xs.length + 1) x
    rw [← hst0] at ho
    rcases step_cases (MullinTriangulation.ofWalk xs) (xs.length + 1) x with ⟨rfl, hst⟩ |
      ⟨rfl, hst⟩ | ⟨rfl, p, rest, hl, hp, hst⟩ | ⟨rfl, hn, hst⟩ | ⟨rfl, q, rest, hr, hq, hst⟩ |
      ⟨rfl, hn, hst⟩
    · -- e1: push a red dart
      rw [hst] at hst0
      have n0 := new_dart0 (MullinTriangulation.ofWalk xs) (MullinTriangulation.ofWalk (xs ++ [Step.e1]))
        ⟨.red, (MullinTriangulation.ofWalk xs).dtail (MullinTriangulation.ofWalk xs).act,
          (MullinTriangulation.ofWalk xs).vred.length, xs.length + 1⟩
        [⟨.green, (MullinTriangulation.ofWalk xs).vred.length,
          (MullinTriangulation.ofWalk xs).dhead (MullinTriangulation.ofWalk xs).act, xs.length + 1⟩]
        (by rw [hst0]; rfl)
      have hlst : (MullinTriangulation.ofWalk (xs ++ [Step.e1])).lst =
          (2 * (MullinTriangulation.ofWalk xs).edges.length) :: (MullinTriangulation.ofWalk xs).lst := by
        rw [hst0]; rfl
      have hU : (MullinTriangulation.ofWalk (xs ++ [Step.e1])).u =
          (MullinTriangulation.ofWalk xs).vred.length := by
        rw [hst0]; exact pushL_u _ _ _
      intro i d hd hcol
      rw [hlst] at hd
      simp only [List.length_append, List.length_singleton]
      cases i with
      | zero =>
        have hd' : 2 * (MullinTriangulation.ofWalk xs).edges.length = d := by simpa using hd
        subst hd'
        refine ⟨xs.length, xs.length + 1, (FutMin.last xs).snoc _ (by simp [Step.vec]),
          by simpa using FutMin.last (xs ++ [Step.e1]), ?_, ?_, ?_, ?_⟩
        · rw [Lpos_snoc_le xs _ le_rfl, hLn]; simp [Step.vec]
        · rw [hLn]; simp [Step.vec]
        · rw [n0.2.1, uAt_snoc_le xs _ le_rfl, hu]; rfl
        · have : (MullinTriangulation.ofWalk (xs ++ [Step.e1])).dhead (2 * (MullinTriangulation.ofWalk xs).edges.length) = _ := n0.2.2.1
          rw [this, hu', hU]
      | succ i =>
        have hd' : (MullinTriangulation.ofWalk xs).lst[i]? = some d := by simpa using hd
        have hmem := List.mem_of_getElem? hd'
        have hlt := hs.lst_lt d hmem
        obtain ⟨c1, c2, c3⟩ := old_dart_facts ho hlt
        rw [c1] at hcol
        obtain ⟨s0, s1, h0, h1, e0, e1, t0, t1⟩ := ih i d hd' hcol
        refine ⟨s0, s1, h0.snoc _ (by have := h0.le_end; simp [Step.vec]; omega),
          h1.snoc _ (by have := h1.le_end; simp [Step.vec]; omega), ?_, ?_, ?_, ?_⟩
        · rw [Lpos_snoc_le xs _ h0.1, hLn]; simp [Step.vec]; omega
        · rw [Lpos_snoc_le xs _ h1.1, hLn]; simp [Step.vec]; omega
        · rw [c2, t0, uAt_snoc_le xs _ h0.1]
        · rw [c3, t1, uAt_snoc_le xs _ h1.1]
    · -- e2
      rw [hst] at hst0
      exact redInv_same ih ho
        (by rw [hst0]; rfl) (by simp [Step.vec])
    · -- n1 with a red dart on top: pop it
      rw [hst] at hst0
      have hlst : (MullinTriangulation.ofWalk (xs ++ [Step.n1])).lst = rest := by rw [hst0]; rfl
      intro i d hd hcol
      rw [hlst] at hd
      simp only [List.length_append, List.length_singleton]
      have hd' : (MullinTriangulation.ofWalk xs).lst[i + 1]? = some d := by rw [hl]; simpa using hd
      have hmem := List.mem_of_getElem? hd'
      have hlt := hs.lst_lt d hmem
      obtain ⟨c1, c2, c3⟩ := old_dart_facts ho hlt
      rw [c1] at hcol
      obtain ⟨s0, s1, h0, h1, e0, e1, t0, t1⟩ := ih (i + 1) d hd' hcol
      push_cast at e0 e1
      refine ⟨s0, s1, h0.snoc _ (by have := h0.le_end; simp [Step.vec]; omega),
        h1.snoc _ (by have := h1.le_end; simp [Step.vec]; omega), ?_, ?_, ?_, ?_⟩
      · rw [Lpos_snoc_le xs _ h0.1, hLn]; simp [Step.vec]; omega
      · rw [Lpos_snoc_le xs _ h1.1, hLn]; simp [Step.vec]; omega
      · rw [c2, t0, uAt_snoc_le xs _ h0.1]
      · rw [c3, t1, uAt_snoc_le xs _ h1.1]
    · -- n1 with no red dart on top: push a yellow dart, no red dart exists
      rw [hst] at hst0
      have n0 := new_dart0 (MullinTriangulation.ofWalk xs) (MullinTriangulation.ofWalk (xs ++ [Step.n1]))
        ⟨.yellow, (MullinTriangulation.ofWalk xs).dtail (MullinTriangulation.ofWalk xs).act,
          (MullinTriangulation.ofWalk xs).vred.length, xs.length + 1⟩
        [⟨.green, (MullinTriangulation.ofWalk xs).vred.length,
          (MullinTriangulation.ofWalk xs).dhead (MullinTriangulation.ofWalk xs).act, xs.length + 1⟩]
        (by rw [hst0]; rfl)
      have hlst : (MullinTriangulation.ofWalk (xs ++ [Step.n1])).lst =
          (2 * (MullinTriangulation.ofWalk xs).edges.length) :: (MullinTriangulation.ofWalk xs).lst := by
        rw [hst0]; rfl
      have hyel := lst_yellow_of_head (ofWalk_lst_inv xs) hn
      intro i d hd hcol
      rw [hlst] at hd
      cases i with
      | zero =>
        have hd' : 2 * (MullinTriangulation.ofWalk xs).edges.length = d := by simpa using hd
        subst hd'
        rw [n0.1] at hcol
        exact absurd hcol (by simp)
      | succ i =>
        have hd' : (MullinTriangulation.ofWalk xs).lst[i]? = some d := by simpa using hd
        have hmem := List.mem_of_getElem? hd'
        obtain ⟨c1, -, -⟩ := old_dart_facts ho (hs.lst_lt d hmem)
        rw [c1, hyel d hmem] at hcol
        exact absurd hcol (by decide)
    · rw [hst] at hst0
      exact redInv_same ih ho
        (by rw [hst0]; rfl) (by simp [Step.vec])
    · rw [hst] at hst0
      exact redInv_same ih ho
        (by rw [hst0]; rfl) (by simp [Step.vec])

/-! ### The right stack -/

theorem IsOpenAt.snoc {xs : List Step} {t : ℕ} (h : IsOpenAt xs t) (x : Step)
    (hle : Rw xs t ≤ Rw (xs ++ [x]) (xs.length + 1)) : IsOpenAt (xs ++ [x]) t := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, by simp; omega, by rw [getElem?_snoc_lt xs x (by omega)]; exact h3, fun i hi hi' => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi'
  rw [Rw_append_le xs [x] h2]
  rcases Nat.lt_or_ge i (xs.length + 1) with h5 | h5
  · rw [Rw_append_le xs [x] (by omega)]; exact h4 i hi (by omega)
  · rw [show i = xs.length + 1 by omega]; exact hle

theorem RecordLowR.snoc {xs : List Step} {c : ℕ} (h : RecordLowR xs c) (x : Step) :
    RecordLowR (xs ++ [x]) c := by
  have := h.1
  refine ⟨by simp; omega, fun t ht => ?_⟩
  rw [Rw_append_le xs [x] h.1, Rw_append_le xs [x] (by omega)]
  exact h.2 t ht

theorem walkMinR_le (xs : List Step) {t : ℕ} (ht : t ≤ xs.length) : walkMinR xs ≤ Rw xs t :=
  Finset.inf'_le _ (Finset.mem_range.2 (by omega))

/-- The old darts of the right stack keep their colour, their half edge and its tail. -/
theorem rst_old_facts {s s' : MullinTriangulation} {new : List TEdge} {T : TTri} (hs : WF s)
    (ho : AppendOnly s s' new T) {q : ℕ} (hq : q ∈ s.rst) (hm : hOf s q ∈ s.mdarts) :
    s'.dcol q = s.dcol q ∧ hOf s' q = hOf s q ∧ s'.tailM (hOf s' q) = s.tailM (hOf s q) := by
  have h2 := hOf_old hs ho hq
  exact ⟨ho.dcol_old (hs.rst_lt q hq), h2, by rw [h2]; exact ho.tailM_old hs hm⟩

theorem hOf_mem_mdarts (xs : List Step) {q : ℕ} (hq : q ∈ (MullinTriangulation.ofWalk xs).rst) :
    hOf (MullinTriangulation.ofWalk xs) q ∈ (MullinTriangulation.ofWalk xs).mdarts := by
  have hxs : xs ≠ [] := by
    rintro rfl
    simp [ofWalk_nil, init_rst] at hq
  have hM := ofWalk_isMullin xs hxs
  have h1 : hOf (MullinTriangulation.ofWalk xs) q ∈ (MullinTriangulation.ofWalk xs).toData.halves := by
    rw [ofWalk_halves xs hxs]; exact List.mem_map_of_mem hq
  have h2 : hOf (MullinTriangulation.ofWalk xs) q ∈ (MullinTriangulation.ofWalk xs).toData.restSeg :=
    (List.mem_filter.1 h1).1
  exact (MData.IsMullin.closed hM).restSeg_subset (MData.IsMullin.c2_mem hM) h2

/-- The right-stack invariant: the blue darts from the top are the half edges of the unmatched `e2`
steps, the purple ones are those of the unmatched `n2` steps (strict record lows of `R`). -/
def RstInv (xs : List Step) : Prop :=
  ∀ (i q : ℕ), (MullinTriangulation.ofWalk xs).rst[i]? = some q →
    ((MullinTriangulation.ofWalk xs).dcol q = .blue →
      ∃ t, IsOpenAt xs t ∧ Rw xs t = Rw xs xs.length - (i : ℤ) ∧
        (MullinTriangulation.ofWalk xs).tailM (hOf (MullinTriangulation.ofWalk xs) q) = uAt xs t) ∧
    ((MullinTriangulation.ofWalk xs).dcol q = .purple →
      ∃ c, RecordLowR xs c ∧
        (MullinTriangulation.ofWalk xs).tailM (hOf (MullinTriangulation.ofWalk xs) q) = uAt xs c)

/-- An old dart of the right stack, one step later. -/
theorem rstInv_old {xs : List Step} {x : Step} (ih : RstInv xs) {new : List TEdge} {T : TTri}
    (ho : AppendOnly (MullinTriangulation.ofWalk xs) (MullinTriangulation.ofWalk (xs ++ [x])) new T)
    {j i q : ℕ} (hq : (MullinTriangulation.ofWalk xs).rst[j]? = some q)
    (hshift : (MullinTriangulation.ofWalk xs).dcol q = .blue →
      Rw (xs ++ [x]) (xs.length + 1) - (i : ℤ) = Rw xs xs.length - (j : ℤ)) :
    ((MullinTriangulation.ofWalk (xs ++ [x])).dcol q = .blue →
      ∃ t, IsOpenAt (xs ++ [x]) t ∧ Rw (xs ++ [x]) t = Rw (xs ++ [x]) (xs ++ [x]).length - (i : ℤ) ∧
        (MullinTriangulation.ofWalk (xs ++ [x])).tailM
          (hOf (MullinTriangulation.ofWalk (xs ++ [x])) q) = uAt (xs ++ [x]) t) ∧
    ((MullinTriangulation.ofWalk (xs ++ [x])).dcol q = .purple →
      ∃ c, RecordLowR (xs ++ [x]) c ∧
        (MullinTriangulation.ofWalk (xs ++ [x])).tailM
          (hOf (MullinTriangulation.ofWalk (xs ++ [x])) q) = uAt (xs ++ [x]) c) := by
  have hs := ofWalk_wf xs
  have hmem := List.mem_of_getElem? hq
  obtain ⟨c1, c2, c3⟩ := rst_old_facts hs ho hmem (hOf_mem_mdarts xs hmem)
  obtain ⟨hB, hP⟩ := ih j q hq
  simp only [List.length_append, List.length_singleton]
  refine ⟨fun hb => ?_, fun hp => ?_⟩
  · rw [c1] at hb
    obtain ⟨t, ht, e1, e2⟩ := hB hb
    have hsh := hshift hb
    have hts : t ≤ xs.length := ht.2.1
    refine ⟨t, ht.snoc x (by omega), ?_, by rw [c3, e2, uAt_snoc_le xs x hts]⟩
    rw [Rw_append_le xs [x] hts]; omega
  · rw [c1] at hp
    obtain ⟨c, hc, e2⟩ := hP hp
    exact ⟨c, hc.snoc x, by rw [c3, e2, uAt_snoc_le xs x hc.1]⟩

theorem rstInv_same {xs : List Step} {x : Step} (ih : RstInv xs) {new : List TEdge} {T : TTri}
    (ho : AppendOnly (MullinTriangulation.ofWalk xs) (MullinTriangulation.ofWalk (xs ++ [x])) new T)
    (hl : (MullinTriangulation.ofWalk (xs ++ [x])).rst = (MullinTriangulation.ofWalk xs).rst)
    (hx : x.vec.2 = 0) : RstInv (xs ++ [x]) := by
  intro i q hq
  rw [hl] at hq
  exact rstInv_old ih ho hq (fun _ => by rw [Rw_snoc_length, hx]; ring)

theorem rst_head_nonblue {xs : List Step}
    (hn : ∀ q ∈ (MullinTriangulation.ofWalk xs).rst.head?, (MullinTriangulation.ofWalk xs).dcol q ≠ .blue) :
    Rw xs xs.length = walkMinR xs := by
  obtain ⟨c, d, hm, hc, hd⟩ := ofWalk_rst_inv xs
  cases c with
  | zero => simp only [Nat.cast_zero] at hc; unfold Rw; omega
  | succ c =>
    exfalso
    cases hl : (MullinTriangulation.ofWalk xs).rst with
    | nil => rw [hl] at hm; simp at hm
    | cons a l =>
      rw [hl] at hm
      simp only [List.map_cons, List.replicate_succ, List.cons_append, List.cons.injEq] at hm
      exact hn a (by simp [hl]) hm.1

/-- The data of a freshly pushed dart of the right stack. -/
theorem pushR_new_rst {s : MullinTriangulation} (hs : WF s) {j : ℕ} (hj : j = s.tris.length + 1)
    (c : EdgeColor) :
    (s.pushR j c).rst = (2 * s.edges.length) :: s.rst ∧
    (s.pushR j c).dcol (2 * s.edges.length) = c ∧
    (s.pushR j c).tailM (hOf (s.pushR j c) (2 * s.edges.length)) = s.u := by
  refine ⟨rfl, (pushR_new_dcol s j c).1, ?_⟩
  have h1 : dartRev (2 * s.edges.length) = 2 * s.edges.length + 1 := by
    unfold dartRev; simp
  have h2 := hOf_of_triOf (s := s.pushR j c) (q := 2 * s.edges.length) (t := ⟨s.act, 2 * s.edges.length + 1,
    2 * (s.edges.length + 1) + 1, j⟩) (by rw [h1]; exact pushR_triOf_T hs j c (Or.inr (Or.inl rfl)))
  rw [h2]
  exact tailM_inr_new_pushR hs j c hj

theorem ofWalk_rstInv (xs : List Step) : RstInv xs := by
  induction xs using List.reverseRecOn with
  | nil => intro i q hq; simp [ofWalk_nil, init_rst] at hq
  | append_singleton xs x ih =>
    have hs := ofWalk_wf xs
    have hj : xs.length + 1 = (MullinTriangulation.ofWalk xs).tris.length + 1 := by
      rw [tris_length_ofWalk]
    have hu : uAt xs xs.length = (MullinTriangulation.ofWalk xs).u := uAt_length xs
    have hu' := uAt_snoc_length xs x
    have hst0 := ofWalk_append_singleton xs x
    obtain ⟨new, T, ho⟩ := step_appendOnly (MullinTriangulation.ofWalk xs) (xs.length + 1) x
    rw [← hst0] at ho
    rcases step_cases (MullinTriangulation.ofWalk xs) (xs.length + 1) x with ⟨rfl, hst⟩ |
      ⟨rfl, hst⟩ | ⟨rfl, p, rest, hl, hp, hst⟩ | ⟨rfl, hn, hst⟩ | ⟨rfl, q, rest, hr, hq, hst⟩ |
      ⟨rfl, hn, hst⟩
    · rw [hst] at hst0
      exact rstInv_same ih ho (by rw [hst0]; rfl) (by simp [Step.vec])
    · -- e2: push a blue dart
      rw [hst] at hst0
      obtain ⟨hr', hc', ht'⟩ := pushR_new_rst hs hj .blue
      rw [← hst0] at hr' hc' ht'
      have hU : (MullinTriangulation.ofWalk (xs ++ [Step.e2])).u = (MullinTriangulation.ofWalk xs).u := by
        rw [hst0]; exact pushR_u _ _ _
      intro i q hq
      rw [hr'] at hq
      cases i with
      | zero =>
        have hq' : 2 * (MullinTriangulation.ofWalk xs).edges.length = q := by simpa using hq
        subst hq'
        refine ⟨fun _ => ?_, fun hp => ?_⟩
        · refine ⟨xs.length + 1, ⟨by omega, by simp, by simp,
            fun i hi hi' => ?_⟩, ?_, ?_⟩
          · simp only [List.length_append, List.length_singleton] at hi'
            rw [show i = xs.length + 1 by omega]
          · simp
          · rw [ht', hu', hU]
        · rw [hc'] at hp; exact absurd hp (by simp)
      | succ i =>
        have hq' : (MullinTriangulation.ofWalk xs).rst[i]? = some q := by simpa using hq
        exact rstInv_old ih ho hq' (fun _ => by rw [Rw_snoc_length]; simp [Step.vec])
    · rw [hst] at hst0
      exact rstInv_same ih ho (by rw [hst0]; rfl) (by simp [Step.vec])
    · rw [hst] at hst0
      exact rstInv_same ih ho (by rw [hst0]; rfl) (by simp [Step.vec])
    · -- n2 with a blue dart on top: pop it
      rw [hst] at hst0
      intro i q hq
      have hr' : (MullinTriangulation.ofWalk (xs ++ [Step.n2])).rst = rest := by rw [hst0]; rfl
      rw [hr'] at hq
      have hq' : (MullinTriangulation.ofWalk xs).rst[i + 1]? = some q := by rw [hr]; simpa using hq
      exact rstInv_old ih ho hq' (fun _ => by rw [Rw_snoc_length]; simp only [Step.vec]; push_cast; ring)
    · -- n2 with no blue dart on top: push a purple dart
      rw [hst] at hst0
      obtain ⟨hr', hc', ht'⟩ := pushR_new_rst hs hj .purple
      rw [← hst0] at hr' hc' ht'
      have hU : (MullinTriangulation.ofWalk (xs ++ [Step.n2])).u = (MullinTriangulation.ofWalk xs).u := by
        rw [hst0]; exact pushR_u _ _ _
      have hmin := rst_head_nonblue hn
      intro i q hq
      rw [hr'] at hq
      cases i with
      | zero =>
        have hq' : 2 * (MullinTriangulation.ofWalk xs).edges.length = q := by simpa using hq
        subst hq'
        refine ⟨fun hb => ?_, fun _ => ?_⟩
        · rw [hc'] at hb; exact absurd hb (by simp)
        · refine ⟨xs.length + 1, ⟨by simp, fun t ht => ?_⟩, ?_⟩
          · have ht' : t ≤ xs.length := by omega
            rw [Rw_append_le xs [Step.n2] ht', Rw_snoc_length]
            have := walkMinR_le xs ht'
            simp [Step.vec]; omega
          · rw [ht', hu', hU]
      | succ i =>
        have hq' : (MullinTriangulation.ofWalk xs).rst[i]? = some q := by simpa using hq
        refine rstInv_old ih ho hq' (fun hb => ?_)
        exact absurd hb (rst_nonblue_of_head (ofWalk_rst_inv xs) hn q (List.mem_of_getElem? hq'))

/-! ### The dictionaries -/

/-- The colour decomposition of the right stack: `blue^c purple^d`. -/
theorem rst_decomp (xs : List Step) :
    ∃ B P : List ℕ, (MullinTriangulation.ofWalk xs).rst = B ++ P ∧
      (∀ q ∈ B, (MullinTriangulation.ofWalk xs).dcol q = .blue) ∧
      (∀ q ∈ P, (MullinTriangulation.ofWalk xs).dcol q = .purple) := by
  obtain ⟨c, d, hm, -, -⟩ := ofWalk_rst_inv xs
  obtain ⟨B, P, hBP, hB, hP⟩ := List.map_eq_append_iff.1 hm
  refine ⟨B, P, hBP, fun q hq => ?_, fun q hq => ?_⟩
  · have : (MullinTriangulation.ofWalk xs).dcol q ∈ List.replicate c EdgeColor.blue := by
      rw [← hB]; exact List.mem_map_of_mem hq
    exact List.eq_of_mem_replicate this
  · have : (MullinTriangulation.ofWalk xs).dcol q ∈ List.replicate d EdgeColor.purple := by
      rw [← hP]; exact List.mem_map_of_mem hq
    exact List.eq_of_mem_replicate this

theorem idxOf_append_cons_dec {α : Type*} [DecidableEq α] {a : α} {l₁ : List α} (h : a ∉ l₁)
    (l₂ : List α) : (l₁ ++ a :: l₂).idxOf a = l₁.length := by
  induction l₁ with
  | nil => simp
  | cons b l ih =>
    have hne : b ≠ a := fun e => h (e ▸ List.mem_cons_self)
    rw [List.cons_append, List.idxOf_cons_ne _ hne, List.length_cons, ih (fun hm => h (List.mem_cons_of_mem _ hm))]

/-- The upper-right and lower-right arcs of `m_n` in terms of the colour decomposition of the right
stack. -/
theorem right_arcs {xs : List Step} (hxs : xs ≠ []) {B P : List ℕ}
    (hBP : (MullinTriangulation.ofWalk xs).rst = B ++ P)
    (hB : ∀ q ∈ B, (MullinTriangulation.ofWalk xs).dcol q = .blue)
    (hP : ∀ q ∈ P, (MullinTriangulation.ofWalk xs).dcol q = .purple) :
    (MullinTriangulation.ofWalk xs).toData.upperRight = B.map (hOf (MullinTriangulation.ofWalk xs)) ∧
    (MullinTriangulation.ofWalk xs).toData.lowerRight = P.map (hOf (MullinTriangulation.ofWalk xs)) := by
  have hs := ofWalk_wf xs
  have hH := ofWalk_halves xs hxs
  have hnd := ofWalk_halves_nodup xs hxs
  have hUR : (MullinTriangulation.ofWalk xs).upperRight = B := by
    unfold MullinTriangulation.upperRight
    rw [hBP, List.filter_append, List.filter_eq_self.2 (fun q hq => by simp [hB q hq]),
      List.filter_eq_nil_iff.2 (fun q hq => by simp [hP q hq])]
    simp
  unfold MData.upperRight MData.lowerRight
  rcases List.eq_nil_or_concat B with rfl | ⟨B', b, rfl⟩
  · have : (MullinTriangulation.ofWalk xs).toData.ebar = none := ebar_none_of_upperRight hUR
    rw [this]
    simp only
    rw [hH, hBP]; simp
  · have hbmem : b ∈ (MullinTriangulation.ofWalk xs).rst := by
      rw [hBP]; simp
    obtain ⟨t, ht⟩ := hs.rst_triOf hbmem
    have heb : (MullinTriangulation.ofWalk xs).toData.ebar =
        some (hOf (MullinTriangulation.ofWalk xs) b) := by
      change (MullinTriangulation.ofWalk xs).ebar = _
      unfold MullinTriangulation.ebar
      rw [hUR, hOf_of_triOf ht]
      simp [ht]
    rw [heb]
    simp only
    have hHl : (MullinTriangulation.ofWalk xs).toData.halves =
        B'.map (hOf (MullinTriangulation.ofWalk xs)) ++
          hOf (MullinTriangulation.ofWalk xs) b :: P.map (hOf (MullinTriangulation.ofWalk xs)) := by
      rw [hH, hBP]; simp
    have hnd' := hHl ▸ hnd
    have hnm : hOf (MullinTriangulation.ofWalk xs) b ∉ B'.map (hOf (MullinTriangulation.ofWalk xs)) :=
      fun h => (List.nodup_append.1 hnd').2.2 _ h _ List.mem_cons_self rfl
    rw [hHl]
    rw [idxOf_append_cons_dec hnm]
    have e : B'.map (hOf (MullinTriangulation.ofWalk xs)) ++
          hOf (MullinTriangulation.ofWalk xs) b :: P.map (hOf (MullinTriangulation.ofWalk xs)) =
        (B'.map (hOf (MullinTriangulation.ofWalk xs)) ++ [hOf (MullinTriangulation.ofWalk xs) b]) ++
          P.map (hOf (MullinTriangulation.ofWalk xs)) := by simp
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [show (B'.map (hOf (MullinTriangulation.ofWalk xs))).length + 1 =
        (B'.map (hOf (MullinTriangulation.ofWalk xs)) ++ [hOf (MullinTriangulation.ofWalk xs) b]).length by simp,
        List.take_left]
      simp
    · rw [List.drop_left' (by simp)]

/-- **Dictionary (i).**  The tails of the lower-right half edges of `m_n` are the vertices `u_c`
for the strict record-low times `c` of `R` (the unmatched `n2` steps). -/
theorem lowerRight_recordLowR {xs : List Step} (hxs : xs ≠ []) {x : MDart}
    (hx : x ∈ (MullinTriangulation.ofWalk xs).toData.lowerRight) :
    ∃ c, RecordLowR xs c ∧ (MullinTriangulation.ofWalk xs).tailM x = uAt xs c := by
  obtain ⟨B, P, hBP, hB, hP⟩ := rst_decomp xs
  rw [(right_arcs hxs hBP hB hP).2] at hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  have hq' : q ∈ (MullinTriangulation.ofWalk xs).rst := by rw [hBP]; exact List.mem_append_right _ hq
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hq'
  exact (ofWalk_rstInv xs i q hi).2 (hP q hq)

/-- The tails of the upper-right half edges of `m_n` are the vertices `u_t` for the unmatched `e2`
steps `t`. -/
theorem upperRight_isOpenAt {xs : List Step} (hxs : xs ≠ []) {x : MDart}
    (hx : x ∈ (MullinTriangulation.ofWalk xs).toData.upperRight) :
    ∃ t, IsOpenAt xs t ∧ (MullinTriangulation.ofWalk xs).tailM x = uAt xs t := by
  obtain ⟨B, P, hBP, hB, hP⟩ := rst_decomp xs
  rw [(right_arcs hxs hBP hB hP).1] at hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  have hq' : q ∈ (MullinTriangulation.ofWalk xs).rst := by rw [hBP]; exact List.mem_append_left _ hq
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hq'
  obtain ⟨t, ht, -, e⟩ := (ofWalk_rstInv xs i q hi).1 (hB q hq)
  exact ⟨t, ht, e⟩

/-- The red arc: the upper-left darts are the red darts of the left stack. -/
theorem upperLeft_red (xs : List Step) {x : MDart}
    (hx : x ∈ (MullinTriangulation.ofWalk xs).toData.upperLeft) :
    ∃ d, x = Sum.inl d ∧ d ∈ (MullinTriangulation.ofWalk xs).lst ∧
      (MullinTriangulation.ofWalk xs).dcol d = .red := by
  set S := MullinTriangulation.ofWalk xs with hS
  obtain ⟨c, e, hcol⟩ := (ofWalk_wf xs).lcol
  obtain ⟨l1, l2, hl, h1, h2⟩ := List.map_eq_append_iff.1 hcol
  have hy : ∀ x ∈ l2, S.dcol x = .yellow := fun x hx => by
    have : S.dcol x ∈ List.replicate e EdgeColor.yellow := by
      rw [← h2]; exact List.mem_map_of_mem hx
    exact List.eq_of_mem_replicate this
  have hrd : ∀ x ∈ l1, S.dcol x = .red := fun x hx => by
    have : S.dcol x ∈ List.replicate c EdgeColor.red := by
      rw [← h1]; exact List.mem_map_of_mem hx
    exact List.eq_of_mem_replicate this
  have hvidx : S.toData.vidx = l2.length := by
    change S.lowerLeft.length = _
    unfold MullinTriangulation.lowerLeft
    rw [hl, List.reverse_append, List.filter_append,
      List.filter_eq_self.2 (fun x hx => by simpa using hy x (List.mem_reverse.1 hx)),
      List.filter_eq_nil_iff.2 (fun x hx => by simp [hrd x (List.mem_reverse.1 hx)])]
    simp
  have hup : S.toData.upperLeft = l1.reverse.map Sum.inl := by
    unfold MData.upperLeft
    rw [ofWalk_baSeg xs, hvidx, hl, List.reverse_append, List.map_append]
    have : l2.length = (l2.reverse.map (Sum.inl : ℕ → MDart)).length := by simp
    rw [this, List.drop_left]
  rw [hup] at hx
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
  have hd1 : d ∈ l1 := List.mem_reverse.1 hd
  exact ⟨d, rfl, by rw [hl]; exact List.mem_append_left _ hd1, hrd d hd1⟩

/-- **Dictionary (ii).**  Every vertex of the frozen `upperVertices` of `m_n` is a time target
(`TimeTarget`): the apex `u_n`, a vertex of the red arc (a future-minimum time of `L`), or the tail of
an unmatched `e2` step. -/
theorem upperVertices_timeTarget {xs : List Step} (hxs : xs ≠ []) {v : ℕ}
    (hv : v ∈ (MullinTriangulation.ofWalk xs).upperVertices) : TimeTarget xs v := by
  unfold MullinTriangulation.upperVertices at hv
  simp only [List.mem_eraseDups, List.mem_append, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hv
  rcases hv with (hv | ⟨x, hx, hv⟩) | ⟨x, hx, rfl⟩
  · have : v = (MullinTriangulation.ofWalk xs).u := by
      rw [hv]; exact tailM_endM_ofWalk hxs
    rw [this, ← uAt_length]; exact timeTarget_apex xs
  · obtain ⟨d, rfl, hd, hcol⟩ := upperLeft_red xs hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hd
    obtain ⟨s0, s1, h0, h1, -, -, t0, t1⟩ := ofWalk_redInv xs i d hi hcol
    rcases hv with rfl | rfl
    · exact Or.inl ⟨s0, h0.1, t0.symm, h0.2⟩
    · exact Or.inl ⟨s1, h1.1, t1.symm, h1.2⟩
  · obtain ⟨t, ht, e⟩ := upperRight_isOpenAt hxs hx
    exact Or.inr ⟨t, ht, e.symm⟩

end DirectedUST.Mullin
