module

public import DirectedUST.Infrastructure.Mullin.Procedure.Contour
public import DirectedUST.Infrastructure.Mullin.Procedure.Stacks
public import DirectedUST.Infrastructure.Mullin.Procedure.PushWF
public import DirectedUST.Infrastructure.Mullin.Procedure.PopWF
public import DirectedUST.Infrastructure.Mullin.Generic.BaOrder
public import DirectedUST.Frozen.MullinMap.MullinMap
public import DirectedUST.Frozen.MullinMap.MData_encodingWalk
public import DirectedUST.Frozen.MullinMap.MMap_encodingWalk

/-!
# The encoding walk of the Mullin map of a walk is the walk (packet PR4)

`ofWalk_encodingWalk`: for `xs ≠ []`, `(ofWalk xs).toData.encodingWalk = xs` (`f₃ ∘ f₂ ∘ f₁ = id`,
Proposition 2.7); `mullinMap_encodingWalk` adds the empty walk.

The proof is by induction on `xs` (`encodingWalk_ofWalk_append`): the label of the `i`-th contour
dart is `posLabel m c i x` (the frozen definition read off), the contour grows by one dart per step
(`contour_ofWalk_append`), the label of the new last position is the step (`posLabel_pushL`,
`posLabel_pushR`, `posLabel_popL`, `posLabel_popR`), and the labels of earlier positions are stable
(`posLabel_congr` with the dictionary `baSeg = Lof`, `halves = rst.map hOf`, the surgery lemmas
of packet PR2 for `alp`, `tree`, `vidx`, `ebar`, and the stack colour invariants).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {D : Type} [DecidableEq D]

/-- The label rule of the encoding walk at a half edge. -/
def halfLabel (m : MData D) (x : D) : Step :=
  match m.ebar with
  | some e => if m.halves.idxOf x ≤ m.halves.idxOf e then Step.e2 else Step.n2
  | none => Step.n2

/-- The label of the `i`-th contour dart `x` (contour `c`). -/
def posLabel (m : MData D) (c : List D) (i : ℕ) (x : D) : Step :=
  if m.baSeg.contains x then (if m.baSeg.idxOf x < m.vidx then Step.n1 else Step.e1)
  else if m.tree x then (if (c.take i).contains (m.alp x) then Step.n1 else Step.e1)
  else if m.alp x = x then halfLabel m x
  else (if (c.take i).contains (m.alp x) then Step.n2 else Step.e2)

theorem encodingWalk_eq_mapIdx (m : MData D) :
    m.encodingWalk = m.contour.mapIdx (posLabel m m.contour) := by
  unfold MData.encodingWalk posLabel halfLabel
  rfl

theorem posLabel_ba {m : MData D} {c : List D} {i : ℕ} {x : D} (h : x ∈ m.baSeg) :
    posLabel m c i x = if m.baSeg.idxOf x < m.vidx then Step.n1 else Step.e1 := by
  unfold posLabel
  simp [h]

theorem posLabel_tree {m : MData D} {c : List D} {i : ℕ} {x : D} (h : x ∉ m.baSeg)
    (ht : m.tree x = true) :
    posLabel m c i x = if m.alp x ∈ c.take i then Step.n1 else Step.e1 := by
  unfold posLabel
  simp [h, ht]

theorem posLabel_half {m : MData D} {c : List D} {i : ℕ} {x : D} (h : x ∉ m.baSeg)
    (ht : m.tree x = false) (ha : m.alp x = x) : posLabel m c i x = halfLabel m x := by
  unfold posLabel
  simp [h, ht, ha]

theorem posLabel_nontree {m : MData D} {c : List D} {i : ℕ} {x : D} (h : x ∉ m.baSeg)
    (ht : m.tree x = false) (ha : m.alp x ≠ x) :
    posLabel m c i x = if m.alp x ∈ c.take i then Step.n2 else Step.e2 := by
  unfold posLabel
  simp [h, ht, ha]

theorem posLabel_congr {m m' : MData D} {c c' : List D} {i : ℕ} {x : D}
    (hba : x ∈ m'.baSeg ↔ x ∈ m.baSeg)
    (hidx : x ∈ m.baSeg → (m'.baSeg.idxOf x < m'.vidx ↔ m.baSeg.idxOf x < m.vidx))
    (htree : m'.tree x = m.tree x) (halp : m.tree x = true → m'.alp x = m.alp x)
    (halp1 : m.tree x = false → (m'.alp x = x ↔ m.alp x = x))
    (halp2 : m.tree x = false → m.alp x ≠ x → m'.alp x = m.alp x)
    (hHE : m.tree x = false → m.alp x = x → halfLabel m' x = halfLabel m x)
    (hc : c'.take i = c.take i) : posLabel m' c' i x = posLabel m c i x := by
  by_cases h1 : x ∈ m.baSeg
  · rw [posLabel_ba h1, posLabel_ba (hba.2 h1)]
    have := hidx h1
    by_cases h2 : m.baSeg.idxOf x < m.vidx
    · simp [h2, this.2 h2]
    · have : ¬ m'.baSeg.idxOf x < m'.vidx := fun h => h2 (this.1 h)
      simp [h2, this]
  · have h1' : x ∉ m'.baSeg := fun h => h1 (hba.1 h)
    by_cases h2 : m.tree x = true
    · rw [posLabel_tree h1 h2, posLabel_tree h1' (htree ▸ h2), halp h2, hc]
    · have h2' : m.tree x = false := by simpa using h2
      have h2'' : m'.tree x = false := htree ▸ h2'
      by_cases h3 : m.alp x = x
      · have : m'.alp x = x := (halp1 h2').2 h3
        rw [posLabel_half h1 h2' h3, posLabel_half h1' h2'' this]
        exact hHE h2' h3
      · have : ¬ m'.alp x = x := fun h => h3 ((halp1 h2').1 h)
        rw [posLabel_nontree h1 h2' h3, posLabel_nontree h1' h2'' this, halp2 h2' h3, hc]

theorem encodingWalk_append {m m' : MData D} {d : D} (hc : m'.contour = m.contour ++ [d])
    (hstab : ∀ i (hi : i < m.contour.length),
      posLabel m' m'.contour i m.contour[i] = posLabel m m.contour i m.contour[i]) :
    m'.encodingWalk = m.encodingWalk ++ [posLabel m' m'.contour m.contour.length d] := by
  rw [encodingWalk_eq_mapIdx m', encodingWalk_eq_mapIdx m, hc]
  have hc' := hc
  generalize m.contour = c at *
  rw [List.mapIdx_append]
  simp only [List.mapIdx_cons, List.mapIdx_nil, Nat.zero_add]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_mapIdx]
    have := hstab i (by simpa using h1)
    rw [hc'] at this
    simpa using this

theorem idxOf_snoc_new {l : List D} {n : D} (h : n ∉ l) : (l ++ [n]).idxOf n = l.length := by
  rw [List.idxOf_append_of_notMem h]; simp

theorem idxOf_snoc_old {l : List D} {n x : D} (h : x ∈ l) :
    (l ++ [n]).idxOf x = l.idxOf x := List.idxOf_append_of_mem h

theorem idxOf_lt_len {l : List D} {x : D} (h : x ∈ l) : l.idxOf x < l.length :=
  List.idxOf_lt_length_of_mem h

theorem take_append_single {α : Type*} (c : List α) (d : α) {i : ℕ} (hi : i ≤ c.length) :
    (c ++ [d]).take i = c.take i := List.take_append_of_le_length hi

theorem halfLabel_congr {m m' : MData D} (h1 : m'.ebar = m.ebar) (h2 : m'.halves = m.halves)
    (x : D) : halfLabel m' x = halfLabel m x := by
  unfold halfLabel; rw [h1, h2]

theorem contour_getElem_mem_dom {m : MData D} (h : m.IsMullin) {i : ℕ} (hi : i < m.contour.length) :
    m.contour[i] ∈ m.dom := IsMullin.contour_subset_dom h (List.getElem_mem hi)

variable {s : MullinTriangulation}

theorem posLabel_pushL (hs : WF s) (hE : 2 ≤ s.edges.length) {j : ℕ} (hj : j = s.tris.length + 1)
    {c : EdgeColor} (hc : c = .red ∨ (c = .yellow ∧ ∀ p ∈ s.lst.head?, s.dcol p ≠ .red))
    (h : s.toData.IsMullin)
    (hcont : (s.pushL j c).toData.contour = s.toData.contour ++ [Sum.inl (2 * s.edges.length)])
    (hb : s.toData.baSeg = s.lst.reverse.map Sum.inl)
    (hb' : (s.pushL j c).toData.baSeg = (s.pushL j c).lst.reverse.map Sum.inl)
    (hh : s.toData.halves = s.rst.map (hOf s))
    (hh' : (s.pushL j c).toData.halves = (s.pushL j c).rst.map (hOf (s.pushL j c)))
    (hy : c = .yellow → ∀ q ∈ s.lst, s.dcol q = .yellow) :
    (s.pushL j c).toData.encodingWalk =
      s.toData.encodingWalk ++ [if c = .yellow then Step.n1 else Step.e1] := by
  obtain ⟨hd0, hd1, halp, -, -, htree, -, -, hsig, hsn, -, -, hc1a, hc1b, hvidx, hebar⟩ :=
    pushL_toData hs hE hj hc
  have hn : (Sum.inl (2 * s.edges.length) : MDart) ∉ s.toData.dom := by
    rw [hd0]; exact inl_new_nmem hs le_rfl
  have hba' : (s.pushL j c).toData.baSeg = s.toData.baSeg ++ [Sum.inl (2 * s.edges.length)] := by
    rw [hb', hb]; simp [MullinTriangulation.pushL]
  have hhal : (s.pushL j c).toData.halves = s.toData.halves := by
    rw [hh', hh]
    show List.map (hOf (s.pushL j c)) s.rst = _
    exact List.map_congr_left (fun q hq => hOf_old hs (pushL_appendOnly s j c) hq)
  have hvle := hs.toData_vidx_le hE
  have hnba : (Sum.inl (2 * s.edges.length) : MDart) ∉ s.toData.baSeg := fun hm =>
    hn (h.baSeg_subset_dom hm)
  have hlen : s.toData.baSeg.length = s.lst.length := by rw [hb]; simp
  have hvy : c = .yellow → s.toData.vidx = s.toData.baSeg.length := by
    intro hcy
    have hall := hy hcy
    show s.lowerLeft.length = _
    unfold MullinTriangulation.lowerLeft
    rw [List.filter_eq_self.2 (fun q hq => by simpa using hall q (List.mem_reverse.1 hq))]
    rw [hlen]; simp
  have hnew : posLabel (s.pushL j c).toData (s.pushL j c).toData.contour s.toData.contour.length
      (Sum.inl (2 * s.edges.length)) = if c = .yellow then Step.n1 else Step.e1 := by
    have hin : (Sum.inl (2 * s.edges.length) : MDart) ∈ (s.pushL j c).toData.baSeg := by
      rw [hba']; simp
    rw [posLabel_ba hin, hba', idxOf_snoc_new hnba, hvidx]
    by_cases hcy : c = .yellow
    · have := hvy hcy
      simp [hcy, this]
    · simp [hcy]
      omega
  rw [← hnew]
  refine encodingWalk_append hcont ?_
  intro i hi
  have hx := contour_getElem_mem_dom h hi
  refine posLabel_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hba']
    have : s.toData.contour[i] ≠ Sum.inl (2 * s.edges.length) := fun e => hn (e ▸ hx)
    simp [this]
  · intro hmem
    have hm : s.toData.contour[i] ∈ s.toData.baSeg := by simpa using hmem
    rw [hba', idxOf_snoc_old hm, hvidx]
    have hlt := idxOf_lt_len hm
    by_cases hcy : c = .yellow
    · have := hvy hcy
      simp [hcy]; omega
    · simp [hcy]
  · exact htree _ hx
  · intro _; exact halp _ hx
  · intro _; rw [halp _ hx]
  · intro _ _; exact halp _ hx
  · intro _ _; exact halfLabel_congr hebar hhal _
  · rw [hcont]; exact take_append_single _ _ (by omega)

theorem idxOf_cons_new {l : List D} {n x : D} (h : n ≠ x) : (n :: l).idxOf x = l.idxOf x + 1 :=
  List.idxOf_cons_ne l h

theorem idxOf_cons_self' {l : List D} {n : D} : (n :: l).idxOf n = 0 := by simp

theorem fixed_mem_halves {m : MData D} (h : m.IsMullin) {x : D} (hx : x ∈ m.dom)
    (ha : m.alp x = x) : x ∈ m.halves := by
  unfold MData.halves
  exact List.mem_filter.2 ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx ha, by simpa using ha⟩

theorem ebar_none_of_upperRight {s : MullinTriangulation} (h : s.upperRight = []) :
    s.toData.ebar = none := by
  show s.ebar = none
  unfold MullinTriangulation.ebar; rw [h]; rfl

theorem ebar_some_of_upperRight {s : MullinTriangulation} (hs : WF s) (h : s.upperRight ≠ []) :
    ∃ e, s.toData.ebar = some e := by
  obtain ⟨q, hq⟩ : ∃ q, s.upperRight.getLast? = some q := by
    cases hg : s.upperRight.getLast? with
    | some q => exact ⟨q, rfl⟩
    | none => exact absurd (List.getLast?_eq_none_iff.1 hg) h
  have hqm : q ∈ s.upperRight := List.mem_of_getLast? hq
  simp only [MullinTriangulation.upperRight, List.mem_filter, decide_eq_true_eq] at hqm
  obtain ⟨t, ht⟩ := hs.rst_triOf hqm.1
  refine ⟨Sum.inr t.birth, ?_⟩
  show s.ebar = _
  unfold MullinTriangulation.ebar
  rw [hq]; simp [ht]

theorem upperRight_eq_nil {s : MullinTriangulation} (h : ∀ q ∈ s.rst, s.dcol q ≠ .blue) :
    s.upperRight = [] := by
  unfold MullinTriangulation.upperRight
  exact List.filter_eq_nil_iff.2 (fun q hq => by simpa using h q hq)

theorem posLabel_pushR (hs : WF s) (hE : 2 ≤ s.edges.length) {j : ℕ} (hj : j = s.tris.length + 1)
    {c : EdgeColor} (hc : c = .blue ∨ (c = .purple ∧ ∀ q ∈ s.rst.head?, s.dcol q ≠ .blue))
    (h : s.toData.IsMullin)
    (hcont : (s.pushR j c).toData.contour = s.toData.contour ++ [Sum.inr j])
    (hb : s.toData.baSeg = s.lst.reverse.map Sum.inl)
    (hb' : (s.pushR j c).toData.baSeg = (s.pushR j c).lst.reverse.map Sum.inl)
    (hh : s.toData.halves = s.rst.map (hOf s))
    (hh' : (s.pushR j c).toData.halves = (s.pushR j c).rst.map (hOf (s.pushR j c)))
    (hy : c = .purple → ∀ q ∈ s.rst, s.dcol q ≠ .blue) :
    (s.pushR j c).toData.encodingWalk =
      s.toData.encodingWalk ++ [if c = .blue then Step.e2 else Step.n2] := by
  obtain ⟨hd0, hd1, halp, halpn, htree, htreen, hsig, hsn, -, hc1a, hc1b, hvidx, hebar⟩ :=
    pushR_toData hs hE hj hc
  have hn : (Sum.inr j : MDart) ∉ s.toData.dom := by
    rw [hd0]; exact inr_new_nmem hs hj
  have hba' : (s.pushR j c).toData.baSeg = s.toData.baSeg := by
    rw [hb', hb]; rfl
  have hh0 : hOf (s.pushR j c) (2 * s.edges.length) = Sum.inr j := by
    unfold hOf
    rw [dartRev_even, pushR_triOf_T hs j c (Or.inr (Or.inl rfl))]
  have hhal : (s.pushR j c).toData.halves = Sum.inr j :: s.toData.halves := by
    rw [hh', hh]
    show (hOf (s.pushR j c) (2 * s.edges.length)) :: List.map (hOf (s.pushR j c)) s.rst = _
    rw [hh0]
    congr 1
    exact List.map_congr_left (fun q hq => hOf_old hs (pushR_appendOnly s j c) hq)
  have hnba : (Sum.inr j : MDart) ∉ s.toData.baSeg := fun hm => hn (h.baSeg_subset_dom hm)
  have hnew : posLabel (s.pushR j c).toData (s.pushR j c).toData.contour s.toData.contour.length
      (Sum.inr j) = if c = .blue then Step.e2 else Step.n2 := by
    rw [posLabel_half (by rw [hba']; exact hnba) (by exact htreen) halpn]
    unfold halfLabel
    rw [hhal, hebar]
    by_cases hcb : c = .blue
    · by_cases hu : s.upperRight = []
      · simp [hcb, hu]
      · obtain ⟨e, he⟩ := ebar_some_of_upperRight hs hu
        simp [hcb, hu, he]
    · have hcp : c = .purple := by rcases hc with h1 | ⟨h1, _⟩; exact absurd h1 hcb; exact h1
      have hu := upperRight_eq_nil (hy hcp)
      simp [hcb, hcp, ebar_none_of_upperRight hu]
  rw [← hnew]
  refine encodingWalk_append hcont ?_
  intro i hi
  have hx := contour_getElem_mem_dom h hi
  refine posLabel_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hba']
  · intro _; rw [hba', hvidx]
  · exact htree _ hx
  · intro _; exact halp _ hx
  · intro _; rw [halp _ hx]
  · intro _ _; exact halp _ hx
  · intro _ ha
    have hxH := fixed_mem_halves h hx ha
    have hne : (Sum.inr j : MDart) ≠ s.toData.contour[i] := fun e => hn (e ▸ hx)
    unfold halfLabel
    rw [hhal, hebar, idxOf_cons_new hne]
    by_cases hcu : c = .blue ∧ s.upperRight = []
    · simp [hcu, ebar_none_of_upperRight hcu.2]
    · simp only [hcu, ite_false]
      cases he : s.toData.ebar with
      | none => simp
      | some e =>
        have hem : e ∈ s.toData.dom ∧ s.toData.alp e = e := by
          rcases h.2.2.2.2.2.2.2.2.2.2.2.2.2 with h0 | ⟨e', he', he'', hae⟩
          · rw [he] at h0; cases h0
          · rw [he] at he''; cases he''; exact ⟨he', hae⟩
        have hne' : (Sum.inr j : MDart) ≠ e := fun e' => hn (e' ▸ hem.1)
        simp only [idxOf_cons_new hne']
        simp
  · rw [hcont]; exact take_append_single _ _ (by omega)

theorem ebar_of_cons {s : MullinTriangulation} (hs : WF s) {q : ℕ} {L : List ℕ}
    (hu : s.upperRight = q :: L) (hL : L ≠ []) : ∃ r ∈ L, s.toData.ebar = some (hOf s r) := by
  obtain ⟨R0, r, hR⟩ := (List.eq_nil_or_concat' L).resolve_left hL
  have hrL : r ∈ L := by rw [hR]; simp
  have hg : s.upperRight.getLast? = some r := by
    rw [hu, hR, ← List.cons_append, List.getLast?_append]; simp
  have hrm : r ∈ s.upperRight := by rw [hu]; exact List.mem_cons_of_mem _ hrL
  simp only [MullinTriangulation.upperRight, List.mem_filter, decide_eq_true_eq] at hrm
  obtain ⟨t, ht⟩ := hs.rst_triOf hrm.1
  refine ⟨r, hrL, ?_⟩
  show s.ebar = _
  unfold MullinTriangulation.ebar hOf
  rw [hg]; simp [ht]

theorem posLabel_popR (hs : WF s) (hE : 2 ≤ s.edges.length) {j : ℕ} (hj : j = s.tris.length + 1)
    {q : ℕ} {rest : List ℕ} (hrst : s.rst = q :: rest) (hq : s.dcol q = .blue)
    (h : s.toData.IsMullin)
    (hcont : (s.popR j q rest).toData.contour = s.toData.contour ++ [Sum.inr j])
    (hb : s.toData.baSeg = s.lst.reverse.map Sum.inl)
    (hb' : (s.popR j q rest).toData.baSeg = (s.popR j q rest).lst.reverse.map Sum.inl)
    (hh : s.toData.halves = s.rst.map (hOf s))
    (hh' : (s.popR j q rest).toData.halves =
      (s.popR j q rest).rst.map (hOf (s.popR j q rest)))
    (hnd : s.toData.halves.Nodup) :
    (s.popR j q rest).toData.encodingWalk = s.toData.encodingWalk ++ [Step.n2] := by
  obtain ⟨hd0, hd1, hnone, hsome, htree, htreen, hsig, hsn, -, hc1a, hc1b, hvidx, hebar1, hebar2⟩ :=
    popR_toData hs hE hj hrst hq
  obtain ⟨t', ht'⟩ := hs.rst_triOf (q := q) (by rw [hrst]; simp)
  obtain ⟨hmemh, hfixh, halph, halpn, halpo⟩ := hsome t' ht'
  set hh0 : MDart := Sum.inr t'.birth with hhdef
  have hn : (Sum.inr j : MDart) ∉ s.toData.dom := by
    rw [hd0]; exact inr_new_nmem hs hj
  have hba' : (s.popR j q rest).toData.baSeg = s.toData.baSeg := by
    rw [hb', hb]; rfl
  have hhq : hOf s q = hh0 := by unfold hOf; rw [ht']
  have hH' : (s.popR j q rest).toData.halves = rest.map (hOf s) := by
    rw [hh']
    show List.map (hOf (s.popR j q rest)) rest = _
    exact List.map_congr_left (fun r hr => hOf_old hs (popR_appendOnly s j q rest)
      (by rw [hrst]; exact List.mem_cons_of_mem _ hr))
  have hH : s.toData.halves = hh0 :: rest.map (hOf s) := by
    rw [hh, hrst, List.map_cons, hhq]
  have hnh : hh0 ∉ rest.map (hOf s) := by
    rw [hH] at hnd; exact (List.nodup_cons.1 hnd).1
  have hur : (s.popR j q rest).upperRight = rest.filter (fun d => s.dcol d = .blue) := by
    unfold MullinTriangulation.upperRight
    show rest.filter (fun d => (s.popR j q rest).dcol d = .blue) = _
    apply List.filter_congr
    intro d hd
    have : d ∈ s.rst := by rw [hrst]; simp [hd]
    rw [(popR_appendOnly s j q rest).dcol_old (hs.rst_lt d this)]
  have hur0 : s.upperRight = q :: rest.filter (fun d => s.dcol d = .blue) := by
    unfold MullinTriangulation.upperRight
    rw [hrst, List.filter_cons_of_pos (by simpa using hq)]
  have hhd : hh0 ∈ s.toData.dom := hmemh
  have hhba : hh0 ∉ s.toData.baSeg := by
    rw [hb]; simp [hhdef]
  have hnh' : hh0 ≠ Sum.inr j := fun e => hn (e ▸ hhd)
  have hnba : (Sum.inr j : MDart) ∉ s.toData.baSeg := fun hm => hn (h.baSeg_subset_dom hm)
  -- the new position
  have hnew : posLabel (s.popR j q rest).toData (s.popR j q rest).toData.contour
      s.toData.contour.length (Sum.inr j) = Step.n2 := by
    rw [posLabel_nontree (by rw [hba']; exact hnba) htreen (by rw [halpn]; exact hnh'), halpn, hcont,
      take_append_single _ _ le_rfl, List.take_length]
    have hc : hh0 ∈ s.toData.contour := by
      rw [IsMullin.mem_contour_iff h hhd]
      intro hm
      obtain ⟨b, hbm, e⟩ := List.mem_map.1 hm
      rw [hb] at hbm
      obtain ⟨d, -, rfl⟩ := List.mem_map.1 hbm
      change Sum.inl (dartRev d) = Sum.inr t'.birth at e
      exact Sum.inl_ne_inr e
    simp [hc]
  rw [← hnew]
  refine encodingWalk_append hcont ?_
  intro i hi
  have hx := contour_getElem_mem_dom h hi
  by_cases hxh : s.toData.contour[i] = hh0
  · have htr : s.toData.tree hh0 = false := rfl
    have e1 : posLabel s.toData s.toData.contour i s.toData.contour[i] = Step.e2 := by
      rw [hxh, posLabel_half hhba htr hfixh]
      obtain ⟨e, he⟩ := ebar_some_of_upperRight hs (by rw [hur0]; simp)
      unfold halfLabel
      rw [he, hH]
      simp [idxOf_cons_self']
    have e2 : posLabel (s.popR j q rest).toData (s.popR j q rest).toData.contour i
        s.toData.contour[i] = Step.e2 := by
      rw [hxh, posLabel_nontree (by rw [hba']; exact hhba) (by rw [htree _ hhd]; exact htr)
        (by rw [halph]; exact (Ne.symm hnh')), halph, hcont,
        take_append_single _ _ (by omega)]
      have : Sum.inr j ∉ s.toData.contour.take i := fun hm =>
        hn (IsMullin.contour_subset_dom h (List.mem_of_mem_take hm))
      simp [this]
    rw [e1, e2]
  · refine posLabel_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hba']
    · intro _; rw [hba', hvidx]
    · exact htree _ hx
    · intro ht; exact halpo _ hx hxh
    · intro _; rw [halpo _ hx hxh]
    · intro _ _; exact halpo _ hx hxh
    · intro _ ha
      have hxH := fixed_mem_halves h hx ha
      rw [hH] at hxH
      have hxr : s.toData.contour[i] ∈ rest.map (hOf s) := by
        rcases List.mem_cons.1 hxH with e | e
        · exact absurd e hxh
        · exact e
      have hne : hh0 ≠ s.toData.contour[i] := fun e => hxh e.symm
      unfold halfLabel
      rw [hH, hH']
      by_cases hu : (s.popR j q rest).upperRight = []
      · obtain ⟨he1, he2⟩ := hebar1 hu
        rw [he1, he2, ht']
        simp only [Option.map_some]
        rw [← hhdef]
        simp [idxOf_cons_new hne]
      · rw [hebar2 hu]
        have hLne : rest.filter (fun d => s.dcol d = .blue) ≠ [] := by rwa [hur] at hu
        obtain ⟨r, hrL, hr⟩ := ebar_of_cons hs hur0 hLne
        have hrr : r ∈ rest := (List.mem_filter.1 hrL).1
        rw [hr]
        have hne2 : hh0 ≠ hOf s r := fun e => hnh (e ▸ List.mem_map.2 ⟨r, hrr, rfl⟩)
        simp only [idxOf_cons_new hne, idxOf_cons_new hne2]
        simp
    · rw [hcont]; exact take_append_single _ _ (by omega)

theorem ba_subset_contour {m : MData D} (h : m.IsMullin) {b : D} (hb : b ∈ m.baSeg) :
    b ∈ m.contour := by
  obtain ⟨L, hL, hLN, hba, hphiL, hne⟩ := ba_spec h
  rw [hba] at hb
  obtain ⟨j, hj, rfl⟩ := mem_iterList.1 hb
  exact ba_mem_contour h hba hj

theorem alp_ba_ne_ba {m : MData D} (h : m.IsMullin) {b b' : D} (hb : b ∈ m.baSeg)
    (hb' : b' ∈ m.baSeg) : m.alp b ≠ b' := by
  obtain ⟨L, hL, hLN, hba, hphiL, hne⟩ := ba_spec h
  rw [hba] at hb hb'
  obtain ⟨j, hj, rfl⟩ := mem_iterList.1 hb
  obtain ⟨s, hs, rfl⟩ := mem_iterList.1 hb'
  exact alp_ba_ne h hba hj hs

theorem posLabel_popL (hs : WF s) (hE : 2 ≤ s.edges.length) {j : ℕ} (hj : j = s.tris.length + 1)
    {p : ℕ} {rest : List ℕ} (hl : s.lst = p :: rest) (hp : s.dcol p = .red)
    (h : s.toData.IsMullin)
    (hcont : (s.popL j p rest).toData.contour = s.toData.contour ++ [Sum.inl (dartRev p)])
    (hb : s.toData.baSeg = s.lst.reverse.map Sum.inl)
    (hb' : (s.popL j p rest).toData.baSeg = (s.popL j p rest).lst.reverse.map Sum.inl)
    (hh : s.toData.halves = s.rst.map (hOf s))
    (hh' : (s.popL j p rest).toData.halves =
      (s.popL j p rest).rst.map (hOf (s.popL j p rest))) :
    (s.popL j p rest).toData.encodingWalk = s.toData.encodingWalk ++ [Step.n1] := by
  obtain ⟨hdom, halp, hsig, htree, hc1, hc2, hvidx, hebar⟩ := popL_toData hs hE hj hl hp
  have hbE : s.toData.baSeg = (s.popL j p rest).toData.baSeg ++ [Sum.inl p] := by
    rw [hb, hb', hl]; simp [MullinTriangulation.popL]
  have hhal : (s.popL j p rest).toData.halves = s.toData.halves := by
    rw [hh', hh]
    show List.map (hOf (s.popL j p rest)) s.rst = _
    exact List.map_congr_left (fun q hq => hOf_old hs (popL_appendOnly s j p rest) hq)
  have hpba : (Sum.inl p : MDart) ∈ s.toData.baSeg := by rw [hbE]; simp
  have hnd : s.toData.baSeg.Nodup := h.baSeg_nodup
  have hpn : (Sum.inl p : MDart) ∉ (s.popL j p rest).toData.baSeg := by
    rw [hbE] at hnd
    exact fun hm => (List.nodup_append.1 hnd).2.2 _ hm _ (by simp) rfl
  have hpdom : (Sum.inl p : MDart) ∈ s.toData.dom := h.baSeg_subset_dom hpba
  have hptree : s.toData.tree (Sum.inl p) = true := h.tree_baSeg _ hpba
  have hd : s.toData.alp (Sum.inl p) = Sum.inl (dartRev p) := rfl
  have hddom : (Sum.inl (dartRev p) : MDart) ∈ s.toData.dom := hd ▸ h.alp_mem hpdom
  have hdtree : s.toData.tree (Sum.inl (dartRev p)) = true := hd ▸ h.tree_alp hpdom hptree
  have hdnba : (Sum.inl (dartRev p) : MDart) ∉ (s.popL j p rest).toData.baSeg := by
    intro hm
    have hm' : (Sum.inl (dartRev p) : MDart) ∈ s.toData.baSeg := by rw [hbE]; simp [hm]
    exact alp_ba_ne_ba h hpba hm' hd
  have hdnc : (Sum.inl (dartRev p) : MDart) ∉ s.toData.contour := by
    rw [← hd]; exact alp_ba_not_mem_contour h hpba
  have hpc : (Sum.inl p : MDart) ∈ s.toData.contour := ba_subset_contour h hpba
  have hnew : posLabel (s.popL j p rest).toData (s.popL j p rest).toData.contour
      s.toData.contour.length (Sum.inl (dartRev p)) = Step.n1 := by
    have hdd : s.toData.alp (Sum.inl (dartRev p)) = Sum.inl p := by
      rw [← hd]; exact h.alp_alp hpdom
    rw [posLabel_tree hdnba (by rw [htree _ hddom]; exact hdtree), halp _ hddom, hdd, hcont,
      take_append_single _ _ le_rfl, List.take_length]
    simp [hpc]
  rw [← hnew]
  refine encodingWalk_append hcont ?_
  intro i hi
  have hx := contour_getElem_mem_dom h hi
  by_cases hxp : s.toData.contour[i] = Sum.inl p
  · have hvle : s.toData.vidx ≤ (s.popL j p rest).toData.baSeg.length := by
      show s.lowerLeft.length ≤ _
      rw [hb', show (s.popL j p rest).lst = rest from rfl]
      unfold MullinTriangulation.lowerLeft
      rw [hl, List.reverse_cons, List.filter_append]
      simp [hp]
      exact List.length_filter_le _ _
    have e1 : posLabel s.toData s.toData.contour i s.toData.contour[i] = Step.e1 := by
      rw [hxp, posLabel_ba hpba, hbE, idxOf_snoc_new hpn]
      simp [not_lt.2 hvle]
    have e2 : posLabel (s.popL j p rest).toData (s.popL j p rest).toData.contour i
        s.toData.contour[i] = Step.e1 := by
      rw [hxp, posLabel_tree hpn (by rw [htree _ hpdom]; exact hptree), halp _ hpdom, hd, hcont,
        take_append_single _ _ (by omega)]
      have : Sum.inl (dartRev p) ∉ s.toData.contour.take i := fun hm =>
        hdnc (List.mem_of_mem_take hm)
      simp [this]
    rw [e1, e2]
  · have hxba : s.toData.contour[i] ∈ s.toData.baSeg →
        s.toData.contour[i] ∈ (s.popL j p rest).toData.baSeg := by
      intro hm
      rw [hbE] at hm
      rcases List.mem_append.1 hm with h1 | h1
      · exact h1
      · exact absurd (by simpa using h1) hxp
    refine posLabel_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · constructor
      · intro hm; rw [hbE]; exact List.mem_append_left _ hm
      · exact hxba
    · intro hm
      rw [hbE, idxOf_snoc_old (hxba hm), hvidx]
    · exact htree _ hx
    · intro _; exact halp _ hx
    · intro _; rw [halp _ hx]
    · intro _ _; exact halp _ hx
    · intro _ _; exact halfLabel_congr hebar hhal _
    · rw [hcont]; exact take_append_single _ _ (by omega)

theorem lst_yellow_of_head {s : MullinTriangulation} {Ln mn : ℤ}
    (hI : StackInv .red .yellow (s.lst.map s.dcol) Ln mn)
    (hn : ∀ p ∈ s.lst.head?, s.dcol p ≠ .red) : ∀ q ∈ s.lst, s.dcol q = .yellow := by
  obtain ⟨c, d, hm, -, -⟩ := hI
  cases c with
  | zero =>
    intro q hq
    have : s.dcol q ∈ s.lst.map s.dcol := List.mem_map.2 ⟨q, hq, rfl⟩
    rw [hm] at this
    exact (by simpa using this : ¬d = 0 ∧ s.dcol q = EdgeColor.yellow).2
  | succ c =>
    exfalso
    cases hl : s.lst with
    | nil => rw [hl] at hm; simp at hm
    | cons a l =>
      rw [hl] at hm
      simp only [List.map_cons, List.replicate_succ, List.cons_append, List.cons.injEq] at hm
      exact hn a (by simp [hl]) hm.1

theorem rst_nonblue_of_head {s : MullinTriangulation} {Ln mn : ℤ}
    (hI : StackInv .blue .purple (s.rst.map s.dcol) Ln mn)
    (hn : ∀ q ∈ s.rst.head?, s.dcol q ≠ .blue) : ∀ q ∈ s.rst, s.dcol q ≠ .blue := by
  obtain ⟨c, d, hm, -, -⟩ := hI
  cases c with
  | zero =>
    intro q hq
    have : s.dcol q ∈ s.rst.map s.dcol := List.mem_map.2 ⟨q, hq, rfl⟩
    rw [hm] at this
    simp only [List.replicate_zero, List.nil_append, List.mem_replicate] at this
    rw [this.2]; decide
  | succ c =>
    exfalso
    cases hl : s.rst with
    | nil => rw [hl] at hm; simp at hm
    | cons a l =>
      rw [hl] at hm
      simp only [List.map_cons, List.replicate_succ, List.cons_append, List.cons.injEq] at hm
      exact hn a (by simp [hl]) hm.1

theorem ofWalk_halves_nodup (xs : List Step) (hxs : xs ≠ []) :
    (MullinTriangulation.ofWalk xs).toData.halves.Nodup := by
  obtain ⟨hs, hE, R, hM, hH⟩ := cinv_ofWalk xs hxs
  have hF := hM.face
  have : (MullinTriangulation.ofWalk xs).toData.restSeg = R := restSeg_eq_of_cinv hs hE hM
  unfold MData.halves
  rw [this]
  exact (List.nodup_append.1 hF.nodup).1.filter _

theorem encodingWalk_ofWalk_append (xs : List Step) (x : Step) (hxs : xs ≠ []) :
    (MullinTriangulation.ofWalk (xs ++ [x])).toData.encodingWalk =
      (MullinTriangulation.ofWalk xs).toData.encodingWalk ++ [x] := by
  obtain ⟨hs, hE, hj⟩ := ofWalk_step_hyps hxs
  have h := ofWalk_isMullin xs hxs
  have h' := ofWalk_isMullin (xs ++ [x]) (by simp)
  have hsz := ofWalk_size (xs ++ [x]) (by simp)
  have hsz0 := ofWalk_size xs hxs
  have hb := ofWalk_baSeg xs
  have hb' := ofWalk_baSeg (xs ++ [x])
  have hh := ofWalk_halves xs hxs
  have hh' := ofWalk_halves (xs ++ [x]) (by simp)
  have hnd := ofWalk_halves_nodup xs hxs
  have hli := ofWalk_lst_inv xs
  have hri := ofWalk_rst_inv xs
  rw [ofWalk_append_singleton] at h' hsz hb' hh' ⊢
  generalize MullinTriangulation.ofWalk xs = s at *
  have hsize : (s.step (xs.length + 1) x).toData.size = s.toData.size + 1 := by
    rw [hsz, hsz0]; simp
  rcases step_cases s (xs.length + 1) x with ⟨rfl, hst⟩ | ⟨rfl, hst⟩ | ⟨rfl, p, rest, hl, hp, hst⟩ |
    ⟨rfl, hn, hst⟩ | ⟨rfl, q, rest, hr, hq, hst⟩ | ⟨rfl, hn, hst⟩
  · rw [hst] at h' hsize hb' hh' ⊢
    have := posLabel_pushL hs hE hj (c := .red) (Or.inl rfl) h
      (contour_pushL hs hE hj (Or.inl rfl) h h' hsize) hb hb' hh hh' (by simp)
    simpa using this
  · rw [hst] at h' hsize hb' hh' ⊢
    have := posLabel_pushR hs hE hj (c := .blue) (Or.inl rfl) h
      (contour_pushR hs hE hj (Or.inl rfl) h h' hsize) hb hb' hh hh' (by simp)
    simpa using this
  · rw [hst] at h' hsize hb' hh' ⊢
    have := posLabel_popL hs hE hj hl hp h
      (contour_popL hs hE hj hl hp h h' hsize) hb hb' hh hh'
    exact this
  · rw [hst] at h' hsize hb' hh' ⊢
    have := posLabel_pushL hs hE hj (c := .yellow) (Or.inr ⟨rfl, hn⟩) h
      (contour_pushL hs hE hj (Or.inr ⟨rfl, hn⟩) h h' hsize) hb hb' hh hh'
      (fun _ => lst_yellow_of_head hli hn)
    simpa using this
  · rw [hst] at h' hsize hb' hh' ⊢
    have := posLabel_popR hs hE hj hr hq h
      (contour_popR hs hE hj hr hq h h' hsize) hb hb' hh hh' hnd
    exact this
  · rw [hst] at h' hsize hb' hh' ⊢
    have := posLabel_pushR hs hE hj (c := .purple) (Or.inr ⟨rfl, hn⟩) h
      (contour_pushR hs hE hj (Or.inr ⟨rfl, hn⟩) h h' hsize) hb hb' hh hh'
      (fun _ => rst_nonblue_of_head hri hn)
    simpa using this

theorem iterList_one {α : Type*} (f : α → α) (x : α) : iterList f 1 x = [x] := by
  simp [iterList]

theorem ofWalk_single_contour (x : Step) :
    (MullinTriangulation.ofWalk [x]).toData.contour =
      [(MullinTriangulation.ofWalk [x]).toData.sigInv
        (MullinTriangulation.ofWalk [x]).toData.c1] := by
  have h := ofWalk_isMullin [x] (by simp)
  obtain ⟨k, -, -, hcont, -⟩ := contour_spec h
  have hlen := IsMullin.contour_length h
  rw [ofWalk_size [x] (by simp), hcont, length_iterList] at hlen
  have hk : k = 1 := by simpa using hlen
  rw [hcont, hk, iterList_one]

theorem ofWalk_single_encodingWalk (x : Step) :
    (MullinTriangulation.ofWalk [x]).toData.encodingWalk = [x] := by
  cases x with
  | e1 =>
    have hc1 : (MullinTriangulation.ofWalk [.e1]).toData.c1 = Sum.inl 2 := by decide
    have hsi : (MullinTriangulation.ofWalk [.e1]).toData.sigInv (Sum.inl 2) = Sum.inl 2 := by
      decide
    have hl : (MullinTriangulation.ofWalk [.e1]).lst = [2] := by decide
    have hba : (MullinTriangulation.ofWalk [.e1]).toData.baSeg = [Sum.inl 2] := by
      rw [ofWalk_baSeg, hl]; rfl
    have hv : (MullinTriangulation.ofWalk [.e1]).toData.vidx = 0 := by decide
    rw [encodingWalk_eq_mapIdx, ofWalk_single_contour, hc1, hsi]
    simp only [List.mapIdx_cons, List.mapIdx_nil]
    rw [posLabel_ba (by rw [hba]; simp), hba, hv]
    simp
  | n1 =>
    have hc1 : (MullinTriangulation.ofWalk [.n1]).toData.c1 = Sum.inl 2 := by decide
    have hsi : (MullinTriangulation.ofWalk [.n1]).toData.sigInv (Sum.inl 2) = Sum.inl 2 := by
      decide
    have hl : (MullinTriangulation.ofWalk [.n1]).lst = [2] := by decide
    have hba : (MullinTriangulation.ofWalk [.n1]).toData.baSeg = [Sum.inl 2] := by
      rw [ofWalk_baSeg, hl]; rfl
    have hv : (MullinTriangulation.ofWalk [.n1]).toData.vidx = 1 := by decide
    rw [encodingWalk_eq_mapIdx, ofWalk_single_contour, hc1, hsi]
    simp only [List.mapIdx_cons, List.mapIdx_nil]
    rw [posLabel_ba (by rw [hba]; simp), hba, hv]
    simp
  | e2 =>
    have hc1 : (MullinTriangulation.ofWalk [.e2]).toData.c1 = Sum.inr 1 := by decide
    have hsi : (MullinTriangulation.ofWalk [.e2]).toData.sigInv (Sum.inr 1) = Sum.inr 1 := by
      decide
    have hl : (MullinTriangulation.ofWalk [.e2]).lst = [] := by decide
    have hba : (MullinTriangulation.ofWalk [.e2]).toData.baSeg = [] := by
      rw [ofWalk_baSeg, hl]; rfl
    have hhal : (MullinTriangulation.ofWalk [.e2]).toData.halves = [Sum.inr 1] := by
      rw [ofWalk_halves [.e2] (by simp)]; decide
    have hal : (MullinTriangulation.ofWalk [.e2]).toData.alp (Sum.inr 1) = Sum.inr 1 := by
      decide
    have htr : (MullinTriangulation.ofWalk [.e2]).toData.tree (Sum.inr 1) = false := by decide
    have heb : (MullinTriangulation.ofWalk [.e2]).toData.ebar = some (Sum.inr 1) := by decide
    rw [encodingWalk_eq_mapIdx, ofWalk_single_contour, hc1, hsi]
    simp only [List.mapIdx_cons, List.mapIdx_nil]
    rw [posLabel_half (by rw [hba]; simp) htr hal]
    unfold halfLabel
    rw [heb, hhal]
    simp
  | n2 =>
    have hc1 : (MullinTriangulation.ofWalk [.n2]).toData.c1 = Sum.inr 1 := by decide
    have hsi : (MullinTriangulation.ofWalk [.n2]).toData.sigInv (Sum.inr 1) = Sum.inr 1 := by
      decide
    have hl : (MullinTriangulation.ofWalk [.n2]).lst = [] := by decide
    have hba : (MullinTriangulation.ofWalk [.n2]).toData.baSeg = [] := by
      rw [ofWalk_baSeg, hl]; rfl
    have hal : (MullinTriangulation.ofWalk [.n2]).toData.alp (Sum.inr 1) = Sum.inr 1 := by
      decide
    have htr : (MullinTriangulation.ofWalk [.n2]).toData.tree (Sum.inr 1) = false := by decide
    have heb : (MullinTriangulation.ofWalk [.n2]).toData.ebar = none := by decide
    rw [encodingWalk_eq_mapIdx, ofWalk_single_contour, hc1, hsi]
    simp only [List.mapIdx_cons, List.mapIdx_nil]
    rw [posLabel_half (by rw [hba]; simp) htr hal]
    unfold halfLabel
    rw [heb]

/-- **The encoding walk of the Mullin map of a nonempty walk is the walk** (`f₃ ∘ f₂ ∘ f₁ = id`,
Proposition 2.7). -/
theorem ofWalk_encodingWalk (xs : List Step) (hxs : xs ≠ []) :
    (MullinTriangulation.ofWalk xs).toData.encodingWalk = xs := by
  induction xs using List.reverseRecOn with
  | nil => exact absurd rfl hxs
  | append_singleton xs x ih =>
    by_cases h : xs = []
    · subst h; exact ofWalk_single_encodingWalk x
    · rw [encodingWalk_ofWalk_append xs x h, ih h]

theorem mullinMap_encodingWalk (xs : List Step) : (mullinMap xs).encodingWalk = xs := by
  by_cases h : xs = []
  · subst h; simp [mullinMap, MMap.encodingWalk]
  · have h' : xs.isEmpty = false := by simpa using h
    simp only [mullinMap, h', Bool.false_eq_true, ite_false, MMap.encodingWalk]
    exact ofWalk_encodingWalk xs h

end DirectedUST.Mullin
