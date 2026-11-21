module

public import DirectedUST.Frozen.Anchors.Prop_2_7
public import DirectedUST.Infrastructure.Mullin.Generic.Transport
public import DirectedUST.Infrastructure.Mullin.Procedure.EncodingWalk
public import DirectedUST.Frozen.MullinMap.MMap_vIdx
public import DirectedUST.Frozen.MullinMap.MMap_eIdx
public import DirectedUST.Frozen.MullinMap.MMap_arcLen
public import DirectedUST.Frozen.MullinMap.MMap_halfCount
public import DirectedUST.Frozen.MullinMap.MMap_UnmarkedIso

/-!
# Marks of Mullin maps and the counting part of Lemma 2.10 (packet L1)

Re-marking (`remark`: change `v̄` and `ē` keeping the unmarked data `(M̄, T, C¹, C²)`),
`marks_in_range`, symmetry and transitivity of unmarked isomorphisms of Mullin data, and
`exists_unique_walk_with_marks`: in the unmarked-isomorphism class of the Mullin map of a walk `w₀`,
for every `i ≤ |ba|` and `j ≤ #halves` there is exactly one walk with marks `(vIdx, eIdx) = (i, j)`.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin

section Generic

variable {D D' D'' : Type}

/-- Re-marking: the Mullin data with the same unmarked data and the marks `v̄` at index `i` along
`ba` and `ē` the `j`-th half edge (`ē` empty for `j = 0`). -/
def remark [DecidableEq D] (m : MData D) (i j : ℕ) : MData D :=
  { m with vidx := i, ebar := if j = 0 then none else m.halves[j - 1]? }

/-- A half edge of `halves` lies in `dom` and is fixed by `alp`. -/
theorem halves_mem_dom_alp [DecidableEq D] {m : MData D} (hm : m.IsMullin) {e : D}
    (he : e ∈ m.halves) : e ∈ m.dom ∧ m.alp e = e := by
  unfold MData.halves at he
  obtain ⟨h1, h2⟩ := List.mem_filter.mp he
  exact ⟨(Transport.refl hm.closed hm.c1_mem hm.c2_mem).restSeg_mem_dom h1, by simpa using h2⟩

/-- Re-marking a Mullin map with valid marks gives a Mullin map with the same unmarked data and the
requested marks (`halves` must be duplicate free, as it is for the Mullin map of a walk). -/
theorem remark_isMullin [DecidableEq D] {m : MData D} (hm : m.IsMullin) (hnd : m.halves.Nodup)
    {i j : ℕ} (hi : i ≤ m.baSeg.length) (hj : j ≤ m.halves.length) :
    (remark m i j).IsMullin ∧ MData.IsUnmarkedIso id m (remark m i j) ∧ (remark m i j).vidx = i ∧
      (MMap.proper (remark m i j)).eIdx = j := by
  have hlast : (remark m i j).ebar = none ∨
      ∃ e ∈ (remark m i j).dom, (remark m i j).ebar = some e ∧ (remark m i j).alp e = e := by
    by_cases h0 : j = 0
    · left; simp [remark, h0]
    · right
      have hlt : j - 1 < m.halves.length := by omega
      refine ⟨m.halves[j - 1], (halves_mem_dom_alp hm (List.getElem_mem hlt)).1, ?_,
        (halves_mem_dom_alp hm (List.getElem_mem hlt)).2⟩
      simp [remark, h0, hlt]
  refine ⟨?_, ⟨Set.bijOn_id _, fun d _ => ⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -, h13, -⟩ := hm
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hi, h13, hlast⟩
  · by_cases h0 : j = 0
    · simp [MMap.eIdx, remark, h0]
    · have hlt : j - 1 < m.halves.length := by omega
      have hh : (remark m i j).halves = m.halves := rfl
      have he : (remark m i j).ebar = some m.halves[j - 1] := by
        simp [remark, h0, List.getElem?_eq_getElem hlt]
      simp only [MMap.eIdx, he, hh]
      rw [hnd.idxOf_getElem]
      omega

/-- The marks of Mullin data are in range: `v̄` lies on `ba` and the rank of `ē` is at most the
number of half edges. -/
theorem marks_in_range_data [DecidableEq D] {m : MData D} (hm : m.IsMullin) :
    m.vidx ≤ m.baSeg.length ∧ (MMap.proper m).eIdx ≤ m.halves.length := by
  refine ⟨hm.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  rcases hm.2.2.2.2.2.2.2.2.2.2.2.2.2 with h | ⟨e, he, h1, h2⟩
  · simp [MMap.eIdx, h]
  · have hmem : e ∈ m.halves :=
      fixed_mem_halves hm he h2
    simp only [MMap.eIdx, h1]
    have := List.idxOf_lt_length_of_mem hmem
    omega

/-- Symmetry of unmarked isomorphisms of Mullin data. -/
theorem isUnmarkedIso_symm [DecidableEq D] {m : MData D} {m' : MData D'} (hm : m.IsMullin)
    {f : D → D'} (hf : MData.IsUnmarkedIso f m m') : ∃ g : D' → D, MData.IsUnmarkedIso g m' m := by
  have : Nonempty D := ⟨m.c1⟩
  classical
  have hinv := hf.1.invOn_invFunOn
  refine ⟨Function.invFunOn f {d | d ∈ m.dom}, hf.1.symm hinv.symm, ?_, ?_, ?_⟩
  · intro d' hd'
    obtain ⟨d, hd, rfl⟩ := hf.1.surjOn hd'
    obtain ⟨ha, hs, ht⟩ := hf.2.1 d hd
    have hL := hinv.1
    have e1 : Function.invFunOn f {d | d ∈ m.dom} (f d) = d := hL hd
    refine ⟨?_, ?_, ?_⟩
    · rw [← ha, e1]; exact hL (hm.alp_mem hd)
    · rw [← hs, e1]; exact hL (hm.sig_mem hd)
    · rw [e1, ht]
  · rw [← hf.2.2.1]; exact hinv.1 hm.c1_mem
  · rw [← hf.2.2.2]; exact hinv.1 hm.c2_mem

/-- Transitivity of unmarked isomorphisms of Mullin data. -/
theorem isUnmarkedIso_trans {m : MData D} {m' : MData D'} {m'' : MData D''} {f : D → D'}
    {g : D' → D''} (hf : MData.IsUnmarkedIso f m m') (hg : MData.IsUnmarkedIso g m' m'') :
    MData.IsUnmarkedIso (g ∘ f) m m'' := by
  refine ⟨hg.1.comp hf.1, ?_, ?_, ?_⟩
  · intro d hd
    have hd' : f d ∈ m'.dom := hf.1.mapsTo hd
    obtain ⟨a1, s1, t1⟩ := hf.2.1 d hd
    obtain ⟨a2, s2, t2⟩ := hg.2.1 (f d) hd'
    refine ⟨?_, ?_, ?_⟩
    · simp only [Function.comp, a1, a2]
    · simp only [Function.comp, s1, s2]
    · simp only [Function.comp, t2, t1]
  · simp only [Function.comp, hf.2.2.1, hg.2.2.1]
  · simp only [Function.comp, hf.2.2.2, hg.2.2.2]

/-- An unmarked isomorphism of Mullin data preserving `v̄` and the rank of `ē` is a full isomorphism. -/
theorem iso_of_unmarkedIso_marks [DecidableEq D] [DecidableEq D'] {m : MData D} {m' : MData D'}
    (hm : m.IsMullin) (hm' : m'.IsMullin) {f : D → D'} (hf : MData.IsUnmarkedIso f m m')
    (hv : m.vidx = m'.vidx) (he : (MMap.proper m).eIdx = (MMap.proper m').eIdx) :
    MData.Iso m m' := by
  refine ⟨f, hf, hv, ?_⟩
  have T := Transport.of_isUnmarkedIso hm hm' hf
  rcases hm.2.2.2.2.2.2.2.2.2.2.2.2.2 with h1 | ⟨e, hed, h1, h2⟩ <;>
    rcases hm'.2.2.2.2.2.2.2.2.2.2.2.2.2 with h1' | ⟨e', hed', h1', h2'⟩
  · simp [h1, h1']
  · simp [MMap.eIdx, h1, h1'] at he
  · simp [MMap.eIdx, h1, h1'] at he
  · rw [h1, h1']
    simp only [MMap.eIdx, h1, h1', Nat.add_right_cancel_iff] at he
    have hm1 : e ∈ m.halves := fixed_mem_halves hm hed h2
    have hm2 : e' ∈ m'.halves := fixed_mem_halves hm' hed' h2'
    have hfe : f e ∈ m'.halves := by rw [T.halves]; exact List.mem_map_of_mem hm1
    rw [← T.idxOf_halves hed] at he
    simpa using (List.idxOf_inj hfe).mp he

end Generic

section Maps

variable {D D' D'' : Type}

/-- Symmetry of unmarked isomorphism of Mullin maps. -/
theorem mmap_unmarkedIso_symm [DecidableEq D] {m : MMap D} {m' : MMap D'} (hm : m.IsMullin)
    (h : m.UnmarkedIso m') : m'.UnmarkedIso m := by
  cases m with
  | point => cases m' <;> simp_all [MMap.UnmarkedIso]
  | proper a =>
    cases m' with
    | point => simp [MMap.UnmarkedIso] at h
    | proper b => obtain ⟨f, hf⟩ := h; exact isUnmarkedIso_symm hm hf

/-- Transitivity of unmarked isomorphism of Mullin maps. -/
theorem mmap_unmarkedIso_trans {m : MMap D} {m' : MMap D'} {m'' : MMap D''}
    (h : m.UnmarkedIso m') (h' : m'.UnmarkedIso m'') : m.UnmarkedIso m'' := by
  cases m with
  | point => cases m' <;> cases m'' <;> simp_all [MMap.UnmarkedIso]
  | proper a =>
    cases m' with
    | point => simp [MMap.UnmarkedIso] at h
    | proper b =>
      cases m'' with
      | point => simp [MMap.UnmarkedIso] at h'
      | proper c =>
        obtain ⟨f, hf⟩ := h; obtain ⟨g, hg⟩ := h'
        exact ⟨g ∘ f, isUnmarkedIso_trans hf hg⟩

theorem mmap_unmarkedIso_refl (m : MMap D) : m.UnmarkedIso m := by
  cases m with
  | point => trivial
  | proper d => exact ⟨id, Set.bijOn_id _, fun _ _ => ⟨rfl, rfl, rfl⟩, rfl, rfl⟩

end Maps

section Walks

theorem mullinMap_nil : mullinMap [] = MMap.point := by simp [mullinMap]

theorem mullinMap_ne_nil {xs : List Step} (h : xs ≠ []) :
    mullinMap xs = MMap.proper (MullinTriangulation.ofWalk xs).toData := by
  simp [mullinMap, h]

/-- The marks of the Mullin map of a walk are in range. -/
theorem marks_in_range (n : ℕ) (w : Fin n → Step) :
    (mullinMap (List.ofFn w)).vIdx ≤ (mullinMap (List.ofFn w)).arcLen ∧
      (mullinMap (List.ofFn w)).eIdx ≤ (mullinMap (List.ofFn w)).halfCount := by
  by_cases h : List.ofFn w = []
  · simp [h, mullinMap_nil, MMap.vIdx, MMap.arcLen, MMap.eIdx, MMap.halfCount]
  · have hm := (DirectedUST.prop_2_7.1 (List.ofFn w)).1
    rw [mullinMap_ne_nil h] at hm ⊢
    exact marks_in_range_data (m := (MullinTriangulation.ofWalk (List.ofFn w)).toData) hm

/-- Two walks whose Mullin maps have unmarked isomorphic data and the same marks are equal. -/
theorem walk_eq_of_unmarkedIso_marks {xs ys : List Step}
    (h : (mullinMap xs).UnmarkedIso (mullinMap ys)) (hv : (mullinMap xs).vIdx = (mullinMap ys).vIdx)
    (he : (mullinMap xs).eIdx = (mullinMap ys).eIdx) : xs = ys := by
  by_cases hx : xs = [] <;> by_cases hy : ys = []
  · rw [hx, hy]
  · rw [hx, mullinMap_nil, mullinMap_ne_nil hy] at h; simp [MMap.UnmarkedIso] at h
  · rw [hy, mullinMap_nil, mullinMap_ne_nil hx] at h; simp [MMap.UnmarkedIso] at h
  · have h1 := (DirectedUST.prop_2_7.1 xs)
    have h2 := (DirectedUST.prop_2_7.1 ys)
    rw [mullinMap_ne_nil hx] at h1
    rw [mullinMap_ne_nil hy] at h2
    rw [mullinMap_ne_nil hx, mullinMap_ne_nil hy] at h hv he
    obtain ⟨f, hf⟩ := h
    have hI := iso_of_unmarkedIso_marks h1.1 h2.1 hf hv he
    have := DirectedUST.prop_2_7.2.2 MDart MDart (MMap.proper _) (MMap.proper _) h1.1 h2.1 hI
    rw [← h1.2.2, ← h2.2.2]
    exact this

/-- Counting: in the unmarked-isomorphism class of the Mullin map of `w₀`, exactly one walk has
marks `(i, j)`. -/
theorem exists_unique_walk_with_marks (n : ℕ) (w₀ : Fin n → Step) (i j : ℕ)
    (hi : i ≤ (mullinMap (List.ofFn w₀)).arcLen) (hj : j ≤ (mullinMap (List.ofFn w₀)).halfCount) :
    ∃! w : Fin n → Step, (mullinMap (List.ofFn w)).UnmarkedIso (mullinMap (List.ofFn w₀)) ∧
      (mullinMap (List.ofFn w)).vIdx = i ∧ (mullinMap (List.ofFn w)).eIdx = j := by
  have hex : ∃ w : Fin n → Step, (mullinMap (List.ofFn w)).UnmarkedIso (mullinMap (List.ofFn w₀)) ∧
      (mullinMap (List.ofFn w)).vIdx = i ∧ (mullinMap (List.ofFn w)).eIdx = j := by
    by_cases h0 : List.ofFn w₀ = []
    · refine ⟨w₀, mmap_unmarkedIso_refl _, ?_, ?_⟩
      · simp only [h0, mullinMap_nil, MMap.arcLen, MMap.vIdx] at hi ⊢; omega
      · simp only [h0, mullinMap_nil, MMap.halfCount, MMap.eIdx] at hj ⊢; omega
    · set a := (MullinTriangulation.ofWalk (List.ofFn w₀)).toData with hadef
      have ha := mullinMap_ne_nil h0
      have hnd : a.halves.Nodup := ofWalk_halves_nodup _ h0
      have hc1 := DirectedUST.prop_2_7.1 (List.ofFn w₀)
      rw [ha] at hc1
      have hmM : a.IsMullin := hc1.1
      have hsz : a.size = n := by
        have h := hc1.2.1
        simp only [List.length_ofFn] at h
        exact h
      rw [ha] at hi hj
      simp only [MMap.arcLen, MMap.halfCount] at hi hj
      obtain ⟨hR1, hUI, hR3, hR4⟩ := remark_isMullin hmM hnd hi hj
      have hRM : (MMap.proper (remark a i j)).IsMullin := hR1
      obtain ⟨hlen, hIso⟩ := DirectedUST.prop_2_7.2.1 MDart (MMap.proper (remark a i j)) hRM
      have hlen' : (MMap.proper (remark a i j)).encodingWalk.length = n := by
        rw [hlen]; exact hsz
      generalize (MMap.proper (remark a i j)).encodingWalk = ys at hlen' hIso
      have hysne : ys ≠ [] := by
        intro h; rw [h] at hlen'; simp at hlen'; subst hlen'; simp at h0
      refine ⟨fun k => ys[k.1]'(hlen' ▸ k.2), ?_⟩
      have hw : List.ofFn (fun k : Fin n => ys[k.1]'(hlen' ▸ k.2)) = ys :=
        List.ext_getElem (by simp [hlen']) (by simp)
      rw [hw]
      rw [mullinMap_ne_nil hysne] at hIso ⊢
      have hbM := (DirectedUST.prop_2_7.1 ys).1
      rw [mullinMap_ne_nil hysne] at hbM
      obtain ⟨hv', he'⟩ := mmap_vIdx_eIdx_iso hRM hbM hIso
      obtain ⟨f, hf⟩ := hIso
      refine ⟨?_, ?_, ?_⟩
      · rw [ha]
        exact isUnmarkedIso_symm hmM (isUnmarkedIso_trans hUI hf.1)
      · rw [← hv']; exact hR3
      · rw [← he']; exact hR4
  obtain ⟨w, hw⟩ := hex
  refine ⟨w, hw, fun w' hw' => ?_⟩
  have hMw := (DirectedUST.prop_2_7.1 (List.ofFn w)).1
  have h1 : (mullinMap (List.ofFn w')).UnmarkedIso (mullinMap (List.ofFn w)) :=
    mmap_unmarkedIso_trans hw'.1 (mmap_unmarkedIso_symm hMw hw.1)
  have := walk_eq_of_unmarkedIso_marks h1 (hw'.2.1.trans hw.2.1.symm) (hw'.2.2.trans hw.2.2.symm)
  exact List.ofFn_injective this

end Walks

end DirectedUST.Internal
