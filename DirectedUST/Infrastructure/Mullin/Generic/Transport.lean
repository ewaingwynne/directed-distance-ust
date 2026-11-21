module

public import DirectedUST.Infrastructure.Mullin.Generic.Laws
public import DirectedUST.Frozen.MullinMap.MData_IsUnmarkedIso
public import DirectedUST.Frozen.MullinMap.MData_halves
public import DirectedUST.Frozen.MullinMap.MData_encodingWalk
public import DirectedUST.Frozen.MullinMap.MData_orient
public import DirectedUST.Frozen.MullinMap.MData_Iso
public import DirectedUST.Frozen.MullinMap.MData_IsIso
public import DirectedUST.Frozen.MullinMap.MMap_Iso
public import DirectedUST.Frozen.MullinMap.MMap_UnmarkedIso
public import DirectedUST.Frozen.MullinMap.MMap_IsMullin
public import DirectedUST.Frozen.MullinMap.MMap_encodingWalk
public import DirectedUST.Frozen.MullinMap.MMap_orient
public import DirectedUST.Frozen.MullinMap.MMap_arcLen
public import DirectedUST.Frozen.MullinMap.MMap_halfCount
public import DirectedUST.Frozen.MullinMap.MMap_eIdx
public import DirectedUST.Frozen.MullinMap.MMap_vIdx

/-!
# Transport along isomorphisms of Mullin data (packet C1-B)

`Transport f m m'` is the generic hypothesis: `f` maps the (duplicate-free, `alp`/`sig`/`sigInv`
closed) dart list of `m` bijectively onto that of `m'`, commutes with `alp`, `sig`, `sigInv`,
preserves `tree` and the corners `c1`, `c2`.  It does not mention the marks `vidx`, `ebar` and
does not need the planarity, spanning-tree or boundary laws of `IsMullin`, so the Lemma 2.19 cut
maps can reuse it for their partial data.  Under it:

* `phi`, `cstep`, iterates, `iterList`, `orbit` are transported (`phi`, `cstep`, `iterate`,
  `map_iterList`, `map_orbit`, `sigOrbit`);
* `baSeg`, `restSeg`, `halves`, `contour` are transported elementwise by `List.map f`
  (`baSeg`, `restSeg`, `halves`, `contour`), positions are preserved (`idxOf_baSeg`,
  `idxOf_halves`, `idxOf_contour`, `idxOf_map`, `contains_map`), lengths agree;
* `treeReach` is transported as a set (`treeReach_rel`);
* `orient` is transported (`mem_orient_iff`); `encodingWalk` is invariant if the marks are
  preserved (`encodingWalk`).

`Transport.of_isUnmarkedIso` shows the predicate holds for the real objects: an unmarked isomorphism
between two `IsMullin` data (`sigInv` commutes with `f` by the rotation laws).  The
source-facing consequences are `encodingWalk_iso_invariant` (Proposition 2.7, conjunct 3),
`orient_iso_invariant` and `arcLen_halfCount_unmarkedIso` (Lemma 2.10), with `MMap`-level
versions `mmap_*`.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

section ListLemmas
variable {α β : Type*}

theorem takeWhile_map_congr (f : α → β) (p : α → Bool) (q : β → Bool) (l : List α)
    (h : ∀ x ∈ l, q (f x) = p x) : (l.map f).takeWhile q = (l.takeWhile p).map f := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.takeWhile_cons]
    rw [h a (by simp)]
    split_ifs
    · simp [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    · rfl

theorem filter_map_congr (f : α → β) (p : α → Bool) (q : β → Bool) (l : List α)
    (h : ∀ x ∈ l, q (f x) = p x) : (l.map f).filter q = (l.filter p).map f := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.filter_cons]
    rw [h a (by simp)]
    split_ifs
    · simp [ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    · exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem idxOf_map_of_injOn [DecidableEq α] [DecidableEq β] (f : α → β) (S : Set α)
    (hf : Set.InjOn f S) (l : List α) (hl : ∀ x ∈ l, x ∈ S) {x : α} (hx : x ∈ S) :
    (l.map f).idxOf (f x) = l.idxOf x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a ∈ S := hl a (by simp)
    have ih' := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    by_cases hax : a = x
    · subst hax; simp
    · have : f a ≠ f x := fun h => hax (hf ha hx h)
      simp [this, hax, ih']

theorem contains_map_of_injOn [DecidableEq α] [DecidableEq β] (f : α → β) (S : Set α)
    (hf : Set.InjOn f S) (l : List α) (hl : ∀ x ∈ l, x ∈ S) {x : α} (hx : x ∈ S) :
    (l.map f).contains (f x) = l.contains x := by
  rw [Bool.eq_iff_iff]
  simp only [List.contains_iff_mem]
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := List.mem_map.1 h
    rwa [← hf (hl y hy) hx hyx]
  · exact fun h => List.mem_map_of_mem h

end ListLemmas

variable {D D' : Type}

/-- The generic transport hypothesis: `f` is a bijection of the dart lists commuting with `alp`,
`sig`, `sigInv`, preserving `tree` and the corners; `m` is closed (`Closed`) and `m'` has a
duplicate-free dart list (its closure follows, `Transport.closed'`). -/
structure Transport (f : D → D') (m : MData D) (m' : MData D') : Prop where
  closed : Closed m
  nodup' : m'.dom.Nodup
  bij : Set.BijOn f {d | d ∈ m.dom} {d | d ∈ m'.dom}
  alp : ∀ d ∈ m.dom, f (m.alp d) = m'.alp (f d)
  sig : ∀ d ∈ m.dom, f (m.sig d) = m'.sig (f d)
  sigInv : ∀ d ∈ m.dom, f (m.sigInv d) = m'.sigInv (f d)
  tree : ∀ d ∈ m.dom, m'.tree (f d) = m.tree d
  c1_mem : m.c1 ∈ m.dom
  c2_mem : m.c2 ∈ m.dom
  c1 : f m.c1 = m'.c1
  c2 : f m.c2 = m'.c2

namespace Transport

variable {f : D → D'} {m : MData D} {m' : MData D'} (T : Transport f m m')
include T

/-- `f` maps `dom` into `dom'`. -/
theorem mem' {d : D} (hd : d ∈ m.dom) : f d ∈ m'.dom := T.bij.mapsTo hd

theorem injOn : Set.InjOn f {d | d ∈ m.dom} := T.bij.injOn

theorem inj {d e : D} (hd : d ∈ m.dom) (he : e ∈ m.dom) : f d = f e ↔ d = e :=
  ⟨fun h => T.injOn hd he h, fun h => h ▸ rfl⟩

theorem surj {d' : D'} (hd : d' ∈ m'.dom) : ∃ d ∈ m.dom, f d = d' := by
  obtain ⟨d, hd, h⟩ := T.bij.surjOn hd
  exact ⟨d, hd, h⟩

theorem closed' : Closed m' := by
  refine ⟨T.nodup', fun d' hd' => ?_⟩
  obtain ⟨d, hd, rfl⟩ := T.surj hd'
  refine ⟨?_, ?_, ?_⟩
  · rw [← T.alp d hd]; exact T.mem' (T.closed.alp_mem hd)
  · rw [← T.sig d hd]; exact T.mem' (T.closed.sig_mem hd)
  · rw [← T.sigInv d hd]; exact T.mem' (T.closed.sigInv_mem hd)

theorem c1_mem' : m'.c1 ∈ m'.dom := T.c1 ▸ T.mem' T.c1_mem
theorem c2_mem' : m'.c2 ∈ m'.dom := T.c2 ▸ T.mem' T.c2_mem

/-- the dart lists are in bijection -/
theorem dom_perm : (m.dom.map f).Perm m'.dom := by
  classical
  rw [List.perm_ext_iff_of_nodup]
  · intro a
    constructor
    · intro h
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      exact T.mem' hd
    · intro h
      obtain ⟨d, hd, rfl⟩ := T.surj h
      exact List.mem_map_of_mem hd
  · exact List.Nodup.map_on (fun x hx y hy h => T.injOn hx hy h) T.closed.nodup
  · exact T.nodup'

theorem length_dom : m'.dom.length = m.dom.length := by
  classical
  rw [← T.dom_perm.length_eq, List.length_map]

theorem phi {d : D} (hd : d ∈ m.dom) : f (m.phi d) = m'.phi (f d) := by
  unfold MData.phi
  rw [T.sig _ (T.closed.alp_mem hd), T.alp d hd]

theorem cstep {d : D} (hd : d ∈ m.dom) : f (m.cstep d) = m'.cstep (f d) := by
  unfold MData.cstep
  rw [T.tree d hd]
  split
  · rw [T.sigInv _ (T.closed.alp_mem hd), T.alp d hd]
  · exact T.sigInv d hd

omit T in
/-- `f` commutes with iterates of commuting maps. -/
theorem iterate {g : D → D} {g' : D' → D'} (hg : ∀ d ∈ m.dom, g d ∈ m.dom)
    (hgg : ∀ d ∈ m.dom, f (g d) = g' (f d)) {x : D} (hx : x ∈ m.dom) (k : ℕ) :
    f (g^[k] x) = g'^[k] (f x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (hg x hx), hgg x hx]

omit T in
/-- `f` maps `iterList g n x` to `iterList g' n (f x)`. -/
theorem map_iterList {g : D → D} {g' : D' → D'} (hg : ∀ d ∈ m.dom, g d ∈ m.dom)
    (hgg : ∀ d ∈ m.dom, f (g d) = g' (f d)) {x : D} (hx : x ∈ m.dom) (n : ℕ) :
    (iterList g n x).map f = iterList g' n (f x) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, getElem?_iterList, getElem?_iterList]
  split_ifs
  · simp only [Option.map_some, Option.some.injEq]
    exact iterate hg hgg hx i
  · rfl

theorem map_orbit {g : D → D} {g' : D' → D'}
    (hg : ∀ d ∈ m.dom, g d ∈ m.dom)
    (hgg : ∀ d ∈ m.dom, f (g d) = g' (f d)) {x : D} (hx : x ∈ m.dom) :
    (m.orbit g x).map f = m'.orbit g' (f x) := by
  unfold MData.orbit
  rw [T.length_dom, map_iterList hg hgg hx]

theorem phi_mem_dom : ∀ d ∈ m.dom, m.phi d ∈ m.dom := fun _ hd => T.closed.phi_mem hd

theorem cstep_mem_dom : ∀ d ∈ m.dom, m.cstep d ∈ m.dom := fun _ hd => T.closed.cstep_mem hd

section Segments

variable [DecidableEq D] [DecidableEq D']

/-- `baSeg` is transported elementwise. -/
theorem baSeg : m'.baSeg = m.baSeg.map f := by
  have hst : (iterList m.phi m.dom.length m.c1).map f
      = iterList m'.phi m'.dom.length m'.c1 := by
    rw [T.length_dom, ← T.c1]
    exact map_iterList T.phi_mem_dom (fun _ hd => T.phi hd) T.c1_mem _
  unfold MData.baSeg
  simp only
  rw [← hst, takeWhile_map_congr f (fun x => decide (x ≠ m.c2)) (fun x => decide (x ≠ m'.c2)),
    List.length_map, List.map_take]
  intro x hx
  have hx' := iterList_mem_dom T.phi_mem_dom T.c1_mem _ hx
  rw [← T.c2]
  simp [T.inj hx' T.c2_mem]

/-- `restSeg` is transported elementwise. -/
theorem restSeg : m'.restSeg = m.restSeg.map f := by
  have hst : (iterList m.phi (m.dom.length + 1) m.c2).map f
      = iterList m'.phi (m'.dom.length + 1) m'.c2 := by
    rw [T.length_dom, ← T.c2]
    exact map_iterList T.phi_mem_dom (fun _ hd => T.phi hd) T.c2_mem _
  unfold MData.restSeg
  simp only
  rw [← hst, T.length_dom]
  simp only [← List.map_drop, ← List.map_take]
  rw [
takeWhile_map_congr f (fun x => decide (x ≠ m.c1)) (fun x => decide (x ≠ m'.c1)),
    List.length_map]
  intro x hx
  have hx' := iterList_mem_dom T.phi_mem_dom T.c2_mem _
    (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  rw [← T.c1]
  simp [T.inj hx' T.c1_mem]

omit [DecidableEq D'] in
theorem restSeg_mem_dom {d : D} (hd : d ∈ m.restSeg) : d ∈ m.dom :=
  T.closed.restSeg_subset T.c2_mem hd

omit [DecidableEq D'] in
theorem baSeg_mem_dom {d : D} (hd : d ∈ m.baSeg) : d ∈ m.dom :=
  T.closed.baSeg_subset T.c1_mem hd

omit [DecidableEq D'] in
theorem contour_mem_dom {d : D} (hd : d ∈ m.contour) : d ∈ m.dom :=
  T.closed.contour_subset T.c1_mem hd

/-- `halves` is transported elementwise (in order). -/
theorem halves : m'.halves = m.halves.map f := by
  unfold MData.halves
  rw [T.restSeg]
  apply filter_map_congr
  intro x hx
  have hx' := T.restSeg_mem_dom hx
  rw [← T.alp x hx']
  simp [T.inj (T.closed.alp_mem hx') hx']

/-- `contour` is transported elementwise. -/
theorem contour : m'.contour = m.contour.map f := by
  have hs1 : f (m.sigInv m.c1) = m'.sigInv m'.c1 := by rw [← T.c1]; exact T.sigInv _ T.c1_mem
  have hs2 : f (m.sigInv m.c2) = m'.sigInv m'.c2 := by rw [← T.c2]; exact T.sigInv _ T.c2_mem
  have hst : (iterList m.cstep (m.dom.length + 2) (m.sigInv m.c1)).map f
      = iterList m'.cstep (m'.dom.length + 2) (m'.sigInv m'.c1) := by
    rw [T.length_dom, ← hs1]
    exact map_iterList T.cstep_mem_dom (fun d hd => T.cstep hd)
      (T.closed.sigInv_mem T.c1_mem) _
  unfold MData.contour
  simp only
  rw [← hst, T.length_dom]
  simp only [← List.map_drop, ← List.map_take]
  rw [takeWhile_map_congr f (fun x => decide (x ≠ m.sigInv m.c2))
    (fun x => decide (x ≠ m'.sigInv m'.c2)), List.length_map]
  intro x hx
  have hx' := iterList_mem_dom T.cstep_mem_dom (T.closed.sigInv_mem T.c1_mem) _
    (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  rw [← hs2]
  simp [T.inj hx' (T.closed.sigInv_mem T.c2_mem)]

/-- Positions in a transported list. -/
theorem idxOf_map {l : List D} (hl : ∀ x ∈ l, x ∈ m.dom) {x : D} (hx : x ∈ m.dom) :
    (l.map f).idxOf (f x) = l.idxOf x :=
  idxOf_map_of_injOn f {d | d ∈ m.dom} T.injOn l hl hx

theorem contains_map {l : List D} (hl : ∀ x ∈ l, x ∈ m.dom) {x : D} (hx : x ∈ m.dom) :
    (l.map f).contains (f x) = l.contains x :=
  contains_map_of_injOn f {d | d ∈ m.dom} T.injOn l hl hx

theorem idxOf_contour {x : D} (hx : x ∈ m.dom) :
    m'.contour.idxOf (f x) = m.contour.idxOf x := by
  rw [T.contour]; exact T.idxOf_map (fun _ hy => T.contour_mem_dom hy) hx

theorem idxOf_baSeg {x : D} (hx : x ∈ m.dom) :
    m'.baSeg.idxOf (f x) = m.baSeg.idxOf x := by
  rw [T.baSeg]; exact T.idxOf_map (fun _ hy => T.baSeg_mem_dom hy) hx

theorem idxOf_halves {x : D} (hx : x ∈ m.dom) :
    m'.halves.idxOf (f x) = m.halves.idxOf x := by
  rw [T.halves]
  exact T.idxOf_map (fun _ hy => T.restSeg_mem_dom (List.mem_of_mem_filter hy)) hx

theorem length_baSeg : m'.baSeg.length = m.baSeg.length := by rw [T.baSeg, List.length_map]
theorem length_halves : m'.halves.length = m.halves.length := by rw [T.halves, List.length_map]
theorem length_contour : m'.contour.length = m.contour.length := by rw [T.contour, List.length_map]

omit [DecidableEq D] [DecidableEq D'] in
/-- `orbit` is transported. -/
theorem sigOrbit {x : D} (hx : x ∈ m.dom) : m'.orbit m'.sig (f x) = (m.orbit m.sig x).map f :=
  (T.map_orbit (fun _ hd => T.closed.sig_mem hd) (fun d hd => T.sig d hd) hx).symm

/-- The encoding walk is transported by an isomorphism preserving the marks. -/
theorem encodingWalk (hv : m.vidx = m'.vidx) (he : m.ebar.map f = m'.ebar)
    (hebar : ∀ e, m.ebar = some e → e ∈ m.dom) : m'.encodingWalk = m.encodingWalk := by
  unfold MData.encodingWalk
  simp only
  rw [T.contour, T.baSeg, T.halves, ← he, ← hv]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < m.contour.length := by simpa using h2
    simp only [List.getElem_mapIdx, List.getElem_map]
    have hx : m.contour[i] ∈ m.dom := T.contour_mem_dom (List.getElem_mem _)
    generalize m.contour[i] = x at hx
    have hba : ∀ y ∈ m.baSeg, y ∈ m.dom := fun _ hy => T.baSeg_mem_dom hy
    have hcT : ∀ y ∈ m.contour.take i, y ∈ m.dom :=
      fun _ hy => T.contour_mem_dom (List.mem_of_mem_take hy)
    have hh : ∀ y ∈ m.halves, y ∈ m.dom :=
      fun _ hy => T.restSeg_mem_dom (List.mem_of_mem_filter hy)
    rw [← List.map_take, T.contains_map hba hx, T.tree x hx, ← T.alp x hx,
      T.contains_map hcT (T.closed.alp_mem hx), T.idxOf_map hba hx]
    simp only [T.inj (T.closed.alp_mem hx) hx]
    cases hme : m.ebar with
    | none => simp
    | some e =>
      have he' := hebar e hme
      simp only [Option.map_some, T.idxOf_map hh hx, T.idxOf_map hh he']

/-- The orientation is transported (Lemma 2.10 (1)). -/
theorem mem_orient_iff {d : D} (hd : d ∈ m.dom) : f d ∈ m'.orient ↔ d ∈ m.orient := by
  unfold MData.orient
  simp only [List.mem_filter]
  have hba : ∀ y ∈ m.baSeg, y ∈ m.dom := fun _ hy => T.baSeg_mem_dom hy
  have had := T.closed.alp_mem hd
  rw [T.baSeg]
  simp only [T.mem' hd, hd, true_and, T.tree d hd, ← T.alp d hd, T.contains_map hba hd,
    T.contains_map hba had, T.contour, T.idxOf_map (fun _ hy => T.contour_mem_dom hy) hd,
    T.idxOf_map (fun _ hy => T.contour_mem_dom hy) had, ne_eq, T.inj had hd]


omit [DecidableEq D] [DecidableEq D'] in
theorem orbit_mem_dom_sig {x : D} (hx : x ∈ m.dom) {y : D} (hy : y ∈ m.orbit m.sig x) :
    y ∈ m.dom :=
  iterList_mem_dom (fun _ hd => T.closed.sig_mem hd) hx _ hy

theorem reachStep_rel {S : List D} {S' : List D'} (hS : ∀ x ∈ S, x ∈ m.dom)
    (hSS : ∀ y, y ∈ S' ↔ ∃ x ∈ S, f x = y) :
    (∀ x ∈ reachStep m S, x ∈ m.dom) ∧
      ∀ y, y ∈ reachStep m' S' ↔ ∃ x ∈ reachStep m S, f x = y := by
  refine ⟨fun x hx => ?_, fun y => ?_⟩
  · rcases mem_reachStep.1 hx with h | ⟨s, hs, -, hx⟩
    · exact hS x h
    · exact T.orbit_mem_dom_sig (T.closed.alp_mem (hS s hs)) hx
  · rw [mem_reachStep, hSS y]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨s', hs', hts', hy⟩)
      · exact ⟨x, mem_reachStep.2 (Or.inl hx), rfl⟩
      · obtain ⟨s, hs, rfl⟩ := (hSS s').1 hs'
        have hsd := hS s hs
        rw [T.tree s hsd, ← T.alp s hsd, T.sigOrbit (T.closed.alp_mem hsd)] at *
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact ⟨x, mem_reachStep.2 (Or.inr ⟨s, hs, hts', hx⟩), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rcases mem_reachStep.1 hx with h | ⟨s, hs, hts, hx⟩
      · exact Or.inl ⟨x, h, rfl⟩
      · have hsd := hS s hs
        refine Or.inr ⟨f s, (hSS _).2 ⟨s, hs, rfl⟩, by rw [T.tree s hsd]; exact hts, ?_⟩
        rw [← T.alp s hsd, T.sigOrbit (T.closed.alp_mem hsd)]
        exact List.mem_map_of_mem hx

/-- `treeReach` is transported (as a set). -/
theorem treeReach_rel : (∀ x ∈ m.treeReach, x ∈ m.dom) ∧
    ∀ y, y ∈ m'.treeReach ↔ ∃ x ∈ m.treeReach, f x = y := by
  rw [MData.treeReach, MData.treeReach, T.length_dom]
  have h0 : (∀ x ∈ m.orbit m.sig m.c1, x ∈ m.dom) ∧
      ∀ y, y ∈ m'.orbit m'.sig m'.c1 ↔ ∃ x ∈ m.orbit m.sig m.c1, f x = y := by
    refine ⟨fun x hx => T.orbit_mem_dom_sig T.c1_mem hx, fun y => ?_⟩
    rw [← T.c1, T.sigOrbit T.c1_mem]
    simp
  have key : ∀ k : ℕ,
      (∀ x ∈ (reachStep m)^[k] (m.orbit m.sig m.c1), x ∈ m.dom) ∧
      ∀ y, y ∈ (reachStep m')^[k] (m'.orbit m'.sig m'.c1) ↔
        ∃ x ∈ (reachStep m)^[k] (m.orbit m.sig m.c1), f x = y := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact T.reachStep_rel ih.1 ih.2
  exact key m.dom.length


end Segments

end Transport

/-- Non-vacuity: the identity is a `Transport` of closed data with corners in `dom`. -/
theorem Transport.refl {m : MData D} (h : Closed m) (h1 : m.c1 ∈ m.dom) (h2 : m.c2 ∈ m.dom) :
    Transport id m m where
  closed := h
  nodup' := h.nodup
  bij := Set.bijOn_id _
  alp _ _ := rfl
  sig _ _ := rfl
  sigInv _ _ := rfl
  tree _ _ := rfl
  c1_mem := h1
  c2_mem := h2
  c1 := rfl
  c2 := rfl

/-! ### From isomorphisms of Mullin data -/

section Iso

variable [DecidableEq D] [DecidableEq D'] {f : D → D'} {m : MData D} {m' : MData D'}

/-- The marked half edge of Mullin data is a dart of `dom`. -/
theorem ebar_mem_dom (hm : m.IsMullin) {e : D} (he : m.ebar = some e) : e ∈ m.dom := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hE⟩ := hm
  rcases hE with h | ⟨e', he', h1, -⟩
  · rw [he] at h; cases h
  · rw [he] at h1; cases h1; exact he'

/-- An isomorphism of unmarked data between Mullin data is a `Transport`: `sigInv` commutes
with `f` by the rotation laws. -/
theorem Transport.of_isUnmarkedIso (hm : m.IsMullin) (hm' : m'.IsMullin)
    (hf : MData.IsUnmarkedIso f m m') : Transport f m m' where
  closed := hm.closed
  nodup' := hm'.nodup
  bij := hf.1
  alp d hd := (hf.2.1 d hd).1
  sig d hd := (hf.2.1 d hd).2.1
  sigInv d hd := by
    have h1 : f d = m'.sig (f (m.sigInv d)) := by
      have := (hf.2.1 (m.sigInv d) (hm.sigInv_mem hd)).2.1
      rw [hm.sig_sigInv hd] at this; exact this
    have hm1 : f (m.sigInv d) ∈ m'.dom := hf.1.mapsTo (hm.sigInv_mem hd)
    rw [h1, hm'.sigInv_sig hm1]
  tree d hd := (hf.2.1 d hd).2.2
  c1_mem := hm.c1_mem
  c2_mem := hm.c2_mem
  c1 := hf.2.2.1
  c2 := hf.2.2.2

/-- Lemma 2.10 (1), generic: an isomorphism of the unmarked data maps oriented darts to oriented
darts and back. -/
theorem orient_iso_invariant {m : MData D} {m' : MData D'} (hm : m.IsMullin) (hm' : m'.IsMullin)
    {f : D → D'} (hf : MData.IsUnmarkedIso f m m') :
    ∀ d ∈ m.dom, (d ∈ m.orient ↔ f d ∈ m'.orient) :=
  fun _ hd => ((Transport.of_isUnmarkedIso hm hm' hf).mem_orient_iff hd).symm

/-- Invariance of `|ba|` and of the number of half edges under unmarked isomorphisms. -/
theorem arcLen_halfCount_unmarkedIso {m : MData D} {m' : MData D'} (hm : m.IsMullin)
    (hm' : m'.IsMullin) {f : D → D'} (hf : MData.IsUnmarkedIso f m m') :
    m.baSeg.length = m'.baSeg.length ∧ m.halves.length = m'.halves.length :=
  have T := Transport.of_isUnmarkedIso hm hm' hf
  ⟨T.length_baSeg.symm, T.length_halves.symm⟩

/-- Proposition 2.7, conjunct 3, for Mullin data: the encoding walk is invariant under
isomorphism. -/
theorem encodingWalk_iso_invariant {m : MData D} {m' : MData D'} (hm : m.IsMullin)
    (hm' : m'.IsMullin) (h : MData.Iso m m') : m.encodingWalk = m'.encodingWalk := by
  obtain ⟨f, hf, hv, he⟩ := h
  exact ((Transport.of_isUnmarkedIso hm hm' hf).encodingWalk hv he
    (fun _ h => ebar_mem_dom hm h)).symm

/-- The rank of the marked half edge among the half edges is preserved by an unmarked isomorphism
that preserves the mark. -/
theorem eIdx_iso {m : MData D} {m' : MData D'} (hm : m.IsMullin)
    (hm' : m'.IsMullin) (h : MData.Iso m m') :
    (MMap.proper m).eIdx = (MMap.proper m').eIdx := by
  obtain ⟨f, hf, hv, he⟩ := h
  have T := Transport.of_isUnmarkedIso hm hm' hf
  simp only [MMap.eIdx]
  rw [← he]
  cases hme : m.ebar with
  | none => rfl
  | some e => simp only [Option.map_some, T.idxOf_halves (ebar_mem_dom hm hme)]

end Iso

/-! ### `MMap`-level statements -/

section MMapLevel

variable {D D' : Type} [DecidableEq D] [DecidableEq D']

/-- Proposition 2.7, conjunct 3, at the level of `MMap`. -/
theorem mmap_encodingWalk_iso_invariant {m : MMap D} {m' : MMap D'} (hm : m.IsMullin)
    (hm' : m'.IsMullin) (h : MMap.Iso m m') : m.encodingWalk = m'.encodingWalk := by
  cases m with
  | point => cases m' <;> simp_all [MMap.Iso, MMap.encodingWalk]
  | proper a =>
    cases m' with
    | point => simp [MMap.Iso] at h
    | proper b => exact encodingWalk_iso_invariant hm hm' h

/-- Isomorphic Mullin maps have the same marked indices. -/
theorem mmap_vIdx_eIdx_iso {m : MMap D} {m' : MMap D'} (hm : m.IsMullin)
    (hm' : m'.IsMullin) (h : MMap.Iso m m') : m.vIdx = m'.vIdx ∧ m.eIdx = m'.eIdx := by
  cases m with
  | point => cases m' <;> simp_all [MMap.Iso, MMap.vIdx, MMap.eIdx]
  | proper a =>
    cases m' with
    | point => simp [MMap.Iso] at h
    | proper b =>
      obtain ⟨f, hf, hv, he⟩ := h
      exact ⟨hv, eIdx_iso hm hm' ⟨f, hf, hv, by assumption⟩⟩

/-- Unmarked isomorphic Mullin maps have the same `|ba|` and number of half edges. -/
theorem mmap_arcLen_halfCount_unmarkedIso {m : MMap D} {m' : MMap D'} (hm : m.IsMullin)
    (hm' : m'.IsMullin) (h : MMap.UnmarkedIso m m') :
    m.arcLen = m'.arcLen ∧ m.halfCount = m'.halfCount := by
  cases m with
  | point => cases m' <;> simp_all [MMap.UnmarkedIso, MMap.arcLen, MMap.halfCount]
  | proper a =>
    cases m' with
    | point => simp [MMap.UnmarkedIso] at h
    | proper b =>
      obtain ⟨f, hf⟩ := h
      exact arcLen_halfCount_unmarkedIso hm hm' hf

/-- Lemma 2.10 (1) at the level of `MMap`: unmarked isomorphic Mullin maps are both the point map,
or both proper with an unmarked isomorphism `f` transporting the orientation. -/
theorem mmap_orient_unmarkedIso {m : MMap D} {m' : MMap D'} (hm : m.IsMullin)
    (hm' : m'.IsMullin) (h : MMap.UnmarkedIso m m') :
    (m = MMap.point ∧ m' = MMap.point) ∨
      ∃ (a : MData D) (b : MData D') (f : D → D'), m = MMap.proper a ∧ m' = MMap.proper b ∧
        MData.IsUnmarkedIso f a b ∧ ∀ d ∈ a.dom, (d ∈ m.orient ↔ f d ∈ m'.orient) := by
  cases m with
  | point => cases m' <;> simp_all [MMap.UnmarkedIso]
  | proper a =>
    cases m' with
    | point => simp [MMap.UnmarkedIso] at h
    | proper b =>
      obtain ⟨f, hf⟩ := h
      exact Or.inr ⟨a, b, f, rfl, rfl, hf, orient_iso_invariant hm hm' hf⟩

end MMapLevel


end DirectedUST.Mullin
