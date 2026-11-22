module

public import DirectedUST.Infrastructure.Mullin.Generic.Transport
public import DirectedUST.Infrastructure.Mullin.Geodesic.Classes

/-!
# Transport of directed paths and geodesics along isomorphisms (packet LG16b, part 2)

For a `Transport f m m'` (in particular for an isomorphism of Mullin data, `Transport.of_isUnmarkedIso`),
`f` carries `SameVtx`, directed paths `DirPath`, `IsPath12`, geodesics `IsGeo12` of `m` to those of
`m'` (and back), commutes with `ccwArc` and `baSeg`, and preserves lengths and uniqueness of the
geodesic.  Used to move the class predicates `IsLeftClass`, `IsRightClass` (stated for the
canonical `mullinMap`) to any isomorphic intrinsic Mullin datum.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

namespace Transport

variable {D D' : Type} [DecidableEq D] [DecidableEq D'] {f : D → D'} {m : MData D} {m' : MData D'}
  (T : Transport f m m')
include T

theorem sameVtx_map {x y : D} (hx : x ∈ m.dom) (hy : y ∈ m.dom) :
    SameVtx m' (f x) (f y) ↔ SameVtx m x y := by
  unfold SameVtx
  rw [T.sigOrbit hx]
  constructor
  · intro h
    obtain ⟨z, hz, hzy⟩ := List.mem_map.1 h
    have hzd := T.orbit_mem_dom_sig hx hz
    rwa [← (T.inj hzd hy).1 hzy]
  · exact fun h => List.mem_map_of_mem h

theorem exists_preimage : ∀ Q' : List D', (∀ x ∈ Q', x ∈ m'.dom) →
    ∃ Q : List D, (∀ x ∈ Q, x ∈ m.dom) ∧ Q.map f = Q'
  | [], _ => ⟨[], by simp, rfl⟩
  | x :: Q', h => by
    obtain ⟨y, hy, rfl⟩ := T.surj (h x (by simp))
    obtain ⟨Q, hQ, rfl⟩ := exists_preimage Q' (fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact ⟨y :: Q, by simpa [hy] using hQ, rfl⟩

theorem map_injOn : ∀ Q R : List D, (∀ x ∈ Q, x ∈ m.dom) → (∀ x ∈ R, x ∈ m.dom) →
    Q.map f = R.map f → Q = R
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: Q, y :: R, hQ, hR, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have := (T.inj (hQ x (by simp)) (hR y (by simp))).1 h.1
    subst this
    rw [map_injOn Q R (fun z hz => hQ z (List.mem_cons_of_mem _ hz))
      (fun z hz => hR z (List.mem_cons_of_mem _ hz)) h.2]

theorem dirPath_map_iff {Q : List D} (hQ : ∀ x ∈ Q, x ∈ m.dom) :
    DirPath m' (Q.map f) ↔ DirPath m Q := by
  unfold DirPath
  have h1 : (∀ x ∈ Q.map f, x ∈ m'.orient) ↔ ∀ x ∈ Q, x ∈ m.orient := by
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun x hx => T.mem_orient_iff (hQ x hx)
  rw [h1]
  refine and_congr_right fun _ => ?_
  simp only [List.length_map, List.getElem_map]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  have hx : Q[i] ∈ m.dom := hQ _ (List.getElem_mem _)
  have hy : Q[i + 1] ∈ m.dom := hQ _ (List.getElem_mem _)
  rw [← T.alp _ hx]
  exact T.sameVtx_map (T.closed.alp_mem hx) hy

theorem isPath12_map_iff {Q : List D} (hQ : ∀ x ∈ Q, x ∈ m.dom) :
    IsPath12 m' (Q.map f) ↔ IsPath12 m Q := by
  unfold IsPath12
  rw [T.dirPath_map_iff hQ]
  refine and_congr_right fun _ => and_congr ?_ (and_congr ?_ ?_)
  · rw [← T.c1]
    constructor
    · intro h x hx
      have hxd := hQ x (List.mem_of_mem_head? hx)
      exact (T.sameVtx_map T.c1_mem hxd).1
        (h (f x) (by rw [Option.mem_def, List.head?_map, Option.mem_def.1 hx]; rfl))
    · intro h y hy
      rw [List.head?_map] at hy
      obtain ⟨x, hx, rfl⟩ := Option.mem_def.1 hy |> fun h => by
        simpa [Option.map_eq_some_iff] using h
      exact (T.sameVtx_map T.c1_mem (hQ x (List.mem_of_mem_head? hx))).2 (h x hx)
  · rw [← T.c2]
    constructor
    · intro h y hy
      have hyd := hQ y (List.mem_of_mem_getLast? hy)
      have := h (f y) (by rw [Option.mem_def, List.getLast?_map, Option.mem_def.1 hy]; rfl)
      rw [← T.alp y hyd] at this
      exact (T.sameVtx_map (T.closed.alp_mem hyd) T.c2_mem).1 this
    · intro h y hy
      rw [List.getLast?_map] at hy
      obtain ⟨x, hx, rfl⟩ := Option.mem_def.1 hy |> fun h => by
        simpa [Option.map_eq_some_iff] using h
      have hxd := hQ x (List.mem_of_mem_getLast? hx)
      rw [← T.alp x hxd]
      exact (T.sameVtx_map (T.closed.alp_mem hxd) T.c2_mem).2 (h x hx)
  · rw [← T.c1, ← T.c2]
    constructor
    · intro h h0
      exact (T.sameVtx_map T.c1_mem T.c2_mem).1 (h (by simp [h0]))
    · intro h h0
      have : Q = [] := by simpa using h0
      exact (T.sameVtx_map T.c1_mem T.c2_mem).2 (h this)

theorem path_subset_dom {Q : List D} (hQ : IsPath12 m Q) : ∀ x ∈ Q, x ∈ m.dom :=
  fun x hx => mem_dom_of_mem_orient (hQ.1.1 x hx)

theorem path_subset_dom' {Q : List D'} (hQ : IsPath12 m' Q) : ∀ x ∈ Q, x ∈ m'.dom :=
  fun x hx => mem_dom_of_mem_orient (hQ.1.1 x hx)

theorem isGeo12_map_iff {Q : List D} (hQ : ∀ x ∈ Q, x ∈ m.dom) :
    IsGeo12 m' (Q.map f) ↔ IsGeo12 m Q := by
  unfold IsGeo12
  rw [T.isPath12_map_iff hQ]
  refine and_congr_right fun hP => ?_
  constructor
  · intro h Q'' hQ''
    have := h (Q''.map f) ((T.isPath12_map_iff (T.path_subset_dom hQ'')).2 hQ'')
    simpa using this
  · intro h Q' hQ'
    obtain ⟨Q'', hd, rfl⟩ := T.exists_preimage Q' (T.path_subset_dom' hQ')
    have := h Q'' ((T.isPath12_map_iff hd).1 hQ')
    simpa using this

theorem ccwArc_map : ccwArc m' = (ccwArc m).map f := by
  unfold ccwArc
  rw [T.restSeg, List.map_reverse, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp]
  exact (T.alp x (T.restSeg_mem_dom hx)).symm

theorem ccwArc_subset_dom : ∀ x ∈ ccwArc m, x ∈ m.dom := by
  intro x hx
  unfold ccwArc at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
  exact T.closed.alp_mem (T.restSeg_mem_dom hy)

theorem baSeg_subset_dom : ∀ x ∈ m.baSeg, x ∈ m.dom := fun _ hx => T.baSeg_mem_dom hx

/-- the geodesic `ccwArc` is unique in `m'` iff in `m` -/
theorem unique_ccwArc_iff :
    (∀ Q', IsGeo12 m' Q' → Q' = ccwArc m') ↔ (∀ Q, IsGeo12 m Q → Q = ccwArc m) := by
  constructor
  · intro h Q hQ
    have hd := T.path_subset_dom hQ.1
    have := h (Q.map f) ((T.isGeo12_map_iff hd).2 hQ)
    rw [T.ccwArc_map] at this
    exact T.map_injOn _ _ hd T.ccwArc_subset_dom this
  · intro h Q' hQ'
    obtain ⟨Q, hd, rfl⟩ := T.exists_preimage Q' (T.path_subset_dom' hQ'.1)
    rw [(T.isGeo12_map_iff hd)] at hQ'
    rw [T.ccwArc_map, h Q hQ']

/-- all three clauses (3), (4) of the left class transport -/
theorem leftGeo_iff (s : ℕ) :
    (IsGeo12 m' (ccwArc m') ∧ (ccwArc m').length = s ∧ ∀ Q, IsGeo12 m' Q → Q = ccwArc m') ↔
    (IsGeo12 m (ccwArc m) ∧ (ccwArc m).length = s ∧ ∀ Q, IsGeo12 m Q → Q = ccwArc m) := by
  rw [T.unique_ccwArc_iff, T.ccwArc_map, T.isGeo12_map_iff T.ccwArc_subset_dom,
    List.length_map]

/-- clauses (3) of the right class transport -/
theorem rightGeo_iff (s : ℕ) :
    (IsGeo12 m' m'.baSeg ∧ m'.baSeg.length = s) ↔ (IsGeo12 m m.baSeg ∧ m.baSeg.length = s) := by
  rw [T.baSeg, T.isGeo12_map_iff T.baSeg_subset_dom, List.length_map]

end Transport

end DirectedUST.Mullin
