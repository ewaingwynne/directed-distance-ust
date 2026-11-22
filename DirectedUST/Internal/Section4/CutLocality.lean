module

public import DirectedUST.Internal.Section4.CutLocalityCore
public import DirectedUST.Internal.Lemma219.Sep

/-!
# Cut locality on the frozen cut maps: the walk-level reduction (packet CM)

For `w ∈ A_{ℓ,r}` with leftmost geodesic `P`, `DL = leftDarts`, `DR = rightDarts` the dart sets of the
frozen cut maps.  The generic shortcut lemma `cutLocality_walk_core` is instantiated with the
oriented darts of `m = ofWalk w`, `S = DL` (resp. `DR`), and the vertices of `P`.  The separation
hypothesis is `sep_lr` (plus `darts_cover`, `darts_inter` for the darts of the edges of `P`), the
closure under `α̂` is `leftDarts_alp_closed`/`rightDarts_alp_closed`, and the geodesic property of
`P` is `leftmostGeodesic_isGeo` with `isGeo12_iff_dist'`.

The orientation of the cut maps is **not** assumed to be known here: the theorems
`cutLocality_left_reach_of_orient`, `cutLocality_right_reach_of_orient` take the arrow set `E'` of
the cut map as a parameter together with its relation to the orientation of `m` (the content of
`restrict_orient_left`/`restrict_orient_right`, to be instantiated once `cut_orient` holds).
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin

/-- the left dart set `DL` of the frozen cut of `w` -/
abbrev cutL (w : List Step) (P : List MDart) : List MDart :=
  leftDarts (MullinTriangulation.ofWalk w) ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P

/-- the right dart set `DR` of the frozen cut of `w` -/
abbrev cutR (w : List Step) (P : List MDart) : List MDart :=
  rightDarts (MullinTriangulation.ofWalk w) ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P

/-- the vertices of the path `P` (tails of its darts and the head of the last one) -/
def pathVerts (w : List Step) (P : List MDart) (v : ℕ) : Prop :=
  v ∈ P.map (MullinTriangulation.ofWalk w).tailM ++
    (P.getLast?.map (MullinTriangulation.ofWalk w).headM).toList

section PathVerts

variable {w : List Step} {P : List MDart} {u : ℕ}

theorem pathVerts_tail {p : MDart} (hp : p ∈ P) :
    pathVerts w P ((MullinTriangulation.ofWalk w).tailM p) := by
  unfold pathVerts
  exact List.mem_append_left _ (List.mem_map_of_mem hp)

theorem pathVerts_head (hW : OWalk w 0 u P) {p : MDart} (hp : p ∈ P) :
    pathVerts w P ((MullinTriangulation.ofWalk w).headM p) := by
  rcases lwalk_head_mem hW hp with h | ⟨q, hq, hqq⟩
  · obtain ⟨l, hl⟩ : ∃ l, P.getLast? = some l := by
      rcases P.eq_nil_or_concat with h0 | ⟨L, b, rfl⟩
      · simp [h0] at hp
      · exact ⟨b, by simp⟩
    have := lwalk_last hW hl
    unfold pathVerts
    refine List.mem_append_right _ ?_
    simp only [hl, Option.map_some, Option.toList_some, List.mem_singleton]
    rw [h, this]
  · rw [← hqq]; exact pathVerts_tail hq

theorem pathVerts_imp (hW : OWalk w 0 u P) {v : ℕ} (h : pathVerts w P v) :
    v = u ∨ ∃ d ∈ P, (MullinTriangulation.ofWalk w).tailM d = v := by
  unfold pathVerts at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
    exact Or.inr ⟨d, hd, rfl⟩
  · cases hl : P.getLast? with
    | none => simp [hl] at h
    | some l =>
      simp only [hl, Option.map_some, Option.toList_some, List.mem_singleton] at h
      exact Or.inl (h.trans (lwalk_last hW hl))

end PathVerts

section Sep

variable {w : List Step} {P : List MDart} {u : ℕ}

/-- a dart on an edge of `P` has its tail on `P` -/
theorem pathVerts_of_edge (hW : OWalk w 0 u P) (hPm : ∀ x ∈ P, x ∈ (MullinTriangulation.ofWalk w).mdarts)
    {d : MDart} (hd : d ∈ (MullinTriangulation.ofWalk w).mdarts)
    (he : (MullinTriangulation.ofWalk w).edgeId d ∈ P.map (MullinTriangulation.ofWalk w).edgeId) :
    pathVerts w P ((MullinTriangulation.ofWalk w).tailM d) := by
  obtain ⟨p, hp, hpe⟩ := List.mem_map.1 he
  rcases (edgeId_eq_iff (ofWalk_wf w) (hPm p hp) hd).1 hpe with rfl | rfl
  · exact pathVerts_tail hp
  · rw [tailM_alp_ofWalk]; exact pathVerts_head hW hp

/-- separation, left form: a dart of `DL` and a dart outside `DL` at one vertex: the vertex is on `P` -/
theorem sepL_aux (ℓ r : ℕ) (hw : IsA ℓ r w) (hP : leftmostGeodesic w = some P)
    (hW : OWalk w 0 u P) (hPm : ∀ x ∈ P, x ∈ (MullinTriangulation.ofWalk w).mdarts)
    {d d' : MDart} (hd : d ∈ cutL w P) (hd' : d' ∈ (MullinTriangulation.ofWalk w).mdarts)
    (hd'L : d' ∉ cutL w P)
    (htl : (MullinTriangulation.ofWalk w).tailM d = (MullinTriangulation.ofWalk w).tailM d') :
    pathVerts w P ((MullinTriangulation.ofWalk w).tailM d) := by
  have hdm : d ∈ (MullinTriangulation.ofWalk w).mdarts := leftDarts_subset _ _ d hd
  have hd'R : d' ∈ cutR w P := (darts_cover w P hP d' hd').resolve_left hd'L
  by_cases hdR : d ∈ cutR w P
  · exact pathVerts_of_edge hW hPm hdm ((darts_inter w P hP d hdm).1 ⟨hd, hdR⟩)
  · exact sep_lr w P ℓ r hw hP hd hdR hd'R hd'L htl

/-- separation, right form -/
theorem sepR_aux (ℓ r : ℕ) (hw : IsA ℓ r w) (hP : leftmostGeodesic w = some P)
    (hW : OWalk w 0 u P) (hPm : ∀ x ∈ P, x ∈ (MullinTriangulation.ofWalk w).mdarts)
    {d d' : MDart} (hd : d ∈ cutR w P) (hd' : d' ∈ (MullinTriangulation.ofWalk w).mdarts)
    (hd'R : d' ∉ cutR w P)
    (htl : (MullinTriangulation.ofWalk w).tailM d = (MullinTriangulation.ofWalk w).tailM d') :
    pathVerts w P ((MullinTriangulation.ofWalk w).tailM d) := by
  have hdm : d ∈ (MullinTriangulation.ofWalk w).mdarts := rightDarts_subset _ _ d hd
  have hd'L : d' ∈ cutL w P := (darts_cover w P hP d' hd').resolve_right hd'R
  by_cases hdL : d ∈ cutL w P
  · exact pathVerts_of_edge hW hPm hdm ((darts_inter w P hP d hdm).1 ⟨hdL, hd⟩)
  · have := sep_lr w P ℓ r hw hP hd'L hd'R hd hdL htl.symm
    rwa [← htl] at this

end Sep

section Main

theorem lwalk_mem {D : Type} {E : D → Prop} {tl hd : D → ℕ} :
    ∀ {Q : List D} {a b : ℕ} {d : D}, LWalk E tl hd a b Q → d ∈ Q → E d
  | [], _, _, _, _, hd' => absurd hd' List.not_mem_nil
  | x :: Q, _, _, d, h, hm => by
    obtain ⟨h1, -, h3⟩ := (lwalk_cons).1 h
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h1
    · exact lwalk_mem h3 hm

variable {w : List Step} {P : List MDart}

/-- `P` is a shortest oriented walk from `u_0` to the apex `u` of `w`, inside `mdarts` -/
theorem geo_data (ℓ r : ℕ) (hw : IsA ℓ r w) (hne : w ≠ []) (hP : leftmostGeodesic w = some P) :
    OWalk w 0 (MullinTriangulation.ofWalk w).u P ∧
      (∀ Q, OWalk w 0 (MullinTriangulation.ofWalk w).u Q → P.length ≤ Q.length) ∧
      ∀ x ∈ P, x ∈ (MullinTriangulation.ofWalk w).mdarts := by
  obtain ⟨m, hm, hg⟩ := leftmostGeodesic_isGeo ℓ r w hw hne hP
  have hg' : IsGeo12 (MullinTriangulation.ofWalk w).toData P := by
    have : mullinMap w = .proper (MullinTriangulation.ofWalk w).toData := by
      simp [mullinMap, hne]
    rw [this] at hm
    exact (MMap.proper.inj hm) ▸ hg
  obtain ⟨hW, hd⟩ := (isGeo12_iff_dist' hne).1 hg'
  obtain ⟨-, -, Q0, -, hlen, hmin⟩ := (dist_eq_some_iff w _ _ _).1 hd
  exact ⟨hW, fun Q hQ => hlen ▸ hmin Q hQ, (toData_geo ℓ r hw hne hP).2.2⟩

theorem cutL_subset : ∀ d ∈ cutL w P, d ∈ (MullinTriangulation.ofWalk w).mdarts :=
  leftDarts_subset _ _

theorem mem_cutL_of_mem_path (hPm : ∀ x ∈ P, x ∈ (MullinTriangulation.ofWalk w).mdarts) {p : MDart}
    (hp : p ∈ P) : p ∈ cutL w P := by
  rw [mem_leftDarts_iff]
  exact ⟨hPm p hp, Or.inl (List.mem_map_of_mem (List.mem_append_right _ hp))⟩

theorem mem_cutR_of_mem_path (hPm : ∀ x ∈ P, x ∈ (MullinTriangulation.ofWalk w).mdarts) {p : MDart}
    (hp : p ∈ P) : p ∈ cutR w P := by
  rw [mem_rightDarts_iff]
  exact ⟨hPm p hp, Or.inl (List.mem_map_of_mem hp)⟩

/-- **Left cut locality at the level of walks** (conditional on the orientation `E'` of `m^L`):
if `E'` is the orientation of `m` restricted to `DL`, then from any vertex of `m^L` the walks to the
apex of `P` of length `≤ k` exist in `m` iff they exist in `m^L`. -/
theorem cutLocality_left_reach_of_orient (ℓ r : ℕ) (hw : IsA ℓ r w) (hne : w ≠ [])
    (hP : leftmostGeodesic w = some P) (E' : MDart → Prop)
    (hE'S : ∀ d, E' d → d ∈ cutL w P)
    (hE' : ∀ d ∈ cutL w P, (E' d ↔ d ∈ orientation w))
    {x : ℕ} (hx : pathVerts w P x ∨ ∃ d₀ ∈ cutL w P, (MullinTriangulation.ofWalk w).tailM d₀ = x)
    (k : ℕ) :
    (∃ Q, OWalk w x (MullinTriangulation.ofWalk w).u Q ∧ Q.length ≤ k) ↔
      (∃ Q, LWalk E' (MullinTriangulation.ofWalk w).tailM (MullinTriangulation.ofWalk w).headM x
        (MullinTriangulation.ofWalk w).u Q ∧ Q.length ≤ k) := by
  obtain ⟨hW, hmin, hPm⟩ := geo_data ℓ r hw hne hP
  refine cutLocality_reach_iff (S := (· ∈ cutL w P)) (alp := (MullinTriangulation.ofWalk w).alp)
    (Pv := pathVerts w P) ?_ ?_ ?_ ?_ ?_ (by simpa using hx) k
  · intro d hd
    exact ⟨(hE' d (hE'S d hd)).1 hd, hE'S d hd⟩
  · intro d hEd hSd _
    exact (hE' d hSd).2 hEd
  · intro d hd
    exact ⟨leftDarts_alp_closed w hne P hd, tailM_alp_ofWalk w d⟩
  · intro d d' hd hEd' hnd' htl
    exact sepL_aux ℓ r hw hP hW hPm hd (orientation_subset_mdarts w hEd') hnd' htl
  · have hPE' : ∀ d ∈ P, E' d := fun d hd =>
      (hE' d (mem_cutL_of_mem_path hPm hd)).2 (lwalk_mem hW hd)
    intro v hv Q hQ
    refine cutLocality_suffix (E' := E') hW hmin hPE' v ?_ Q hQ
    rcases pathVerts_imp hW hv with h | h
    · exact Or.inl h
    · exact Or.inr h

/-- **Right cut locality at the level of walks** (conditional on the orientation `E'` of `m^R`):
`E'` is the orientation of `m` restricted to `DR`, with the edges of `P` singly oriented along `P`. -/
theorem cutLocality_right_reach_of_orient (ℓ r : ℕ) (hw : IsA ℓ r w) (hne : w ≠ [])
    (hP : leftmostGeodesic w = some P) (E' : MDart → Prop)
    (hE'S : ∀ d, E' d → d ∈ cutR w P)
    (hE' : ∀ d ∈ cutR w P, (E' d ↔
      (if d ∈ P ∨ (MullinTriangulation.ofWalk w).alp d ∈ P then d ∈ P else d ∈ orientation w)))
    {x : ℕ} (hx : pathVerts w P x ∨ ∃ d₀ ∈ cutR w P, (MullinTriangulation.ofWalk w).tailM d₀ = x)
    (k : ℕ) :
    (∃ Q, OWalk w x (MullinTriangulation.ofWalk w).u Q ∧ Q.length ≤ k) ↔
      (∃ Q, LWalk E' (MullinTriangulation.ofWalk w).tailM (MullinTriangulation.ofWalk w).headM x
        (MullinTriangulation.ofWalk w).u Q ∧ Q.length ≤ k) := by
  obtain ⟨hW, hmin, hPm⟩ := geo_data ℓ r hw hne hP
  have hPo : ∀ d ∈ P, d ∈ orientation w := fun d hd => lwalk_mem hW hd
  refine cutLocality_reach_iff (S := (· ∈ cutR w P)) (alp := (MullinTriangulation.ofWalk w).alp)
    (Pv := pathVerts w P) ?_ ?_ ?_ ?_ ?_ (by simpa using hx) k
  · intro d hd
    refine ⟨?_, hE'S d hd⟩
    have := (hE' d (hE'S d hd)).1 hd
    split_ifs at this with h
    · exact hPo d this
    · exact this
  · intro d hEd hSd hnv
    refine (hE' d hSd).2 ?_
    have hn : ¬ (d ∈ P ∨ (MullinTriangulation.ofWalk w).alp d ∈ P) := by
      rintro (h | h)
      · exact hnv (pathVerts_tail h)
      · apply hnv
        have := pathVerts_head hW h
        have hdm : d ∈ (MullinTriangulation.ofWalk w).mdarts := orientation_subset_mdarts w hEd
        rwa [← tailM_alp_ofWalk, ((ofWalk_wf w).alp_mem hdm).2] at this
    simpa [hn] using hEd
  · intro d hd
    exact ⟨rightDarts_alp_closed w hne P hd, tailM_alp_ofWalk w d⟩
  · intro d d' hd hEd' hnd' htl
    exact sepR_aux ℓ r hw hP hW hPm hd (orientation_subset_mdarts w hEd') hnd' htl
  · have hPE' : ∀ d ∈ P, E' d := fun d hd =>
      (hE' d (mem_cutR_of_mem_path hPm hd)).2 (by simp [hd])
    intro v hv Q hQ
    refine cutLocality_suffix (E' := E') hW hmin hPE' v ?_ Q hQ
    rcases pathVerts_imp hW hv with h | h
    · exact Or.inl h
    · exact Or.inr h

/-- the arrows of `m` inside `DL` (the orientation of `m^L`, by `restrict_orient_left`) -/
def leftArrows (w : List Step) (P : List MDart) (d : MDart) : Prop :=
  d ∈ cutL w P ∧ d ∈ orientation w

/-- the arrows of `m` inside `DR`, with the edges of `P` singly oriented along `P`
(the orientation of `m^R`, by `restrict_orient_right`) -/
def rightArrows (w : List Step) (P : List MDart) (d : MDart) : Prop :=
  d ∈ cutR w P ∧
    (if d ∈ P ∨ (MullinTriangulation.ofWalk w).alp d ∈ P then d ∈ P else d ∈ orientation w)

/-- **Left cut locality, unconditional form** (the sub-map having the restricted arrows
`leftArrows`; non-vacuity of the hypotheses of `cutLocality_left_reach_of_orient`). -/
theorem cutLocality_left_reach (ℓ r : ℕ) (hw : IsA ℓ r w) (hne : w ≠ [])
    (hP : leftmostGeodesic w = some P)
    {x : ℕ} (hx : pathVerts w P x ∨ ∃ d₀ ∈ cutL w P, (MullinTriangulation.ofWalk w).tailM d₀ = x)
    (k : ℕ) :
    (∃ Q, OWalk w x (MullinTriangulation.ofWalk w).u Q ∧ Q.length ≤ k) ↔
      (∃ Q, LWalk (leftArrows w P) (MullinTriangulation.ofWalk w).tailM
        (MullinTriangulation.ofWalk w).headM x (MullinTriangulation.ofWalk w).u Q ∧ Q.length ≤ k) :=
  cutLocality_left_reach_of_orient ℓ r hw hne hP (leftArrows w P) (fun _ h => h.1)
    (fun _ hd => ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩) hx k

/-- **Right cut locality, unconditional form**. -/
theorem cutLocality_right_reach (ℓ r : ℕ) (hw : IsA ℓ r w) (hne : w ≠ [])
    (hP : leftmostGeodesic w = some P)
    {x : ℕ} (hx : pathVerts w P x ∨ ∃ d₀ ∈ cutR w P, (MullinTriangulation.ofWalk w).tailM d₀ = x)
    (k : ℕ) :
    (∃ Q, OWalk w x (MullinTriangulation.ofWalk w).u Q ∧ Q.length ≤ k) ↔
      (∃ Q, LWalk (rightArrows w P) (MullinTriangulation.ofWalk w).tailM
        (MullinTriangulation.ofWalk w).headM x (MullinTriangulation.ofWalk w).u Q ∧ Q.length ≤ k) :=
  cutLocality_right_reach_of_orient ℓ r hw hne hP (rightArrows w P) (fun _ h => h.1)
    (fun _ hd => ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩) hx k

end Main

end DirectedUST.Internal
