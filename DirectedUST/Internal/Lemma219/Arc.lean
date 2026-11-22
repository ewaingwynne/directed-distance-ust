module

public import DirectedUST.Internal.Lemma219.Vertex
public import DirectedUST.Infrastructure.Mullin.Orientation.IncreasingCut
public import DirectedUST.Infrastructure.Mullin.Orientation.Characterize
public import DirectedUST.Infrastructure.Mullin.Orientation.Jordan
public import DirectedUST.Infrastructure.Mullin.Geodesic.LensR
public import DirectedUST.Infrastructure.Mullin.Geodesic.Transfer
public import DirectedUST.Frozen.Geodesic.LeftmostGeodesic
public import DirectedUST.Frozen.Boltzmann.IsA

/-!
# Adequacy of the literal leftmost arc, part 1: existence and the orbit bookkeeping (packet LG8)

`leftmostGeodesic w` is the frozen literal clockwise boundary arc `leftmostBoundaryArcWith`: with
`G` the geodesic arrows `0 → u` and `D = G ∪ α̂ G`, the orbit `iterList φ_U (|mdarts|+2) st` of
`φ_U z = σ_D (α̂ z)` from `st = firstIn D C¹`, cut at the first occurrence of `en = firstIn D C²`.

* `leftmostGeodesic_some`: the arc exists (`some P`) for every walk (in particular `w ∈ A_{ℓ,r}`):
  `d(0, u)` is finite (the boundary arc `ba` is a directed path), `x¹` is the tail of a geodesic
  arrow and `x²` is the head of one, so both `firstIn` of the definition are `some`.
* Layer calculus for `geoArr` (`= G`) and `geoD` (`= D`): `exists_out` (every vertex of a geodesic
  has an outgoing geodesic arrow), `exists_in`, `geoArr_layer`.
* `orbit_arc_eq`, `arc_eq_of_sector`, `arc_props_of_sector`: the orbit bookkeeping of the literal
  definition.  *Conditional* on the sector hypothesis `hsec` (along the `φ_U`-orbit of `st` every
  step before `en` is a geodesic arrow and the step at `len - 1` lands on `en`), the frozen arc is
  `P_0, …, P_{len-1}` with `P_{i+1} = firstIn D (σ̂ (α̂ P_i))`; it lies in `G` (no reverse dart), is a
  directed geodesic `x¹ → x²` (`IsGeo12`, via `isGeo12_iff_dist'`), equals the greedy path "first
  geodesic arrow clockwise after `α̂ P_i`", and `en` first occurs at index `len`.  The hypothesis
  `hsec` is the topological content of (A3); it is proved in `ArcSector.lean` (`sector_hyp`), which
  makes these statements unconditional.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin


section Fin

variable (xs : List Step)

theorem dist_zero_u_ne_none :
    MullinVertex.dist xs 0 (MullinTriangulation.ofWalk xs).u ≠ none := by
  intro h
  rw [dist_eq_none_iff] at h
  apply h
  obtain ⟨p⟩ := reachable_u_zero_last xs ⟨0, Or.inl rfl⟩ ⟨(MullinTriangulation.ofWalk xs).u, isVert_u xs⟩ rfl rfl
  exact ⟨Or.inl rfl, isVert_u xs, _, owalk_of_path xs p⟩

end Fin


theorem takeWhile_ne_length {α : Type*} [DecidableEq α] (en : α) :
    ∀ (l : List α) (k : ℕ) (hk : k < l.length),
      (∀ i (hi : i < k), l[i]'(by omega) ≠ en) → l[k] = en →
      (l.takeWhile fun x => decide (x ≠ en)).length = k
  | [], k, hk, _, _ => by simp at hk
  | a :: l, 0, _, _, h2 => by simp at h2; simp [h2]
  | a :: l, k + 1, hk, h1, h2 => by
    have ha : a ≠ en := h1 0 (by omega)
    simp only [List.takeWhile_cons, ha, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
      List.length_cons, add_left_inj]
    exact takeWhile_ne_length en l k (by simpa using hk)
      (fun i hi => h1 (i + 1) (by omega)) (by simpa using h2)

/-- the orbit-prefix form of the literal arc: if the orbit of `st` under `f` first meets `en` at
index `k` (and `k < n`), the arc is `[st, f st, …, f^{k-1} st]`. -/
theorem orbit_arc_eq {α : Type*} [DecidableEq α] (f : α → α) (n : ℕ) (st en : α) (k : ℕ)
    (hkn : k < n) (h1 : ∀ i, i < k → f^[i] st ≠ en) (h2 : f^[k] st = en) :
    (iterList f n st).take ((iterList f n st).takeWhile fun x => decide (x ≠ en)).length =
      (List.range k).map (fun i => f^[i] st) := by
  have hlen : (iterList f n st).length = n := length_iterList f n st
  have hk : ((iterList f n st).takeWhile fun x => decide (x ≠ en)).length = k := by
    refine takeWhile_ne_length en _ k (by omega) (fun i hi => ?_) ?_
    · rw [getElem_iterList]; exact h1 i hi
    · rw [getElem_iterList]; exact h2
  rw [hk, iterList_eq_map_range, ← List.map_take, List.take_range]
  simp [Nat.min_eq_left hkn.le]



section FirstIn

variable {s : MullinTriangulation}

theorem firstIn_spec {S : List MDart} {z d : MDart} (h : s.firstIn S z = some d) :
    d ∈ S ∧ ∃ k, k < s.mdarts.length + 2 ∧ s.sig^[k] z = d := by
  unfold MullinTriangulation.firstIn at h
  refine ⟨?_, mem_iterList.1 (List.mem_of_find?_eq_some h)⟩
  simpa using List.find?_some h

theorem firstIn_isSome {S : List MDart} {z : MDart}
    (h : ∃ k, k < s.mdarts.length + 2 ∧ s.sig^[k] z ∈ S) : ∃ d, s.firstIn S z = some d := by
  unfold MullinTriangulation.firstIn
  have : ((iterList s.sig (s.mdarts.length + 2) z).find? fun d => S.contains d).isSome = true := by
    rw [List.find?_isSome]
    obtain ⟨k, hk, hS⟩ := h
    exact ⟨_, mem_iterList.2 ⟨k, hk, rfl⟩, by simpa using hS⟩
  exact Option.isSome_iff_exists.1 this

theorem firstIn_mono {S S' : List MDart} (hsub : ∀ x ∈ S', x ∈ S) {z d : MDart}
    (h : s.firstIn S z = some d) (hd : d ∈ S') : s.firstIn S' z = some d := by
  unfold MullinTriangulation.firstIn at h ⊢
  rw [List.find?_eq_some_iff_append] at h ⊢
  obtain ⟨-, as, bs, hl, hnot⟩ := h
  refine ⟨by simpa using hd, as, bs, hl, fun a ha => ?_⟩
  have := hnot a ha
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_eq_any_beq,
    List.any_eq_false] at this ⊢
  intro x hx
  exact this x (hsub x hx)

end FirstIn


/-! ### Layers of the geodesic arrows -/

noncomputable section Layers

variable (xs : List Step)

/-- the geodesic arrows from `x¹ = 0` to `x² = u` (the set `G` of the frozen arc) -/
abbrev geoArr : List MDart :=
  geodesicArrows (MullinVertex.dist xs) xs 0 (MullinTriangulation.ofWalk xs).u

/-- the union `D = G ∪ α̂ G` of the frozen arc -/
abbrev geoD : List MDart := geoArr xs ++ (geoArr xs).map (MullinTriangulation.ofWalk xs).alp

variable {xs}

theorem geoArr_layer {len : ℕ} (hlen : MullinVertex.dist xs 0 (MullinTriangulation.ofWalk xs).u = some len)
    {a : MDart} (ha : a ∈ geoArr xs) :
    a ∈ orientation xs ∧ ∃ p, p + 1 ≤ len ∧
      MullinVertex.dist xs 0 ((MullinTriangulation.ofWalk xs).tailM a) = some p ∧
      MullinVertex.dist xs 0 ((MullinTriangulation.ofWalk xs).headM a) = some (p + 1) := by
  obtain ⟨hao, p, q, c, h1, h2, h3, h4⟩ := (mem_geodesicArrows_iff xs).1 ha
  rw [hlen] at h3
  cases h3
  exact ⟨hao, p, by omega, h1, geodesicArrows_head_dist xs ha h1⟩

/-- forward successor: a vertex at distance `j + 1` from `u` has an oriented dart leaving it to a
vertex at distance `j` from `u` -/
theorem exists_succ {v u j : ℕ} (hv : MullinVertex.dist xs v u = some (j + 1)) :
    ∃ x ∈ orientation xs, (MullinTriangulation.ofWalk xs).tailM x = v ∧
      MullinVertex.dist xs ((MullinTriangulation.ofWalk xs).headM x) u = some j := by
  obtain ⟨hvv, hu, Q, hQ, hl, hmin⟩ := (dist_eq_some_iff xs v u (j + 1)).1 hv
  obtain ⟨x, Q', rfl⟩ : ∃ x Q', Q = x :: Q' := by
    cases Q with
    | nil => simp at hl
    | cons x Q' => exact ⟨x, Q', rfl⟩
  obtain ⟨hx, hxt, hrest⟩ := lwalk_cons.1 hQ
  refine ⟨x, hx, hxt, ?_⟩
  have hhv : IsVert xs ((MullinTriangulation.ofWalk xs).headM x) := (isVert_of_mem_orientation xs hx).2
  obtain ⟨i, hi, hile⟩ := exists_dist_le xs hhv hu hrest
  obtain ⟨-, -, Q1, hQ1, hl1, -⟩ := (dist_eq_some_iff xs _ _ i).1 hi
  have hQ1' : OWalk xs v u (x :: Q1) := lwalk_cons.2 ⟨hx, hxt, hQ1⟩
  have := hmin _ hQ1'
  simp only [List.length_cons, hl1] at this
  have hl' : Q'.length = j := by simpa using hl
  have : i = j := by omega
  rw [this] at hi; exact hi

theorem mem_geoArr_of {len : ℕ} (hlen : MullinVertex.dist xs 0 (MullinTriangulation.ofWalk xs).u = some len)
    {a : MDart} (hao : a ∈ orientation xs) {p q : ℕ}
    (h1 : MullinVertex.dist xs 0 ((MullinTriangulation.ofWalk xs).tailM a) = some p)
    (h2 : MullinVertex.dist xs ((MullinTriangulation.ofWalk xs).headM a) (MullinTriangulation.ofWalk xs).u = some q)
    (h : p + 1 + q = len) : a ∈ geoArr xs :=
  (mem_geodesicArrows_iff xs).2 ⟨hao, p, q, len, h1, h2, hlen, h⟩

/-- **Outgoing geodesic arrow.**  A vertex on a geodesic (layer `k`, `k < len`, at distance
`len - k` from `u`) is the tail of a geodesic arrow. -/
theorem exists_out {len k v : ℕ} (hlen : MullinVertex.dist xs 0 (MullinTriangulation.ofWalk xs).u = some len)
    (hk : MullinVertex.dist xs 0 v = some k) (hv : MullinVertex.dist xs v (MullinTriangulation.ofWalk xs).u = some (len - k))
    (hlt : k < len) : ∃ a ∈ geoArr xs, (MullinTriangulation.ofWalk xs).tailM a = v := by
  obtain ⟨x, hx, hxt, hxd⟩ := exists_succ (xs := xs) (j := len - k - 1) (by
    rw [show len - k - 1 + 1 = len - k by omega]; exact hv)
  have h1 : MullinVertex.dist xs 0 ((MullinTriangulation.ofWalk xs).tailM x) = some k := by rw [hxt]; exact hk
  refine ⟨x, mem_geoArr_of hlen hx h1 hxd ?_, hxt⟩
  -- the triangle inequality forces equality
  obtain ⟨k1, hk1, hk1le⟩ := layer_head_le xs hx h1
  obtain ⟨r, hr, hrle⟩ := dist_triangle_le xs hk1 hxd
  rw [hlen] at hr; cases hr
  have : k1 ≥ k + 1 := by
    by_contra hcon
    -- k1 ≤ k : then dist 0 v' ≤ k, and dist 0 u ≤ k + (len-k-1) < len
    omega
  omega

/-- **Incoming geodesic arrow.**  A vertex at layer `k + 1` and distance `j` from `u` with
`k + 1 + j = len` is the head of a geodesic arrow. -/
theorem exists_in {len k j v : ℕ} (hlen : MullinVertex.dist xs 0 (MullinTriangulation.ofWalk xs).u = some len)
    (hk : MullinVertex.dist xs 0 v = some (k + 1)) (hv : MullinVertex.dist xs v (MullinTriangulation.ofWalk xs).u = some j)
    (h : k + 1 + j = len) : ∃ a ∈ geoArr xs, (MullinTriangulation.ofWalk xs).headM a = v := by
  obtain ⟨x, hx, hxh, hxd⟩ := exists_pred xs hk
  refine ⟨x, mem_geoArr_of hlen hx hxd (by rw [hxh]; exact hv) h, hxh⟩

end Layers

/-! ### The rotation `σ_U` and the face permutation `φ_U` of the frozen arc -/

noncomputable section Orbit

/-- the face permutation `φ_U` of the frozen arc (the `let`-bound `phiU` of
`leftmostBoundaryArcWith` at `dist = MullinVertex.dist xs`) -/
abbrev phiU (xs : List Step) (z : MDart) : MDart :=
  ((MullinTriangulation.ofWalk xs).firstIn (geoD xs)
    ((MullinTriangulation.ofWalk xs).sig ((MullinTriangulation.ofWalk xs).alp z))).getD
      ((MullinTriangulation.ofWalk xs).alp z)

variable {xs : List Step}

theorem geoArr_mem_mdarts {a : MDart} (ha : a ∈ geoArr xs) :
    a ∈ (MullinTriangulation.ofWalk xs).mdarts :=
  mem_dom_of_mem_orient ((mem_geodesicArrows_iff xs).1 ha).1

theorem geoD_mem_mdarts (hxs : xs ≠ []) {y : MDart} (hy : y ∈ geoD xs) :
    y ∈ (MullinTriangulation.ofWalk xs).mdarts := by
  rcases List.mem_append.1 hy with h | h
  · exact geoArr_mem_mdarts h
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
    exact (ofWalk_isMullin xs hxs).alp_mem (geoArr_mem_mdarts ha)

theorem firstIn_tail (hxs : xs ≠ []) {S : List MDart} {z d : MDart}
    (hz : z ∈ (MullinTriangulation.ofWalk xs).mdarts)
    (h : (MullinTriangulation.ofWalk xs).firstIn S z = some d) :
    (MullinTriangulation.ofWalk xs).tailM d = (MullinTriangulation.ofWalk xs).tailM z ∧
      d ∈ (MullinTriangulation.ofWalk xs).mdarts := by
  obtain ⟨-, k, -, rfl⟩ := firstIn_spec h
  exact tailM_iterate_sig (ofWalk_wf xs) (ofWalk_two_le_edges hxs) hz k

/-- a vertex that is the tail of a dart of `D` has the first `D`-dart clockwise -/
theorem firstIn_geoD_isSome (hxs : xs ≠ []) {z y : MDart}
    (hz : z ∈ (MullinTriangulation.ofWalk xs).mdarts) (hy : y ∈ geoD xs)
    (ht : (MullinTriangulation.ofWalk xs).tailM y = (MullinTriangulation.ofWalk xs).tailM z) :
    ∃ d, (MullinTriangulation.ofWalk xs).firstIn (geoD xs) z = some d := by
  have hyd := geoD_mem_mdarts hxs hy
  have hsv := (sameVtx_iff_tailM hxs hz hyd).2 ht.symm
  obtain ⟨k, hk, hky⟩ := mem_iterList.1 hsv
  have hky' : (MullinTriangulation.ofWalk xs).sig^[k] z = y := hky
  refine firstIn_isSome ⟨k, ?_, by rw [hky']; exact hy⟩
  have : k < (MullinTriangulation.ofWalk xs).toData.dom.length := hk
  exact Nat.lt_of_lt_of_le this (Nat.le_add_right _ _)

theorem tailM_phiU (hxs : xs ≠ []) {z : MDart} (hz : z ∈ (MullinTriangulation.ofWalk xs).mdarts)
    (hD : ∃ y ∈ geoD xs, (MullinTriangulation.ofWalk xs).tailM y = (MullinTriangulation.ofWalk xs).headM z) :
    ∃ d, (MullinTriangulation.ofWalk xs).firstIn (geoD xs)
        ((MullinTriangulation.ofWalk xs).sig ((MullinTriangulation.ofWalk xs).alp z)) = some d ∧
      phiU xs z = d ∧ (MullinTriangulation.ofWalk xs).tailM d = (MullinTriangulation.ofWalk xs).headM z ∧
      d ∈ geoD xs ∧ d ∈ (MullinTriangulation.ofWalk xs).mdarts := by
  have hM := ofWalk_isMullin xs hxs
  have haz : (MullinTriangulation.ofWalk xs).alp z ∈ (MullinTriangulation.ofWalk xs).mdarts :=
    hM.alp_mem hz
  have hsz : (MullinTriangulation.ofWalk xs).sig ((MullinTriangulation.ofWalk xs).alp z) ∈
      (MullinTriangulation.ofWalk xs).mdarts := hM.sig_mem haz
  have hts : (MullinTriangulation.ofWalk xs).tailM
      ((MullinTriangulation.ofWalk xs).sig ((MullinTriangulation.ofWalk xs).alp z)) =
        (MullinTriangulation.ofWalk xs).headM z :=
    tailM_sig (ofWalk_wf xs) (ofWalk_two_le_edges hxs) haz
  obtain ⟨y, hy, hyt⟩ := hD
  obtain ⟨d, hd⟩ := firstIn_geoD_isSome hxs hsz hy (by rw [hts]; exact hyt)
  obtain ⟨hdt, hdm⟩ := firstIn_tail hxs hsz hd
  exact ⟨d, hd, by simp [phiU, hd], hdt.trans hts, (firstIn_spec hd).1, hdm⟩

end Orbit

/-! ### The frozen arc is `some`, and its unfolding -/

noncomputable section Some

variable {xs : List Step}

theorem leftmostGeodesic_unfold_zero {len : ℕ}
    (hlen : MullinVertex.dist xs 0 (MullinTriangulation.ofWalk xs).u = some len) (h0 : len = 0) :
    leftmostGeodesic xs = some [] := by
  unfold leftmostGeodesic leftmostBoundaryArcWith
  simp only [hlen, h0, ↓reduceIte]

/-- the literal arc, once the first `D`-darts at the two corners are known -/
theorem leftmostGeodesic_unfold {len : ℕ}
    (hlen : MullinVertex.dist xs 0 (MullinTriangulation.ofWalk xs).u = some len) (hpos : len ≠ 0)
    {st en : MDart}
    (hst : (MullinTriangulation.ofWalk xs).firstIn (geoD xs) (MullinTriangulation.ofWalk xs).startM = some st)
    (hen : (MullinTriangulation.ofWalk xs).firstIn (geoD xs) (MullinTriangulation.ofWalk xs).endM = some en) :
    leftmostGeodesic xs =
      some ((iterList (phiU xs) ((MullinTriangulation.ofWalk xs).mdarts.length + 2) st).take
        ((iterList (phiU xs) ((MullinTriangulation.ofWalk xs).mdarts.length + 2) st).takeWhile
          fun x => decide (x ≠ en)).length) := by
  unfold leftmostGeodesic leftmostBoundaryArcWith
  simp only [hlen, hpos, ↓reduceIte, hst, hen]

theorem exists_geoD_start (hxs : xs ≠ []) {len : ℕ}
    (hlen : MullinVertex.dist xs 0 (MullinTriangulation.ofWalk xs).u = some len) (hpos : len ≠ 0) :
    ∃ st, (MullinTriangulation.ofWalk xs).firstIn (geoD xs) (MullinTriangulation.ofWalk xs).startM = some st := by
  have hM := ofWalk_isMullin xs hxs
  obtain ⟨a, ha, hat⟩ := exists_out (xs := xs) (k := 0) (v := 0) hlen (dist_self xs (Or.inl rfl))
    (by rw [Nat.sub_zero]; exact hlen) (Nat.pos_of_ne_zero hpos)
  exact firstIn_geoD_isSome hxs hM.c1_mem (List.mem_append_left _ ha)
    (by rw [hat]; exact (tailM_c1_ofWalk hxs).symm)

theorem exists_geoD_end (hxs : xs ≠ []) {len : ℕ}
    (hlen : MullinVertex.dist xs 0 (MullinTriangulation.ofWalk xs).u = some len) (hpos : len ≠ 0) :
    ∃ en, (MullinTriangulation.ofWalk xs).firstIn (geoD xs) (MullinTriangulation.ofWalk xs).endM = some en := by
  have hM := ofWalk_isMullin xs hxs
  obtain ⟨k, rfl⟩ : ∃ k, len = k + 1 := ⟨len - 1, by omega⟩
  obtain ⟨a, ha, hah⟩ := exists_in (xs := xs) (k := k) (j := 0) (v := (MullinTriangulation.ofWalk xs).u)
    hlen hlen (dist_self xs (isVert_u xs)) (by omega)
  refine firstIn_geoD_isSome hxs hM.c2_mem (List.mem_append_right _ (List.mem_map.2 ⟨a, ha, rfl⟩)) ?_
  rw [tailM_endM_ofWalk hxs]
  exact hah

end Some

noncomputable section Some2

theorem leftmostGeodesic_some_of_ne_nil {xs : List Step} (hxs : xs ≠ []) :
    ∃ P, leftmostGeodesic xs = some P := by
  obtain ⟨len, hlen⟩ := Option.ne_none_iff_exists'.1 (dist_zero_u_ne_none xs)
  by_cases h0 : len = 0
  · exact ⟨[], leftmostGeodesic_unfold_zero hlen h0⟩
  · obtain ⟨st, hst⟩ := exists_geoD_start hxs hlen h0
    obtain ⟨en, hen⟩ := exists_geoD_end hxs hlen h0
    exact ⟨_, leftmostGeodesic_unfold hlen h0 hst hen⟩

theorem u_ofWalk_nil : (MullinTriangulation.ofWalk ([] : List Step)).u = 0 := by rfl

/-- **Adequacy (A3, existence).**  The frozen leftmost geodesic of a walk of `A_{ℓ,r}` is an actual
arc (`some P`).  (The proof does not use the walk class: it holds for every walk.) -/
theorem leftmostGeodesic_some (ℓ r : ℕ) (w : List Step) (_hw : IsA ℓ r w) :
    ∃ P, leftmostGeodesic w = some P := by
  by_cases hw : w = []
  · subst hw
    refine ⟨[], leftmostGeodesic_unfold_zero (len := 0) ?_ rfl⟩
    rw [u_ofWalk_nil]
    exact dist_self [] (Or.inl rfl)
  · exact leftmostGeodesic_some_of_ne_nil hw

end Some2

/-! ### Assembly: the arc from the sector step -/

noncomputable section Assembly

variable {xs : List Step}

theorem geoD_tail_zero {len : ℕ}
    (hlen : MullinVertex.dist xs 0 (MullinTriangulation.ofWalk xs).u = some len) {y : MDart}
    (hy : y ∈ geoD xs) (ht : (MullinTriangulation.ofWalk xs).tailM y = 0) : y ∈ geoArr xs := by
  rcases List.mem_append.1 hy with h | h
  · exact h
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
    obtain ⟨-, p, -, -, h2⟩ := geoArr_layer hlen ha
    have e : (MullinTriangulation.ofWalk xs).tailM ((MullinTriangulation.ofWalk xs).alp a) =
        (MullinTriangulation.ofWalk xs).headM a := rfl
    rw [e] at ht
    rw [ht, dist_self xs (Or.inl rfl)] at h2
    simp at h2

/-- one step of the orbit of `φ_U` from a geodesic arrow: the next dart is a `D`-dart leaving the
head of the previous one -/
theorem phiU_step (hxs : xs ≠ []) {z : MDart} (hz : z ∈ geoArr xs) :
    ∃ d, phiU xs z = d ∧
      (MullinTriangulation.ofWalk xs).tailM d = (MullinTriangulation.ofWalk xs).headM z ∧
      d ∈ geoD xs ∧ d ∈ (MullinTriangulation.ofWalk xs).mdarts ∧
      (MullinTriangulation.ofWalk xs).firstIn (geoD xs)
        ((MullinTriangulation.ofWalk xs).sig ((MullinTriangulation.ofWalk xs).alp z)) = some d := by
  obtain ⟨d, hd, h1, h2, h3, h4⟩ := tailM_phiU hxs (geoArr_mem_mdarts hz)
    ⟨(MullinTriangulation.ofWalk xs).alp z, List.mem_append_right _ (List.mem_map.2 ⟨z, hz, rfl⟩), rfl⟩
  exact ⟨d, h1, h2, h3, h4, hd⟩

/-- the orbit of `φ_U` from the first `D`-dart `st` at the corner `C¹` follows geodesic arrows, as
long as the sector step holds (and it then reaches `en` at index `len`) -/
theorem orbit_layers (hxs : xs ≠ []) {len : ℕ}
    (hlen : MullinVertex.dist xs 0 (MullinTriangulation.ofWalk xs).u = some len) {st : MDart}
    (hst0 : st ∈ geoArr xs) (hst1 : (MullinTriangulation.ofWalk xs).tailM st = 0)
    (hsec : ∀ i, i < len → (∀ j, j ≤ i → (phiU xs)^[j] st ∈ geoArr xs) →
      i + 1 < len → (phiU xs)^[i + 1] st ∈ geoArr xs) :
    ∀ i, i < len → ∀ j, j ≤ i → (phiU xs)^[j] st ∈ geoArr xs ∧
      MullinVertex.dist xs 0 ((MullinTriangulation.ofWalk xs).tailM ((phiU xs)^[j] st)) = some j := by
  intro i
  induction i with
  | zero =>
    intro _ j hj
    obtain rfl : j = 0 := by omega
    exact ⟨hst0, by simp only [Function.iterate_zero, id_eq, hst1]; exact dist_self xs (Or.inl rfl)⟩
  | succ i ih =>
    intro hi j hj
    have ih' := ih (by omega)
    by_cases hj' : j ≤ i
    · exact ih' j hj'
    · obtain rfl : j = i + 1 := by omega
      have hmem : (phiU xs)^[i + 1] st ∈ geoArr xs := hsec i (by omega) (fun j hj => (ih' j hj).1) hi
      refine ⟨hmem, ?_⟩
      obtain ⟨hz, hl⟩ := ih' i le_rfl
      obtain ⟨d, hd, htd, -⟩ := phiU_step hxs hz
      rw [Function.iterate_succ_apply', hd, htd]
      obtain ⟨-, p, -, hp1, hp2⟩ := geoArr_layer hlen hz
      have e : i = p := Option.some.inj (hl.symm.trans hp1)
      subst e
      exact hp2

end Assembly

noncomputable section Main

variable {xs : List Step}

/-- **The arc from the sector step (conditional).**  If, along the orbit of `φ_U` from the first
`D`-dart `st` at `C¹`, every step before `en` stays among the geodesic arrows (`hsec`, the sector
property (LM)) and the step at `len - 1` lands on `en`, then the frozen arc is the list of the first
`len` orbit points.  `hsec` is the whole topological content of the adequacy (A3); it is *not*
proved here. -/
theorem arc_eq_of_sector (hxs : xs ≠ []) {len : ℕ}
    (hlen : MullinVertex.dist xs 0 (MullinTriangulation.ofWalk xs).u = some len) (hpos : len ≠ 0)
    {st en : MDart}
    (hst : (MullinTriangulation.ofWalk xs).firstIn (geoD xs) (MullinTriangulation.ofWalk xs).startM = some st)
    (hen : (MullinTriangulation.ofWalk xs).firstIn (geoD xs) (MullinTriangulation.ofWalk xs).endM = some en)
    (hsec : ∀ i, i < len → (∀ j, j ≤ i → (phiU xs)^[j] st ∈ geoArr xs) →
      (i + 1 < len → (phiU xs)^[i + 1] st ∈ geoArr xs) ∧ (i + 1 = len → (phiU xs)^[i + 1] st = en)) :
    leftmostGeodesic xs = some ((List.range len).map fun i => (phiU xs)^[i] st) ∧
      (∀ i, i < len → (phiU xs)^[i] st ∈ geoArr xs ∧
        MullinVertex.dist xs 0 ((MullinTriangulation.ofWalk xs).tailM ((phiU xs)^[i] st)) = some i) ∧
      (phiU xs)^[len] st = en ∧ (∀ i, i < len → (phiU xs)^[i] st ≠ en) := by
  have hM := ofWalk_isMullin xs hxs
  obtain ⟨hstD, -⟩ := firstIn_spec hst
  obtain ⟨hst1, -⟩ := firstIn_tail hxs hM.c1_mem hst
  rw [tailM_c1_ofWalk hxs] at hst1
  have hst0 : st ∈ geoArr xs := geoD_tail_zero hlen hstD hst1
  have hL := orbit_layers hxs hlen hst0 hst1 (fun i hi h => (hsec i hi h).1 )
  have hall : ∀ i, i < len → (phiU xs)^[i] st ∈ geoArr xs ∧
      MullinVertex.dist xs 0 ((MullinTriangulation.ofWalk xs).tailM ((phiU xs)^[i] st)) = some i :=
    fun i hi => hL i hi i le_rfl
  have hlast : (phiU xs)^[len] st = en := by
    have := (hsec (len - 1) (by omega) (fun j hj => (hL (len - 1) (by omega) j hj).1)).2
      (by omega)
    rwa [show len - 1 + 1 = len by omega] at this
  -- the tail of `en` is `u`
  obtain ⟨hen1, -⟩ := firstIn_tail hxs hM.c2_mem hen
  rw [show (MullinTriangulation.ofWalk xs).tailM (MullinTriangulation.ofWalk xs).toData.c2 = (MullinTriangulation.ofWalk xs).u from tailM_endM_ofWalk hxs] at hen1
  have hne : ∀ i, i < len → (phiU xs)^[i] st ≠ en := by
    intro i hi h
    have := (hall i hi).2
    rw [h, hen1, hlen] at this
    have := Option.some.inj this
    omega
  -- `len < |mdarts| + 2`
  have hinj : Set.InjOn (fun i => (phiU xs)^[i] st) (Finset.range len : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i < len := by simpa using hi
    have hj' : j < len := by simpa using hj
    have h1 := (hall i hi').2
    have h2 := (hall j hj').2
    simp only at hij
    rw [hij] at h1
    exact (Option.some.inj (h1.symm.trans h2))
  have hcard : len ≤ (MullinTriangulation.ofWalk xs).mdarts.length := by
    have h1 : (Finset.range len).card ≤ (MullinTriangulation.ofWalk xs).mdarts.toFinset.card :=
      Finset.card_le_card_of_injOn (fun i => (phiU xs)^[i] st)
        (fun i hi => by
          have hi' : i < len := by simpa using hi
          simpa using geoArr_mem_mdarts (hall i hi').1) hinj
    simpa using h1.trans (List.toFinset_card_le _)
  refine ⟨?_, hall, hlast, hne⟩
  rw [leftmostGeodesic_unfold hlen hpos hst hen]
  congr 1
  exact orbit_arc_eq (phiU xs) _ st en len (by omega) hne hlast

theorem lwalk_range_map {D : Type} {E : D → Prop} {tl hd : D → ℕ} (g : ℕ → D) (v : ℕ → ℕ)
    (k : ℕ) (h : ∀ i, i < k → E (g i) ∧ tl (g i) = v i ∧ hd (g i) = v (i + 1)) :
    LWalk E tl hd (v 0) (v k) ((List.range k).map g) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, lwalk_append_iff]
    refine ⟨v k, ih (fun i hi => h i (by omega)), ?_⟩
    obtain ⟨h1, h2, h3⟩ := h k (by omega)
    simp only [List.map_cons, List.map_nil]
    exact lwalk_single.2 ⟨h1, h2, h3⟩

/-- **The arc, with all its properties, from the sector step (conditional).**  Under the sector
hypothesis `hsec` of `arc_eq_of_sector`: the frozen arc is a list of `len` geodesic arrows
(darts of `M̄`, no half edges), a directed geodesic `x¹ → x²` (`IsGeo12`), and `P_{i+1}` is the first
`D`-dart (hence, being a geodesic arrow, the first geodesic arrow) clockwise at or after `σ̂ (α̂ P_i)`;
the orbit reaches `en` at index `len`. -/
theorem arc_props_of_sector (hxs : xs ≠ []) {len : ℕ}
    (hlen : MullinVertex.dist xs 0 (MullinTriangulation.ofWalk xs).u = some len) (hpos : len ≠ 0)
    {st en : MDart}
    (hst : (MullinTriangulation.ofWalk xs).firstIn (geoD xs) (MullinTriangulation.ofWalk xs).startM = some st)
    (hen : (MullinTriangulation.ofWalk xs).firstIn (geoD xs) (MullinTriangulation.ofWalk xs).endM = some en)
    (hsec : ∀ i, i < len → (∀ j, j ≤ i → (phiU xs)^[j] st ∈ geoArr xs) →
      (i + 1 < len → (phiU xs)^[i + 1] st ∈ geoArr xs) ∧ (i + 1 = len → (phiU xs)^[i + 1] st = en)) :
    ∃ P : List MDart, leftmostGeodesic xs = some P ∧ P.length = len ∧
      (∀ p ∈ P, p ∈ geoArr xs ∧ p ∈ (MullinTriangulation.ofWalk xs).mdarts ∧
        (MullinTriangulation.ofWalk xs).alp p ≠ p) ∧
      IsGeo12 (MullinTriangulation.ofWalk xs).toData P ∧
      P.head? = some st ∧
      (MullinTriangulation.ofWalk xs).firstIn (geoArr xs) (MullinTriangulation.ofWalk xs).startM = some st ∧
      (∀ i, i < len → (MullinTriangulation.ofWalk xs).firstIn (geoD xs)
          ((MullinTriangulation.ofWalk xs).sig ((MullinTriangulation.ofWalk xs).alp ((phiU xs)^[i] st))) =
            some ((phiU xs)^[i + 1] st)) ∧
      (∀ i, i + 1 < len → (MullinTriangulation.ofWalk xs).firstIn (geoArr xs)
          ((MullinTriangulation.ofWalk xs).sig ((MullinTriangulation.ofWalk xs).alp ((phiU xs)^[i] st))) =
            some ((phiU xs)^[i + 1] st)) ∧
      (phiU xs)^[len] st = en ∧ (∀ i, i < len → (phiU xs)^[i] st ≠ en) ∧
      (∀ i, i < len → P[i]? = some ((phiU xs)^[i] st)) := by
  have hM := ofWalk_isMullin xs hxs
  obtain ⟨harc, hall, hlast, hne⟩ := arc_eq_of_sector hxs hlen hpos hst hen hsec
  refine ⟨_, harc, by simp, ?_, ?_, ?_, ?_, ?_, ?_, hlast, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    have hi' : i < len := List.mem_range.1 hi
    have hG := (hall i hi').1
    exact ⟨hG, geoArr_mem_mdarts hG,
      (orient_isOrientationL212 hM).subset _ ((mem_geodesicArrows_iff xs).1 hG).1 |>.2⟩
  · -- `IsGeo12`
    refine (isGeo12_iff_dist' hxs).2 ⟨?_, by simpa using hlen⟩
    have hstep : ∀ i, i < len → (phiU xs)^[i + 1] st = phiU xs ((phiU xs)^[i] st) :=
      fun i _ => Function.iterate_succ_apply' _ _ _
    have hw := lwalk_range_map (E := (· ∈ orientation xs))
      (tl := (MullinTriangulation.ofWalk xs).tailM) (hd := (MullinTriangulation.ofWalk xs).headM)
      (fun i => (phiU xs)^[i] st)
      (fun i => (MullinTriangulation.ofWalk xs).tailM ((phiU xs)^[i] st)) len (by
        intro i hi
        have hG := (hall i hi).1
        obtain ⟨d, hd, htd, -⟩ := phiU_step hxs hG
        refine ⟨((mem_geodesicArrows_iff xs).1 hG).1, rfl, ?_⟩
        rw [hstep i hi, hd, htd])
    have e0 : (MullinTriangulation.ofWalk xs).tailM ((phiU xs)^[0] st) = 0 := by
      simp only [Function.iterate_zero, id_eq]
      obtain ⟨hstD, -⟩ := firstIn_spec hst
      obtain ⟨hst1, -⟩ := firstIn_tail hxs hM.c1_mem hst
      rw [tailM_c1_ofWalk hxs] at hst1
      exact hst1
    have e1 : (MullinTriangulation.ofWalk xs).tailM ((phiU xs)^[len] st) =
        (MullinTriangulation.ofWalk xs).u := by
      rw [hlast]
      obtain ⟨hen1, -⟩ := firstIn_tail hxs hM.c2_mem hen
      rw [hen1]
      exact tailM_endM_ofWalk hxs
    rw [e0, e1] at hw
    exact hw
  · obtain ⟨k, rfl⟩ : ∃ k, len = k + 1 := ⟨len - 1, by omega⟩
    simp [List.range_succ_eq_map]
  · have h0 := (hall 0 (by omega)).1
    simp only [Function.iterate_zero, id_eq] at h0
    exact firstIn_mono (fun x hx => List.mem_append_left _ hx) hst h0
  · intro i hi
    obtain ⟨d, hd, -, -, -, hf⟩ := phiU_step hxs (hall i hi).1
    rw [Function.iterate_succ_apply', hd]
    exact hf
  · intro i hi
    obtain ⟨d, hd, -, -, -, hf⟩ := phiU_step hxs (hall i (by omega)).1
    rw [Function.iterate_succ_apply', hd]
    exact firstIn_mono (fun x hx => List.mem_append_left _ hx) hf (by
      have := (hall (i + 1) hi).1
      rwa [Function.iterate_succ_apply', hd] at this)
  · exact hne
  · intro i hi
    simp [hi]

end Main

end DirectedUST.Internal
