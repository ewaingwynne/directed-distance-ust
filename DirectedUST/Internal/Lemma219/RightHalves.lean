module

public import DirectedUST.Internal.Lemma219.CutClasses2

/-!
# The arc `restSeg` of the right cut map: `hord` (packet LG11)

For a geodesic cut `IsCut h P SL SR` of a Mullin datum `m`:

* `restSeg_nodup_disjoint`: `restSeg` is duplicate-free and disjoint from `ba` (positions on the
  boundary cycle of the external face).
* `IsCut.restSeg_subset_SR`: `restSeg(m)` lies in the right set (an edge of `ba ∖ P` has its other
  side off `R̂(ba ∪ P)` by `ba_right_not_R`, so no dart of `restSeg` lies on it).
* `IsCut.restSeg_right`: `restSeg` of the right restriction is `restSeg(m)`: `φ_R` follows `φ`
  along `restSeg(m)`, the corner `c²` is the same (`firstOn_alp_last`) and after the last dart `φ_R`
  returns to `p₁` (`firstOn_bd_zero`), which is not on `restSeg(m)`.
* `restSeg_rightGeodesicMap`, `halves_rightGeodesicMap` (**`hord`**): the same for the right cut map
  of an `A`-walk, hence its half edges are those of the Mullin map of the walk, in the same order.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

variable {D : Type} [DecidableEq D] {m : MData D}

/-- positions on the boundary cycle of the external face: the arcs `ba` and `restSeg` are `φ^j c1`
for `j < L` resp. `φ^{L+i} c1`, `i < R`, with `L + R` the minimal period of `c1` -/
theorem outer_pos (h : m.IsMullin) :
    ∃ L R : ℕ, 0 < R ∧ L = m.baSeg.length ∧ m.c2 = m.phi^[L] m.c1 ∧
      m.baSeg = iterList m.phi L m.c1 ∧
      m.restSeg = iterList m.phi R m.c2 ∧ m.phi^[L + R] m.c1 = m.c1 ∧
      (∀ a b, a < L + R → b < L + R → m.phi^[a] m.c1 = m.phi^[b] m.c1 → a = b) := by
  obtain ⟨L, R, P, hL, hba, hrest, hc2, hR0, hLR, hP, hP0, -, hfix, -⟩ := outer_face_spec h
  refine ⟨L, R, hR0, hL, hc2, hba, hrest, by rw [hLR]; exact hfix, ?_⟩
  intro a b ha hb hab
  rw [hLR] at ha hb
  rw [hP] at ha hb
  exact Function.iterate_injOn_Iio_minimalPeriod ha hb hab

theorem restSeg_nodup_disjoint (h : m.IsMullin) :
    m.restSeg.Nodup ∧ ∀ y ∈ m.restSeg, y ∉ m.baSeg := by
  obtain ⟨L, R, hR0, hL, hc2, hba, hrest, hfix, hinj⟩ := outer_pos h
  have hpos : ∀ i, m.phi^[i] m.c2 = m.phi^[i + L] m.c1 := fun i => by
    rw [hc2, ← Function.iterate_add_apply]
  constructor
  · rw [hrest, iterList_eq_map_range]
    refine List.Nodup.map_on ?_ (List.nodup_range)
    intro a ha b hb hab
    rw [List.mem_range] at ha hb
    rw [hpos, hpos] at hab
    have := hinj _ _ (by omega) (by omega) hab
    omega
  · intro y hy hyb
    rw [hrest] at hy
    rw [hba] at hyb
    obtain ⟨i, hi, rfl⟩ := mem_iterList.1 hy
    obtain ⟨j, hj, hji⟩ := mem_iterList.1 hyb
    rw [hpos] at hji
    have := hinj _ _ (by omega) (by omega) hji
    omega


theorem restSeg_subset_dom' (h : m.IsMullin) : ∀ y ∈ m.restSeg, y ∈ m.dom :=
  fun _ hy => h.closed.restSeg_subset h.c2_mem hy

namespace IsCut

variable {h : m.IsMullin} {P SL SR : List D} (hc : IsCut h P SL SR)
include hc

/-- the arc `restSeg` of `m` lies in the right set -/
theorem restSeg_subset_SR : ∀ y ∈ m.restSeg, y ∈ SR := by
  intro y hy
  obtain ⟨-, hdis⟩ := restSeg_nodup_disjoint h
  have hyd := restSeg_subset_dom' h y hy
  have hfy : fc h y ∈ RFaces h (m.baSeg ++ P) := by
    rw [fc_restSeg h hy]; exact FReach.seed rfl
  refine (hc.memR y).2 ⟨hyd, ?_⟩
  by_cases hyP : y ∈ P
  · exact Or.inl hyP
  by_cases hayP : m.alp y ∈ P
  · exact Or.inr (Or.inl hayP)
  refine Or.inr (Or.inr ⟨?_, hfy⟩)
  rintro (h1 | h1)
  · rcases List.mem_append.1 h1 with h2 | h2
    · exact hdis y hy h2
    · exact hyP h2
  · rcases List.mem_append.1 h1 with h2 | h2
    · obtain ⟨j, hj, hjy⟩ := (mem_baSeg_iff h).1 h2
      have hbP : bd m j ∉ P := hjy ▸ hayP
      have := ba_right_not_R h hc.path hc.ne hc.simple j hj hbP
      rw [hjy, h.alp_alp hyd] at this
      exact this hfy
    · exact hayP h2

/-- the first dart of `P` is not on `restSeg` -/
theorem qd_zero_not_restSeg : qd m P 0 ∉ m.restSeg := by
  intro hy
  obtain ⟨-, hdis⟩ := restSeg_nodup_disjoint h
  have hn : 0 < P.length := List.length_pos_iff.2 hc.ne
  have hba : qd m P 0 ∉ m.baSeg := hdis _ hy
  have := left_of_P_not_R h hc.path hc.simple (qd_mem m hn) ⟨hba, fun hab => by
    obtain ⟨t, ht, he⟩ := (mem_baSeg_iff h).1 hab
    exact alp_qd_ne_bd h hc.path hn ht he.symm⟩
  apply this
  rw [fc_restSeg h hy]
  exact FReach.seed rfl


/-- **The arc `restSeg` of the right cut map is that of `m`**: `φ_R` follows `φ` along
`restSeg(m)`, starts at the same corner `c²` and returns to `p₁` after `c¹`. -/
theorem restSeg_right (trR : D → Bool) :
    (restrict m SR trR (qd m P 0) (sigOn m SR (m.alp (qd m P (P.length - 1))))
      P.length).restSeg = m.restSeg := by
  classical
  set M := restrict m SR trR (qd m P 0) (sigOn m SR (m.alp (qd m P (P.length - 1))))
    P.length with hM
  obtain ⟨hnd, hdis⟩ := restSeg_nodup_disjoint h
  obtain ⟨L, R, hR0, hL, hc2, hba, hrest, hfix, hinj⟩ := outer_pos h
  have hn : 0 < P.length := List.length_pos_iff.2 hc.ne
  have hLpos := baSeg_length_pos h hc.path hc.simple hc.ne
  have hphiM : ∀ x, M.phi x = (firstOn m SR (m.phi x)).getD (m.alp x) := fun x => rfl
  -- the points of `restSeg`
  have hr : ∀ j, j < R → m.phi^[j] m.c2 ∈ m.restSeg := fun j hj => by
    rw [hrest]; exact mem_iterList.2 ⟨j, hj, rfl⟩
  have hrSR : ∀ j, j < R → m.phi^[j] m.c2 ∈ SR := fun j hj => hc.restSeg_subset_SR _ (hr j hj)
  have hrd : ∀ j, j < R → m.phi^[j] m.c2 ∈ m.dom := fun j hj =>
    restSeg_subset_dom' h _ (hr j hj)
  have hRc1 : m.phi^[R] m.c2 = m.c1 := by
    rw [hc2, ← Function.iterate_add_apply, Nat.add_comm]; exact hfix
  -- one step of `φ_R` along `restSeg`
  have hstep : ∀ j, j < R → m.phi (m.phi^[j] m.c2) ∈ SR → M.phi (m.phi^[j] m.c2) = m.phi (m.phi^[j] m.c2) := by
    intro j hj hS
    have hd : m.phi (m.phi^[j] m.c2) ∈ m.dom := h.permOn_phi.1 _ (hrd j hj)
    rw [hphiM]
    have : firstOn m SR (m.phi (m.phi^[j] m.c2)) = some (m.phi (m.phi^[j] m.c2)) := by
      exact (firstOn_eq_some_iff h.permOn_sig hd).2
        ⟨hS, 0, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    rw [this]; rfl
  -- the start corner
  have hc2M : M.c2 = m.c2 := by
    have e1 := firstOn_alp_last h hc.path hc.ne hc.simple (S := SR) hc.memR
    have e2 : M.c2 = sigOn m SR (m.alp (qd m P (P.length - 1))) := rfl
    rw [e2]
    unfold sigOn
    rw [e1]
    show m.sig (m.alp (bd m (m.baSeg.length - 1))) = m.c2
    rw [hc2, ← hL]
    conv_rhs => rw [show L = (L - 1) + 1 by omega, Function.iterate_succ_apply']
    rfl
  have hchain : ∀ j, j < R → M.phi^[j] M.c2 = m.phi^[j] m.c2 := by
    intro j
    induction j with
    | zero => intro _; exact hc2M
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      exact hstep j (by omega) (by
        rw [← Function.iterate_succ_apply' m.phi j]; exact hrSR (j + 1) hj)
  have hend : M.phi^[R] M.c2 = M.c1 := by
    obtain ⟨R', hR'⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
    rw [hR', Function.iterate_succ_apply', hchain R' (by omega), hphiM]
    have e : m.phi (m.phi^[R'] m.c2) = bd m 0 := by
      rw [← Function.iterate_succ_apply' m.phi R']
      have := hRc1
      rw [hR'] at this
      exact this
    rw [e, firstOn_bd_zero h hc.path hc.ne hc.simple (S := SR) hc.memR]
    rfl
  have hlen : R ≤ M.dom.length := by
    have : m.restSeg.length ≤ SR.length :=
      List.Nodup.length_le_of_subset hnd hc.restSeg_subset_SR
    rw [hrest, length_iterList] at this
    exact this
  refine (restSeg_eq_iterList_of_chain (M := M) hR0 hlen hend (fun j hj1 hjR => ?_)).trans ?_
  · rw [hchain j hjR]
    intro e
    have : m.phi^[j] m.c2 = qd m P 0 := e
    exact hc.qd_zero_not_restSeg (this ▸ hr j hjR)
  · rw [hrest]
    apply List.ext_getElem (by simp [length_iterList])
    intro j h1 h2
    rw [getElem_iterList, getElem_iterList]
    exact hchain j (by simpa [length_iterList] using h1)

end IsCut


section Real

open DirectedUST.Internal

variable {ℓ r : ℕ} {w : List Step}

/-- **`hord`, restSeg form**: the arc `restSeg` of the right cut map of an `A`-walk is that of the
Mullin map of the walk -/
theorem restSeg_rightGeodesicMap (hw : IsA ℓ r w) {mR : MData MDart}
    (hR : rightGeodesicMap w = .proper mR) :
    mR.restSeg = (MullinTriangulation.ofWalk w).toData.restSeg ∧
      mR.alp = (MullinTriangulation.ofWalk w).toData.alp := by
  obtain ⟨P, hP⟩ := leftmostGeodesic_some ℓ r w hw
  by_cases hPne : P = []
  · subst hPne
    obtain ⟨-, hR'⟩ := cutMaps_of_nil w hP
    have hne : w ≠ [] := by
      rintro rfl
      rw [hR'] at hR
      simp [mullinMap] at hR
    rw [hR'] at hR
    have : mullinMap w = .proper (MullinTriangulation.ofWalk w).toData := by simp [mullinMap, hne]
    rw [this] at hR
    have := MMap.proper.inj hR
    subst this
    exact ⟨rfl, rfl⟩
  · have hne : w ≠ [] := by
      rintro rfl
      rw [leftmostGeodesic_nil_eq] at hP
      exact hPne (Option.some.inj hP).symm
    obtain ⟨hic, -, hR'⟩ := real_cut_pack ℓ r w hw hne hP hPne
    rw [hR'] at hR
    have := MMap.proper.inj hR
    subst this
    exact ⟨hic.restSeg_right _, rfl⟩

/-- **`hord`**: the half edges of the right cut map of an `A`-walk, listed along its outer face,
are those of the Mullin map of the walk, in the same order. -/
theorem halves_rightGeodesicMap (hw : IsA ℓ r w) :
    ∀ mR : MData MDart, rightGeodesicMap w = .proper mR →
      mR.halves = (MullinTriangulation.ofWalk w).toData.halves := by
  intro mR hR
  obtain ⟨h1, h2⟩ := restSeg_rightGeodesicMap hw hR
  unfold MData.halves
  rw [h1, h2]

end Real

end DirectedUST.Internal
