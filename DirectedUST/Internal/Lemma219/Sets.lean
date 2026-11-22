module

public import DirectedUST.Infrastructure.Mullin.Geodesic.LensR
public import DirectedUST.Infrastructure.Mullin.Geodesic.Restrict
public import DirectedUST.Infrastructure.Mullin.Procedure.IsMullin
public import DirectedUST.Infrastructure.Mullin.Procedure.SurgeryDict
public import DirectedUST.Frozen.Geodesic.MDart_key
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_phiM
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_faceId
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_edgeId
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_endM
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_floodFaces
public import DirectedUST.Frozen.Triangulation.MullinTriangulation_toData
public import DirectedUST.Internal.Lemma219.Flood
public import DirectedUST.Frozen.Geodesic.GeodesicCutMaps
public import DirectedUST.Frozen.Geodesic.LeftmostGeodesic

/-!
# The dart sets `DL`, `DR` of the geodesic cut and the bridge `geodesicCutMaps_eq` (packet LG7)

* `faceId_eq_iff_fc`: the frozen `faceId` is constant on exactly the `φ̂`-faces (`fc`); `edgeId_mem_iff`:
  `edgeId y ∈ I.map edgeId ↔ y ∈ I ∨ α̂ y ∈ I`.
* `faceId_mem_floodFaces_iff`: the frozen flood and the generic region `RFaces` agree
  (uses `floodFaces_iff`).
* `leftDarts`, `rightDarts` (`DL`, `DR`); `mem_leftDarts_iff_leftDartSet`,
  `mem_rightDarts_iff_rightDartSet` identify them with the generic `leftDartSet`, `rightDartSet` of
  the lens packet (so `left_of_P_not_R`, `right_of_P_in_R_all` apply).
* (T2) `darts_cover`, `darts_inter`, `leftDarts_alp_closed`, `rightDarts_alp_closed`,
  `half_mem_rightDarts_ofWalk`, `rightDarts_ba_subset_ofWalk` (the `hbaS` hypothesis of
  `restrict_orient_right`).
* (B1) `geodesicCutMaps_eq`: the frozen cut maps are `restrict` of the Mullin map to `DL`, `DR`.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin

theorem mdart_key_inj : Function.Injective MDart.key := by
  intro a b hab
  cases a <;> cases b <;> simp only [MDart.key] at hab <;> first | omega | (congr 1; omega)

section Faces

variable {t : MullinTriangulation}

theorem toData_phi (t : MullinTriangulation) (d : MDart) : t.toData.phi d = t.phiM d := rfl

/-- the face id of a dart is the least key of its `φ̂`-orbit -/
theorem faceId_spec (h : t.toData.IsMullin) {x : MDart} (hx : x ∈ t.mdarts) :
    ∃ z, (∃ k, t.phiM^[k] x = z) ∧ t.faceId x = z.key ∧
      ∀ w, (∃ k, t.phiM^[k] x = w) → z.key ≤ w.key := by
  have hperm := h.permOn_phi
  have hx' : x ∈ t.toData.dom := hx
  have hwin : ∀ w, (∃ k, t.phiM^[k] x = w) ↔
      w ∈ iterList t.phiM (t.mdarts.length + 1) x := by
    intro w
    rw [mem_iterList]
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨p, hp, hple, hfix⟩ := hperm.exists_period hx'
      have hper : Function.IsPeriodicPt t.phiM p x := hfix
      exact ⟨k % p, lt_of_lt_of_le (Nat.mod_lt _ hp) (hple.trans (Nat.le_succ _)),
        hper.iterate_mod_apply k⟩
    · rintro ⟨k, -, hk⟩; exact ⟨k, hk⟩
  obtain ⟨h1, h2⟩ := foldl_min_spec x.key ((iterList t.phiM (t.mdarts.length + 1) x).map MDart.key)
  have hf : t.faceId x = List.foldl min x.key ((iterList t.phiM (t.mdarts.length + 1) x).map
      MDart.key) := rfl
  rw [← hf] at h1 h2
  rcases List.mem_cons.1 h1 with e | e
  · refine ⟨x, ⟨0, rfl⟩, e, fun w hw => ?_⟩
    rw [← e]
    exact h2 _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ((hwin w).1 hw)))
  · obtain ⟨z, hz, hzk⟩ := List.mem_map.1 e
    refine ⟨z, (hwin z).2 hz, hzk.symm, fun w hw => ?_⟩
    rw [hzk]
    exact h2 _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ((hwin w).1 hw)))

theorem faceId_eq_iff (h : t.toData.IsMullin) {x y : MDart} (hx : x ∈ t.mdarts)
    (hy : y ∈ t.mdarts) : t.faceId x = t.faceId y ↔ ∃ k, t.phiM^[k] x = y := by
  have hperm := h.permOn_phi
  obtain ⟨zx, hzx, hkx, hminx⟩ := faceId_spec h hx
  obtain ⟨zy, hzy, hky, hminy⟩ := faceId_spec h hy
  constructor
  · intro e
    rw [hkx, hky] at e
    have hz : zx = zy := mdart_key_inj e
    subst hz
    exact reach_trans hzx (PermOn.reach_symm (m := t.toData) (f := t.phiM) hperm hy hzy)
  · intro hxy
    have hyx : ∃ k, t.phiM^[k] y = x :=
      PermOn.reach_symm (m := t.toData) (f := t.phiM) hperm hx hxy
    rw [hkx, hky]
    apply le_antisymm
    · exact hminx zy (reach_trans hxy hzy)
    · exact hminy zx (reach_trans hyx hzx)

theorem faceId_eq_iff_fc (h : t.toData.IsMullin) {x y : MDart} (hx : x ∈ t.mdarts)
    (hy : y ∈ t.mdarts) : t.faceId x = t.faceId y ↔ fc h x = fc h y := by
  rw [faceId_eq_iff h hx hy, fc_eq_iff h hx hy]
  rfl

theorem edgeId_alp (hs : WF t) {y : MDart} (hy : y ∈ t.mdarts) : t.edgeId (t.alp y) = t.edgeId y := by
  unfold MullinTriangulation.edgeId
  rw [(hs.alp_mem hy).2]
  exact min_comm _ _

theorem edgeId_eq_iff (hs : WF t) {y z : MDart} (hy : y ∈ t.mdarts) (hz : z ∈ t.mdarts) :
    t.edgeId y = t.edgeId z ↔ z = y ∨ z = t.alp y := by
  constructor
  · intro e
    unfold MullinTriangulation.edgeId at e
    have hzz := (hs.alp_mem hz).2
    have hyy := (hs.alp_mem hy).2
    have : y.key = z.key ∨ y.key = (t.alp z).key ∨ (t.alp y).key = z.key ∨
        (t.alp y).key = (t.alp z).key := by
      simp only [min_def] at e
      split_ifs at e <;> omega
    rcases this with e1 | e1 | e1 | e1
    · exact Or.inl (mdart_key_inj e1).symm
    · right
      have := mdart_key_inj e1
      rw [← hzz, ← this]
    · exact Or.inr (mdart_key_inj e1).symm
    · left
      have := mdart_key_inj e1
      have h2 := congrArg t.alp this
      rw [hyy, hzz] at h2
      exact h2.symm
  · rintro (rfl | rfl)
    · rfl
    · exact (edgeId_alp hs hy).symm

theorem edgeId_mem_iff (hs : WF t) {I : List MDart} (hI : ∀ x ∈ I, x ∈ t.mdarts) {y : MDart}
    (hy : y ∈ t.mdarts) : t.edgeId y ∈ I.map t.edgeId ↔ y ∈ I ∨ t.alp y ∈ I := by
  rw [List.mem_map]
  constructor
  · rintro ⟨z, hz, e⟩
    rcases (edgeId_eq_iff hs (hI z hz) hy).1 e with rfl | rfl
    · exact Or.inl hz
    · right; rw [(hs.alp_mem (hI _ hz)).2]; exact hz
  · rintro (h1 | h1)
    · exact ⟨y, h1, rfl⟩
    · exact ⟨t.alp y, h1, edgeId_alp hs hy⟩

/-- the faces dual-reachable from the external face off the edges of `I`: the frozen flood and the
generic `RFaces` agree on the face of every dart -/
theorem faceId_mem_floodFaces_iff (hs : WF t) (h : t.toData.IsMullin) {I : List MDart}
    (hI : ∀ x ∈ I, x ∈ t.mdarts) {y : MDart} (hy : y ∈ t.mdarts) :
    t.faceId y ∈ t.floodFaces (I.map t.edgeId) (t.faceId t.endM) ↔ fc h y ∈ RFaces h I := by
  have hc2 : t.endM ∈ t.mdarts := h.c2_mem
  have hc1 : t.toData.c1 ∈ t.mdarts := h.c1_mem
  have hcl : ∀ y ∈ t.mdarts, t.alp y ∈ t.mdarts ∧ t.alp (t.alp y) = y := fun y hy => hs.alp_mem hy
  have hc12 : fc h t.toData.c1 = fc h t.endM := by
    rw [fc_eq_iff h hc1 hc2]
    obtain ⟨k, -, hk⟩ := mem_iterList.1 (h.c2_mem_orbit)
    exact ⟨k, hk⟩
  rw [floodFaces_iff t hs _ _ _ ⟨_, hc2, rfl⟩]
  constructor
  · intro hd
    have key : ∀ f, DualReach t (I.map t.edgeId) (t.faceId t.endM) f →
        ∀ y ∈ t.mdarts, t.faceId y = f → FReach h I {fc h t.toData.c1} (fc h y) := by
      intro f hf
      induction hf with
      | seed =>
        intro y hy e
        refine FReach.seed ?_
        rw [Set.mem_singleton_iff, hc12]
        exact (faceId_eq_iff_fc h hy hc2).1 e
      | @step y0 f hy0 h1 h2 h3 _ ih =>
        intro y hy e
        have hfy : fc h y = fc h (t.alp y0) := (faceId_eq_iff_fc h hy (hs.alp_mem hy0).1).1 e
        rw [hfy]
        have hn := (edgeId_mem_iff hs hI hy0).not.1 h2
        exact FReach.step y0 (ih y0 hy0 h3) hy0 rfl (fun x => hn (Or.inl x))
          (fun x => hn (Or.inr x))
    exact key _ hd y hy rfl
  · intro hf
    have key : ∀ f, FReach h I {fc h t.toData.c1} f →
        ∃ y ∈ t.mdarts, fc h y = f ∧ DualReach t (I.map t.edgeId) (t.faceId t.endM) (t.faceId y) := by
      intro f hf
      induction hf with
      | seed hf =>
        rw [Set.mem_singleton_iff] at hf
        refine ⟨t.toData.c1, hc1, hf.symm, ?_⟩
        rw [(faceId_eq_iff_fc h hc1 hc2).2 hc12]
        exact DualReach.seed
      | @step f x _ hx hfx hxC haxC ih =>
        obtain ⟨y, hy, hfy, hd⟩ := ih
        have hxy : t.faceId x = t.faceId y := (faceId_eq_iff_fc h hx hy).2 (by rw [hfx, hfy])
        have hd' : DualReach t (I.map t.edgeId) (t.faceId t.endM) (t.faceId x) := hxy ▸ hd
        by_cases hax : t.alp x = x
        · refine ⟨x, hx, ?_, hd'⟩
          show fc h x = fc h (t.alp x)
          rw [hax]
        · refine ⟨t.alp x, (hs.alp_mem hx).1, rfl, ?_⟩
          refine DualReach.step hx hax ?_ rfl hd'
          intro hmem
          rcases (edgeId_mem_iff hs hI hx).1 hmem with h1 | h1
          · exact hxC h1
          · exact haxC h1
    obtain ⟨y', hy', hfy', hd'⟩ := key _ hf
    have : t.faceId y = t.faceId y' := (faceId_eq_iff_fc h hy hy').2 hfy'.symm
    rw [this]; exact hd'

end Faces

/-! ### The dart sets `DL`, `DR` -/

section Sets

/-- the left dart set `DL` of the frozen `geodesicCutMaps` -/
def leftDarts (t : MullinTriangulation) (baD P : List MDart) : List MDart :=
  t.mdarts.filter fun y => ((baD ++ P).map t.edgeId).contains (t.edgeId y) ||
    !((t.floodFaces ((baD ++ P).map t.edgeId) (t.faceId t.endM)).contains (t.faceId y))

/-- the right dart set `DR` -/
def rightDarts (t : MullinTriangulation) (baD P : List MDart) : List MDart :=
  t.mdarts.filter fun y => (P.map t.edgeId).contains (t.edgeId y) ||
    (!(((baD ++ P).map t.edgeId).contains (t.edgeId y)) &&
      (t.floodFaces ((baD ++ P).map t.edgeId) (t.faceId t.endM)).contains (t.faceId y))

variable {t : MullinTriangulation}

theorem mem_leftDarts_iff {baD P : List MDart} {y : MDart} :
    y ∈ leftDarts t baD P ↔ y ∈ t.mdarts ∧ (t.edgeId y ∈ (baD ++ P).map t.edgeId ∨
      t.faceId y ∉ t.floodFaces ((baD ++ P).map t.edgeId) (t.faceId t.endM)) := by
  simp [leftDarts]

theorem mem_rightDarts_iff {baD P : List MDart} {y : MDart} :
    y ∈ rightDarts t baD P ↔ y ∈ t.mdarts ∧ (t.edgeId y ∈ P.map t.edgeId ∨
      (t.edgeId y ∉ (baD ++ P).map t.edgeId ∧
        t.faceId y ∈ t.floodFaces ((baD ++ P).map t.edgeId) (t.faceId t.endM))) := by
  simp [rightDarts]

theorem leftDarts_subset (baD P : List MDart) : ∀ y ∈ leftDarts t baD P, y ∈ t.mdarts :=
  fun _ hy => (mem_leftDarts_iff.1 hy).1

theorem rightDarts_subset (baD P : List MDart) : ∀ y ∈ rightDarts t baD P, y ∈ t.mdarts :=
  fun _ hy => (mem_rightDarts_iff.1 hy).1

/-- (T2) `DL ∪ DR` is every dart -/
theorem darts_cover_gen (baD P : List MDart) :
    ∀ y ∈ t.mdarts, y ∈ leftDarts t baD P ∨ y ∈ rightDarts t baD P := by
  intro y hy
  by_cases h1 : t.edgeId y ∈ P.map t.edgeId
  · right
    exact mem_rightDarts_iff.2 ⟨hy, Or.inl h1⟩
  · by_cases h2 : t.edgeId y ∈ (baD ++ P).map t.edgeId
    · left; exact mem_leftDarts_iff.2 ⟨hy, Or.inl h2⟩
    · by_cases h3 : t.faceId y ∈ t.floodFaces ((baD ++ P).map t.edgeId) (t.faceId t.endM)
      · right; exact mem_rightDarts_iff.2 ⟨hy, Or.inr ⟨h2, h3⟩⟩
      · left; exact mem_leftDarts_iff.2 ⟨hy, Or.inr h3⟩

/-- (T2) `DL ∩ DR` is the darts of the edges of `P` -/
theorem darts_inter_gen (baD P : List MDart) :
    ∀ y ∈ t.mdarts, (y ∈ leftDarts t baD P ∧ y ∈ rightDarts t baD P) ↔
      t.edgeId y ∈ P.map t.edgeId := by
  intro y hy
  constructor
  · rintro ⟨hl, hr⟩
    rcases (mem_rightDarts_iff.1 hr).2 with h | ⟨h1, h2⟩
    · exact h
    · rcases (mem_leftDarts_iff.1 hl).2 with h3 | h3
      · exact absurd h3 h1
      · exact absurd h2 h3
  · intro h
    refine ⟨mem_leftDarts_iff.2 ⟨hy, Or.inl ?_⟩, mem_rightDarts_iff.2 ⟨hy, Or.inl h⟩⟩
    rw [List.map_append]
    exact List.mem_append_right _ h

/-- the dart set `DR` excludes the darts on edges of `ba` outside `P` (the hypothesis `hbaS` of
`restrict_orient_right`) -/
theorem rightDarts_ba_subset (hs : WF t) {baD P : List MDart}
    (hba : ∀ x ∈ baD, x ∈ t.mdarts) (hP : ∀ x ∈ P, x ∈ t.mdarts) :
    ∀ x ∈ rightDarts t baD P, (x ∈ baD ∨ t.alp x ∈ baD) → x ∈ P ∨ t.alp x ∈ P := by
  intro x hx hb
  obtain ⟨hxm, h⟩ := mem_rightDarts_iff.1 hx
  have hI : ∀ z ∈ baD ++ P, z ∈ t.mdarts := fun z hz => by
    rcases List.mem_append.1 hz with hz | hz
    · exact hba z hz
    · exact hP z hz
  rcases h with h | ⟨h1, -⟩
  · exact (edgeId_mem_iff hs hP hxm).1 h
  · exfalso
    apply h1
    rw [edgeId_mem_iff hs hI hxm]
    rcases hb with hb | hb
    · exact Or.inl (List.mem_append_left _ hb)
    · exact Or.inr (List.mem_append_left _ hb)

/-- crossing an edge off `B` does not change membership in the flood -/
theorem floodFaces_alp_iff (hs : WF t) {B : List ℕ} {f0 : ℕ} (hf0 : ∃ y ∈ t.mdarts, t.faceId y = f0)
    {y : MDart} (hy : y ∈ t.mdarts) (hB : t.edgeId y ∉ B) :
    t.faceId (t.alp y) ∈ t.floodFaces B f0 ↔ t.faceId y ∈ t.floodFaces B f0 := by
  rw [floodFaces_iff t hs B f0 _ hf0, floodFaces_iff t hs B f0 _ hf0]
  by_cases hay : t.alp y = y
  · rw [hay]
  · obtain ⟨hy', hyy⟩ := hs.alp_mem hy
    constructor
    · intro hd
      have := DualReach.step (t := t) (B := B) (f0 := f0) hy' (by rw [hyy]; exact Ne.symm hay)
        (by rw [edgeId_alp hs hy]; exact hB) rfl hd
      rwa [hyy] at this
    · intro hd
      exact DualReach.step hy hay hB rfl hd

theorem leftDarts_alp (hs : WF t) (hend : t.endM ∈ t.mdarts) {baD P : List MDart} {y : MDart}
    (hy : y ∈ leftDarts t baD P) : t.alp y ∈ leftDarts t baD P := by
  obtain ⟨hym, h⟩ := mem_leftDarts_iff.1 hy
  refine mem_leftDarts_iff.2 ⟨(hs.alp_mem hym).1, ?_⟩
  by_cases hB : t.edgeId y ∈ (baD ++ P).map t.edgeId
  · left; rw [edgeId_alp hs hym]; exact hB
  · right
    rw [floodFaces_alp_iff hs ⟨_, hend, rfl⟩ hym hB]
    rcases h with h | h
    · exact absurd h hB
    · exact h

theorem rightDarts_alp (hs : WF t) (hend : t.endM ∈ t.mdarts) {baD P : List MDart} {y : MDart}
    (hy : y ∈ rightDarts t baD P) : t.alp y ∈ rightDarts t baD P := by
  obtain ⟨hym, h⟩ := mem_rightDarts_iff.1 hy
  refine mem_rightDarts_iff.2 ⟨(hs.alp_mem hym).1, ?_⟩
  rw [edgeId_alp hs hym]
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · right
    exact ⟨h1, (floodFaces_alp_iff hs ⟨_, hend, rfl⟩ hym (fun e => h1 e)).2 h2⟩

end Sets

/-! ### Half edges and the generic dart sets -/

section Generic

variable {t : MullinTriangulation}

theorem half_mem_restSeg (h : t.toData.IsMullin) {d : MDart} (hd : d ∈ t.toData.dom)
    (hh : t.toData.alp d = d) : d ∈ t.toData.restSeg :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1 d hd hh

/-- (T2) the half edges lie in `DR` (for a family `P` without half edges) -/
theorem half_mem_rightDarts (hs : WF t) (h : t.toData.IsMullin) {P : List MDart}
    (hP : ∀ x ∈ P, x ∈ t.mdarts ∧ t.alp x ≠ x) {y : MDart} (hy : y ∈ t.mdarts)
    (hh : t.alp y = y) : y ∈ rightDarts t t.toData.baSeg P := by
  have hba : ∀ x ∈ t.toData.baSeg, x ∈ t.mdarts := fun x hx => h.baSeg_subset_dom hx
  have hI : ∀ z ∈ t.toData.baSeg ++ P, z ∈ t.mdarts := fun z hz => by
    rcases List.mem_append.1 hz with hz | hz
    · exact hba z hz
    · exact (hP z hz).1
  refine mem_rightDarts_iff.2 ⟨hy, Or.inr ⟨?_, ?_⟩⟩
  · rw [edgeId_mem_iff hs hI hy]
    rintro (hm | hm)
    · rcases List.mem_append.1 hm with hm | hm
      · exact h.alp_ne_of_tree hy (h.tree_baSeg y hm) hh
      · exact (hP y hm).2 hh
    · rw [hh] at hm
      rcases List.mem_append.1 hm with hm | hm
      · exact h.alp_ne_of_tree hy (h.tree_baSeg y hm) hh
      · exact (hP y hm).2 hh
  · rw [faceId_mem_floodFaces_iff hs h hI hy]
    obtain ⟨k, hk⟩ := fc_restSeg_aux h (half_mem_restSeg h hy hh)
    refine FReach.seed ?_
    rw [Set.mem_singleton_iff]
    exact ((fc_eq_iff h h.c1_mem hy).2 ⟨k, hk⟩).symm

/-- `DL` is the generic left dart set of the lens packet -/
theorem mem_leftDarts_iff_leftDartSet (hs : WF t) (h : t.toData.IsMullin) {P : List MDart}
    (hP : ∀ x ∈ P, x ∈ t.mdarts) {y : MDart} (hy : y ∈ t.mdarts) :
    y ∈ leftDarts t t.toData.baSeg P ↔ leftDartSet h P y := by
  have hI : ∀ z ∈ t.toData.baSeg ++ P, z ∈ t.mdarts := fun z hz => by
    rcases List.mem_append.1 hz with hz | hz
    · exact h.baSeg_subset_dom hz
    · exact hP z hz
  rw [mem_leftDarts_iff, edgeId_mem_iff hs hI hy, faceId_mem_floodFaces_iff hs h hI hy]
  unfold leftDartSet
  constructor
  · rintro ⟨-, (h1 | h1) | h1⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  · rintro (h1 | h1 | h1)
    · exact ⟨hy, Or.inl (Or.inl h1)⟩
    · exact ⟨hy, Or.inl (Or.inr h1)⟩
    · exact ⟨hy, Or.inr h1⟩

/-- `DR` is the generic right dart set of the lens packet -/
theorem mem_rightDarts_iff_rightDartSet (hs : WF t) (h : t.toData.IsMullin) {P : List MDart}
    (hP : ∀ x ∈ P, x ∈ t.mdarts) {y : MDart} (hy : y ∈ t.mdarts) :
    y ∈ rightDarts t t.toData.baSeg P ↔ rightDartSet h P y := by
  have hI : ∀ z ∈ t.toData.baSeg ++ P, z ∈ t.mdarts := fun z hz => by
    rcases List.mem_append.1 hz with hz | hz
    · exact h.baSeg_subset_dom hz
    · exact hP z hz
  rw [mem_rightDarts_iff, edgeId_mem_iff hs hP hy, edgeId_mem_iff hs hI hy,
    faceId_mem_floodFaces_iff hs h hI hy]
  unfold rightDartSet
  constructor
  · rintro ⟨-, h1 | h1⟩
    · rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  · rintro (h1 | h1 | h1)
    · exact ⟨hy, Or.inl (Or.inl h1)⟩
    · exact ⟨hy, Or.inl (Or.inr h1)⟩
    · exact ⟨hy, Or.inr h1⟩

end Generic

/-! ### The Mullin map of a walk -/

section OfWalk

/-- the boundary arc `ba` of the frozen cut, as the list of darts of the left stack -/
abbrev baDarts (w : List Step) : List MDart :=
  (MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl

theorem baDarts_eq (w : List Step) : baDarts w = (MullinTriangulation.ofWalk w).toData.baSeg :=
  (ofWalk_baSeg w).symm

theorem endM_mem (w : List Step) (hw : w ≠ []) :
    (MullinTriangulation.ofWalk w).endM ∈ (MullinTriangulation.ofWalk w).mdarts :=
  (ofWalk_isMullin w hw).c2_mem

/-- (T2, design form) `DL ∪ DR` is every dart -/
theorem darts_cover (w : List Step) (P : List MDart) (_hP : leftmostGeodesic w = some P) :
    ∀ y ∈ (MullinTriangulation.ofWalk w).mdarts,
      y ∈ leftDarts (MullinTriangulation.ofWalk w)
          ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P ∨
        y ∈ rightDarts (MullinTriangulation.ofWalk w)
          ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P :=
  darts_cover_gen _ _

/-- (T2, design form) `DL ∩ DR` is the darts of the edges of `P` -/
theorem darts_inter (w : List Step) (P : List MDart) (_hP : leftmostGeodesic w = some P) :
    ∀ y ∈ (MullinTriangulation.ofWalk w).mdarts,
      (y ∈ leftDarts (MullinTriangulation.ofWalk w)
            ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P ∧
          y ∈ rightDarts (MullinTriangulation.ofWalk w)
            ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P) ↔
        (MullinTriangulation.ofWalk w).edgeId y ∈ P.map (MullinTriangulation.ofWalk w).edgeId :=
  darts_inter_gen _ _

/-- (T2) `DL` is closed under `α̂` -/
theorem leftDarts_alp_closed (w : List Step) (hw : w ≠ []) (P : List MDart) {y : MDart}
    (hy : y ∈ leftDarts (MullinTriangulation.ofWalk w)
      ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P) :
    (MullinTriangulation.ofWalk w).alp y ∈ leftDarts (MullinTriangulation.ofWalk w)
      ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P :=
  leftDarts_alp (ofWalk_wf w) (endM_mem w hw) hy

/-- (T2) `DR` is closed under `α̂` -/
theorem rightDarts_alp_closed (w : List Step) (hw : w ≠ []) (P : List MDart) {y : MDart}
    (hy : y ∈ rightDarts (MullinTriangulation.ofWalk w)
      ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P) :
    (MullinTriangulation.ofWalk w).alp y ∈ rightDarts (MullinTriangulation.ofWalk w)
      ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P :=
  rightDarts_alp (ofWalk_wf w) (endM_mem w hw) hy

/-- (T2) the half edges lie in `DR`, for a list `P` of full edges of `M̄` -/
theorem half_mem_rightDarts_ofWalk (w : List Step) (hw : w ≠ []) (P : List MDart)
    (hP : ∀ x ∈ P, x ∈ (MullinTriangulation.ofWalk w).mdarts ∧
      (MullinTriangulation.ofWalk w).alp x ≠ x) {y : MDart}
    (hy : y ∈ (MullinTriangulation.ofWalk w).mdarts) (hh : (MullinTriangulation.ofWalk w).alp y = y) :
    y ∈ rightDarts (MullinTriangulation.ofWalk w)
      ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P := by
  have := half_mem_rightDarts (ofWalk_wf w) (ofWalk_isMullin w hw) hP hy hh
  rwa [ofWalk_baSeg] at this

/-- (T2) `DR` excludes the darts of `ba ∖ P` (the hypothesis `hbaS` of `restrict_orient_right`) -/
theorem rightDarts_ba_subset_ofWalk (w : List Step) (P : List MDart)
    (hba : ∀ x ∈ (MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl,
      x ∈ (MullinTriangulation.ofWalk w).mdarts)
    (hP : ∀ x ∈ P, x ∈ (MullinTriangulation.ofWalk w).mdarts) :
    ∀ x ∈ rightDarts (MullinTriangulation.ofWalk w)
        ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P,
      (x ∈ (MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl ∨
        (MullinTriangulation.ofWalk w).alp x ∈ (MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) →
      x ∈ P ∨ (MullinTriangulation.ofWalk w).alp x ∈ P :=
  rightDarts_ba_subset (ofWalk_wf w) hba hP

end OfWalk

/-! ### (B1) the bridge `geodesicCutMaps_eq` -/

theorem restrict_toData_eq (t : MullinTriangulation) (S : List MDart) (tr : MDart → Bool)
    (c1 c : MDart) (v : ℕ) :
    restrict t.toData S tr c1 (sigOn t.toData S c) v =
      { dom := S, alp := t.alp, sig := t.sigOn S, sigInv := t.sigInvOn S, tree := tr, c1 := c1,
        c2 := t.sigOn S c, vidx := v, ebar := none } := by
  unfold restrict
  have h1 : sigOn t.toData S = t.sigOn S := funext fun z => sigOn_toData t S z
  have h2 : sigInvOn t.toData S = t.sigInvOn S := funext fun z => sigInvOn_toData t S z
  simp only [h1, h2]
  rfl

/-- (B1) the frozen cut maps of a nonempty geodesic are the generic restrictions of the Mullin map
to `DL`, `DR` with the marks of Definition 2.15.  (The design's proof by `rfl` fails because the
frozen `firstIn` uses the `BEq` of `Sum` and the generic `firstOn` the `BEq` of `DecidableEq`;
`sigOn_toData`, `sigInvOn_toData` bridge the two.) -/
theorem geodesicCutMaps_eq (w : List Step) (P : List MDart) (hP : leftmostGeodesic w = some P)
    {b1 bl p1 pl : MDart}
    (hb1 : ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl : List MDart).head? = some b1)
    (hbl : ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl : List MDart).getLast? = some bl)
    (hp1 : P.head? = some p1) (hpl : P.getLast? = some pl) :
    geodesicCutMaps w =
      (.proper (restrict (MullinTriangulation.ofWalk w).toData
          (leftDarts (MullinTriangulation.ofWalk w)
            ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P)
          (MullinTriangulation.ofWalk w).inT b1
          (sigOn (MullinTriangulation.ofWalk w).toData
            (leftDarts (MullinTriangulation.ofWalk w)
              ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P)
            ((MullinTriangulation.ofWalk w).alp bl)) (MullinTriangulation.ofWalk w).lst.length),
       .proper (restrict (MullinTriangulation.ofWalk w).toData
          (rightDarts (MullinTriangulation.ofWalk w)
            ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P)
          (fun y => (MullinTriangulation.ofWalk w).inT y ||
            (P.map (MullinTriangulation.ofWalk w).edgeId).contains
              ((MullinTriangulation.ofWalk w).edgeId y)) p1
          (sigOn (MullinTriangulation.ofWalk w).toData
            (rightDarts (MullinTriangulation.ofWalk w)
              ((MullinTriangulation.ofWalk w).lst.reverse.map Sum.inl) P)
            ((MullinTriangulation.ofWalk w).alp pl)) P.length)) := by
  unfold geodesicCutMaps
  rw [hP]
  simp only [hb1, hbl, hp1, hpl]
  simp only [restrict_toData_eq, leftDarts, rightDarts, List.length_map, List.length_reverse]

end DirectedUST.Internal
