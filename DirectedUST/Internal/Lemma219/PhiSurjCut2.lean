module

public import DirectedUST.Internal.Lemma219.PhiInj
public import DirectedUST.Infrastructure.Mullin.Geodesic.CutTransport

/-!
# Transport of geodesic cuts along isomorphisms (packet LG18c, part 2)

For `T : Transport f m m'` between intrinsic Mullin data and a geodesic cut `IsCut h P SL SR`
of `m`:

* `IsCut.map`: `IsCut h' (P.map f) (SL.map f) (SR.map f)`;
* `injCutL_unmarkedIso`: for any `IsCut h' (P.map f) SL' SR'` of `m'` (e.g. the one of
  `real_cut_all`), `f` is an unmarked isomorphism `injCutL m SL ≅ injCutL m' SL'`;
* `injCutR_unmarkedIso`: likewise `injCutR m P SR trR ≅ injCutR m' (P.map f) SR' trR'` for any tree
  indicators with the generic tree requirement.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

section Cut

variable {D D' : Type} [DecidableEq D] [DecidableEq D'] {f : D → D'} {m : MData D} {m' : MData D'}
  {h : m.IsMullin} {h' : m'.IsMullin} {P SL SR : List D}

/-- **Transport of a geodesic cut.** -/
theorem IsCut.map (T : Transport f m m') (hc : IsCut h P SL SR) :
    IsCut h' (P.map f) (SL.map f) (SR.map f) := by
  have hP : ∀ x ∈ P, x ∈ m.dom := fun _ hx => hc.P_sub_dom hx
  have hPm : ∀ x ∈ P.map f, x ∈ m'.dom := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact T.mem' (hP y hy)
  refine ⟨(T.isPath12_map_iff hP).2 hc.path, by simpa using hc.ne,
    (T.pSimple_map_iff h h' hP).2 hc.simple,
    hc.ndL.map_on fun x hx y hy hxy => T.injOn (hc.subL hx) (hc.subL hy) hxy,
    hc.ndR.map_on fun x hx y hy hxy => T.injOn (hc.subR hx) (hc.subR hy) hxy, ?_, ?_⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
      obtain ⟨hxd, hxl⟩ := (hc.memL x).1 hx
      exact ⟨T.mem' hxd, (T.leftDartSet_map_iff h h' hP hxd).2 hxl⟩
    · rintro ⟨hzd, hzl⟩
      obtain ⟨x, hxd, rfl⟩ := T.surj hzd
      exact List.mem_map_of_mem ((hc.memL x).2
        ⟨hxd, (T.leftDartSet_map_iff h h' hP hxd).1 hzl⟩)
  · intro z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
      obtain ⟨hxd, hxl⟩ := (hc.memR x).1 hx
      exact ⟨T.mem' hxd, (T.rightDartSet_map_iff h h' hP hxd).2 hxl⟩
    · rintro ⟨hzd, hzl⟩
      obtain ⟨x, hxd, rfl⟩ := T.surj hzd
      exact List.mem_map_of_mem ((hc.memR x).2
        ⟨hxd, (T.rightDartSet_map_iff h h' hP hxd).1 hzl⟩)

variable {SL' SR' : List D'}

/-- `f` maps the left set bijectively onto the left set of the image cut -/
theorem IsCut.bijOnL (T : Transport f m m') (hc : IsCut h P SL SR)
    (hc' : IsCut h' (P.map f) SL' SR') : Set.BijOn f {d | d ∈ SL} {d | d ∈ SL'} := by
  have hP : ∀ x ∈ P, x ∈ m.dom := fun _ hx => hc.P_sub_dom hx
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => T.injOn (hc.subL hx) (hc.subL hy) hxy,
    fun y hy => ?_⟩
  · obtain ⟨hxd, hxl⟩ := (hc.memL x).1 hx
    exact (hc'.memL _).2 ⟨T.mem' hxd, (T.leftDartSet_map_iff h h' hP hxd).2 hxl⟩
  · obtain ⟨hyd, hyl⟩ := (hc'.memL y).1 hy
    obtain ⟨x, hxd, rfl⟩ := T.surj hyd
    exact ⟨x, (hc.memL x).2 ⟨hxd, (T.leftDartSet_map_iff h h' hP hxd).1 hyl⟩, rfl⟩

theorem IsCut.bijOnR (T : Transport f m m') (hc : IsCut h P SL SR)
    (hc' : IsCut h' (P.map f) SL' SR') : Set.BijOn f {d | d ∈ SR} {d | d ∈ SR'} := by
  have hP : ∀ x ∈ P, x ∈ m.dom := fun _ hx => hc.P_sub_dom hx
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => T.injOn (hc.subR hx) (hc.subR hy) hxy,
    fun y hy => ?_⟩
  · obtain ⟨hxd, hxl⟩ := (hc.memR x).1 hx
    exact (hc'.memR _).2 ⟨T.mem' hxd, (T.rightDartSet_map_iff h h' hP hxd).2 hxl⟩
  · obtain ⟨hyd, hyl⟩ := (hc'.memR y).1 hy
    obtain ⟨x, hxd, rfl⟩ := T.surj hyd
    exact ⟨x, (hc.memR x).2 ⟨hxd, (T.rightDartSet_map_iff h h' hP hxd).1 hyl⟩, rfl⟩

/-- **Cut maps along isomorphic cuts (left).** -/
theorem injCutL_unmarkedIso (T : Transport f m m') (hc : IsCut h P SL SR)
    (hc' : IsCut h' (P.map f) SL' SR') :
    MData.IsUnmarkedIso f (injCutL m SL) (injCutL m' SL') := by
  have hB := hc.bijOnL T hc'
  have hSS : ∀ x ∈ m.dom, f x ∈ SL' ↔ x ∈ SL := by
    intro x hx
    constructor
    · intro hfx
      obtain ⟨y, hy, hyx⟩ := hB.surjOn hfx
      rwa [← T.injOn (hc.subL hy) hx hyx]
    · exact fun hx' => hB.mapsTo hx'
  have hbd : (bd m (m.baSeg.length - 1)) ∈ m.dom := bd_mem_dom h _
  refine ⟨hB, fun d hd => ⟨T.alp d (hc.subL hd), ?_, ?_⟩, ?_, ?_⟩
  · exact T.sigOn_map h h' hc.subL hc'.subL hSS (hc.subL hd)
  · exact T.tree d (hc.subL hd)
  · exact T.c1
  · change f (sigOn m SL (m.alp (bd m (m.baSeg.length - 1)))) =
      sigOn m' SL' (m'.alp (bd m' (m'.baSeg.length - 1)))
    rw [T.sigOn_map h h' hc.subL hc'.subL hSS (h.alp_mem hbd), T.alp _ hbd, T.length_baSeg,
      T.bd_map]

/-- **Cut maps along isomorphic cuts (right).** -/
theorem injCutR_unmarkedIso (T : Transport f m m') (hc : IsCut h P SL SR)
    (hc' : IsCut h' (P.map f) SL' SR') {trR : D → Bool} {trR' : D' → Bool}
    (htr : ∀ d ∈ SR, trR d = true ↔ (m.tree d = true ∨ d ∈ P ∨ m.alp d ∈ P))
    (htr' : ∀ d ∈ SR', trR' d = true ↔ (m'.tree d = true ∨ d ∈ P.map f ∨ m'.alp d ∈ P.map f)) :
    MData.IsUnmarkedIso f (injCutR m P SR trR) (injCutR m' (P.map f) SR' trR') := by
  have hB := hc.bijOnR T hc'
  have hP : ∀ x ∈ P, x ∈ m.dom := fun _ hx => hc.P_sub_dom hx
  have hSS : ∀ x ∈ m.dom, f x ∈ SR' ↔ x ∈ SR := by
    intro x hx
    constructor
    · intro hfx
      obtain ⟨y, hy, hyx⟩ := hB.surjOn hfx
      rwa [← T.injOn (hc.subR hy) hx hyx]
    · exact fun hx' => hB.mapsTo hx'
  have hq : qd m P (P.length - 1) ∈ m.dom := T.qd_mem_dom hP _
  refine ⟨hB, fun d hd => ⟨T.alp d (hc.subR hd), ?_, ?_⟩, ?_, ?_⟩
  · exact T.sigOn_map h h' hc.subR hc'.subR hSS (hc.subR hd)
  · have hdd := hc.subR hd
    have hfd : f d ∈ SR' := hB.mapsTo hd
    apply Bool.eq_iff_iff.2
    change trR' (f d) = true ↔ trR d = true
    rw [htr' _ hfd, htr d hd, T.tree d hdd, ← T.alp d hdd, T.mem_map_iff_of_dom hP hdd,
      T.mem_map_iff_of_dom hP (h.alp_mem hdd)]
  · exact (T.qd_map P 0).symm
  · change f (sigOn m SR (m.alp (qd m P (P.length - 1)))) =
      sigOn m' SR' (m'.alp (qd m' (P.map f) ((P.map f).length - 1)))
    rw [T.sigOn_map h h' hc.subR hc'.subR hSS (h.alp_mem hq), T.alp _ hq, List.length_map,
      T.qd_map]

end Cut

end DirectedUST.Internal
