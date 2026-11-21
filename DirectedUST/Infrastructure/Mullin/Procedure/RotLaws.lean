module

public import DirectedUST.Infrastructure.Mullin.Procedure.SurgeryStep
public import DirectedUST.Infrastructure.Mullin.Procedure.SurgeryDict
public import DirectedUST.Infrastructure.Mullin.Generic.Orbit
public import DirectedUST.Infrastructure.Mullin.Procedure.Redirect
public import DirectedUST.Frozen.MullinMap.MData_IsMullin

/-!
# The rotation laws of the Mullin map of a well-formed triangulation (packet PR3)

For a well-formed triangulation `s` with at least two edges: `phi` is injective on the darts of
`t`; the probing source of every dart of `M̄` is a probe stop with value that dart; hence `sig` is
an injective self-map of `mdarts` (`sig_injOn`), and `alp` is a self-inverse self-map of `mdarts`.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {s : MullinTriangulation}

theorem WF.tri_darts_nodup (hs : WF s) {t : TTri} (ht : t ∈ s.tris) : t.darts.Nodup := by
  have h := hs.tri_nodup
  rw [List.nodup_flatMap] at h
  exact h.1 t ht

theorem mod_succ_inj {l i i' : ℕ} (hi : i < l) (hi' : i' < l)
    (h : (i + 1) % l = (i' + 1) % l) : i = i' := by
  rcases Nat.lt_or_ge (i + 1) l with h1 | h1 <;> rcases Nat.lt_or_ge (i' + 1) l with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · have : i' + 1 = l := by omega
    rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at h; omega
  · have : i + 1 = l := by omega
    rw [Nat.mod_eq_of_lt h2, this, Nat.mod_self] at h; omega
  · omega

theorem WF.phi_inj (hs : WF s) {d d' : ℕ} (hd : d < 2 * s.edges.length)
    (hd' : d' < 2 * s.edges.length) (h : s.phi d = s.phi d') : d = d' := by
  have hmixed : ∀ {x y : ℕ} {t : TTri}, x < 2 * s.edges.length → y < 2 * s.edges.length →
      s.triOf x = none → s.triOf y = some t → s.phi x = s.phi y → False := by
    intro x y t hx hy htx hty hxy
    have hb := (hs.triOf_eq_none_iff hx).1 htx
    have h1 := hs.phi_mem_tri hty
    have h2 := hs.phi_mem_bdry hb
    rw [hxy] at h2
    have := (hs.bdry_iff (s.phi y) (hs.phi_spec hy).1).1 h2
    exact this (List.mem_flatMap.2 ⟨t, (triOf_mem hty).1, h1⟩)
  cases ht : s.triOf d with
  | none =>
    cases ht' : s.triOf d' with
    | some t' => exact (hmixed hd hd' ht ht' h).elim
    | none =>
      have hb := (hs.triOf_eq_none_iff hd).1 ht
      have hb' := (hs.triOf_eq_none_iff hd').1 ht'
      rw [hs.phi_of_bdry hd hb, hs.phi_of_bdry hd' hb'] at h
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
      obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.1 hb'
      rw [cycNext_getElem hs.bdry_nodup hi, cycNext_getElem hs.bdry_nodup hi'] at h
      have := (List.Nodup.getElem_inj_iff hs.bdry_nodup).1 h
      have := mod_succ_inj hi hi' this
      subst this; rfl
  | some t =>
    cases ht' : s.triOf d' with
    | none => exact (hmixed hd' hd ht' ht h.symm).elim
    | some t' =>
      obtain ⟨hm, hdt⟩ := triOf_mem ht
      obtain ⟨hm', hdt'⟩ := triOf_mem ht'
      have h1 := hs.phi_mem_tri ht
      have h2 := hs.phi_mem_tri ht'
      rw [h] at h1
      have htt := hs.tri_unique hm hm' h1 h2
      subst htt
      have hnd := hs.tri_darts_nodup hm
      simp only [TTri.darts, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        not_or, List.nodup_nil, and_true, List.mem_singleton] at hnd
      rw [hs.phi_of_tri ht, hs.phi_of_tri ht'] at h
      simp only [TTri.darts, List.mem_cons, List.not_mem_nil, or_false] at hdt hdt'
      obtain ⟨⟨n12, n13⟩, n23⟩ := hnd
      simp only [beq_iff_eq] at h
      rcases hdt with rfl | rfl | rfl <;> rcases hdt' with rfl | rfl | rfl <;>
        simp_all [eq_comm]

theorem WF.rotCW_inj (hs : WF s) {e e' : ℕ} (he : e < 2 * s.edges.length)
    (he' : e' < 2 * s.edges.length) (h : s.rotCW e = s.rotCW e') : e = e' := by
  have := hs.phi_inj (dartRev_lt he) (dartRev_lt he') h
  have h2 := congrArg dartRev this
  rwa [dartRev_dartRev, dartRev_dartRev] at h2

theorem WF.rotCW_iter_spec (hs : WF s) {e : ℕ} (he : e < 2 * s.edges.length) (k : ℕ) :
    s.rotCW^[k] e < 2 * s.edges.length ∧ s.dtail (s.rotCW^[k] e) = s.dtail e := by
  induction k with
  | zero => exact ⟨he, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := hs.rotCW_spec ih.1
    exact ⟨h1, h2.trans ih.2⟩

theorem WF.rotCW_iter_inj (hs : WF s) (k : ℕ) {e e' : ℕ} (he : e < 2 * s.edges.length)
    (he' : e' < 2 * s.edges.length) (h : s.rotCW^[k] e = s.rotCW^[k] e') : e = e' := by
  induction k generalizing e e' with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    exact hs.rotCW_inj he he' (ih (hs.rotCW_spec he).1 (hs.rotCW_spec he').1 h)

/-! ### The stop of a probe chain -/

theorem WF.nextFrom_stop_iter (hs : WF s) (hE : 2 ≤ s.edges.length) {e : ℕ}
    (he : e < 2 * s.edges.length) (hred : s.vred[s.dtail e]! = true) :
    ∃ i X, 1 ≤ i ∧ i ≤ 3 ∧ (∀ k, 1 ≤ k → k < i → s.nfStop (s.rotCW^[k] e) = none) ∧
      s.nfStop (s.rotCW^[i] e) = some X ∧ s.nextFrom e = X := by
  rcases hs.nextFrom_stop hE he hred with ⟨r, h1, h⟩ | ⟨h1, r, h2, h⟩ | ⟨h1, h2, r, h3, h⟩
  · exact ⟨1, r, le_rfl, by omega, fun k hk hk' => by omega, by simpa using h1, h⟩
  · refine ⟨2, r, by omega, by omega, fun k hk hk' => ?_, by simpa using h2, h⟩
    have : k = 1 := by omega
    subst this; simpa using h1
  · refine ⟨3, r, by omega, le_rfl, fun k hk hk' => ?_, by simpa using h3, h⟩
    interval_cases k
    · simpa using h1
    · simpa using h2

theorem nfStop_some_cases (hs : WF s) {r : ℕ} {X : MDart} (h : s.nfStop r = some X) :
    (X = Sum.inl r ∧ s.isRY r = true) ∨
      (∃ t ∈ s.tris, s.triOf r = some t ∧ s.isBlueTri t = true ∧ X = Sum.inr t.birth) := by
  unfold MullinTriangulation.nfStop at h
  cases ht : s.triOf r with
  | none =>
    rw [ht] at h
    by_cases hry : s.isRY r = true
    · simp [hry] at h; exact Or.inl ⟨h.symm, hry⟩
    · simp [hry] at h
  | some t =>
    rw [ht] at h
    by_cases hb : s.isBlueTri t = true
    · simp [hb] at h
      exact Or.inr ⟨t, (triOf_mem ht).1, rfl, hb, h.symm⟩
    · by_cases hry : s.isRY r = true
      · simp [hb, hry] at h; exact Or.inl ⟨h.symm, hry⟩
      · simp [hb, hry] at h

theorem WF.stop_unique (hs : WF s) {r r' : ℕ} {X : MDart} (hr : s.vred[s.dtail r]! = true)
    (hr' : s.vred[s.dtail r']! = true) (h : s.nfStop r = some X) (h' : s.nfStop r' = some X) :
    r = r' := by
  rcases nfStop_some_cases hs h with ⟨rfl, -⟩ | ⟨t, ht, htr, hb, rfl⟩ <;>
    rcases nfStop_some_cases hs h' with ⟨e1, -⟩ | ⟨t', ht', htr', hb', e2⟩
  · exact Sum.inl.inj e1
  · exact absurd e2 (by simp)
  · exact absurd e1 (by simp)
  · have hbirth : t.birth = t'.birth := Sum.inr.inj e2
    have h1 := (hs.tri_birth_mem ht).2.2
    have h2 := (hs.tri_birth_mem ht').2.2
    have htt : t = t' := by rw [← h1, ← h2, hbirth]
    subst htt
    have hspec := hs.blue_tri_spec ht hb
    have e1 := hspec.2.2.2.2.2.2 r (triOf_mem htr).2 hr
    have e2' := hspec.2.2.2.2.2.2 r' (triOf_mem htr').2 hr'
    rw [hspec.2.2.2.2.1 r (triOf_mem htr).2 e1, hspec.2.2.2.2.1 r' (triOf_mem htr').2 e2']

/-- The probing source of a dart of `M̄` is a stop with value that dart. -/
theorem WF.src_stop (hs : WF s) {d : MDart} (hd : d ∈ s.mdarts) :
    s.nfStop (srcOf s d) = some d := by
  rcases mem_mdarts_cases hd with ⟨d0, rfl, hlt, hry⟩ | ⟨t, ht, rfl, hb⟩
  · show s.nfStop d0 = some (Sum.inl d0)
    unfold MullinTriangulation.nfStop
    cases htr : s.triOf d0 with
    | none => simp [hry]
    | some t =>
      obtain ⟨htm, hdt⟩ := triOf_mem htr
      have hng : d0 = s.ng t := by
        obtain ⟨-, -, h3⟩ := hs.ng_spec htm
        refine h3 d0 hdt ?_
        have : s.dcol d0 = .red ∨ s.dcol d0 = .yellow := by simpa [MullinTriangulation.isRY] using hry
        rcases this with h | h <;> rw [h] <;> decide
      have hnb : s.isBlueTri t = false := by
        unfold MullinTriangulation.isBlueTri; rw [← hng]; simp [hry]
      simp [hnb, hry]
  · obtain ⟨-, -, h3⟩ := hs.tri_birth_mem ht
    have hspec := hs.blue_tri_spec ht hb
    have heq : srcOf s (Sum.inr t.birth) = s.outD t := by simp [srcOf, h3]
    rw [heq]
    have htr := hs.triOf_eq_some ht hspec.2.1
    unfold MullinTriangulation.nfStop
    rw [htr]; simp [hb]

theorem inl_mem_mdarts {d : ℕ} (hlt : d < 2 * s.edges.length) (hry : s.isRY d = true) :
    Sum.inl d ∈ s.mdarts := by
  unfold MullinTriangulation.mdarts
  rw [List.mem_append]; left
  exact List.mem_map.2 ⟨d, List.mem_filter.2 ⟨List.mem_range.2 hlt, hry⟩, rfl⟩

theorem inr_mem_mdarts {t : TTri} (ht : t ∈ s.tris) (hb : s.isBlueTri t = true) :
    Sum.inr t.birth ∈ s.mdarts := by
  unfold MullinTriangulation.mdarts
  rw [List.mem_append]; right
  exact List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, hb⟩, rfl⟩

theorem WF.sig_mem (hs : WF s) (hE : 2 ≤ s.edges.length) {d : MDart} (hd : d ∈ s.mdarts) :
    s.toData.sig d ∈ s.mdarts := by
  obtain ⟨hlt, hred⟩ := hs.srcOf_spec hd
  show s.sig d ∈ s.mdarts
  rw [sig_eq_nextFrom_src]
  rcases hs.nextFrom_cases hE hlt hred with ⟨d', h, hl, hry, -⟩ | ⟨t, ht, h, hb, -⟩
  · rw [h]; exact inl_mem_mdarts hl hry
  · rw [h]; exact inr_mem_mdarts ht hb

theorem WF.sig_injOn (hs : WF s) (hE : 2 ≤ s.edges.length) {d d' : MDart} (hd : d ∈ s.mdarts)
    (hd' : d' ∈ s.mdarts) (h : s.sig d = s.sig d') : d = d' := by
  obtain ⟨hlt, hred⟩ := hs.srcOf_spec hd
  obtain ⟨hlt', hred'⟩ := hs.srcOf_spec hd'
  rw [sig_eq_nextFrom_src, sig_eq_nextFrom_src] at h
  obtain ⟨i, X, hi1, hi3, hk, hs1, hX⟩ := hs.nextFrom_stop_iter hE hlt hred
  obtain ⟨i', X', hi1', hi3', hk', hs1', hX'⟩ := hs.nextFrom_stop_iter hE hlt' hred'
  have hXX : X = X' := by rw [← hX, ← hX']; exact h
  subst hXX
  have hr := (hs.rotCW_iter_spec hlt i)
  have hr' := (hs.rotCW_iter_spec hlt' i')
  have hreq : s.rotCW^[i] (srcOf s d) = s.rotCW^[i'] (srcOf s d') :=
    hs.stop_unique (by rw [hr.2]; exact hred) (by rw [hr'.2]; exact hred') hs1 hs1'
  have f1 := hs.src_stop hd
  have f2 := hs.src_stop hd'
  rcases lt_trichotomy i i' with hlt3 | heq | hgt
  · -- i < i' : srcOf d = rot^(i'-i) (srcOf d')
    exfalso
    have : s.rotCW^[i'] (srcOf s d') = s.rotCW^[i] (s.rotCW^[i' - i] (srcOf s d')) := by
      rw [← Function.iterate_add_apply]; congr 1; omega
    rw [this] at hreq
    have := hs.rotCW_iter_inj i hlt (hs.rotCW_iter_spec hlt' _).1 hreq
    have hn := hk' (i' - i) (by omega) (by omega)
    rw [← this, f1] at hn
    simp at hn
  · subst heq
    have := hs.rotCW_iter_inj i hlt hlt' hreq
    rw [this] at f1
    have := f1.symm.trans f2
    exact Option.some.inj this
  · exfalso
    have : s.rotCW^[i] (srcOf s d) = s.rotCW^[i'] (s.rotCW^[i - i'] (srcOf s d)) := by
      rw [← Function.iterate_add_apply]; congr 1; omega
    rw [this] at hreq
    have := hs.rotCW_iter_inj i' (hs.rotCW_iter_spec hlt _).1 hlt' hreq
    have hn := hk (i - i') (by omega) (by omega)
    rw [this, f2] at hn
    simp at hn

/-! ### The darts of `M̄` and the edge involution -/

theorem WF.mdarts_nodup (hs : WF s) : s.mdarts.Nodup := by
  unfold MullinTriangulation.mdarts
  rw [List.nodup_append]
  refine ⟨(List.nodup_range.filter _).map Sum.inl_injective, ?_, ?_⟩
  · have h1 : (s.tris.map TTri.birth).Nodup := by rw [hs.tris_birth]; exact List.nodup_range'
    have h2 : ((s.tris.filter fun t => s.isBlueTri t).map TTri.birth).Nodup :=
      h1.sublist ((List.filter_sublist).map _)
    have := h2.map (f := (Sum.inr : ℕ → MDart)) Sum.inr_injective
    simpa [Function.comp_def] using this
  · intro a ha b hb hab
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hb
    exact absurd hab (by simp)

theorem isRY_dartRev (s : MullinTriangulation) (d : ℕ) : s.isRY (dartRev d) = s.isRY d := by
  simp [MullinTriangulation.isRY, dcol_dartRev]

theorem alp_inr (hs : WF s) {t : TTri} (ht : t ∈ s.tris) :
    s.alp (Sum.inr t.birth) = match s.triOf (dartRev (s.ng t)) with
      | some t' => Sum.inr t'.birth
      | none => Sum.inr t.birth := by
  show (match s.triOf (dartRev (s.ng (s.tri t.birth))) with
      | some t' => Sum.inr t'.birth
      | none => Sum.inr t.birth) = _
  rw [(hs.tri_birth_mem ht).2.2]

theorem WF.partner (hs : WF s) {t t' : TTri} (ht : t ∈ s.tris)
    (h : s.triOf (dartRev (s.ng t)) = some t') :
    t' ∈ s.tris ∧ s.ng t' = dartRev (s.ng t) ∧ s.isBlueTri t' = s.isBlueTri t := by
  obtain ⟨ht', hd'⟩ := triOf_mem h
  obtain ⟨-, hne, -⟩ := hs.ng_spec ht
  have hng : dartRev (s.ng t) = s.ng t' := by
    refine (hs.ng_spec ht').2.2 _ hd' ?_
    rwa [dcol_dartRev]
  refine ⟨ht', hng.symm, ?_⟩
  unfold MullinTriangulation.isBlueTri
  rw [← hng, isRY_dartRev]

theorem WF.alp_mem (hs : WF s) {d : MDart} (hd : d ∈ s.mdarts) :
    s.alp d ∈ s.mdarts ∧ s.alp (s.alp d) = d := by
  rcases mem_mdarts_cases hd with ⟨d0, rfl, hlt, hry⟩ | ⟨t, ht, rfl, hb⟩
  · refine ⟨?_, ?_⟩
    · show Sum.inl (dartRev d0) ∈ s.mdarts
      exact inl_mem_mdarts (dartRev_lt hlt) (by rw [isRY_dartRev]; exact hry)
    · show Sum.inl (dartRev (dartRev d0)) = _
      rw [dartRev_dartRev]
  · rw [alp_inr hs ht]
    cases hp : s.triOf (dartRev (s.ng t)) with
    | none => exact ⟨hd, by simp only; rw [alp_inr hs ht, hp]⟩
    | some t' =>
      obtain ⟨ht', hng, hb'⟩ := hs.partner ht hp
      refine ⟨inr_mem_mdarts ht' (by rw [hb']; exact hb), ?_⟩
      show s.alp (Sum.inr t'.birth) = _
      rw [alp_inr hs ht', hng, dartRev_dartRev,
        hs.triOf_eq_some ht (hs.ng_spec ht).1]

theorem WF.alp_eq_self_iff (hs : WF s) {t : TTri} (ht : t ∈ s.tris) :
    s.alp (Sum.inr t.birth) = Sum.inr t.birth ↔ s.triOf (dartRev (s.ng t)) = none := by
  rw [alp_inr hs ht]
  cases hp : s.triOf (dartRev (s.ng t)) with
  | none => simp
  | some t' =>
    simp only [Sum.inr.injEq, reduceCtorEq, iff_false]
    intro h
    have hh := (hs.tri_birth_mem ht).2.2
    have hh' := (hs.tri_birth_mem (hs.partner ht hp).1).2.2
    have htt : t' = t := by rw [← hh', h, hh]
    obtain ⟨-, hd⟩ := triOf_mem hp
    rw [htt] at hd
    have := (hs.ng_spec ht).2.2 _ hd (by rw [dcol_dartRev]; exact (hs.ng_spec ht).2.1)
    exact dartRev_ne _ this

/-! ### Permutations -/

theorem WF.permOn_sig (hs : WF s) (hE : 2 ≤ s.edges.length) : PermOn s.toData s.toData.sig :=
  ⟨fun _ hd => hs.sig_mem hE hd, fun _ hd _ he h => hs.sig_injOn hE hd he h⟩

theorem WF.permOn_alp (hs : WF s) : PermOn s.toData s.toData.alp :=
  ⟨fun _ hd => (hs.alp_mem hd).1, fun d hd e he h => by
    rw [← (hs.alp_mem hd).2, ← (hs.alp_mem he).2]
    exact congrArg s.alp h⟩

theorem WF.sigInv_spec (hs : WF s) (hE : 2 ≤ s.edges.length) {y : MDart} (hy : y ∈ s.mdarts) :
    s.sigInv y ∈ s.mdarts ∧ s.sig (s.sigInv y) = y := by
  obtain ⟨x, hx, hxy⟩ := (hs.permOn_sig hE).surj' (m := s.toData) hy
  have hsome : (s.mdarts.find? fun x => s.sig x == y).isSome = true := by
    rw [List.find?_isSome]; exact ⟨x, hx, by simpa using (show s.sig x = y from hxy)⟩
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hsome
  have hsi : s.sigInv y = z := by unfold MullinTriangulation.sigInv; rw [hz]; rfl
  rw [hsi]
  exact ⟨List.mem_of_find?_eq_some hz, by simpa using List.find?_some hz⟩

theorem WF.sigInv_sig (hs : WF s) (hE : 2 ≤ s.edges.length) {d : MDart} (hd : d ∈ s.mdarts) :
    s.sigInv (s.sig d) = d := by
  obtain ⟨h1, h2⟩ := hs.sigInv_spec hE (hs.sig_mem hE hd)
  exact hs.sig_injOn hE h1 hd h2

/-- Conjuncts 1 and 2 of `MData.IsMullin` for the Mullin map of a well-formed triangulation. -/
theorem WF.toData_laws (hs : WF s) (hE : 2 ≤ s.edges.length) :
    s.toData.dom.Nodup ∧
    (∀ d ∈ s.toData.dom, s.toData.alp d ∈ s.toData.dom ∧ s.toData.sig d ∈ s.toData.dom ∧
      s.toData.sigInv d ∈ s.toData.dom ∧
      s.toData.alp (s.toData.alp d) = d ∧ s.toData.sig (s.toData.sigInv d) = d ∧
      s.toData.sigInv (s.toData.sig d) = d) := by
  refine ⟨hs.mdarts_nodup, fun d hd => ?_⟩
  exact ⟨(hs.alp_mem hd).1, hs.sig_mem hE hd, (hs.sigInv_spec hE hd).1, (hs.alp_mem hd).2,
    (hs.sigInv_spec hE hd).2, hs.sigInv_sig hE hd⟩

theorem WF.rst_triOf (hs : WF s) {q : ℕ} (hq : q ∈ s.rst) : ∃ t, s.triOf (dartRev q) = some t := by
  cases h : s.triOf (dartRev q) with
  | some t => exact ⟨t, rfl⟩
  | none =>
    exfalso
    have hb := (hs.triOf_eq_none_iff (dartRev_lt (hs.rst_lt q hq))).1 h
    have hq' : q ∈ s.bdry := by simp [MullinTriangulation.bdry, hq]
    refine hs.bdry_no_rev hq' hb ?_
    rw [hs.bdry_length]
    have := List.length_pos_of_mem hq
    omega


end DirectedUST.Mullin
