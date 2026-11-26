module

public import DirectedUST.Infrastructure.Mullin.Generic.Transport
public import DirectedUST.Infrastructure.Mullin.Geodesic.Lens
public import DirectedUST.Infrastructure.Mullin.Geodesic.LensR
public import DirectedUST.Infrastructure.Mullin.Geodesic.Restrict

/-!
# Transport of the geodesic cut data along a `Transport` (packet LG18c, part 1)

For `T : Transport f m m'` between intrinsic Mullin data (`h : m.IsMullin`, `h' : m'.IsMullin`) and a
dart list `P ⊆ m.dom`:

* `fc_map_iff`, `vt_map_iff`: `f` respects faces and vertices (on `dom`);
* `bd_map`, `qd_map`: `ba` and indexed darts of `P.map f` are the images;
* `rFaces_map_iff`: `fc h' (f x) ∈ RFaces h' (I.map f) ↔ fc h x ∈ RFaces h I` for `I ⊆ dom`;
* `leftDartSet_map_iff`, `rightDartSet_map_iff`: `leftDartSet h' (P.map f) (f x) ↔ leftDartSet h P x`
  and the same for `rightDartSet`;
* `pSimple_map_iff`: `PSimple` is transported;
* `firstOn_map`, `sigOn_map`: the restricted rotation `σ_S` of `m'` along any dart list `S'` with
  `f x ∈ S' ↔ x ∈ S` is the transport of that of `m` along `S`.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST DirectedUST.Mullin.Lens

namespace Transport

variable {D D' : Type} [DecidableEq D] [DecidableEq D'] {f : D → D'} {m : MData D} {m' : MData D'}
  (T : Transport f m m')
include T

omit [DecidableEq D] [DecidableEq D'] in
theorem mem_map_iff_of_dom {l : List D} (hl : ∀ x ∈ l, x ∈ m.dom) {x : D} (hx : x ∈ m.dom) :
    f x ∈ l.map f ↔ x ∈ l := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := List.mem_map.1 h
    rwa [← T.injOn (hl y hy) hx hyx]
  · exact fun h => List.mem_map_of_mem h

omit [DecidableEq D] [DecidableEq D'] in
theorem iterate_phi {x : D} (hx : x ∈ m.dom) (k : ℕ) :
    f (m.phi^[k] x) = m'.phi^[k] (f x) :=
  Transport.iterate (f := f) (g := m.phi) (g' := m'.phi) T.phi_mem_dom
    (fun _ hd => T.phi hd) hx k

omit [DecidableEq D] [DecidableEq D'] in
theorem iterate_sig {x : D} (hx : x ∈ m.dom) (k : ℕ) :
    f (m.sig^[k] x) = m'.sig^[k] (f x) :=
  Transport.iterate (f := f) (g := m.sig) (g' := m'.sig)
    (fun _ hd => T.closed.sig_mem hd) (fun _ hd => T.sig _ hd) hx k

theorem fc_map_iff (h : m.IsMullin) (h' : m'.IsMullin) {x y : D} (hx : x ∈ m.dom)
    (hy : y ∈ m.dom) : fc h' (f x) = fc h' (f y) ↔ fc h x = fc h y := by
  rw [fc_eq_iff h' (T.mem' hx) (T.mem' hy), fc_eq_iff h hx hy]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, T.injOn (h.permOn_phi.iterate_mem hx k) hy ?_⟩
    rw [T.iterate_phi hx, hk]
  · rintro ⟨k, rfl⟩
    exact ⟨k, (T.iterate_phi hx k).symm⟩

omit [DecidableEq D] [DecidableEq D'] in
theorem bd_map (j : ℕ) : bd m' j = f (bd m j) := by
  unfold bd
  rw [T.iterate_phi T.c1_mem, T.c1]

omit [DecidableEq D] [DecidableEq D'] in
theorem qd_map (P : List D) (i : ℕ) : qd m' (P.map f) i = f (qd m P i) := by
  unfold qd
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases P[i]? with
  | none => exact T.c1.symm
  | some _ => rfl

omit [DecidableEq D] [DecidableEq D'] in
theorem qd_mem_dom {P : List D} (hP : ∀ x ∈ P, x ∈ m.dom) (i : ℕ) : qd m P i ∈ m.dom := by
  unfold qd
  rw [List.getD_eq_getElem?_getD]
  cases hq : P[i]? with
  | none => exact T.c1_mem
  | some x => exact hP x (List.mem_of_getElem? hq)

/-! ### Faces -/

section Faces

variable (h : m.IsMullin) (h' : m'.IsMullin)
include h h'

theorem rFaces_fwd {I : List D} (hI : ∀ x ∈ I, x ∈ m.dom) {g : Fc h}
    (hg : FReach h I {fc h m.c1} g) :
    ∀ x ∈ m.dom, fc h x = g → FReach h' (I.map f) {fc h' m'.c1} (fc h' (f x)) := by
  induction hg with
  | seed hs =>
    intro x hx hxg
    refine FReach.seed ?_
    rw [Set.mem_singleton_iff] at hs ⊢
    rw [← T.c1, T.fc_map_iff h h' hx T.c1_mem, hxg, hs]
  | @step g0 y _ hy hyg hyI hayI ih =>
    intro x hx hxg
    have h1 := ih y hy hyg
    have h2 := FReach.step (h := h') (f y) h1 (T.mem' hy) rfl
      (fun e => hyI ((T.mem_map_iff_of_dom hI hy).1 e))
      (fun e => by
        rw [← T.alp y hy] at e
        exact hayI ((T.mem_map_iff_of_dom hI (h.alp_mem hy)).1 e))
    rw [← T.alp y hy] at h2
    rwa [(T.fc_map_iff h h' hx (h.alp_mem hy)).2 hxg]

theorem rFaces_bwd {I : List D} {g' : Fc h'}
    (hg : FReach h' (I.map f) {fc h' m'.c1} g') :
    ∀ x ∈ m.dom, fc h' (f x) = g' → FReach h I {fc h m.c1} (fc h x) := by
  induction hg with
  | seed hs =>
    intro x hx hxg
    refine FReach.seed ?_
    rw [Set.mem_singleton_iff] at hs ⊢
    rw [← T.fc_map_iff h h' hx T.c1_mem, T.c1, hxg, hs]
  | @step g0 y' _ hy' hyg hyI hayI ih =>
    intro x hx hxg
    obtain ⟨y, hy, rfl⟩ := T.surj hy'
    have h1 := ih y hy hyg
    have h2 := FReach.step (h := h) y h1 hy rfl
      (fun e => hyI (List.mem_map_of_mem e))
      (fun e => hayI (by rw [← T.alp y hy]; exact List.mem_map_of_mem e))
    rw [← T.alp y hy, T.fc_map_iff h h' hx (h.alp_mem hy)] at hxg
    rwa [hxg]

/-- the region `R̂(I)` is transported -/
theorem rFaces_map_iff {I : List D} (hI : ∀ x ∈ I, x ∈ m.dom) {x : D} (hx : x ∈ m.dom) :
    fc h' (f x) ∈ RFaces h' (I.map f) ↔ fc h x ∈ RFaces h I := by
  unfold RFaces
  constructor
  · intro hr
    exact T.rFaces_bwd h h' hr x hx rfl
  · intro hr
    exact T.rFaces_fwd h h' hI hr x hx rfl

theorem leftDartSet_map_iff {P : List D} (hP : ∀ x ∈ P, x ∈ m.dom) {x : D} (hx : x ∈ m.dom) :
    leftDartSet h' (P.map f) (f x) ↔ leftDartSet h P x := by
  have hI : ∀ y ∈ m.baSeg ++ P, y ∈ m.dom := fun y hy => by
    rcases List.mem_append.1 hy with hy | hy
    · exact T.baSeg_mem_dom hy
    · exact hP y hy
  have e1 : m'.baSeg ++ P.map f = (m.baSeg ++ P).map f := by rw [T.baSeg, List.map_append]
  unfold leftDartSet
  rw [e1, ← T.alp x hx, T.mem_map_iff_of_dom hI hx, T.mem_map_iff_of_dom hI (h.alp_mem hx),
    T.rFaces_map_iff h h' hI hx]

theorem rightDartSet_map_iff {P : List D} (hP : ∀ x ∈ P, x ∈ m.dom) {x : D} (hx : x ∈ m.dom) :
    rightDartSet h' (P.map f) (f x) ↔ rightDartSet h P x := by
  have hI : ∀ y ∈ m.baSeg ++ P, y ∈ m.dom := fun y hy => by
    rcases List.mem_append.1 hy with hy | hy
    · exact T.baSeg_mem_dom hy
    · exact hP y hy
  have e1 : m'.baSeg ++ P.map f = (m.baSeg ++ P).map f := by rw [T.baSeg, List.map_append]
  unfold rightDartSet
  rw [e1, ← T.alp x hx, T.mem_map_iff_of_dom hP hx, T.mem_map_iff_of_dom hP (h.alp_mem hx),
    T.mem_map_iff_of_dom hI hx, T.mem_map_iff_of_dom hI (h.alp_mem hx),
    T.rFaces_map_iff h h' hI hx]

end Faces

/-! ### The restricted rotation -/

section Rot

variable (h : m.IsMullin) (h' : m'.IsMullin)
include h h'

theorem firstOn_map {S : List D} {S' : List D'} (hS : S ⊆ m.dom) (hS' : S' ⊆ m'.dom)
    (hSS : ∀ x ∈ m.dom, f x ∈ S' ↔ x ∈ S) {z : D} (hz : z ∈ m.dom) :
    firstOn m' S' (f z) = (firstOn m S z).map f := by
  have hit : ∀ j, m.sig^[j] z ∈ m.dom := fun j => h.permOn_sig.iterate_mem hz j
  cases hc : firstOn m S z with
  | some y =>
    obtain ⟨hyS, k, hk, hmin⟩ := (firstOn_eq_some_iff h.permOn_sig hz).1 hc
    change firstOn m' S' (f z) = some (f y)
    rw [firstOn_eq_some_iff h'.permOn_sig (T.mem' hz)]
    refine ⟨(hSS y (hS hyS)).2 hyS, k, ?_, fun j hj hjS => ?_⟩
    · rw [← T.iterate_sig hz, hk]
    · rw [← T.iterate_sig hz] at hjS
      exact hmin j hj ((hSS _ (hit j)).1 hjS)
  | none =>
    change firstOn m' S' (f z) = none
    cases hc' : firstOn m' S' (f z) with
    | none => rfl
    | some y' =>
      exfalso
      obtain ⟨hyS', k, hk, hmin⟩ := (firstOn_eq_some_iff h'.permOn_sig (T.mem' hz)).1 hc'
      obtain ⟨y, hy, rfl⟩ := T.surj (hS' hyS')
      have hk' : m.sig^[k] z = y := T.injOn (hit k) hy (by rw [T.iterate_sig hz]; exact hk)
      have : firstOn m S z = some y := by
        rw [firstOn_eq_some_iff h.permOn_sig hz]
        refine ⟨(hSS y hy).1 hyS', k, hk', fun j hj hjS => ?_⟩
        apply hmin j hj
        rw [← T.iterate_sig hz j]
        exact (hSS _ (hit j)).2 hjS
      rw [hc] at this
      cases this

theorem sigOn_map {S : List D} {S' : List D'} (hS : S ⊆ m.dom) (hS' : S' ⊆ m'.dom)
    (hSS : ∀ x ∈ m.dom, f x ∈ S' ↔ x ∈ S) {z : D} (hz : z ∈ m.dom) :
    f (sigOn m S z) = sigOn m' S' (f z) := by
  unfold sigOn
  rw [← T.sig z hz, T.firstOn_map h h' hS hS' hSS (h.sig_mem hz)]
  cases firstOn m S (m.sig z) <;> rfl

end Rot

end Transport

end DirectedUST.Mullin
