module

public import DirectedUST.Infrastructure.Mullin.Orientation.Window
public import DirectedUST.Infrastructure.Mullin.Orientation.Endpoints
public import DirectedUST.Infrastructure.Mullin.Infinite.Prefix
public import DirectedUST.Internal.Prop71.Level
public import DirectedUST.Internal.Prop71.Vertex
public import DirectedUST.Frozen.MullinMap.InstQuiverMullinVertex

/-!
# The time model of the finite stage maps: window transfer of directed distances (packet TM)

The darts of the directed Mullin map of a walk `xs` are the time arrows `(kind, a, b)` of `tpairSet`,
an arrow `(a, b)` going from `u_a` to `u_b` (`tpair_tail`, `tpair_head`), and `u_s = u_t` iff
`L(s) = L(t)` and `L ≥ L(s)` on `[s, t]` (`u_eq_level`, `level_eq_u`).  Everything below reads
the quiver of `m_{0,n}` through this dictionary.

* `Lpos_drop`, `uIdx_drop_iff`: the class criterion of the window walk `xs.drop c` is that of `xs`
  shifted by `c` (the criterion only looks at `[s, t]`);
* `exists_dart_of_drop`, `exists_dart_of_window`: the darts of the window map are the darts of the
  window `[c, |xs|]` (`window_tpairSet`);
* `NewClosed xs c`: every dart whose tail class meets `[c, |xs|]` lies in the window (the dart
  classification at a time `c`; see `DartSplit.lean` for `c = τ_k` and `c = 1` after an `n2` step);
* `sdp_uVtx_drop`: under `NewClosed`, the directed distance between `u_{c+s}` and `u_{c+t}` in the map
  of `xs` is the directed distance between `u_s` and `u_t` in the map of `xs.drop c`.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST DirectedUST.Internal

/-! ### The window walk -/

theorem foldl_posStep_acc (l : List Step) (p : ℤ × ℤ) :
    l.foldl posStep p = (p.1 + (l.foldl posStep (0, 0)).1, p.2 + (l.foldl posStep (0, 0)).2) := by
  induction l generalizing p with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (posStep (0, 0) x)]
    simp only [posStep]
    ext <;> simp <;> ring

theorem listWalkAt_drop (xs : List Step) (c j : ℕ) :
    listWalkAt (xs.drop c) j = ((listWalkAt xs (c + j)).1 - (listWalkAt xs c).1,
      (listWalkAt xs (c + j)).2 - (listWalkAt xs c).2) := by
  rw [listWalkAt_eq_foldl, listWalkAt_eq_foldl, listWalkAt_eq_foldl, List.take_add,
    List.foldl_append, foldl_posStep_acc _ (List.foldl posStep (0, 0) (xs.take c))]
  ext <;> simp

theorem Lpos_drop (xs : List Step) (c j : ℕ) :
    Lpos (xs.drop c) j = Lpos xs (c + j) - Lpos xs c := by
  unfold Lpos
  rw [listWalkAt_drop]

theorem Lpos_succ (xs : List Step) {i : ℕ} {y : Step} (h : xs[i]? = some y) :
    Lpos xs (i + 1) = Lpos xs i + y.vec.1 := by
  have := Lpos_drop xs i 1
  rw [add_comm i 1] at this
  have h1 : Lpos (xs.drop i) 1 = y.vec.1 := by
    unfold Lpos
    rw [listWalkAt_eq_foldl]
    have : (xs.drop i)[0]? = some y := by rw [List.getElem?_drop]; simpa using h
    obtain ⟨zs, hz⟩ : ∃ zs, xs.drop i = y :: zs := by
      cases hd : xs.drop i with
      | nil => rw [hd] at this; simp at this
      | cons z zs => rw [hd] at this; simp at this; exact ⟨zs, by rw [this]⟩
    rw [hz]; simp [posStep]
  rw [h1] at this
  rw [show i + 1 = 1 + i by omega]; linarith

/-- the class criterion of the window walk is that of `xs`, shifted -/
theorem uIdx_drop_iff (xs : List Step) {c s t : ℕ} (hst : s ≤ t) (ht : c + t ≤ xs.length) :
    uIdx (xs.drop c) s = uIdx (xs.drop c) t ↔ uIdx xs (c + s) = uIdx xs (c + t) := by
  have hlen : (xs.drop c).length = xs.length - c := List.length_drop
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := u_eq_level (xs.drop c) hst (by omega) h
    rw [Lpos_drop, Lpos_drop] at h1
    refine level_eq_u xs (by omega) ht (by omega) (fun r hr1 hr2 => ?_)
    have := h2 (r - c) (by omega) (by omega)
    rw [Lpos_drop, Lpos_drop, show c + (r - c) = r by omega] at this
    have h3 : c + s ≤ r := hr1
    linarith
  · intro h
    obtain ⟨h1, h2⟩ := u_eq_level xs (by omega) ht h
    refine level_eq_u (xs.drop c) hst (by omega) ?_ (fun r hr1 hr2 => ?_)
    · rw [Lpos_drop, Lpos_drop]; linarith
    · rw [Lpos_drop, Lpos_drop]
      have := h2 (c + r) (by omega) (by omega)
      linarith

theorem uIdx_drop_iff' (xs : List Step) {c s t : ℕ} (hs : c + s ≤ xs.length) (ht : c + t ≤ xs.length) :
    uIdx (xs.drop c) s = uIdx (xs.drop c) t ↔ uIdx xs (c + s) = uIdx xs (c + t) := by
  rcases le_total s t with h | h
  · exact uIdx_drop_iff xs h ht
  · rw [eq_comm, uIdx_drop_iff xs h hs, eq_comm]

/-! ### Darts of the window -/

theorem InWindow.le {c d : ℕ} {x : MDart} {p : ℕ × ℕ} (h : InWindow c d x p) : c ≤ p.1 ∧ p.2 ≤ d := by
  cases x <;> simp only [InWindow] at h <;> omega

theorem exists_dart_of_drop (xs : List Step) {c : ℕ} (hc : c ≤ xs.length) {x' : MDart}
    (hx' : x' ∈ orientation (xs.drop c)) :
    ∃ x ∈ orientation xs, isBlack x = isBlack x' ∧
      tpair xs x = ((tpair (xs.drop c) x').1 + c, (tpair (xs.drop c) x').2 + c) := by
  have h := window_tpairSet xs c xs.length hc le_rfl
  rw [List.take_length] at h
  have hq : (isBlack x', tpair (xs.drop c) x') ∈ tpairSet (xs.drop c) := ⟨x', hx', rfl⟩
  have : ((isBlack x', (tpair (xs.drop c) x').1 + c, (tpair (xs.drop c) x').2 + c) :
      Bool × ℕ × ℕ) ∈ shiftSet c (tpairSet (xs.drop c)) := ⟨_, hq, rfl⟩
  rw [h] at this
  obtain ⟨x, hx, hq, -⟩ := this
  exact ⟨x, hx, (Prod.mk.inj hq).1.symm, by rw [← (Prod.mk.inj hq).2]⟩

theorem exists_dart_of_window (xs : List Step) {c : ℕ} (hc : c ≤ xs.length) {x : MDart}
    (hx : x ∈ orientation xs) (hw : InWindow c xs.length x (tpair xs x)) :
    ∃ x' ∈ orientation (xs.drop c), isBlack x' = isBlack x ∧
      tpair (xs.drop c) x' = ((tpair xs x).1 - c, (tpair xs x).2 - c) := by
  have h := window_tpairSet xs c xs.length hc le_rfl
  rw [List.take_length] at h
  have : (isBlack x, tpair xs x) ∈ shiftSet c (tpairSet (xs.drop c)) := by
    rw [h]; exact ⟨x, hx, rfl, hw⟩
  obtain ⟨r, ⟨x', hx', hr⟩, hq⟩ := this
  have hle := hw.le
  subst hr
  refine ⟨x', hx', ?_, ?_⟩
  · exact (Prod.mk.inj hq).1.symm
  · have h2 := (Prod.mk.inj hq).2
    rw [h2]
    ext <;> simp

/-! ### Vertices `u_t` and paths -/

/-- the vertex `u_t` of the map of `xs` (any `t`, red by `uIdx_red`) -/
def uVtx (xs : List Step) (t : ℕ) : MullinVertex xs := ⟨uIdx xs t, Or.inr (uIdx_red xs t)⟩

@[simp] theorem uVtx_val (xs : List Step) (t : ℕ) : (uVtx xs t).val = uIdx xs t := rfl

theorem mullinVertex_ext' {xs : List Step} {v w : MullinVertex xs} (h : v.val = w.val) : v = w := by
  cases v; cases w; simp only at h; subst h; rfl

/-- every dart whose tail class meets `[c, |xs|]` lies in the window `[c, |xs|]` -/
def NewClosed (xs : List Step) (c : ℕ) : Prop :=
  ∀ x ∈ orientation xs, (∃ t, c ≤ t ∧ t ≤ xs.length ∧ uIdx xs (tpair xs x).1 = uIdx xs t) →
    InWindow c xs.length x (tpair xs x)

theorem path_up (xs : List Step) {c : ℕ} (hc : c ≤ xs.length) {v' w' : MullinVertex (xs.drop c)}
    (p : Quiver.Path v' w') : ∀ (s : ℕ), s ≤ (xs.drop c).length → v'.val = uIdx (xs.drop c) s →
    ∀ y : MullinVertex xs, y.val = uIdx xs (c + s) →
    ∃ t, t ≤ (xs.drop c).length ∧ w'.val = uIdx (xs.drop c) t ∧
      ∀ z : MullinVertex xs, z.val = uIdx xs (c + t) →
        ∃ q : Quiver.Path y z, q.length = p.length := by
  have hlen : (xs.drop c).length = xs.length - c := List.length_drop
  induction p with
  | nil =>
    intro s hs hv y hy
    refine ⟨s, hs, hv, fun z hz => ?_⟩
    have : y = z := mullinVertex_ext' (hy.trans hz.symm)
    subst this
    exact ⟨Quiver.Path.nil, rfl⟩
  | @cons b w q e ih =>
    intro s hs hv y hy
    obtain ⟨t0, ht0, hb, hq⟩ := ih s hs hv y hy
    obtain ⟨x', hx', htl, hhd⟩ := e
    have hlt := tpair_lt hx'
    have ht1 := tpair_tail hx'
    have hh1 := tpair_head hx'
    refine ⟨(tpair (xs.drop c) x').2, by omega, by rw [← hhd, hh1]; rfl, fun z hz => ?_⟩
    obtain ⟨x, hx, -, hxt⟩ := exists_dart_of_drop xs hc hx'
    have e1 : uIdx (xs.drop c) t0 = uIdx (xs.drop c) (tpair (xs.drop c) x').1 := by
      rw [← hb]; exact htl.symm.trans ht1
    have e2 : uIdx xs (c + t0) = uIdx xs (c + (tpair (xs.drop c) x').1) :=
      (uIdx_drop_iff' xs (by omega) (by omega)).1 e1
    obtain ⟨q', hq'⟩ := hq (uVtx xs (c + t0)) rfl
    have hxl : (tpair xs x).1 = c + (tpair (xs.drop c) x').1 := by rw [hxt]; omega
    have hxr : (tpair xs x).2 = c + (tpair (xs.drop c) x').2 := by rw [hxt]; omega
    refine ⟨q'.cons ⟨x, hx, ?_, ?_⟩, by rw [Quiver.Path.length_cons, Quiver.Path.length_cons, hq']⟩
    · rw [tpair_tail hx, hxl]; exact e2.symm
    · rw [tpair_head hx, hxr]; exact hz.symm

theorem path_down (xs : List Step) {c : ℕ} (hc : c ≤ xs.length) (hN : NewClosed xs c)
    {v w : MullinVertex xs} (p : Quiver.Path v w) :
    ∀ (s : ℕ), s ≤ (xs.drop c).length → v.val = uIdx xs (c + s) →
    ∀ y : MullinVertex (xs.drop c), y.val = uIdx (xs.drop c) s →
    ∃ t, t ≤ (xs.drop c).length ∧ w.val = uIdx xs (c + t) ∧
      ∀ z : MullinVertex (xs.drop c), z.val = uIdx (xs.drop c) t →
        ∃ q : Quiver.Path y z, q.length = p.length := by
  have hlen : (xs.drop c).length = xs.length - c := List.length_drop
  induction p with
  | nil =>
    intro s hs hv y hy
    refine ⟨s, hs, hv, fun z hz => ?_⟩
    have : y = z := mullinVertex_ext' (hy.trans hz.symm)
    subst this
    exact ⟨Quiver.Path.nil, rfl⟩
  | @cons b w q e ih =>
    intro s hs hv y hy
    obtain ⟨t0, ht0, hb, hq⟩ := ih s hs hv y hy
    obtain ⟨x, hx, htl, hhd⟩ := e
    have hlt := tpair_lt hx
    have ht1 := tpair_tail hx
    have hh1 := tpair_head hx
    have hcl : uIdx xs (tpair xs x).1 = uIdx xs (c + t0) := by
      rw [← hb, ← htl, ht1]; rfl
    have hw := hN x hx ⟨c + t0, by omega, by omega, hcl⟩
    have hwle := hw.le
    obtain ⟨x', hx', -, hxt⟩ := exists_dart_of_window xs hc hx hw
    have e1 : uIdx (xs.drop c) ((tpair xs x).1 - c) = uIdx (xs.drop c) t0 := by
      rw [uIdx_drop_iff' xs (by omega) (by omega), show c + ((tpair xs x).1 - c) = (tpair xs x).1 by omega]
      exact hcl
    obtain ⟨q', hq'⟩ := hq (uVtx (xs.drop c) t0) rfl
    refine ⟨(tpair xs x).2 - c, by omega, ?_, fun z hz => ?_⟩
    · rw [← hhd, hh1, show c + ((tpair xs x).2 - c) = (tpair xs x).2 by omega]; rfl
    · refine ⟨q'.cons ⟨x', hx', ?_, ?_⟩, by rw [Quiver.Path.length_cons, Quiver.Path.length_cons, hq']⟩
      · rw [tpair_tail hx', hxt]; exact e1
      · rw [tpair_head hx', hxt]; exact hz.symm

/-- **Window transfer** of directed distances: under `NewClosed`, the directed distance from `u_{c+s}`
to `u_{c+t}` in the map of `xs` is the one from `u_s` to `u_t` in the map of the window walk
`xs.drop c`. -/
theorem sdp_uVtx_drop (xs : List Step) {c : ℕ} (hc : c ≤ xs.length) (hN : NewClosed xs c)
    {s t : ℕ} (hs : s ≤ (xs.drop c).length) (ht : t ≤ (xs.drop c).length) :
    DirectedDistances.sdp (uVtx xs (c + s)) (uVtx xs (c + t)) =
      DirectedDistances.sdp (uVtx (xs.drop c) s) (uVtx (xs.drop c) t) := by
  have hlen : (xs.drop c).length = xs.length - c := List.length_drop
  apply le_antisymm
  · refine le_iInf fun p => ?_
    obtain ⟨t0, ht0, hw, hq⟩ := path_up xs hc p s hs rfl (uVtx xs (c + s)) rfl
    obtain ⟨q, hq⟩ := hq (uVtx xs (c + t))
      ((uIdx_drop_iff' xs (by omega) (by omega)).1 hw)
    exact (DirectedDistances.sdp_le_length q).trans (by exact_mod_cast hq.le)
  · refine le_iInf fun p => ?_
    obtain ⟨t0, ht0, hw, hq⟩ := path_down xs hc hN p s hs rfl (uVtx (xs.drop c) s) rfl
    obtain ⟨q, hq⟩ := hq (uVtx (xs.drop c) t)
      ((uIdx_drop_iff' xs (by omega) (by omega)).2 hw)
    exact (DirectedDistances.sdp_le_length q).trans (by exact_mod_cast hq.le)

/-- `sdp_uVtx_drop`, with the window walk named by an equation (to rewrite along `xs.drop c = xs'`) -/
theorem sdp_uVtx_of_eq_drop (xs xs' : List Step) {c : ℕ} (hc : c ≤ xs.length) (hN : NewClosed xs c)
    (h : xs' = xs.drop c) {s t : ℕ} (hs : s ≤ xs'.length) (ht : t ≤ xs'.length) :
    DirectedDistances.sdp (uVtx xs (c + s)) (uVtx xs (c + t)) =
      DirectedDistances.sdp (uVtx xs' s) (uVtx xs' t) := by
  subst h
  exact sdp_uVtx_drop xs hc hN hs ht

end DirectedUST.Mullin
