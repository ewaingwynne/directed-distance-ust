module

public import DirectedUST.Infrastructure.Mullin.Geodesic.Classes
public import DirectedUST.Infrastructure.Mullin.Geodesic.Transfer
public import DirectedUST.Infrastructure.Mullin.Orientation.Characterize

/-!
# Jordan for the non-simple curve `I = ba ∪ P` by lens cycles (packet LG4, part 1)

Generic tools (`freach_mono_edge`, `fan_freach`, `isSimpleCycle_of_chain`) and the lens cycle
`ba[a,b) ++ (P[k,j))⁻¹` between two common vertices of the clockwise arc `ba` and a directed
path `P` of duplicate-free vertex sequence (`PSimple`).

* `IsSeg h P i k j a b`: `P[k,j)` is the maximal segment around the `i`-th dart (not on `ba`)
  whose interior vertices are off `ba`, with end vertices `u_a`, `u_b` of `ba` (`exists_seg`).
* `seg_order`: `a < b`, i.e. the common vertices of `ba` and `P` are met in the same order
  (otherwise `P[k,j) ++ ba[b,a)` is a clockwise directed simple cycle, `no_cw_cycle`).
* `lens_isSimpleCycle`, `lens_isCW`: the lens `ba[a,b) ++ P[k,j)⁻¹` is a clockwise simple cycle.
* `rFaces_subset_lhat`: `R̂(ba ∪ P)` lies on the left of the lens; with `jordan_disjoint` this gives
  `left_of_P_not_R`.

**Deviation from the design (Appendix A).**  `left_of_P_not_R` there assumes only that the tails of
`P` are duplicate-free.  This is false: for `P' = P ++ [q, α q]`, where `q` is a doubly oriented
tree edge off `ba` leaving `x²`, `P'` is a directed path from `x¹` to `x²` with distinct tails, but
the face on the left of `q` is in `R̂(ba ∪ P')` (checked on the literal maps of all walks of length
≤ 7: of the 749 pairs (walk, `q`), 744 are counterexamples; the smallest walk is `WEW`).  The
corrected hypothesis `PSimple` also asks that the head of the last dart is not a tail; every
directed geodesic satisfies it (`pSimple_of_isGeo12`, in `LensR`).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {D : Type} [DecidableEq D] {m : MData D}

namespace Lens

/-! ### Generic tools -/

/-- `FReach` for a smaller forbidden list: every dart of `C` has its edge on `C'` -/
theorem freach_mono_edge {h : m.IsMullin} {C C' : List D} {S : Set (Fc h)} {f : Fc h}
    (hCC : ∀ x ∈ C, x ∈ C' ∨ m.alp x ∈ C') (hf : FReach h C' S f) : FReach h C S f := by
  induction hf with
  | seed hf => exact FReach.seed hf
  | step x _ hx hfc hxC haxC ih =>
    refine FReach.step x ih hx hfc (fun e => ?_) (fun e => ?_)
    · rcases hCC x e with e' | e'
      · exact hxC e'
      · exact haxC e'
    · rcases hCC _ e with e' | e'
      · exact haxC e'
      · rw [h.alp_alp hx] at e'
        exact hxC e'

/-- the fan lemma in `FReach` form: around a vertex, the face on the right of `y` is joined to the
face of `σ^k y` by dual steps across the darts `σ^t y`, `0 < t < k`, none of whose edges is on
`I` -/
theorem fan_freach (h : m.IsMullin) {I : List D} {y : D} (hy : y ∈ m.dom) {k : ℕ} (hk : 1 ≤ k)
    (hcross : ∀ t, 0 < t → t < k → m.sig^[t] y ∉ I ∧ m.alp (m.sig^[t] y) ∉ I) :
    FReach h I {fc h (m.alp y)} (fc h (m.sig^[k] y)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Function.iterate_one, fc_sig h hy]
    exact FReach.seed rfl
  | succ k hk ih =>
    have ih' := ih (fun t ht1 ht2 => hcross t ht1 (by omega))
    have hyk := iterate_sig_mem h hy k
    have hc := hcross k (by omega) (by omega)
    have := FReach.step (h := h) (m.sig^[k] y) ih' hyk rfl hc.1 hc.2
    rw [Function.iterate_succ_apply', fc_sig h hyk]
    exact this

/-- a simple cycle from a chain of darts closing up, with distinct tails and no dart together with
its reverse -/
theorem isSimpleCycle_of_chain (h : m.IsMullin) {C : List D} (hne : C ≠ [])
    (hdom : ∀ x ∈ C, x ∈ m.dom ∧ m.alp x ≠ x)
    (hch : List.IsChain (fun x y => vt h (m.alp x) = vt h y) C)
    (hcl : ∀ x ∈ C.getLast?, ∀ y ∈ C.head?, vt h (m.alp x) = vt h y)
    (hv : (C.map (vt h)).Nodup) (hal : ∀ x ∈ C, m.alp x ∉ C) : IsSimpleCycle h C := by
  have hN : 0 < C.length := List.length_pos_iff.2 hne
  refine ⟨hne, hdom, fun i hi => ?_, hv, ?_⟩
  · by_cases hlast : i + 1 < C.length
    · simp only [Nat.mod_eq_of_lt hlast]
      exact (List.isChain_iff_getElem.1 hch) i hlast
    · have e : i + 1 = C.length := by omega
      have e0 : (i + 1) % C.length = 0 := by rw [e, Nat.mod_self]
      simp only [e0]
      apply hcl
      · rw [Option.mem_def, List.getLast?_eq_getElem?, show C.length - 1 = i by omega,
          List.getElem?_eq_getElem hi]
      · rw [Option.mem_def, List.head?_eq_getElem?, List.getElem?_eq_getElem hN]
  · have hnd : C.Nodup := List.Nodup.of_map _ hv
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) hnd
    rcases Sym2.eq_iff.1 hxy with ⟨e1, -⟩ | ⟨e1, e2⟩
    · exact e1
    · exfalso
      apply hal y hy
      rw [← e1]
      exact hx


/-! ### The arc `ba` and the path `P` as indexed families -/

/-- the `j`-th dart of `ba` (total: `φ^j c1`) -/
def bd (m : MData D) (j : ℕ) : D := m.phi^[j] m.c1

/-- the `i`-th dart of `P` (junk `c1` out of range) -/
def qd (m : MData D) (P : List D) (i : ℕ) : D := P.getD i m.c1

end Lens

/-- the vertex sequence of a path `P` is duplicate-free: the tails of its darts and the head of the
last one (this holds for every directed geodesic, and is needed: with tails only, a leaf excursion
`[q, α q]` at `x²` gives a counterexample to `left_of_P_not_R`) -/
def PSimple (h : m.IsMullin) (P : List D) : Prop :=
  (P.map (vt h) ++ (P.getLast?.map fun d => vt h (m.alp d)).toList).Nodup

namespace Lens

/-- the vertex sequence of `P`: `pv i` for `i < n` is the tail of the `i`-th dart, `pv n` the head
of the last dart -/
noncomputable def pv (h : m.IsMullin) (P : List D) (i : ℕ) : Vtx h :=
  (P.map (vt h) ++ (P.getLast?.map fun d => vt h (m.alp d)).toList).getD i (vt h m.c1)

/-- the vertex `u_j` of `ba` (`u_j` is the tail of `b_j`, and `u_L` is the head of the last dart) -/
noncomputable def uv (h : m.IsMullin) (j : ℕ) : Vtx h := vt h (bd m j)

/-- a vertex of `ba` -/
def OnBa (h : m.IsMullin) (v : Vtx h) : Prop := ∃ a, a ≤ m.baSeg.length ∧ uv h a = v

section Basic

variable {h : m.IsMullin} {P : List D}

omit [DecidableEq D] in
theorem bd_succ (j : ℕ) : bd m (j + 1) = m.phi (bd m j) := Function.iterate_succ_apply' _ _ _

theorem bd_mem_dom (h : m.IsMullin) (j : ℕ) : bd m j ∈ m.dom := phi_dom h j

theorem bd_mem_baSeg (h : m.IsMullin) {j : ℕ} (hj : j < m.baSeg.length) : bd m j ∈ m.baSeg := by
  obtain ⟨L, hL, -, hba, -⟩ := ba_spec h
  rw [hba]
  exact mem_iterList.2 ⟨j, by omega, rfl⟩

theorem mem_baSeg_iff (h : m.IsMullin) {x : D} :
    x ∈ m.baSeg ↔ ∃ j, j < m.baSeg.length ∧ bd m j = x := by
  obtain ⟨L, hL, -, hba, -⟩ := ba_spec h
  have hmem : x ∈ m.baSeg ↔ x ∈ iterList m.phi L m.c1 := by rw [← hba]
  rw [hmem]
  constructor
  · intro hx
    obtain ⟨j, hj, rfl⟩ := mem_iterList.1 hx
    exact ⟨j, by omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact mem_iterList.2 ⟨j, by omega, rfl⟩

theorem vt_alp_bd (h : m.IsMullin) (j : ℕ) : vt h (m.alp (bd m j)) = uv h (j + 1) := by
  rw [← vt_phi h (bd_mem_dom h j), ← bd_succ]
  rfl

theorem uv_inj (h : m.IsMullin) {a b : ℕ} (ha : a ≤ m.baSeg.length) (hb : b ≤ m.baSeg.length)
    (e : uv h a = uv h b) : a = b := by
  obtain ⟨L, hL, -, hba, -⟩ := ba_spec h
  exact ba_vt_inj h hba (by omega) (by omega) e

theorem uv_last (h : m.IsMullin) : uv h m.baSeg.length = vt h m.c2 := by
  obtain ⟨L, hL, -, hba, hc2, -⟩ := ba_spec h
  rw [uv, bd, ← hL, hc2]

theorem bd_orient (h : m.IsMullin) {j : ℕ} (hj : j < m.baSeg.length) : bd m j ∈ m.orient :=
  (orient_isOrientationL212 h).ba_single _ (bd_mem_baSeg h hj) |>.1

theorem alp_bd_not_orient (h : m.IsMullin) {j : ℕ} (hj : j < m.baSeg.length) :
    m.alp (bd m j) ∉ m.orient :=
  (orient_isOrientationL212 h).ba_single _ (bd_mem_baSeg h hj) |>.2

theorem fc_bd (h : m.IsMullin) {j : ℕ} (hj : j < m.baSeg.length) : fc h (bd m j) = fc h m.c1 :=
  fc_ba h (bd_mem_baSeg h hj)

theorem alp_bd_ne_bd (h : m.IsMullin) {j s : ℕ} (hj : j < m.baSeg.length)
    (hs : s < m.baSeg.length) : m.alp (bd m j) ≠ bd m s :=
  alp_baSeg_ne_baSeg h (bd_mem_baSeg h hj) (bd_mem_baSeg h hs)

theorem bd_alp_ne (h : m.IsMullin) {j : ℕ} (hj : j < m.baSeg.length) : m.alp (bd m j) ≠ bd m j :=
  h.alp_ne_of_tree (bd_mem_dom h j) (h.tree_baSeg _ (bd_mem_baSeg h hj))


end Basic

/-! ### The vertex sequence of `P` -/

section PathFacts

variable {h : m.IsMullin} {P : List D}

omit [DecidableEq D] in
theorem getD_idx {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by simp [hi]

omit [DecidableEq D] in
theorem qd_eq_getElem (m : MData D) {i : ℕ} (hi : i < P.length) : qd m P i = P[i] :=
  getD_idx _ _ hi

omit [DecidableEq D] in
theorem qd_mem (m : MData D) {i : ℕ} (hi : i < P.length) : qd m P i ∈ P := by
  rw [qd_eq_getElem m hi]; exact List.getElem_mem hi

theorem qd_orient (hP : IsPath12 m P) {i : ℕ} (hi : i < P.length) : qd m P i ∈ m.orient :=
  hP.1.1 _ (qd_mem m hi)

theorem qd_dom (hP : IsPath12 m P) {i : ℕ} (hi : i < P.length) : qd m P i ∈ m.dom :=
  mem_dom_of_mem_orient (qd_orient hP hi)

theorem alp_qd_dom (h : m.IsMullin) (hP : IsPath12 m P) {i : ℕ} (hi : i < P.length) :
    m.alp (qd m P i) ∈ m.dom := h.alp_mem (qd_dom hP hi)

theorem alp_qd_ne (h : m.IsMullin) (hP : IsPath12 m P) {i : ℕ} (hi : i < P.length) :
    m.alp (qd m P i) ≠ qd m P i :=
  (orient_isOrientationL212 h).subset _ (qd_orient hP hi) |>.2

theorem pv_lt (h : m.IsMullin) {i : ℕ} (hi : i < P.length) : pv h P i = vt h (qd m P i) := by
  unfold pv
  rw [getD_idx _ _ (by simp; omega), List.getElem_append_left (by simpa using hi),
    List.getElem_map, qd_eq_getElem m hi]

theorem pv_n (h : m.IsMullin) (hne : P ≠ []) :
    pv h P P.length = vt h (m.alp (qd m P (P.length - 1))) := by
  have hn : 0 < P.length := List.length_pos_iff.2 hne
  unfold pv
  have hlast : P.getLast? = some (P[P.length - 1]) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  rw [hlast]
  have : (P.map (vt h) ++ ((some P[P.length - 1]).map fun d => vt h (m.alp d)).toList).length
      = P.length + 1 := by simp
  rw [getD_idx _ _ (by omega)]
  rw [List.getElem_append_right (by simp)]
  simp [qd_eq_getElem m (show P.length - 1 < P.length by omega)]

theorem pv_succ (h : m.IsMullin) (hP : IsPath12 m P) {i : ℕ} (hi : i < P.length) :
    pv h P (i + 1) = vt h (m.alp (qd m P i)) := by
  by_cases hlast : i + 1 < P.length
  · rw [pv_lt h hlast]
    have := hP.1.2 i hlast
    rw [← qd_eq_getElem m hi, ← qd_eq_getElem m hlast,
      sameVtx_iff_vt h (alp_qd_dom h hP hi) (qd_dom hP hlast)] at this
    exact this.symm
  · have e : i + 1 = P.length := by omega
    have hne : P ≠ [] := by rintro rfl; simp at hi
    rw [e, pv_n h hne]
    congr 3
    omega

theorem pvl_length (h : m.IsMullin) (hne : P ≠ []) :
    (P.map (vt h) ++ (P.getLast?.map fun d => vt h (m.alp d)).toList).length = P.length + 1 := by
  obtain ⟨x, hx⟩ : ∃ x, P.getLast? = some x := by
    rcases hl : P.getLast? with _ | x
    · exact absurd (List.getLast?_eq_none_iff.1 hl) hne
    · exact ⟨x, rfl⟩
  simp [hx]

theorem pv_inj (h : m.IsMullin) (hne : P ≠ []) (hs : PSimple h P) {i j : ℕ} (hi : i ≤ P.length)
    (hj : j ≤ P.length) (e : pv h P i = pv h P j) : i = j := by
  have hlen := pvl_length h hne
  unfold pv at e
  rw [getD_idx _ _ (by omega), getD_idx _ _ (by omega)] at e
  exact (List.Nodup.getElem_inj_iff hs).1 e

theorem pv_zero (h : m.IsMullin) (hP : IsPath12 m P) (hne : P ≠ []) : pv h P 0 = uv h 0 := by
  have hn : 0 < P.length := List.length_pos_iff.2 hne
  rw [pv_lt h hn]
  have := hP.2.1 P[0] (by simp [List.head?_eq_getElem?, hn])
  rw [← qd_eq_getElem m hn, sameVtx_iff_vt h h.c1_mem (qd_dom hP hn)] at this
  rw [← this]
  rfl

theorem pv_last (h : m.IsMullin) (hP : IsPath12 m P) (hne : P ≠ []) :
    pv h P P.length = uv h m.baSeg.length := by
  have hn : 0 < P.length := List.length_pos_iff.2 hne
  rw [pv_n h hne, uv_last h]
  have := hP.2.2.1 P[P.length - 1] (by
    rw [Option.mem_def, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)])
  rw [← qd_eq_getElem m (show P.length - 1 < P.length by omega),
    sameVtx_iff_vt h (alp_qd_dom h hP (by omega)) h.c2_mem] at this
  exact this


end PathFacts

/-! ### Arcs of `ba` and of `P`, chains -/

section Arcs

variable {P : List D}

/-- the darts `b_a, …, b_{b-1}` of `ba` -/
def baArc (m : MData D) (a b : ℕ) : List D := (List.range (b - a)).map fun t => bd m (a + t)

/-- the darts `q_k, …, q_{j-1}` of `P` -/
def pArc (m : MData D) (P : List D) (k j : ℕ) : List D :=
  (List.range (j - k)).map fun t => qd m P (k + t)

/-- the reversed darts `α q_{j-1}, …, α q_k` -/
def pRev (m : MData D) (P : List D) (k j : ℕ) : List D :=
  (List.range (j - k)).map fun t => m.alp (qd m P (j - 1 - t))

omit [DecidableEq D] in
theorem isChain_range_map {α : Type*} {R : α → α → Prop} (f : ℕ → α) (N : ℕ)
    (hR : ∀ t, t + 1 < N → R (f t) (f (t + 1))) : List.IsChain R ((List.range N).map f) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [List.getElem_map, List.getElem_range]
  exact hR i (by simpa using hi)

omit [DecidableEq D] in
theorem range_map_head? {α : Type*} (f : ℕ → α) {N : ℕ} (hN : 0 < N) :
    ((List.range N).map f).head? = some (f 0) := by
  rw [List.head?_eq_getElem?, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

omit [DecidableEq D] in
theorem range_map_getLast? {α : Type*} (f : ℕ → α) {N : ℕ} (hN : 0 < N) :
    ((List.range N).map f).getLast? = some (f (N - 1)) := by
  rw [List.getLast?_eq_getElem?, List.getElem?_map, List.length_map, List.length_range,
    List.getElem?_range (by omega)]
  rfl

omit [DecidableEq D] in
theorem mem_baArc {a b : ℕ} {x : D} :
    x ∈ baArc m a b ↔ ∃ t, t < b - a ∧ bd m (a + t) = x := by
  simp [baArc]

omit [DecidableEq D] in
theorem mem_pArc {P : List D} {k j : ℕ} {x : D} :
    x ∈ pArc m P k j ↔ ∃ t, t < j - k ∧ qd m P (k + t) = x := by
  simp [pArc]

omit [DecidableEq D] in
theorem mem_pRev {P : List D} {k j : ℕ} {x : D} :
    x ∈ pRev m P k j ↔ ∃ t, t < j - k ∧ m.alp (qd m P (j - 1 - t)) = x := by
  simp [pRev]

theorem baArc_chain (h : m.IsMullin) (a b : ℕ) :
    List.IsChain (fun x y => vt h (m.alp x) = vt h y) (baArc m a b) := by
  apply isChain_range_map
  intro t _
  rw [vt_alp_bd]
  rfl

theorem pArc_chain (h : m.IsMullin) (hP : IsPath12 m P) {k j : ℕ} (hj : j ≤ P.length) :
    List.IsChain (fun x y => vt h (m.alp x) = vt h y) (pArc m P k j) := by
  apply isChain_range_map
  intro t ht
  rw [← pv_succ h hP (show k + t < P.length by omega), pv_lt h (show k + t + 1 < P.length by omega)]
  rfl

theorem pRev_chain (h : m.IsMullin) (hP : IsPath12 m P) {k j : ℕ} (hj : j ≤ P.length) :
    List.IsChain (fun x y => vt h (m.alp x) = vt h y) (pRev m P k j) := by
  apply isChain_range_map
  intro t ht
  have h1 : j - 1 - t < P.length := by omega
  have h2 : j - 1 - (t + 1) < P.length := by omega
  change vt h (m.alp (m.alp (qd m P (j - 1 - t)))) = vt h (m.alp (qd m P (j - 1 - (t + 1))))
  rw [h.alp_alp (qd_dom hP h1), ← pv_succ h hP h2, show j - 1 - (t + 1) + 1 = j - 1 - t by omega,
    pv_lt h h1]


end Arcs

/-! ### The segment of `P` around a dart -/

section Segment

variable {h : m.IsMullin} {P : List D}

/-- `P[k,j)` is the maximal segment around the `i`-th dart whose interior vertices are off `ba`,
with end vertices `u_a = pv k`, `u_b = pv j`, and the `i`-th dart is not on `ba`. -/
def IsSeg (h : m.IsMullin) (P : List D) (i k j a b : ℕ) : Prop :=
  k ≤ i ∧ i < j ∧ j ≤ P.length ∧ a ≤ m.baSeg.length ∧ b ≤ m.baSeg.length ∧
    pv h P k = uv h a ∧ pv h P j = uv h b ∧ (∀ l, k < l → l < j → ¬ OnBa h (pv h P l)) ∧
    qd m P i ∉ m.baSeg

theorem exists_seg (h : m.IsMullin) (hP : IsPath12 m P) {i : ℕ} (hi : i < P.length)
    (hpb : qd m P i ∉ m.baSeg) : ∃ k j a b, IsSeg h P i k j a b := by
  classical
  have hne : P ≠ [] := by rintro rfl; simp at hi
  have h0 : OnBa h (pv h P 0) := ⟨0, Nat.zero_le _, (pv_zero h hP hne).symm⟩
  have hn : OnBa h (pv h P P.length) := ⟨_, le_rfl, (pv_last h hP hne).symm⟩
  set k := Nat.findGreatest (fun l => OnBa h (pv h P l)) i with hk
  have hkspec : OnBa h (pv h P k) := Nat.findGreatest_spec (P := fun l => OnBa h (pv h P l))
    (Nat.zero_le i) h0
  have hkle : k ≤ i := Nat.findGreatest_le i
  have hex : ∃ j, i < j ∧ j ≤ P.length ∧ OnBa h (pv h P j) := ⟨P.length, hi, le_rfl, hn⟩
  set j := Nat.find hex with hj
  obtain ⟨hij, hjn, hjspec⟩ := Nat.find_spec hex
  obtain ⟨a, ha, hka⟩ := hkspec
  obtain ⟨b, hb, hjb⟩ := hjspec
  refine ⟨k, j, a, b, hkle, hij, hjn, ha, hb, hka.symm, hjb.symm, ?_, hpb⟩
  intro l hkl hlj hl
  by_cases hli : l ≤ i
  · exact Nat.findGreatest_is_greatest (P := fun l => OnBa h (pv h P l)) hkl hli hl
  · exact Nat.find_min hex hlj ⟨by omega, by omega, hl⟩


theorem pv_ne_uv_of_interior {k j l : ℕ} (hint : ∀ l, k < l → l < j → ¬ OnBa h (pv h P l))
    (hkl : k < l) (hlj : l < j) {t : ℕ} (ht : t ≤ m.baSeg.length) : pv h P l ≠ uv h t :=
  fun e => hint l hkl hlj ⟨t, ht, e.symm⟩

theorem qd_not_baSeg (hP : IsPath12 m P) {i k j a b : ℕ} (hseg : IsSeg h P i k j a b) {l : ℕ}
    (hkl : k ≤ l) (hlj : l < j) : qd m P l ∉ m.baSeg := by
  obtain ⟨hki, hij, hjn, ha, hb, hka, hjb, hint, hpb⟩ := hseg
  intro hmem
  obtain ⟨t, ht, he⟩ := (mem_baSeg_iff h).1 hmem
  have hl : l < P.length := by omega
  have e1 : pv h P l = uv h t := by rw [pv_lt h hl, ← he]; rfl
  have e2 : pv h P (l + 1) = uv h (t + 1) := by rw [pv_succ h hP hl, ← he, vt_alp_bd]
  have hlk : l = k := by
    by_contra hne
    exact hint l (by omega) hlj ⟨t, by omega, e1.symm⟩
  have hj1 : l + 1 = j := by
    by_contra hne
    exact hint (l + 1) (by omega) (by omega) ⟨t + 1, by omega, e2.symm⟩
  apply hpb
  have : i = l := by omega
  rw [this]
  exact hmem

theorem alp_qd_ne_qd (h : m.IsMullin) (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P)
    {l l' : ℕ} (hl : l < P.length) (hl' : l' < P.length) : m.alp (qd m P l) ≠ qd m P l' := by
  intro e
  have e1 : pv h P (l + 1) = pv h P l' := by
    rw [pv_succ h hP hl, e, pv_lt h hl']
  have e2 : pv h P (l' + 1) = pv h P l := by
    rw [pv_succ h hP hl', ← e, h.alp_alp (qd_dom hP hl), pv_lt h hl]
  have := pv_inj h hne hs (by omega) (by omega) e1
  have := pv_inj h hne hs (by omega) (by omega) e2
  omega

theorem alp_qd_ne_bd (h : m.IsMullin) (hP : IsPath12 m P) {l t : ℕ} (hl : l < P.length)
    (ht : t < m.baSeg.length) : m.alp (qd m P l) ≠ bd m t := by
  intro e
  apply alp_bd_not_orient h ht
  rw [← e, h.alp_alp (qd_dom hP hl)]
  exact qd_orient hP hl

theorem alp_bd_ne_qd (h : m.IsMullin) (hP : IsPath12 m P) {l t : ℕ} (hl : l < P.length)
    (ht : t < m.baSeg.length) : m.alp (bd m t) ≠ qd m P l := by
  intro e
  exact alp_bd_not_orient h ht (e ▸ qd_orient hP hl)


theorem baArc_vt (h : m.IsMullin) (a b : ℕ) :
    (baArc m a b).map (vt h) = (List.range (b - a)).map fun t => uv h (a + t) := by
  rw [baArc, List.map_map]
  rfl

theorem pRev_vt (h : m.IsMullin) (hP : IsPath12 m P) {k j : ℕ} (hj : j ≤ P.length) :
    (pRev m P k j).map (vt h) = (List.range (j - k)).map fun t => pv h P (j - t) := by
  rw [pRev, List.map_map]
  refine List.map_congr_left fun t ht => ?_
  have ht' := List.mem_range.1 ht
  change vt h (m.alp (qd m P (j - 1 - t))) = _
  rw [← pv_succ h hP (show j - 1 - t < P.length by omega)]
  congr 1
  omega

theorem pArc_vt (h : m.IsMullin) {k j : ℕ} (hj : j ≤ P.length) :
    (pArc m P k j).map (vt h) = (List.range (j - k)).map fun t => pv h P (k + t) := by
  rw [pArc, List.map_map]
  refine List.map_congr_left fun t ht => ?_
  have ht' := List.mem_range.1 ht
  change vt h (qd m P (k + t)) = _
  rw [pv_lt h (show k + t < P.length by omega)]

/-- the lens cycle `ba[a,b) ++ P[k,j)⁻¹` is a simple cycle when `a < b` -/
theorem lens_isSimpleCycle (h : m.IsMullin) (hP : IsPath12 m P) (hs : PSimple h P)
    {i k j a b : ℕ} (hseg : IsSeg h P i k j a b) (hab : a < b) :
    IsSimpleCycle h (baArc m a b ++ pRev m P k j) := by
  have hseg' := hseg
  obtain ⟨hki, hij, hjn, ha, hb, hka, hjb, hint, hpb⟩ := hseg'
  have hne : P ≠ [] := by rintro rfl; simp at hjn; omega
  have hbal : b - a ≠ 0 := by omega
  have hjk : j - k ≠ 0 := by omega
  have hbaL : ∀ t, t < b - a → a + t < m.baSeg.length := fun t ht => by omega
  have hpl : ∀ t, t < j - k → j - 1 - t < P.length := fun t ht => by omega
  apply isSimpleCycle_of_chain h
  · intro e
    have := congrArg List.length e
    simp [baArc, pRev] at this
    omega
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨t, ht, rfl⟩ := mem_baArc.1 hx
      exact ⟨bd_mem_dom h _, bd_alp_ne h (hbaL t ht)⟩
    · obtain ⟨t, ht, rfl⟩ := mem_pRev.1 hx
      refine ⟨alp_qd_dom h hP (hpl t ht), ?_⟩
      rw [h.alp_alp (qd_dom hP (hpl t ht))]
      exact (alp_qd_ne h hP (hpl t ht)).symm
  · rw [List.isChain_append]
    refine ⟨baArc_chain h a b, pRev_chain h hP hjn, ?_⟩
    intro x hx y hy
    rw [baArc, range_map_getLast? _ (by omega), Option.mem_def, Option.some.injEq] at hx
    rw [pRev, range_map_head? _ (by omega), Option.mem_def, Option.some.injEq] at hy
    subst hx hy
    rw [vt_alp_bd, Nat.sub_zero, ← pv_succ h hP (show j - 1 < P.length by omega),
      show j - 1 + 1 = j by omega, hjb]
    congr 1
    omega
  · intro x hx y hy
    have hl : (baArc m a b ++ pRev m P k j).getLast? = (pRev m P k j).getLast? := by
      rw [List.getLast?_append]
      rw [pRev, range_map_getLast? _ (by omega)]
      rfl
    have hh : (baArc m a b ++ pRev m P k j).head? = (baArc m a b).head? := by
      rw [List.head?_append]
      rw [baArc, range_map_head? _ (by omega)]
      rfl
    rw [hl, pRev, range_map_getLast? _ (by omega), Option.mem_def, Option.some.injEq] at hx
    rw [hh, baArc, range_map_head? _ (by omega), Option.mem_def, Option.some.injEq] at hy
    subst hx hy
    have hk : k < P.length := by omega
    rw [show j - 1 - (j - k - 1) = k by omega, h.alp_alp (qd_dom hP hk), ← pv_lt h hk, hka]
    rfl
  · rw [List.map_append, baArc_vt, pRev_vt h hP hjn]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range
      have := uv_inj h (show a + x ≤ m.baSeg.length by have := List.mem_range.1 hx; omega)
        (show a + y ≤ m.baSeg.length by have := List.mem_range.1 hy; omega) hxy
      omega
    · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range
      have hx' := List.mem_range.1 hx
      have hy' := List.mem_range.1 hy
      have := pv_inj h hne hs (show j - x ≤ P.length by omega) (show j - y ≤ P.length by omega) hxy
      omega
    · intro u hu v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
      have hx' := List.mem_range.1 hx
      have hy' := List.mem_range.1 hy
      intro e
      by_cases hy0 : y = 0
      · subst hy0
        rw [Nat.sub_zero, hjb] at e
        have := uv_inj h (show a + x ≤ m.baSeg.length by omega) hb e
        omega
      · exact hint (j - y) (by omega) (by omega) ⟨a + x, by omega, e⟩
  · intro x hx hax
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨t, ht, rfl⟩ := mem_baArc.1 hx
      rcases List.mem_append.1 hax with hax | hax
      · obtain ⟨t', ht', e⟩ := mem_baArc.1 hax
        exact alp_bd_ne_bd h (hbaL t ht) (hbaL t' ht') e.symm
      · obtain ⟨t', ht', e⟩ := mem_pRev.1 hax
        have e' : qd m P (j - 1 - t') = bd m (a + t) := by
          have := congrArg m.alp e
          rwa [h.alp_alp (qd_dom hP (hpl t' ht')), h.alp_alp (bd_mem_dom h _)] at this
        exact qd_not_baSeg hP hseg (show k ≤ j - 1 - t' by omega) (by omega)
          (e' ▸ bd_mem_baSeg h (hbaL t ht))
    · obtain ⟨t, ht, rfl⟩ := mem_pRev.1 hx
      rw [h.alp_alp (qd_dom hP (hpl t ht))] at hax
      rcases List.mem_append.1 hax with hax | hax
      · obtain ⟨t', ht', e⟩ := mem_baArc.1 hax
        exact qd_not_baSeg hP hseg (show k ≤ j - 1 - t by omega) (by omega)
          (e ▸ bd_mem_baSeg h (hbaL t' ht'))
      · obtain ⟨t', ht', e⟩ := mem_pRev.1 hax
        exact alp_qd_ne_qd h hP hne hs (hpl t' ht') (hpl t ht) e


/-- the directed cycle `P[k,j) ++ ba[b,a)` when the common vertices are in the wrong order -/
theorem dir_isSimpleCycle (h : m.IsMullin) (hP : IsPath12 m P) (hs : PSimple h P)
    {i k j a b : ℕ} (hseg : IsSeg h P i k j a b) (hba : b < a) :
    IsSimpleCycle h (pArc m P k j ++ baArc m b a) := by
  have hseg' := hseg
  obtain ⟨hki, hij, hjn, ha, hb, hka, hjb, hint, hpb⟩ := hseg'
  have hne : P ≠ [] := by rintro rfl; simp at hjn; omega
  have hbaL : ∀ t, t < a - b → b + t < m.baSeg.length := fun t ht => by omega
  have hpl : ∀ t, t < j - k → k + t < P.length := fun t ht => by omega
  apply isSimpleCycle_of_chain h
  · intro e
    have := congrArg List.length e
    simp [baArc, pArc] at this
    omega
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨t, ht, rfl⟩ := mem_pArc.1 hx
      exact ⟨qd_dom hP (hpl t ht), (alp_qd_ne h hP (hpl t ht))⟩
    · obtain ⟨t, ht, rfl⟩ := mem_baArc.1 hx
      exact ⟨bd_mem_dom h _, bd_alp_ne h (hbaL t ht)⟩
  · rw [List.isChain_append]
    refine ⟨pArc_chain h hP hjn, baArc_chain h b a, ?_⟩
    intro x hx y hy
    rw [pArc, range_map_getLast? _ (by omega), Option.mem_def, Option.some.injEq] at hx
    rw [baArc, range_map_head? _ (by omega), Option.mem_def, Option.some.injEq] at hy
    subst hx hy
    rw [← pv_succ h hP (show k + (j - k - 1) < P.length by omega),
      show k + (j - k - 1) + 1 = j by omega, hjb]
    rfl
  · intro x hx y hy
    have hl : (pArc m P k j ++ baArc m b a).getLast? = (baArc m b a).getLast? := by
      rw [List.getLast?_append]
      rw [baArc, range_map_getLast? _ (by omega)]
      rfl
    have hh : (pArc m P k j ++ baArc m b a).head? = (pArc m P k j).head? := by
      rw [List.head?_append]
      rw [pArc, range_map_head? _ (by omega)]
      rfl
    rw [hl, baArc, range_map_getLast? _ (by omega), Option.mem_def, Option.some.injEq] at hx
    rw [hh, pArc, range_map_head? _ (by omega), Option.mem_def, Option.some.injEq] at hy
    subst hx hy
    rw [vt_alp_bd, ← pv_lt h (show k + 0 < P.length by omega)]
    rw [show k + 0 = k from rfl, hka]
    congr 1
    omega
  · rw [List.map_append, baArc_vt, pArc_vt h hjn]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range
      have hx' := List.mem_range.1 hx
      have hy' := List.mem_range.1 hy
      have := pv_inj h hne hs (show k + x ≤ P.length by omega) (show k + y ≤ P.length by omega) hxy
      omega
    · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range
      have := uv_inj h (show b + x ≤ m.baSeg.length by have := List.mem_range.1 hx; omega)
        (show b + y ≤ m.baSeg.length by have := List.mem_range.1 hy; omega) hxy
      omega
    · intro u hu v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
      have hx' := List.mem_range.1 hx
      have hy' := List.mem_range.1 hy
      intro e
      by_cases hx0 : x = 0
      · subst hx0
        rw [Nat.add_zero, hka] at e
        have := uv_inj h ha (show b + y ≤ m.baSeg.length by omega) e
        omega
      · exact hint (k + x) (by omega) (by omega) ⟨b + y, by omega, e.symm⟩
  · intro x hx hax
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨t, ht, rfl⟩ := mem_pArc.1 hx
      rcases List.mem_append.1 hax with hax | hax
      · obtain ⟨t', ht', e⟩ := mem_pArc.1 hax
        exact alp_qd_ne_qd h hP hne hs (hpl t ht) (hpl t' ht') e.symm
      · obtain ⟨t', ht', e⟩ := mem_baArc.1 hax
        exact alp_qd_ne_bd h hP (hpl t ht) (hbaL t' ht') e.symm
    · obtain ⟨t, ht, rfl⟩ := mem_baArc.1 hx
      rcases List.mem_append.1 hax with hax | hax
      · obtain ⟨t', ht', e⟩ := mem_pArc.1 hax
        exact alp_bd_ne_qd h hP (hpl t' ht') (hbaL t ht) e.symm
      · obtain ⟨t', ht', e⟩ := mem_baArc.1 hax
        exact alp_bd_ne_bd h (hbaL t ht) (hbaL t' ht') e.symm

/-- the common vertices of `ba` and `P` are met in the same order (`no_cw_cycle`) -/
theorem seg_order (h : m.IsMullin) (hP : IsPath12 m P) (hs : PSimple h P)
    {i k j a b : ℕ} (hseg : IsSeg h P i k j a b) : a < b := by
  by_contra hnot
  have hseg' := hseg
  obtain ⟨hki, hij, hjn, ha, hb, hka, hjb, hint, hpb⟩ := hseg'
  have hne : P ≠ [] := by rintro rfl; simp at hjn; omega
  have hab : a ≠ b := by
    intro e
    subst e
    have := pv_inj h hne hs (by omega : k ≤ P.length) hjn (hka.trans hjb.symm)
    omega
  have hba : b < a := by omega
  have hD := dir_isSimpleCycle h hP hs hseg hba
  refine no_cw_cycle h hD ?_ ?_
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨t, ht, rfl⟩ := mem_pArc.1 hx
      exact qd_orient hP (by omega)
    · obtain ⟨t, ht, rfl⟩ := mem_baArc.1 hx
      exact bd_orient h (by omega)
  · refine isCW_of_left_face_ext h (x := bd m b) ?_ (fc_bd h (by omega))
    refine List.mem_append.2 (Or.inr (mem_baArc.2 ⟨0, by omega, rfl⟩))

theorem lens_isCW (h : m.IsMullin) (hP : IsPath12 m P) (hs : PSimple h P)
    {i k j a b : ℕ} (hseg : IsSeg h P i k j a b) :
    IsCW h (baArc m a b ++ pRev m P k j) := by
  have hab := seg_order h hP hs hseg
  have hb := hseg.2.2.2.2.1
  refine isCW_of_left_face_ext h (x := bd m a) ?_ (fc_bd h (by omega))
  exact List.mem_append.2 (Or.inl (mem_baArc.2 ⟨0, by omega, rfl⟩))


end Segment

end Lens

/-- the region `R̂(I)`: faces dual-reachable from the external face across edges not on `I` -/
def RFaces (h : m.IsMullin) (I : List D) : Set (Fc h) :=
  {f | FReach h I {fc h m.c1} f}

namespace Lens

section Left

variable {h : m.IsMullin} {P : List D}

/-- `R̂(ba ++ P)` lies on the left of every lens cycle -/
theorem rFaces_subset_lhat (h : m.IsMullin) (hP : IsPath12 m P) (hs : PSimple h P)
    {i k j a b : ℕ} (hseg : IsSeg h P i k j a b) :
    RFaces h (m.baSeg ++ P) ⊆ LHat h (baArc m a b ++ pRev m P k j) := by
  have hab := seg_order h hP hs hseg
  obtain ⟨hki, hij, hjn, ha, hb, hka, hjb, hint, hpb⟩ := hseg
  intro f hf
  have hcw := lens_isCW h hP hs ⟨hki, hij, hjn, ha, hb, hka, hjb, hint, hpb⟩
  have h1 : FReach h (baArc m a b ++ pRev m P k j) {fc h m.c1} f := by
    refine freach_mono_edge ?_ hf
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨t, ht, rfl⟩ := mem_baArc.1 hx
      exact Or.inl (List.mem_append.2 (Or.inl (bd_mem_baSeg h (by omega))))
    · obtain ⟨t, ht, rfl⟩ := mem_pRev.1 hx
      have hl : j - 1 - t < P.length := by omega
      right
      rw [h.alp_alp (qd_dom hP hl)]
      exact List.mem_append.2 (Or.inr (qd_mem m hl))
  exact FReach.trans (fun g hg => by rw [Set.mem_singleton_iff.1 hg]; exact hcw) h1

/-- **`left_of_P_not_R`**: the face on the left of a dart of `P` off `ba` is not in `R̂(ba ∪ P)`. -/
theorem left_of_P_not_R_aux (h : m.IsMullin) (hP : IsPath12 m P) (hs : PSimple h P) {p : D}
    (hp : p ∈ P) (hpb : p ∉ m.baSeg) : fc h p ∉ RFaces h (m.baSeg ++ P) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  rw [← qd_eq_getElem m hi] at hpb ⊢
  obtain ⟨k, j, a, b, hseg⟩ := exists_seg h hP hi hpb
  intro hf
  have hL := rFaces_subset_lhat h hP hs hseg hf
  have hR : fc h (qd m P i) ∈ RHat h (baArc m a b ++ pRev m P k j) := by
    refine FReach.seed ⟨m.alp (qd m P i),
      List.mem_append.2 (Or.inr (mem_pRev.2 ⟨j - 1 - i, ?_, ?_⟩)), ?_⟩
    · have := hseg.2.1; have := hseg.1; omega
    · rw [show j - 1 - (j - 1 - i) = i by have := hseg.2.1; omega]
    · rw [h.alp_alp (qd_dom hP hi)]
  exact Set.disjoint_left.1
    (jordan_disjoint h (lens_isSimpleCycle h hP hs hseg (seg_order h hP hs hseg))) hL hR


end Left

end Lens

/-- **`left_of_P_not_R`** (J-I, left half): the face on the left of a dart of `P` that is not on
`ba` is not in `R̂(ba ∪ P)`.  The vertex sequence of `P` (tails and the final head) is
duplicate-free (`PSimple`); with tails only the statement is false (see the module docstring). -/
theorem left_of_P_not_R (h : m.IsMullin) {P : List D} (hP : IsPath12 m P) (hsimple : PSimple h P)
    {p : D} (hp : p ∈ P) (hpb : p ∉ m.baSeg ∧ m.alp p ∉ m.baSeg) :
    fc h p ∉ RFaces h (m.baSeg ++ P) :=
  Lens.left_of_P_not_R_aux h hP hsimple hp hpb.1

theorem pSimple_nil (h : m.IsMullin) : PSimple h ([] : List D) := by
  simp [PSimple]

end DirectedUST.Mullin
