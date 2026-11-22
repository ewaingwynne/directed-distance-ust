module

public import DirectedUST.Internal.Lemma219.Sep
public import DirectedUST.Infrastructure.Mullin.Orientation.NoCwCycle
public import DirectedUST.Infrastructure.Mullin.Generic.TreeGraph
public import DirectedUST.Infrastructure.Mullin.Generic.TreeContour
public import DirectedUST.Internal.Lemma219.Lemma216Geom

/-!
# Lemma 2.16, paths in the tree: no excursion to the right of `P` (packet LG13, part 2)

Generic statements on a Mullin data `m` with a directed geodesic `P`.

* `no_seg_excursion`: a simple path of the tree graph with all edges outside the left set, whose
  end vertices lie on `P` and whose inner vertices do not, contradicts Lemma 2.11 (it closes up
  with a segment of `P` to a clockwise directed simple cycle: `no_excursion`).
* `run_const`, `exists_left`, `exists_right`: runs of a path between vertices of `P`.
* `tree_path_left_edges`: every simple path of the tree graph between two vertices of the left cut
  map uses only edges that have a dart in the left set (`T^L` is connected).
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin DirectedUST.Mullin.Lens

section Gen

variable {D : Type} [DecidableEq D] {m : MData D} (h : m.IsMullin) {P : List D}

/-- **no excursion**, in indexed form: a path `V lo, …, V hi` of the tree graph with distinct
vertices, whose edges are tree darts `a lo, …, a (hi-1)` outside the left set, whose end vertices
lie on `P` and whose inner vertices do not, cannot exist. -/
theorem no_seg_excursion (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P)
    (V : ℕ → Vtx h) (a : ℕ → D) {lo hi ilo ihi : ℕ} (hlh : lo < hi)
    (hVinj : ∀ x y, lo ≤ x → x ≤ hi → lo ≤ y → y ≤ hi → V x = V y → x = y)
    (ha : ∀ i, lo ≤ i → i < hi → (a i ∈ m.dom ∧ m.tree (a i) = true) ∧ vt h (a i) = V i ∧
      vt h (m.alp (a i)) = V (i + 1) ∧ ¬ leftDartSet h P (a i))
    (hilo : ilo ≤ P.length) (hihi : ihi ≤ P.length) (hpl : pv h P ilo = V lo)
    (hph : pv h P ihi = V hi)
    (hint : ∀ i, lo < i → i < hi → ∀ x, x ≤ P.length → pv h P x ≠ V i) : False := by
  have hne' : ilo ≠ ihi := by
    intro e
    subst e
    have := hVinj lo hi le_rfl hlh.le hlh.le le_rfl (hpl.symm.trans hph)
    omega
  have hnL : ∀ i, lo ≤ i → i < hi → ¬ leftDartSet h P (m.alp (a i)) := by
    intro i hi1 hi2 hl
    have := leftDartSet_alp h (h.alp_mem (ha i hi1 hi2).1.1) hl
    rw [h.alp_alp (ha i hi1 hi2).1.1] at this
    exact (ha i hi1 hi2).2.2.2 this
  have hne2 : ∀ i, lo ≤ i → i < hi → m.alp (a i) ≠ a i := fun i hi1 hi2 =>
    h.alp_ne_of_tree (ha i hi1 hi2).1.1 (ha i hi1 hi2).1.2
  have hM : 0 < hi - lo := by omega
  have key : ∀ c c', lo ≤ c → c < hi → lo ≤ c' → c' < hi → m.alp (a c') = a c → False := by
    intro c c' hc1 hc2 hc1' hc2' e
    have e1 : V (c' + 1) = V c := by
      rw [← (ha c' hc1' hc2').2.2.1, ← (ha c hc1 hc2).2.1, e]
    have e2 : V (c + 1) = V c' := by
      rw [← (ha c hc1 hc2).2.2.1, ← (ha c' hc1' hc2').2.1, ← e, h.alp_alp (ha c' hc1' hc2').1.1]
    have := hVinj _ _ (by omega) (by omega) (by omega) (by omega) e1
    have := hVinj _ _ (by omega) (by omega) (by omega) (by omega) e2
    omega
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · -- `T` is the reversed segment
    refine no_excursion h hP hne hs (k := ilo) (j := ihi) hlt hihi
      (T := (List.range (hi - lo)).map fun t => m.alp (a (hi - 1 - t))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro e
      have := congrArg List.length e
      simp at this
      omega
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      have ht := List.mem_range.1 ht
      refine ⟨h.alp_mem (ha _ (by omega) (by omega)).1.1, ?_⟩
      rw [h.alp_alp (ha _ (by omega) (by omega)).1.1]
      exact (hne2 _ (by omega) (by omega)).symm
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      have ht := List.mem_range.1 ht
      exact h.tree_alp (ha _ (by omega) (by omega)).1.1 (ha _ (by omega) (by omega)).1.2
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      have ht := List.mem_range.1 ht
      exact hnL _ (by omega) (by omega)
    · apply isChain_range_map
      intro t ht
      have h1 := (ha (hi - 1 - t) (by omega) (by omega)).2.1
      have h2 := (ha (hi - 1 - (t + 1)) (by omega) (by omega)).2.2.1
      change vt h (m.alp (m.alp (a (hi - 1 - t)))) = vt h (m.alp (a (hi - 1 - (t + 1))))
      rw [h.alp_alp (ha _ (by omega) (by omega)).1.1, h1, h2]
      congr 1
      omega
    · intro x hx
      rw [range_map_head? _ hM, Option.mem_def, Option.some.injEq] at hx
      subst hx
      rw [(ha (hi - 1 - 0) (by omega) (by omega)).2.2.1, hph]
      congr 1
      omega
    · intro x hx
      rw [List.getLast?_eq_getElem?, List.getElem?_map, List.length_map, List.length_range,
        List.getElem?_range (by omega), Option.map_some, Option.mem_def, Option.some.injEq] at hx
      subst hx
      rw [h.alp_alp (ha _ (by omega) (by omega)).1.1, (ha _ (by omega) (by omega)).2.1, hpl]
      congr 1
      omega
    · rw [List.map_map]
      refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range
      have hx' := List.mem_range.1 hx
      have hy' := List.mem_range.1 hy
      have e1 := (ha (hi - 1 - x) (by omega) (by omega)).2.2.1
      have e2 := (ha (hi - 1 - y) (by omega) (by omega)).2.2.1
      simp only [Function.comp] at hxy
      rw [e1, e2] at hxy
      have := hVinj _ _ (by omega) (by omega) (by omega) (by omega) hxy
      omega
    · intro x hx i hi1 hi2
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      have ht := List.mem_range.1 ht
      rw [(ha (hi - 1 - t) (by omega) (by omega)).2.2.1]
      intro e
      by_cases h0 : t = 0
      · subst h0
        have e' : pv h P i = pv h P ihi := by
          rw [show hi - 1 - 0 + 1 = hi by omega] at e
          exact e.symm.trans hph.symm
        have := pv_inj h hne hs (by omega) hihi e'
        omega
      · exact hint (hi - 1 - t + 1) (by omega) (by omega) i (by omega) e.symm
    · intro x hx hax
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      have ht := List.mem_range.1 ht
      rw [h.alp_alp (ha _ (by omega) (by omega)).1.1] at hax
      obtain ⟨t', ht', e⟩ := List.mem_map.1 hax
      have ht' := List.mem_range.1 ht'
      exact key _ _ (by omega) (by omega) (by omega) (by omega) e
  · -- `T` is the segment itself
    refine no_excursion h hP hne hs (k := ihi) (j := ilo) hgt hilo
      (T := (List.range (hi - lo)).map fun t => a (lo + t)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro e
      have := congrArg List.length e
      simp at this
      omega
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      have ht := List.mem_range.1 ht
      exact ⟨(ha _ (by omega) (by omega)).1.1, hne2 _ (by omega) (by omega)⟩
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      have ht := List.mem_range.1 ht
      exact (ha _ (by omega) (by omega)).1.2
    · intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      have ht := List.mem_range.1 ht
      exact (ha _ (by omega) (by omega)).2.2.2
    · apply isChain_range_map
      intro t ht
      have h1 := (ha (lo + t) (by omega) (by omega)).2.2.1
      have h2 := (ha (lo + (t + 1)) (by omega) (by omega)).2.1
      change vt h (m.alp (a (lo + t))) = vt h (a (lo + (t + 1)))
      rw [h1, h2]
      congr 1
    · intro x hx
      rw [range_map_head? _ hM, Option.mem_def, Option.some.injEq] at hx
      subst hx
      rw [(ha (lo + 0) (by omega) (by omega)).2.1, hpl, Nat.add_zero]
    · intro x hx
      rw [List.getLast?_eq_getElem?, List.getElem?_map, List.length_map, List.length_range,
        List.getElem?_range (by omega), Option.map_some, Option.mem_def, Option.some.injEq] at hx
      subst hx
      rw [(ha _ (by omega) (by omega)).2.2.1, hph]
      congr 1
      omega
    · rw [List.map_map]
      refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range
      have hx' := List.mem_range.1 hx
      have hy' := List.mem_range.1 hy
      have e1 := (ha (lo + x) (by omega) (by omega)).2.1
      have e2 := (ha (lo + y) (by omega) (by omega)).2.1
      simp only [Function.comp] at hxy
      rw [e1, e2] at hxy
      have := hVinj _ _ (by omega) (by omega) (by omega) (by omega) hxy
      omega
    · intro x hx i hi1 hi2
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      have ht := List.mem_range.1 ht
      rw [(ha (lo + t) (by omega) (by omega)).2.1]
      intro e
      by_cases h0 : t = 0
      · subst h0
        have e' : pv h P i = pv h P ilo := by
          rw [Nat.add_zero] at e
          exact e.symm.trans hpl.symm
        have := pv_inj h hne hs (by omega) hilo e'
        omega
      · exact hint (lo + t) (by omega) (by omega) i (by omega) e.symm
    · intro x hx hax
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      have ht := List.mem_range.1 ht
      obtain ⟨t', ht', e⟩ := List.mem_map.1 hax
      have ht' := List.mem_range.1 ht'
      exact key _ _ (by omega) (by omega) (by omega) (by omega) e.symm

end Gen

/-! ### Runs along a path -/

section Runs

theorem run_const {N : ℕ} (Pv Lf : ℕ → Prop)
    (hprop : ∀ i, 1 ≤ i → i < N → ¬ Pv i → (Lf (i - 1) ↔ Lf i)) {a b : ℕ} (hab : a ≤ b)
    (hb : b < N) (hno : ∀ i, a < i → i ≤ b → ¬ Pv i) : Lf a ↔ Lf b := by
  induction b, hab using Nat.le_induction with
  | base => exact Iff.rfl
  | succ b hab ih =>
    have := hprop (b + 1) (by omega) hb (hno (b + 1) (by omega) le_rfl)
    rw [Nat.add_sub_cancel] at this
    exact (ih (by omega) (fun i hi1 hi2 => hno i hi1 (by omega))).trans this

theorem exists_left (Pv : ℕ → Prop) (j : ℕ) :
    (∃ lo, lo ≤ j ∧ Pv lo ∧ ∀ i, lo < i → i ≤ j → ¬ Pv i) ∨ ∀ i, i ≤ j → ¬ Pv i := by
  classical
  induction j with
  | zero =>
    by_cases h0 : Pv 0
    · exact Or.inl ⟨0, le_rfl, h0, fun i hi1 hi2 => by omega⟩
    · exact Or.inr fun i hi => by
        obtain rfl : i = 0 := by omega
        exact h0
  | succ j ih =>
    by_cases hj : Pv (j + 1)
    · exact Or.inl ⟨j + 1, le_rfl, hj, fun i hi1 hi2 => by omega⟩
    · rcases ih with ⟨lo, hlo, hP, hno⟩ | hall
      · exact Or.inl ⟨lo, by omega, hP, fun i hi1 hi2 => by
          rcases Nat.lt_or_ge i (j + 1) with h1 | h1
          · exact hno i hi1 (by omega)
          · obtain rfl : i = j + 1 := by omega
            exact hj⟩
      · exact Or.inr fun i hi => by
          rcases Nat.lt_or_ge i (j + 1) with h1 | h1
          · exact hall i (by omega)
          · obtain rfl : i = j + 1 := by omega
            exact hj

theorem exists_right (Pv : ℕ → Prop) (j N : ℕ) :
    (∃ hi, j < hi ∧ hi ≤ N ∧ Pv hi ∧ ∀ i, j < i → i < hi → ¬ Pv i) ∨
      ∀ i, j < i → i ≤ N → ¬ Pv i := by
  classical
  by_cases hex : ∃ hi, j < hi ∧ hi ≤ N ∧ Pv hi
  · refine Or.inl ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2.1,
      (Nat.find_spec hex).2.2, fun i hi1 hi2 hP => ?_⟩
    exact Nat.find_min hex hi2 ⟨hi1, by have := (Nat.find_spec hex).2.1; omega, hP⟩
  · exact Or.inr fun i hi1 hi2 hP => hex ⟨i, hi1, hi2, hP⟩

end Runs

section Gen

variable {D : Type} [DecidableEq D] {m : MData D} (h : m.IsMullin) {P : List D}

/-- off `P`, membership in the left set is constant on a vertex -/
theorem left_iff_of_nonP (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P) {x y : D}
    (hx : x ∈ m.dom) (hy : y ∈ m.dom) (hv : vt h x = vt h y)
    (hno : ¬ ∃ i, i ≤ P.length ∧ pv h P i = vt h x) :
    leftDartSet h P x ↔ leftDartSet h P y := by
  constructor
  · intro hl
    by_contra hn
    exact hno (sep_lr_gen h hP hne hs hx hy hl hn hv)
  · intro hl
    by_contra hn
    exact hno (by
      obtain ⟨i, hi, he⟩ := sep_lr_gen h hP hne hs hy hx hl hn hv.symm
      exact ⟨i, hi, he.trans hv.symm⟩)

/-- **the tree path lemma**: every edge of a simple path of the tree graph between two vertices of
the left cut map is an edge of the left cut map (it has a tree dart in the left set) -/
theorem tree_path_left_edges (hP : IsPath12 m P) (hne : P ≠ []) (hs : PSimple h P)
    {u w : Vtx h} (hu : ∃ z ∈ m.dom, leftDartSet h P z ∧ vt h z = u)
    (hw : ∃ z ∈ m.dom, leftDartSet h P z ∧ vt h z = w)
    (p : (treeGraph h).Walk u w) (hp : p.IsPath) :
    ∀ j, j < p.length → ∃ a ∈ trS m, vt h a = p.getVert j ∧
      vt h (m.alp a) = p.getVert (j + 1) ∧ leftDartSet h P a := by
  classical
  have : Nonempty D := ⟨m.c1⟩
  set N := p.length with hN
  have hadj : ∀ i, i < N → ∃ a, a ∈ trS m ∧ vt h a = p.getVert i ∧
      vt h (m.alp a) = p.getVert (i + 1) := by
    intro i hi
    have hA := p.adj_getVert_succ hi
    unfold treeGraph at hA
    rw [SimpleGraph.fromRel_adj] at hA
    rcases hA.2 with h1 | h1
    · obtain ⟨a, ha, h2, h3⟩ := (treeAdj_iff h _ _).1 h1
      exact ⟨a, ha, h2, h3⟩
    · obtain ⟨a, ha, h2, h3⟩ := (treeAdj_iff h _ _).1 h1
      refine ⟨m.alp a, alp_mem_trS h ha, h3, ?_⟩
      rw [h.alp_alp (mem_trS.1 ha).1]
      exact h2
  choose! a ha using hadj
  set V : ℕ → Vtx h := p.getVert with hV
  set n := P.length with hn
  let Pv : ℕ → Prop := fun i => ∃ x, x ≤ n ∧ pv h P x = V i
  let Lf : ℕ → Prop := fun i => leftDartSet h P (a i)
  have hdom : ∀ i, i < N → a i ∈ m.dom := fun i hi => (mem_trS.1 (ha i hi).1).1
  have hLalp : ∀ i, i < N → (leftDartSet h P (m.alp (a i)) ↔ Lf i) := by
    intro i hi
    constructor
    · intro hl
      have := leftDartSet_alp h (h.alp_mem (hdom i hi)) hl
      rwa [h.alp_alp (hdom i hi)] at this
    · intro hl
      exact leftDartSet_alp h (hdom i hi) hl
  have hprop : ∀ i, 1 ≤ i → i < N → ¬ Pv i → (Lf (i - 1) ↔ Lf i) := by
    intro i hi1 hi2 hnP
    have e1 := (ha (i - 1) (by omega)).2.2
    rw [Nat.sub_add_cancel hi1] at e1
    have e2 := (ha i hi2).2.1
    have hx : m.alp (a (i - 1)) ∈ m.dom := h.alp_mem (hdom (i - 1) (by omega))
    have hy := hdom i hi2
    have hv : vt h (m.alp (a (i - 1))) = vt h (a i) := by rw [e1, e2]
    have := left_iff_of_nonP h hP hne hs hx hy hv (by rw [e1]; exact hnP)
    exact (hLalp (i - 1) (by omega)).symm.trans this
  have hinj := hp.getVert_injOn
  have hall : ∀ j, j < N → Lf j := by
    intro j hj
    by_contra hnl
    rcases exists_left Pv j with ⟨lo, hlo, hPlo, hnoL⟩ | hnoL
    · rcases exists_right Pv j N with ⟨hi, hjh, hhN, hPhi, hnoR⟩ | hnoR
      · have hconst : ∀ i, lo ≤ i → i < hi → ¬ Lf i := by
          intro i hi1 hi2
          rcases Nat.lt_or_ge j i with h1 | h1
          · exact fun hl => hnl ((run_const Pv Lf hprop h1.le (by omega)
              (fun i' hi1' hi2' => hnoR i' hi1' (by omega))).2 hl)
          · exact fun hl => hnl ((run_const Pv Lf hprop h1 hj
              (fun i' hi1' hi2' => hnoL i' (by omega) hi2')).1 hl)
        obtain ⟨ilo, hilo, hpl⟩ := hPlo
        obtain ⟨ihi, hihi, hph⟩ := hPhi
        refine no_seg_excursion h hP hne hs V a (lo := lo) (hi := hi) (ilo := ilo) (ihi := ihi)
          (by omega) (fun x y hx1 hx2 hy1 hy2 hxy => hinj (by simp only [Set.mem_ofPred_eq]; omega)
            (by simp only [Set.mem_ofPred_eq]; omega) hxy) ?_ hilo hihi hpl hph ?_
        · intro i hi1 hi2
          have hi3 : i < N := by omega
          have := ha i hi3
          exact ⟨mem_trS.1 this.1, this.2.1, this.2.2, hconst i hi1 hi2⟩
        · intro i hi1 hi2 x hx e
          rcases Nat.lt_or_ge j i with h1 | h1
          · exact hnoR i h1 hi2 ⟨x, hx, e⟩
          · exact hnoL i hi1 h1 ⟨x, hx, e⟩
      · -- no vertex of `P` after `j`: the last vertex `w` is off `P` but has a dart of `DL`
        have h1 : ¬ Lf (N - 1) := fun hl => hnl ((run_const Pv Lf hprop (a := j) (b := N - 1)
          (by omega) (by omega) (fun i hi1 hi2 => hnoR i hi1 (by omega))).2 hl)
        have e1 := (ha (N - 1) (by omega)).2.2
        rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at e1
        obtain ⟨z, hz, hzl, hzv⟩ := hw
        have hVN : V N = w := p.getVert_length
        have hy : m.alp (a (N - 1)) ∈ m.dom := h.alp_mem (hdom (N - 1) (by omega))
        have hyn : ¬ leftDartSet h P (m.alp (a (N - 1))) := fun hl =>
          h1 ((hLalp (N - 1) (by omega)).1 hl)
        have hv : vt h z = vt h (m.alp (a (N - 1))) := by rw [hzv, e1, hVN]
        obtain ⟨x, hx, ex⟩ := sep_lr_gen h hP hne hs hz hy hzl hyn hv
        exact hnoR N hj le_rfl ⟨x, hx, by rw [ex, hzv, ← hVN]⟩
    · -- no vertex of `P` up to `j`: the first vertex `u` is off `P` but has a dart of `DL`
      have h1 : ¬ Lf 0 := fun hl => hnl ((run_const Pv Lf hprop (a := 0) (b := j) (by omega) hj
        (fun i hi1 hi2 => hnoL i hi2)).1 hl)
      obtain ⟨z, hz, hzl, hzv⟩ := hu
      have hV0 : V 0 = u := p.getVert_zero
      have hy := hdom 0 (by omega)
      have hv : vt h z = vt h (a 0) := by rw [hzv, (ha 0 (by omega)).2.1, hV0]
      obtain ⟨x, hx, ex⟩ := sep_lr_gen h hP hne hs hz hy hzl h1 hv
      exact hnoL 0 (by omega) ⟨x, hx, by rw [ex, hzv, ← hV0]⟩
  intro j hj
  exact ⟨a j, (ha j hj).1, (ha j hj).2.1, (ha j hj).2.2, hall j hj⟩

end Gen

end DirectedUST.Internal
