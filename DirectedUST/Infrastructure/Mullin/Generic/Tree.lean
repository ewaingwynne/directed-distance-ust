module

public import DirectedUST.Frozen.MullinMap.MData_IsMullin
public import DirectedUST.Frozen.MullinMap.MData_size
public import DirectedUST.Infrastructure.Mullin.Generic.OrbCount

/-!
# Basic laws of an intrinsic Mullin datum, the tree `T`, and the size (packet C2-A)

Consequences of `MData.IsMullin` that only use the rotation-system laws and the tree conjuncts:
`sig`, `sigInv`, `alp`, `phi` and `cstep` are permutations of the dart list, `treeReach` is the
set of darts joined to `c1` by the steps "rotate" and "cross a tree edge" (`TStep`), the arc
`ba` has at most `E_T` darts (`E_T` = number of tree edges), and `size = |dom| - |ba| > 0`.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {D : Type} [DecidableEq D] {m : MData D}

/-! ### Parity -/

theorem even_card_of_involution {α : Type*} [DecidableEq α] (s : Finset α) (g : α → α)
    (hmem : ∀ a ∈ s, g a ∈ s) (hinv : ∀ a ∈ s, g (g a) = a) (hne : ∀ a ∈ s, g a ≠ a) :
    Even s.card := by
  have h : ∑ x ∈ s, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun a _ => g a) (fun a _ => by decide)
      (fun a ha _ => hne a ha) (fun a ha => hmem a ha) (fun a ha => hinv a ha)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h

end DirectedUST.Mullin

namespace DirectedUST.MData.IsMullin

open DirectedUST DirectedUST.Mullin

variable {D : Type} [DecidableEq D] {m : MData D}

/-! ### Accessors for `IsMullin` -/

theorem nodup (h : m.IsMullin) : m.dom.Nodup := h.1

theorem alp_mem (h : m.IsMullin) {d : D} (hd : d ∈ m.dom) : m.alp d ∈ m.dom :=
  (h.2.1 d hd).1
theorem sig_mem (h : m.IsMullin) {d : D} (hd : d ∈ m.dom) : m.sig d ∈ m.dom :=
  (h.2.1 d hd).2.1
theorem sigInv_mem (h : m.IsMullin) {d : D} (hd : d ∈ m.dom) : m.sigInv d ∈ m.dom :=
  (h.2.1 d hd).2.2.1
theorem alp_alp (h : m.IsMullin) {d : D} (hd : d ∈ m.dom) : m.alp (m.alp d) = d :=
  (h.2.1 d hd).2.2.2.1
theorem sig_sigInv (h : m.IsMullin) {d : D} (hd : d ∈ m.dom) :
    m.sig (m.sigInv d) = d := (h.2.1 d hd).2.2.2.2.1
theorem sigInv_sig (h : m.IsMullin) {d : D} (hd : d ∈ m.dom) :
    m.sigInv (m.sig d) = d := (h.2.1 d hd).2.2.2.2.2

theorem tree_alp (h : m.IsMullin) {d : D} (hd : d ∈ m.dom) (ht : m.tree d = true) :
    m.tree (m.alp d) = true := ((h.2.2.2.1) d hd ht).1
theorem alp_ne_of_tree (h : m.IsMullin) {d : D} (hd : d ∈ m.dom)
    (ht : m.tree d = true) : m.alp d ≠ d := ((h.2.2.2.1) d hd ht).2

theorem c1_mem (h : m.IsMullin) : m.c1 ∈ m.dom := h.2.2.2.2.2.2.1
theorem c2_mem (h : m.IsMullin) : m.c2 ∈ m.dom := h.2.2.2.2.2.2.2.1
theorem c2_mem_orbit (h : m.IsMullin) : m.c2 ∈ m.orbit m.phi m.c1 :=
  h.2.2.2.2.2.2.2.2.1
theorem tree_baSeg (h : m.IsMullin) : ∀ d ∈ m.baSeg, m.tree d = true :=
  h.2.2.2.2.2.2.2.2.2.1
theorem baSeg_keys_nodup (h : m.IsMullin) :
    ((m.baSeg.map (m.orbKey m.sig)) ++
      (match m.baSeg.getLast? with
       | some d => [m.orbKey m.sig (m.alp d)]
       | none => [])).Nodup := h.2.2.2.2.2.2.2.2.2.2.1
theorem treeReach_complete (h : m.IsMullin) : ∀ d ∈ m.dom, d ∈ m.treeReach :=
  h.2.2.2.2.2.1
theorem card_tree (h : m.IsMullin) :
    (m.dom.filter fun d => m.tree d).length / 2 + 1 = m.orbCount m.sig := h.2.2.2.2.1

/-! ### Permutations -/

theorem permOn_sig (h : m.IsMullin) : PermOn m m.sig :=
  ⟨fun _ hd => h.sig_mem hd, fun d hd e he hde => by
    rw [← h.sigInv_sig hd, hde, h.sigInv_sig he]⟩

theorem permOn_sigInv (h : m.IsMullin) : PermOn m m.sigInv :=
  ⟨fun _ hd => h.sigInv_mem hd, fun d hd e he hde => by
    rw [← h.sig_sigInv hd, hde, h.sig_sigInv he]⟩

theorem permOn_alp (h : m.IsMullin) : PermOn m m.alp :=
  ⟨fun _ hd => h.alp_mem hd, fun d hd e he hde => by
    rw [← h.alp_alp hd, hde, h.alp_alp he]⟩

theorem permOn_phi (h : m.IsMullin) : PermOn m m.phi :=
  ⟨fun _ hd => h.sig_mem (h.alp_mem hd), fun d hd e he hde =>
    h.permOn_alp.2 d hd e he (h.permOn_sig.2 _ (h.alp_mem hd) _ (h.alp_mem he) hde)⟩

theorem permOn_cstep (h : m.IsMullin) : PermOn m m.cstep := by
  refine ⟨fun d hd => ?_, fun d hd e he hde => ?_⟩
  · unfold MData.cstep
    split_ifs
    · exact h.sigInv_mem (h.alp_mem hd)
    · exact h.sigInv_mem hd
  · have hs := h.permOn_sigInv.2
    unfold MData.cstep at hde
    by_cases hdt : m.tree d = true <;> by_cases het : m.tree e = true
    · simp only [hdt, het, ↓reduceIte] at hde
      exact h.permOn_alp.2 d hd e he (hs _ (h.alp_mem hd) _ (h.alp_mem he) hde)
    · simp only [hdt, het, ↓reduceIte] at hde
      have := hs _ (h.alp_mem hd) _ he hde
      exact absurd (this ▸ h.tree_alp hd hdt) het
    · simp only [hdt, het, ↓reduceIte] at hde
      have := hs _ hd _ (h.alp_mem he) hde
      exact absurd (this ▸ h.tree_alp he het) hdt
    · simp only [hdt, het, ↓reduceIte] at hde
      exact hs _ hd _ he hde


/-! ### The arc `ba` and the size -/

theorem baSeg_subset_dom (h : m.IsMullin) {d : D} (hd : d ∈ m.baSeg) : d ∈ m.dom := by
  unfold MData.baSeg at hd
  obtain ⟨k, -, rfl⟩ := mem_iterList.1 (List.mem_of_mem_take hd)
  exact h.permOn_phi.iterate_mem h.c1_mem k

theorem baSeg_nodup (h : m.IsMullin) : m.baSeg.Nodup :=
  List.Nodup.of_map _ (List.nodup_append.1 h.baSeg_keys_nodup).1

theorem length_filter_eq_card {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (q : α → Prop) [DecidablePred q] :
    (l.filter fun a => decide (q a)).length = (l.toFinset.filter q).card := by
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext a
  simp

/-- The arc `ba` has at most `E_T` darts, where `E_T` is the number of tree edges. -/
theorem baSeg_length_le (h : m.IsMullin) :
    m.baSeg.length ≤ (m.dom.filter fun d => m.tree d).length / 2 := by
  have hk := h.baSeg_keys_nodup
  have hV := h.card_tree
  rcases hl : m.baSeg.getLast? with _ | d
  · rw [List.getLast?_eq_none_iff] at hl
    simp [hl]
  · rw [hl] at hk
    simp only at hk
    have hdmem : d ∈ m.baSeg := List.mem_of_getLast? hl
    have hsub : (m.baSeg.map (m.orbKey m.sig) ++ [m.orbKey m.sig (m.alp d)]).toFinset ⊆
        (m.dom.map (m.orbKey m.sig)).toFinset := by
      intro n hn
      simp only [List.mem_toFinset, List.mem_append, List.mem_map, List.mem_singleton] at hn ⊢
      rcases hn with ⟨x, hx, rfl⟩ | rfl
      · exact ⟨x, baSeg_subset_dom h hx, rfl⟩
      · exact ⟨m.alp d, h.alp_mem (baSeg_subset_dom h hdmem), rfl⟩
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hk] at hcard
    have hoc : m.orbCount m.sig = (m.dom.map (m.orbKey m.sig)).toFinset.card := by
      unfold MData.orbCount
      exact length_eraseDups_eq_card _
    simp only [List.length_append, List.length_map, List.length_singleton] at hcard
    omega

theorem even_length_filter_alp_ne (h : m.IsMullin) :
    Even (m.dom.filter fun d => decide (m.alp d ≠ d)).length := by
  rw [length_filter_eq_card h.nodup (fun d => m.alp d ≠ d)]
  refine even_card_of_involution _ m.alp ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq] at ha ⊢
    refine ⟨h.alp_mem ha.1, ?_⟩
    rw [h.alp_alp ha.1]
    exact fun e => ha.2 e.symm
  · intro a ha
    simp only [Finset.mem_filter, List.mem_toFinset] at ha
    exact h.alp_alp ha.1
  · intro a ha
    simp only [Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq] at ha
    exact ha.2

theorem length_dom_eq (h : m.IsMullin) :
    (m.dom.filter fun d => decide (m.alp d ≠ d)).length +
      (m.dom.filter fun d => decide (m.alp d = d)).length = m.dom.length := by
  have h1 := List.length_eq_length_filter_add (l := m.dom) (fun d => decide (m.alp d ≠ d))
  have h2 : (m.dom.filter fun d => !decide (m.alp d ≠ d)) =
      (m.dom.filter fun d => decide (m.alp d = d)) := by
    apply List.filter_congr
    intro x _
    simp
  rw [h2] at h1
  omega

/-- The size is the number of darts minus the length of `ba`. -/
theorem size_eq (h : m.IsMullin) : m.size = m.dom.length - m.baSeg.length := by
  have h1 := length_dom_eq h
  obtain ⟨k, hk⟩ := even_length_filter_alp_ne h
  unfold MData.size
  omega

/-- `size` is positive. -/
theorem size_pos_aux (h : m.IsMullin) : 0 < m.size := by
  have h1 := baSeg_length_le h
  have h2 : (m.dom.filter fun d => m.tree d).length ≤ m.dom.length := List.length_filter_le _ _
  have h3 : 0 < m.dom.length := List.length_pos_of_mem h.c1_mem
  rw [size_eq h]
  omega

end DirectedUST.MData.IsMullin

namespace DirectedUST.Mullin

variable {D : Type} [DecidableEq D] {m : MData D}

/-- `sig` is a permutation of the dart list. -/
theorem IsMullin.permOn_sig (h : m.IsMullin) : PermOn m m.sig := MData.IsMullin.permOn_sig h

/-- `size` is positive. -/
theorem IsMullin.size_pos (h : m.IsMullin) : 0 < m.size := MData.IsMullin.size_pos_aux h

/-- `cstep` is a permutation of the dart list. -/
theorem IsMullin.permOn_cstep (h : m.IsMullin) : PermOn m m.cstep :=
  MData.IsMullin.permOn_cstep h


/-! ### Tree reachability -/

/-- One step of tree connectivity: rotate around the vertex, or cross a tree edge. -/
def TStep (m : MData D) (a b : D) : Prop := b = m.sig a ∨ (m.tree a = true ∧ b = m.alp a)

/-- `b` is joined to `a` by rotations and tree edges. -/
def TConn (m : MData D) : D → D → Prop := Relation.ReflTransGen (TStep m)

/-- One round of the closure computed by `treeReach`. -/
def reachStep (m : MData D) (S : List D) : List D :=
  (S ++ ((S.filter fun d => m.tree d).map m.alp).flatMap (m.orbit m.sig)).eraseDups

theorem treeReach_eq (m : MData D) :
    m.treeReach = (reachStep m)^[m.dom.length] (m.orbit m.sig m.c1) := rfl

theorem mem_reachStep {S : List D} {x : D} :
    x ∈ reachStep m S ↔ x ∈ S ∨ ∃ s ∈ S, m.tree s = true ∧ x ∈ m.orbit m.sig (m.alp s) := by
  unfold reachStep
  simp only [List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter]
  constructor
  · rintro (h | ⟨y, ⟨s, ⟨hs, hts⟩, rfl⟩, hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, hts, hx⟩
  · rintro (h | ⟨s, hs, hts, hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨m.alp s, ⟨s, ⟨hs, hts⟩, rfl⟩, hx⟩

theorem mem_orbit_exists {f : D → D} {x y : D} (hy : y ∈ m.orbit f x) : ∃ k, f^[k] x = y := by
  unfold MData.orbit at hy
  obtain ⟨k, -, hk⟩ := mem_iterList.1 hy
  exact ⟨k, hk⟩

theorem tconn_sig_iterate (a : D) (k : ℕ) : TConn m a (m.sig^[k] a) := by
  induction k with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.tail (Or.inl rfl)

/-- Soundness of `treeReach`: every dart listed is joined to `c1`. -/
theorem tconn_of_mem_treeReach {d : D} (hd : d ∈ m.treeReach) : TConn m m.c1 d := by
  have key : ∀ n, ∀ x ∈ (reachStep m)^[n] (m.orbit m.sig m.c1), TConn m m.c1 x := by
    intro n
    induction n with
    | zero =>
      intro x hx
      obtain ⟨k, rfl⟩ := mem_orbit_exists hx
      exact tconn_sig_iterate _ k
    | succ n ih =>
      intro x hx
      rw [Function.iterate_succ_apply'] at hx
      rcases mem_reachStep.1 hx with hx | ⟨s, hs, hts, hx⟩
      · exact ih x hx
      · obtain ⟨k, rfl⟩ := mem_orbit_exists hx
        have h1 : TConn m m.c1 (m.alp s) := (ih s hs).tail (Or.inr ⟨hts, rfl⟩)
        exact h1.trans (tconn_sig_iterate _ k)
  exact key _ d hd

/-- Completeness of `treeReach`: it contains every dart joined to `c1` (the fuel `|dom|` suffices). -/
theorem mem_treeReach_of_tconn (h : m.IsMullin) {d : D} (hd : TConn m m.c1 d) :
    d ∈ m.treeReach := by
  set S : ℕ → List D := fun n => (reachStep m)^[n] (m.orbit m.sig m.c1) with hS
  have hSsucc : ∀ n, S (n + 1) = reachStep m (S n) := fun n => by
    simp only [hS]; rw [Function.iterate_succ_apply']
  have hmono : ∀ n, ∀ x ∈ S n, x ∈ S (n + 1) := fun n x hx => by
    rw [hSsucc]; exact mem_reachStep.2 (Or.inl hx)
  have hmono' : ∀ n x, x ∈ m.orbit m.sig m.c1 → x ∈ S n := by
    intro n
    induction n with
    | zero => intro x hx; exact hx
    | succ n ih => intro x hx; exact hmono n x (ih x hx)
  -- invariants
  have hinv : ∀ n, ∀ x ∈ S n, x ∈ m.dom ∧ m.sig x ∈ S n := by
    intro n
    induction n with
    | zero =>
      intro x hx
      obtain ⟨k, rfl⟩ := mem_orbit_exists hx
      refine ⟨h.permOn_sig.iterate_mem h.c1_mem k, ?_⟩
      show m.sig (m.sig^[k] m.c1) ∈ m.orbit m.sig m.c1
      rw [← Function.iterate_succ_apply' m.sig k]
      exact iterate_mem_orbit h.nodup h.permOn_sig h.c1_mem _
    | succ n ih =>
      intro x hx
      rw [hSsucc] at hx ⊢
      rcases mem_reachStep.1 hx with hx | ⟨s, hs, hts, hx⟩
      · exact ⟨(ih x hx).1, mem_reachStep.2 (Or.inl (ih x hx).2)⟩
      · have hsd := (ih s hs).1
        have had := h.alp_mem hsd
        obtain ⟨k, rfl⟩ := mem_orbit_exists hx
        refine ⟨h.permOn_sig.iterate_mem had k, mem_reachStep.2 (Or.inr ⟨s, hs, hts, ?_⟩)⟩
        rw [← Function.iterate_succ_apply' m.sig k]
        exact iterate_mem_orbit h.nodup h.permOn_sig had _
  have hcl : ∀ n, (∀ x, x ∈ reachStep m (S n) → x ∈ S n) ∨ n + 1 ≤ (S n).toFinset.card := by
    intro n
    induction n with
    | zero =>
      right
      have : m.c1 ∈ S 0 := iterate_mem_orbit h.nodup h.permOn_sig h.c1_mem 0
      simpa using Finset.card_pos.2 ⟨m.c1, List.mem_toFinset.2 this⟩
    | succ n ih =>
      by_cases hc : ∀ x, x ∈ reachStep m (S n) → x ∈ S n
      · left
        have heq : ∀ x, x ∈ S (n + 1) ↔ x ∈ S n := fun x =>
          ⟨fun hx => by rw [hSsucc] at hx; exact hc x hx, hmono n x⟩
        intro x hx
        rw [heq]
        have : x ∈ reachStep m (S n) := by
          rcases mem_reachStep.1 hx with hx | ⟨s, hs, hts, hx⟩
          · exact mem_reachStep.2 (Or.inl ((heq x).1 hx))
          · exact mem_reachStep.2 (Or.inr ⟨s, (heq s).1 hs, hts, hx⟩)
        exact hc x this
      · right
        have hn : n + 1 ≤ (S n).toFinset.card := ih.resolve_left hc
        push Not at hc
        obtain ⟨x, hx1, hx2⟩ := hc
        have hsub : (S n).toFinset ⊂ (S (n + 1)).toFinset := by
          refine Finset.ssubset_iff_of_subset (fun y hy => ?_) |>.2 ⟨x, ?_, ?_⟩
          · exact List.mem_toFinset.2 (hmono n y (List.mem_toFinset.1 hy))
          · exact List.mem_toFinset.2 (by rw [hSsucc]; exact hx1)
          · exact fun hh => hx2 (List.mem_toFinset.1 hh)
        have := Finset.card_lt_card hsub
        omega
  have hclosed : ∀ x, x ∈ reachStep m (S m.dom.length) → x ∈ S m.dom.length := by
    rcases hcl m.dom.length with hc | hc
    · exact hc
    · exfalso
      have hsub : (S m.dom.length).toFinset ⊆ m.dom.toFinset := fun y hy =>
        List.mem_toFinset.2 ((hinv _ y (List.mem_toFinset.1 hy)).1)
      have := Finset.card_le_card hsub
      have := List.toFinset_card_le m.dom
      omega
  have hmain : ∀ x, TConn m m.c1 x → x ∈ S m.dom.length := by
    intro x hx
    induction hx with
    | refl => exact hmono' _ _ (iterate_mem_orbit h.nodup h.permOn_sig h.c1_mem 0)
    | @tail b c _ hstep ih =>
      rcases hstep with rfl | ⟨htb, rfl⟩
      · exact (hinv _ b ih).2
      · apply hclosed
        refine mem_reachStep.2 (Or.inr ⟨b, ih, htb, ?_⟩)
        exact iterate_mem_orbit h.nodup h.permOn_sig (h.alp_mem (hinv _ b ih).1) 0
  exact hmain d hd

theorem treeReach_iff (h : m.IsMullin) {d : D} : d ∈ m.treeReach ↔ TConn m m.c1 d :=
  ⟨tconn_of_mem_treeReach, mem_treeReach_of_tconn h⟩

/-- Every dart of an intrinsic Mullin datum is joined to `c1` by rotations and tree edges. -/
theorem tconn_of_mem_dom (h : m.IsMullin) {d : D} (hd : d ∈ m.dom) : TConn m m.c1 d :=
  tconn_of_mem_treeReach (h.treeReach_complete d hd)


end DirectedUST.Mullin
