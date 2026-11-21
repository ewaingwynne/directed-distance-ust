module

public import DirectedUST.Infrastructure.Mullin.Orientation.NoCwCycle

/-!
# Lemma 2.12: the orientation is characterized by (1)-(4) (packet TP3)
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {D : Type} [DecidableEq D] {m : MData D}

theorem alp_baSeg_ne_baSeg (h : m.IsMullin) {b b' : D} (hb : b ∈ m.baSeg)
    (hb' : b' ∈ m.baSeg) : m.alp b ≠ b' := by
  obtain ⟨L, hL, hLN, hba, hphiL, hne⟩ := ba_spec h
  rw [hba] at hb hb'
  obtain ⟨j, hj, rfl⟩ := mem_iterList.1 hb
  obtain ⟨s, hs, rfl⟩ := mem_iterList.1 hb'
  exact alp_ba_ne h hba hj hs

/-- the requirements (1)-(4) of Lemma 2.12 on a set `E` of darts -/
structure IsOrientationL212 (h : m.IsMullin) (E : D → Prop) : Prop where
  subset : ∀ x, E x → x ∈ m.dom ∧ m.alp x ≠ x
  tree_off_ba : ∀ x ∈ m.dom, m.tree x = true → x ∉ m.baSeg → m.alp x ∉ m.baSeg → E x
  ba_single : ∀ x ∈ m.baSeg, E x ∧ ¬ E (m.alp x)
  nontree_single : ∀ x ∈ m.dom, m.tree x = false → m.alp x ≠ x → (E x ↔ ¬ E (m.alp x))
  no_cw : ∀ C, IsSimpleCycle h C → (∀ x ∈ C, E x) → ¬ IsCW h C

theorem orient_isOrientationL212 (h : m.IsMullin) :
    IsOrientationL212 h (· ∈ m.orient) := by
  have hmem : ∀ x, x ∈ m.orient ↔ x ∈ m.dom ∧
      (if m.tree x then (m.baSeg.contains x || !m.baSeg.contains (m.alp x))
        else m.alp x ≠ x && decide (m.contour.idxOf x < m.contour.idxOf (m.alp x))) = true := by
    intro x
    unfold MData.orient
    simp only [List.mem_filter]
  refine ⟨?_, ?_, ?_, ?_, fun C hC hE => no_cw_cycle h hC hE⟩
  · intro x hx
    obtain ⟨hd, hx⟩ := (hmem x).1 hx
    refine ⟨hd, ?_⟩
    by_cases ht : m.tree x = true
    · exact h.alp_ne_of_tree hd ht
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        decide_not] at hx
      simpa using hx.1
  · intro x hd ht hb hab
    refine (hmem x).2 ⟨hd, ?_⟩
    simp [ht, hab]
  · intro x hx
    have hd := h.baSeg_subset_dom hx
    have ht := h.tree_baSeg x hx
    have hab : m.alp x ∉ m.baSeg := fun hb => alp_baSeg_ne_baSeg h hx hb rfl
    refine ⟨(hmem x).2 ⟨hd, ?_⟩, fun hE => ?_⟩
    · simp [ht, hx]
    · obtain ⟨-, hE⟩ := (hmem _).1 hE
      simp [h.tree_alp hd ht, hab, h.alp_alp hd, hx] at hE
  · intro x hd ht hne
    have hd' := h.alp_mem hd
    have hnt : m.tree (m.alp x) = false := (Recon.tree_alp m h hd).trans ht
    have hxn : x ∈ ntS m := mem_ntS.2 ⟨hd, ht, hne⟩
    obtain ⟨-, -, -, -, hne'⟩ := nt_pos h hxn
    have hne2 : m.contour.idxOf x ≠ m.contour.idxOf (m.alp x) := hne'
    rw [hmem, hmem]
    simp only [ht, hnt, hd, hd', true_and, Bool.false_eq_true, ↓reduceIte, h.alp_alp hd,
      Bool.and_eq_true, decide_eq_true_eq, decide_not, ne_eq]
    simp only [hne, decide_false, Bool.not_false, true_and]
    rcases Nat.lt_or_gt_of_ne hne2 with h3 | h3
    · simp [h3, Nat.not_lt.2 h3.le]
    · have hne4 : x ≠ m.alp x := fun e => hne e.symm
      simp [h3, Nat.not_lt.2 h3.le, hne4]


/-! ### Fundamental cycles of a non-tree edge -/

theorem walk_support_eq_cons {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support = u :: p.support.tail := by
  cases p <;> simp

/-- the dart list of a walk of the tree `T` -/
theorem exists_walk_darts (h : m.IsMullin) {u v : Vtx h} (w : (treeGraph h).Walk u v) :
    ∃ P : List D, (∀ x ∈ P, x ∈ trS m) ∧ P.map (vt h) = w.support.dropLast ∧
      P.map (fun x => vt h (m.alp x)) = w.support.tail ∧
      P.map (fun x => s(vt h x, vt h (m.alp x))) = w.edges := by
  induction w with
  | nil => exact ⟨[], by simp, by simp, by simp, by simp⟩
  | @cons a b c hadj w ih =>
    obtain ⟨P, h1, h2, h3, h4⟩ := ih
    obtain ⟨-, hr⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hadj
    obtain ⟨x, hx, hxv, hxv'⟩ : ∃ x ∈ trS m, vt h x = a ∧ vt h (m.alp x) = b := by
      rcases hr with hr | hr
      · exact (treeAdj_iff h _ _).1 hr
      · obtain ⟨x, hx, e1, e2⟩ := (treeAdj_iff h _ _).1 hr
        refine ⟨m.alp x, alp_mem_trS h hx, e2, ?_⟩
        rw [h.alp_alp (mem_trS.1 hx).1]; exact e1
    refine ⟨x :: P, ?_, ?_, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact h1 y hy
    · rw [List.map_cons, h2, hxv, SimpleGraph.Walk.support_cons,
        List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil w)]
    · rw [List.map_cons, h3, hxv', SimpleGraph.Walk.support_cons, List.tail_cons]
      exact (walk_support_eq_cons w).symm
    · rw [List.map_cons, h4, hxv, hxv', SimpleGraph.Walk.edges_cons]

theorem chain_of_rotate (h : m.IsMullin) {C : List D}
    (hC : C.map (fun x => vt h (m.alp x)) = (C.map (vt h)).rotate 1) :
    ∀ i (hi : i < C.length), vt h (m.alp C[i]) =
      vt h (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
  intro i hi
  have h1 := List.getElem_of_eq hC (i := i) (by simpa using hi)
  simpa [List.getElem_rotate] using h1

/-- the fundamental cycle of a non-tree edge: the dart `d`, then the tree path back -/
theorem exists_fund_cycle (h : m.IsMullin) {d : D} (hd : d ∈ ntS m) :
    ∃ C : List D, IsSimpleCycle h C ∧ d ∈ C ∧ ∀ y ∈ C, y ≠ d → y ∈ trS m := by
  classical
  obtain ⟨hdd, hdt, hda⟩ := mem_ntS.1 hd
  obtain ⟨p0⟩ := (treeGraph_connected h).preconnected (vt h (m.alp d)) (vt h d)
  set p := p0.bypass with hp
  have hpath : p.IsPath := SimpleGraph.Walk.bypass_isPath p0
  obtain ⟨P, h1, h2, h3, h4⟩ := exists_walk_darts h p
  have hsupp : p.support = (vt h (m.alp d)) :: p.support.tail := walk_support_eq_cons p
  have hlast : p.support.dropLast ++ [vt h d] = p.support := by
    simp
  have hnd : p.support.Nodup := hpath.support_nodup
  have hrot : (d :: P).map (fun x => vt h (m.alp x)) = ((d :: P).map (vt h)).rotate 1 := by
    simp only [List.map_cons, h2, h3]
    rw [← hsupp]
    simp [List.rotate_cons_succ, hlast]
  have hnd2 : p.support.dropLast.Nodup ∧ vt h d ∉ p.support.dropLast := by
    rw [← hlast] at hnd
    have := List.nodup_append.1 hnd
    exact ⟨this.1, fun hm => this.2.2 _ hm _ (by simp) rfl⟩
  have hPnd : (P.map fun x => s(x, m.alp x)).Nodup := by
    have : (P.map fun x => s(vt h x, vt h (m.alp x))).Nodup := by
      rw [h4]; exact hpath.isTrail.edges_nodup
    have e : (P.map fun x => s(vt h x, vt h (m.alp x))) =
        (P.map fun x => s(x, m.alp x)).map (Sym2.map (vt h)) := by
      rw [List.map_map]; rfl
    rw [e] at this
    exact List.Nodup.of_map _ this
  refine ⟨d :: P, ⟨by simp, ?_, chain_of_rotate h hrot, ?_, ?_⟩, by simp, ?_⟩
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hdd, hda⟩
    · have := mem_trS.1 (h1 x hx)
      exact ⟨this.1, h.alp_ne_of_tree this.1 this.2⟩
  · simp only [List.map_cons, h2]
    exact List.nodup_cons.2 ⟨hnd2.2, hnd2.1⟩
  · simp only [List.map_cons]
    refine List.nodup_cons.2 ⟨?_, hPnd⟩
    intro hm
    obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hm
    obtain ⟨hxd, hxt⟩ := mem_trS.1 (h1 x hx)
    rcases Sym2.eq_iff.1 hxe with ⟨e1, -⟩ | ⟨e1, e2⟩
    · rw [e1] at hxt; rw [hdt] at hxt; exact absurd hxt (by simp)
    · have := h.tree_alp hxd hxt
      rw [e2, hdt] at this; exact absurd this (by simp)
  · intro y hy hyd
    rcases List.mem_cons.1 hy with e | hy
    · exact absurd e hyd
    · exact h1 y hy


/-! ### The reversed cycle -/

/-- the reverse of a cycle: the reverse darts in reverse order -/
def revCycle (m : MData D) (C : List D) : List D := (C.map m.alp).reverse

omit [DecidableEq D] in
theorem mem_revCycle {C : List D} {x : D} : x ∈ revCycle m C ↔ ∃ y ∈ C, m.alp y = x := by
  simp [revCycle]

theorem rotate_of_chain (h : m.IsMullin) {C : List D}
    (hc : ∀ i (hi : i < C.length), vt h (m.alp C[i]) =
      vt h (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))) :
    C.map (fun x => vt h (m.alp x)) = (C.map (vt h)).rotate 1 := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < C.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_rotate, List.length_map]
  exact hc i hi

theorem IsSimpleCycle.rev (h : m.IsMullin) {C : List D} (hC : IsSimpleCycle h C) :
    IsSimpleCycle h (revCycle m C) := by
  have hrot := rotate_of_chain h hC.chain
  have hdom : ∀ y ∈ C, y ∈ m.dom := fun y hy => (hC.mem_dom y hy).1
  have hA : (revCycle m C).map (vt h) = (C.map (fun x => vt h (m.alp x))).reverse := by
    simp [revCycle, List.map_map, Function.comp_def]
  have hB : (revCycle m C).map (fun x => vt h (m.alp x)) = (C.map (vt h)).reverse := by
    simp only [revCycle, List.map_reverse, List.map_map, Function.comp_def]
    congr 1
    exact List.map_congr_left fun y hy => by rw [h.alp_alp (hdom y hy)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [revCycle] using hC.ne_nil
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_revCycle.1 hx
    obtain ⟨hyd, hyne⟩ := hC.mem_dom y hy
    refine ⟨h.alp_mem hyd, ?_⟩
    rw [h.alp_alp hyd]; exact fun e => hyne e.symm
  · apply chain_of_rotate h
    rw [hA, hB, hrot]
    set A := C.map (vt h)
    have hL : 0 < A.length := by simpa [A] using List.length_pos_iff.2 hC.ne_nil
    rw [List.reverse_rotate, List.rotate_rotate]
    rcases Nat.lt_or_ge 1 A.length with h1 | h1
    · rw [Nat.mod_eq_of_lt h1]
      have : A.length - 1 + 1 = A.length := by omega
      rw [this, ← List.length_reverse (as := A), List.rotate_length]
    · obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (show A.length = 1 by omega)
      rw [ha]; simp
  · rw [hA, List.nodup_reverse, hrot]
    exact (List.rotate_perm _ _).nodup_iff.2 (by simpa using hC.vertices_nodup)
  · have : (revCycle m C).map (fun x => s(x, m.alp x)) =
        (C.map fun x => s(x, m.alp x)).reverse := by
      simp only [revCycle, List.map_reverse, List.map_map, Function.comp_def]
      congr 1
      refine List.map_congr_left fun y hy => ?_
      rw [h.alp_alp (hdom y hy)]; exact Sym2.eq_swap
    rw [this, List.nodup_reverse]
    exact hC.edges_nodup


theorem mem_revCycle_iff (h : m.IsMullin) {C : List D} (hdom : ∀ y ∈ C, y ∈ m.dom) {x : D}
    (hx : x ∈ m.dom) : x ∈ revCycle m C ↔ m.alp x ∈ C := by
  rw [mem_revCycle]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [h.alp_alp (hdom y hy)]
  · intro hax
    exact ⟨m.alp x, hax, h.alp_alp hx⟩

theorem freach_congr (h : m.IsMullin) {C C' : List D} {S : Set (Fc h)}
    (hc : ∀ x ∈ m.dom, (x ∉ C ∧ m.alp x ∉ C) ↔ (x ∉ C' ∧ m.alp x ∉ C')) {f : Fc h}
    (hf : FReach h C S f) : FReach h C' S f := by
  induction hf with
  | seed hf => exact FReach.seed hf
  | step x _ hx hfc hxC haxC ih =>
    exact FReach.step x ih hx hfc ((hc x hx).1 ⟨hxC, haxC⟩).1 ((hc x hx).1 ⟨hxC, haxC⟩).2

theorem lhat_rev (h : m.IsMullin) {C : List D} (hC : IsSimpleCycle h C) :
    LHat h (revCycle m C) = RHat h C := by
  have hdom : ∀ y ∈ C, y ∈ m.dom := fun y hy => (hC.mem_dom y hy).1
  have hseed : {g | ∃ x ∈ revCycle m C, fc h x = g} = {g | ∃ x ∈ C, fc h (m.alp x) = g} := by
    ext g
    simp only [Set.mem_ofPred_eq, mem_revCycle]
    constructor
    · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨m.alp y, ⟨y, hy, rfl⟩, rfl⟩
  have key : ∀ x ∈ m.dom, (x ∉ revCycle m C ∧ m.alp x ∉ revCycle m C) ↔
      (x ∉ C ∧ m.alp x ∉ C) := by
    intro x hx
    rw [mem_revCycle_iff h hdom hx, mem_revCycle_iff h hdom (h.alp_mem hx), h.alp_alp hx]
    exact and_comm
  ext f
  unfold LHat RHat
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hseed]
  exact ⟨freach_congr h fun x hx => (key x hx), freach_congr h fun x hx => (key x hx).symm⟩

theorem not_isCW_of_isCW_rev (h : m.IsMullin) {C : List D} (hC : IsSimpleCycle h C)
    (hcw : IsCW h C) : ¬ IsCW h (revCycle m C) := by
  intro hcw'
  have : fc h m.c1 ∈ RHat h C := by rw [← lhat_rev h hC]; exact hcw'
  exact Set.disjoint_left.1 (jordan_disjoint h hC) hcw this

theorem isCW_rev_of_not (h : m.IsMullin) {C : List D} (hC : IsSimpleCycle h C)
    (hcw : ¬ IsCW h C) : IsCW h (revCycle m C) := by
  rcases jordan_cover h hC (fc h m.c1) with h1 | h1
  · exact absurd h1 hcw
  · unfold IsCW; rw [lhat_rev h hC]; exact h1

/-- a clockwise cycle all of whose darts but `d` are tree darts cannot have `d` oriented -/
theorem IsOrientationL212.not_of_cw (h : m.IsMullin) {E : D → Prop} (hE : IsOrientationL212 h E)
    {C : List D} (hC : IsSimpleCycle h C) {d : D} (_hd : d ∈ C)
    (hother : ∀ y ∈ C, y ≠ d → y ∈ trS m) (hcw : IsCW h C) : ¬ E d := by
  intro hEd
  refine hE.no_cw C hC (fun y hy => ?_) hcw
  by_cases hyd : y = d
  · rw [hyd]; exact hEd
  obtain ⟨hyd', hyt⟩ := mem_trS.1 (hother y hy hyd)
  by_contra hEy
  have hyb : y ∉ m.baSeg := fun hb => hEy (hE.ba_single y hb).1
  have hayb : m.alp y ∈ m.baSeg := by
    by_contra hn
    exact hEy (hE.tree_off_ba y hyd' hyt hyb hn)
  have hrev : IsCW h (revCycle m C) :=
    isCW_of_left_face_ext h (mem_revCycle.2 ⟨y, hy, rfl⟩) (fc_ba h hayb)
  exact not_isCW_of_isCW_rev h hC hcw hrev

theorem IsOrientationL212.tree_iff (h : m.IsMullin) {E : D → Prop} (hE : IsOrientationL212 h E)
    {x : D} (hx : x ∈ m.dom) (ht : m.tree x = true) :
    E x ↔ (x ∈ m.baSeg ∨ m.alp x ∉ m.baSeg) := by
  constructor
  · intro hEx
    by_contra hn
    push Not at hn
    have := (hE.ba_single _ hn.2).2
    rw [h.alp_alp hx] at this
    exact this hEx
  · rintro (hb | hb)
    · exact (hE.ba_single x hb).1
    · by_cases hb' : x ∈ m.baSeg
      · exact (hE.ba_single x hb').1
      · exact hE.tree_off_ba x hx ht hb' hb

theorem IsOrientationL212.ext (h : m.IsMullin) {E₁ E₂ : D → Prop} (h₁ : IsOrientationL212 h E₁)
    (h₂ : IsOrientationL212 h E₂) (x : D) : E₁ x ↔ E₂ x := by
  by_cases hfull : x ∈ m.dom ∧ m.alp x ≠ x
  swap
  · exact ⟨fun e => absurd (h₁.subset x e) hfull, fun e => absurd (h₂.subset x e) hfull⟩
  obtain ⟨hxd, hxne⟩ := hfull
  by_cases ht : m.tree x = true
  · rw [h₁.tree_iff h hxd ht, h₂.tree_iff h hxd ht]
  have ht' : m.tree x = false := by simpa using ht
  have hxn : x ∈ ntS m := mem_ntS.2 ⟨hxd, ht', hxne⟩
  obtain ⟨C, hC, hxC, hoth⟩ := exists_fund_cycle h hxn
  by_cases hcw : IsCW h C
  · exact ⟨fun e => absurd e (h₁.not_of_cw h hC hxC hoth hcw),
      fun e => absurd e (h₂.not_of_cw h hC hxC hoth hcw)⟩
  · have hrev := isCW_rev_of_not h hC hcw
    have hax : m.alp x ∈ revCycle m C := mem_revCycle.2 ⟨x, hxC, rfl⟩
    have hoth' : ∀ y ∈ revCycle m C, y ≠ m.alp x → y ∈ trS m := by
      intro y hy hyx
      obtain ⟨z, hz, rfl⟩ := mem_revCycle.1 hy
      have hzx : z ≠ x := fun e => hyx (by rw [e])
      exact alp_mem_trS h (hoth z hz hzx)
    have n₁ := h₁.not_of_cw h (hC.rev h) hax hoth' hrev
    have n₂ := h₂.not_of_cw h (hC.rev h) hax hoth' hrev
    rw [h₁.nontree_single x hxd ht' hxne, h₂.nontree_single x hxd ht' hxne]
    exact ⟨fun _ => n₂, fun _ => n₁⟩

theorem orient_unique (h : m.IsMullin) {E : D → Prop} (hE : IsOrientationL212 h E) :
    ∀ x, E x ↔ x ∈ m.orient :=
  fun x => hE.ext h (orient_isOrientationL212 h) x

end DirectedUST.Mullin
