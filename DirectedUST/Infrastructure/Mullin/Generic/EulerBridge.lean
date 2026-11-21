module

public import DirectedUST.Infrastructure.Mullin.Generic.Tree
public import DirectedDistances.PlanarMap.CombinatorialMapEulerBound

/-!
# The doubled map and the Euler bound (packet C2-B, bridge)

For an intrinsic Mullin datum `m` we build a `DirectedDistances.PlanarMap.CombinatorialMap`
`M₂` on `{d // d ∈ dom} ⊕ {non-tree darts}`: tree edges are kept, and every non-tree dart `y`
gets a pendant edge `{y, y'}` whose other end `y'` is a new singleton vertex.  Its vertices are
`V + h` (`h` = number of non-tree darts), its edges `E_T + h`, its faces are the cycles of
`cstep` (the pendant dart only lengthens a cycle), and it is connected because `T` spans.  The
DLQG bound `eulerChar_le_two_of_isConnected` then gives `#cycles(cstep) ≤ 1`.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST DirectedDistances.PlanarMap Equiv

variable {D : Type} [DecidableEq D] {m : MData D}

/-- The darts of `m`. -/
abbrev DA (m : MData D) : Type := {d // d ∈ m.dom}

/-- The non-tree darts of `m`. -/
abbrev DB (m : MData D) : Type := {a : DA m // m.tree a.1 = false}

/-- The carrier of the doubled map. -/
abbrev DD (m : MData D) : Type := DA m ⊕ DB m

noncomputable instance (m : MData D) : Fintype (DA m) := Fintype.ofFinite _
noncomputable instance (m : MData D) : Fintype (DB m) := Fintype.ofFinite _

/-- The edge involution of the doubled map. -/
def alp2 (h : m.IsMullin) : DD m → DD m
  | .inl a => if ht : m.tree a.1 = true then .inl ⟨m.alp a.1, h.alp_mem a.2⟩
      else .inr ⟨a, by simpa using ht⟩
  | .inr b => .inl b.1

theorem alp2_invol (h : m.IsMullin) : Function.Involutive (alp2 h) := by
  intro x
  rcases x with a | b
  · by_cases ht : m.tree a.1 = true
    · have ht' : m.tree (m.alp a.1) = true := h.tree_alp a.2 ht
      simp [alp2, ht, ht', h.alp_alp a.2]
    · simp [alp2, ht]
  · have hb : ¬ m.tree b.1.1 = true := by simp [b.2]
    simp [alp2, hb]

theorem alp2_ne (h : m.IsMullin) (x : DD m) : alp2 h x ≠ x := by
  rcases x with a | b
  · by_cases ht : m.tree a.1 = true
    · simp only [alp2, ht]
      intro hh
      exact h.alp_ne_of_tree a.2 ht (congrArg Subtype.val (Sum.inl.inj hh))
    · simp [alp2, ht]
  · simp [alp2]

/-- The rotation of the doubled map: `sig` on the darts, identity on the pendant darts. -/
noncomputable def rot2 (h : m.IsMullin) : Perm (DD m) :=
  Equiv.sumCongr h.permOn_sig.toPerm (1 : Perm (DB m))

/-- The doubled map. -/
noncomputable def M2 (h : m.IsMullin) : CombinatorialMap (DD m) where
  edgeInv := (alp2_invol h).toPerm
  edgeInv_invol := fun d => alp2_invol h d
  edgeInv_ne := fun d => alp2_ne h d
  rot := rot2 h


/-! ### Rotation and faces of the doubled map -/

section Faces

variable (h : m.IsMullin)

theorem rot2_inl (a : DA m) : rot2 h (.inl a) = .inl (h.permOn_sig.toPerm a) := rfl

theorem rot2_inr (b : DB m) : rot2 h (.inr b) = .inr b := rfl

theorem rot2_pow_inl (k : ℕ) (a : DA m) :
    (rot2 h ^ k) (.inl a) = .inl ((h.permOn_sig.toPerm ^ k) a) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih, rot2_inl]

theorem rot2_pow_inr (k : ℕ) (b : DB m) : (rot2 h ^ k) (.inr b) = .inr b := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, ih, rot2_inr]

theorem rot2_inv_inl (a : DA m) :
    (rot2 h)⁻¹ (.inl a) = .inl ⟨m.sigInv a.1, h.sigInv_mem a.2⟩ := by
  rw [Perm.inv_eq_iff_eq, rot2_inl]
  exact congrArg Sum.inl (Subtype.ext (by
    rw [h.permOn_sig.toPerm_apply_coe]; exact (h.sig_sigInv a.2).symm))

theorem rot2_inv_inr (b : DB m) : (rot2 h)⁻¹ (.inr b) = .inr b := by
  rw [Perm.inv_eq_iff_eq, rot2_inr]

theorem faceSucc_apply (x : DD m) : (M2 h).faceSucc x = (rot2 h)⁻¹ (alp2 h x) := rfl

theorem face_inl_tree (a : DA m) (ht : m.tree a.1 = true) :
    (M2 h).faceSucc (.inl a) = .inl ⟨m.cstep a.1, h.permOn_cstep.1 a.1 a.2⟩ := by
  rw [faceSucc_apply]
  simp only [alp2, ht, dite_true]
  rw [rot2_inv_inl]
  refine congrArg Sum.inl (Subtype.ext ?_)
  simp [MData.cstep, ht]

theorem face_inl_nontree (a : DA m) (ht : m.tree a.1 = false) :
    (M2 h).faceSucc (.inl a) = .inr ⟨a, ht⟩ := by
  rw [faceSucc_apply]
  simp only [alp2, ht, Bool.false_eq_true, dite_false]
  rw [rot2_inv_inr]

theorem face_inr (b : DB m) :
    (M2 h).faceSucc (.inr b) = .inl ⟨m.cstep b.1.1, h.permOn_cstep.1 b.1.1 b.1.2⟩ := by
  rw [faceSucc_apply]
  simp only [alp2]
  rw [rot2_inv_inl]
  refine congrArg Sum.inl (Subtype.ext ?_)
  simp [MData.cstep, b.2]

/-- Forgetting the pendant darts. -/
def piDD : DD m → DA m
  | .inl a => a
  | .inr b => b.1

theorem pi_face (x : DD m) :
    piDD ((M2 h).faceSucc x) = h.permOn_cstep.toPerm (piDD x) ∨
      piDD ((M2 h).faceSucc x) = piDD x := by
  rcases x with a | b
  · by_cases ht : m.tree a.1 = true
    · left
      rw [face_inl_tree h a ht]; rfl
    · right
      have ht' : m.tree a.1 = false := by simpa using ht
      rw [face_inl_nontree h a ht']; rfl
  · left
    rw [face_inr]; rfl

theorem sameCycle_face_inl (a : DA m) :
    (M2 h).faceSucc.SameCycle (.inl a) (.inl (h.permOn_cstep.toPerm a)) := by
  by_cases ht : m.tree a.1 = true
  · have := face_inl_tree h a ht
    have e : (Sum.inl (h.permOn_cstep.toPerm a) : DD m) = (M2 h).faceSucc (.inl a) := by
      rw [this]; rfl
    rw [e, Perm.sameCycle_apply_right]
  · have ht' : m.tree a.1 = false := by simpa using ht
    have e : (Sum.inl (h.permOn_cstep.toPerm a) : DD m) =
        (M2 h).faceSucc ((M2 h).faceSucc (.inl a)) := by
      rw [face_inl_nontree h a ht', face_inr]; rfl
    rw [e, Perm.sameCycle_apply_right, Perm.sameCycle_apply_right]

end Faces


/-! ### Counting -/

section Count

theorem natCard_mem_list {l : List D} (hl : l.Nodup) : Nat.card {d // d ∈ l} = l.length := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun x => (List.mem_toFinset (l := l) (a := x)).symm)),
    Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup hl]

variable (h : m.IsMullin)
include h

theorem natCard_DA : Nat.card (DA m) = m.dom.length := natCard_mem_list h.nodup

theorem natCard_DB :
    Nat.card (DB m) = (m.dom.filter fun d => !m.tree d).length := by
  rw [← natCard_mem_list (h.nodup.filter _)]
  refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (fun d => d ∈ m.dom)
    (fun d => m.tree d = false)).trans (Equiv.subtypeEquivRight ?_))
  intro x
  simp

theorem natCard_DA_eq :
    Nat.card (DA m) = (m.dom.filter fun d => m.tree d).length + Nat.card (DB m) := by
  rw [natCard_DA h, natCard_DB h]
  exact List.length_eq_length_filter_add (fun d => m.tree d)

theorem faces_ge : m.orbCount m.cstep ≤ (M2 h).numFaces := by
  classical
  have h1 : m.orbCount m.cstep = Nat.card (Quotient (Perm.SameCycle.setoid h.permOn_cstep.toPerm)) :=
    orbCount_eq_cycCount h.nodup h.permOn_cstep
  have h2 : (M2 h).numFaces = Nat.card (CombinatorialMap.FaceQuotient (M2 h)) := by
    unfold CombinatorialMap.numFaces
    convert (Nat.card_eq_fintype_card (α := CombinatorialMap.FaceQuotient (M2 h))).symm
  rw [h1, h2]
  let ρ := h.permOn_cstep.toPerm
  have hfw : ∀ k (a : DA m), (M2 h).faceSucc.SameCycle (.inl a) (.inl ((ρ ^ k) a)) := by
    intro k
    induction k with
    | zero => intro a; simpa using Perm.SameCycle.refl _ _
    | succ k ih =>
      intro a
      rw [pow_succ', Perm.mul_apply]
      exact (ih a).trans (sameCycle_face_inl h _)
  have hpi : ∀ k (x : DD m), ∃ j, piDD (((M2 h).faceSucc ^ k) x) = (ρ ^ j) (piDD x) := by
    intro k
    induction k with
    | zero => intro x; exact ⟨0, by simp⟩
    | succ k ih =>
      intro x
      obtain ⟨j, hj⟩ := ih x
      rw [pow_succ', Perm.mul_apply]
      rcases pi_face h (((M2 h).faceSucc ^ k) x) with h3 | h3
      · exact ⟨j + 1, by rw [h3, hj, pow_succ', Perm.mul_apply]⟩
      · exact ⟨j, by rw [h3, hj]⟩
  let Ψ : Quotient (Perm.SameCycle.setoid ρ) → CombinatorialMap.FaceQuotient (M2 h) :=
    Quotient.map (sa := Perm.SameCycle.setoid ρ) (sb := Perm.SameCycle.setoid (M2 h).faceSucc)
      (fun a => (Sum.inl a : DD m)) (by
        intro a a' haa
        obtain ⟨k, hk⟩ := haa.exists_nat_pow_eq
        rw [← hk]
        exact hfw k a)
  have hΨ : Function.Injective Ψ := by
    intro q q'
    induction q using Quotient.ind
    induction q' using Quotient.ind
    rename_i a a'
    intro hq
    have hq' : (M2 h).faceSucc.SameCycle (.inl a) (.inl a') := Quotient.exact hq
    obtain ⟨k, hk⟩ := hq'.exists_nat_pow_eq
    obtain ⟨j, hj⟩ := hpi k (.inl a)
    rw [hk] at hj
    exact Quotient.sound (by
      change ρ.SameCycle a a'
      rw [sameCycle_iff_nat]
      exact ⟨j, hj.symm⟩)
  exact Nat.card_le_card_of_injective Ψ hΨ


theorem sameCycle_rot2_inl (a a' : DA m) :
    (rot2 h).SameCycle (.inl a) (.inl a') ↔ h.permOn_sig.toPerm.SameCycle a a' := by
  rw [sameCycle_iff_nat, sameCycle_iff_nat]
  simp only [rot2_pow_inl, Sum.inl.injEq]

theorem not_sameCycle_rot2_inl_inr (a : DA m) (b : DB m) :
    ¬ (rot2 h).SameCycle (.inl a) (.inr b) := by
  rw [sameCycle_iff_nat]
  rintro ⟨k, hk⟩
  rw [rot2_pow_inl] at hk
  exact Sum.inl_ne_inr hk

theorem sameCycle_rot2_inr (b b' : DB m) :
    (rot2 h).SameCycle (.inr b) (.inr b') ↔ b = b' := by
  rw [sameCycle_iff_nat]
  simp only [rot2_pow_inr, Sum.inr.injEq]
  exact ⟨fun ⟨_, hk⟩ => hk, fun hb => ⟨0, hb⟩⟩

theorem vertices_ge : m.orbCount m.sig + Nat.card (DB m) ≤ (M2 h).numVertices := by
  classical
  have h1 : m.orbCount m.sig = Nat.card (Quotient (Perm.SameCycle.setoid h.permOn_sig.toPerm)) :=
    orbCount_eq_cycCount h.nodup h.permOn_sig
  have h2 : (M2 h).numVertices = Nat.card (CombinatorialMap.VertexQuotient (M2 h)) := by
    unfold CombinatorialMap.numVertices
    convert (Nat.card_eq_fintype_card (α := CombinatorialMap.VertexQuotient (M2 h))).symm
  rw [h1, h2, ← Nat.card_sum]
  let Φ : Quotient (Perm.SameCycle.setoid h.permOn_sig.toPerm) ⊕ DB m →
      CombinatorialMap.VertexQuotient (M2 h) :=
    Sum.elim
      (Quotient.map (sa := Perm.SameCycle.setoid h.permOn_sig.toPerm)
        (sb := Perm.SameCycle.setoid (M2 h).rot)
        (fun a => (Sum.inl a : DD m)) (fun a a' haa => (sameCycle_rot2_inl h a a').2 haa))
      (fun b => Quotient.mk (Perm.SameCycle.setoid (M2 h).rot) (Sum.inr b : DD m))
  have hΦ : Function.Injective Φ := by
    rintro (q | b) (q' | b') hq
    · induction q using Quotient.ind
      induction q' using Quotient.ind
      rename_i a a'
      have : (rot2 h).SameCycle (.inl a) (.inl a') := Quotient.exact hq
      exact congrArg Sum.inl (Quotient.sound ((sameCycle_rot2_inl h a a').1 this))
    · induction q using Quotient.ind
      rename_i a
      exact absurd (Quotient.exact hq) (not_sameCycle_rot2_inl_inr h a b')
    · induction q' using Quotient.ind
      rename_i a'
      exact absurd (Quotient.exact hq).symm (not_sameCycle_rot2_inl_inr h a' b)
    · exact congrArg Sum.inr ((sameCycle_rot2_inr h b b').1 (Quotient.exact hq))
  exact Nat.card_le_card_of_injective Φ hΦ

theorem two_mul_edges : 2 * (M2 h).numEdges = Nat.card (DA m) + Nat.card (DB m) := by
  rw [CombinatorialMap.two_mul_numEdges, ← Nat.card_eq_fintype_card, Nat.card_sum]

/-! ### Connectedness -/

theorem edgeInv_M2 (x : DD m) : (M2 h).edgeInv x = alp2 h x := rfl

theorem rot_M2 (x : DD m) : (M2 h).rot x = rot2 h x := rfl

theorem connected_M2 : (M2 h).IsConnected := by
  have hsymm : ∀ x y : DD m, (fun x y : DD m => y = (M2 h).rot x ∨ y = (M2 h).rot.symm x ∨
      y = (M2 h).edgeInv x ∨ y = (M2 h).edgeInv.symm x) x y → (fun x y : DD m => y = (M2 h).rot x ∨ y = (M2 h).rot.symm x ∨
      y = (M2 h).edgeInv x ∨ y = (M2 h).edgeInv.symm x) y x := by
    intro x y hxy
    rcases hxy with e | e | e | e
    · exact Or.inr (Or.inl (by rw [e]; simp))
    · exact Or.inl (by rw [e]; simp)
    · exact Or.inr (Or.inr (Or.inr (by rw [e]; simp)))
    · exact Or.inr (Or.inr (Or.inl (by rw [e]; simp)))
  let root : DD m := .inl ⟨m.c1, h.c1_mem⟩
  have hdarts : ∀ d, TConn m m.c1 d → ∃ hd : d ∈ m.dom,
      Relation.ReflTransGen (fun x y : DD m => y = (M2 h).rot x ∨ y = (M2 h).rot.symm x ∨
        y = (M2 h).edgeInv x ∨ y = (M2 h).edgeInv.symm x) root (.inl ⟨d, hd⟩) := by
    intro d hd
    induction hd with
    | refl => exact ⟨h.c1_mem, Relation.ReflTransGen.refl⟩
    | @tail b c _ hstep ih =>
      obtain ⟨hb, hr⟩ := ih
      rcases hstep with rfl | ⟨htb, rfl⟩
      · exact ⟨h.sig_mem hb, hr.tail (Or.inl (by
          rw [rot_M2, rot2_inl]; rfl))⟩
      · exact ⟨h.alp_mem hb, hr.tail (Or.inr (Or.inr (Or.inl (by
          rw [edgeInv_M2]; simp [alp2, htb]))))⟩
  have hall : ∀ x : DD m, Relation.ReflTransGen (fun x y : DD m => y = (M2 h).rot x ∨
      y = (M2 h).rot.symm x ∨ y = (M2 h).edgeInv x ∨ y = (M2 h).edgeInv.symm x) root x := by
    intro x
    rcases x with a | b
    · obtain ⟨hd, hr⟩ := hdarts a.1 (tconn_of_mem_dom h a.2)
      exact hr
    · obtain ⟨hd, hr⟩ := hdarts b.1.1 (tconn_of_mem_dom h b.1.2)
      refine hr.tail (Or.inr (Or.inr (Or.inl ?_)))
      rw [edgeInv_M2]
      have hb : ¬ m.tree b.1.1 = true := by simp [b.2]
      simp [alp2, hb]
  have hback : ∀ x y, Relation.ReflTransGen (fun x y : DD m => y = (M2 h).rot x ∨
      y = (M2 h).rot.symm x ∨ y = (M2 h).edgeInv x ∨ y = (M2 h).edgeInv.symm x) x y →
      Relation.ReflTransGen (fun x y : DD m => y = (M2 h).rot x ∨
      y = (M2 h).rot.symm x ∨ y = (M2 h).edgeInv x ∨ y = (M2 h).edgeInv.symm x) y x := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hr ih => exact Relation.ReflTransGen.head (hsymm _ _ hr) ih
  intro d e
  exact (hback _ _ (hall d)).trans (hall e)

/-- **The contour permutation has at most one cycle.** -/
theorem orbCount_cstep_le_one : m.orbCount m.cstep ≤ 1 := by
  have hne : Nonempty (DD m) := ⟨.inl ⟨m.c1, h.c1_mem⟩⟩
  have hE := eulerChar_le_two_of_isConnected (M2 h) (connected_M2 h)
  have h1 := faces_ge h
  have h2 := vertices_ge h
  have h3 := two_mul_edges h
  have h4 := natCard_DA_eq h
  have h5 := natCard_DA h
  have h6 := h.card_tree
  unfold CombinatorialMap.eulerChar at hE
  omega

end Count

end DirectedUST.Mullin
