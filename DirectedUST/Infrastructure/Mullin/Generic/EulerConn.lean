module

public import DirectedUST.Infrastructure.Mullin.Generic.EulerBridge

/-!
# The Euler bound for a connected closed rotation system with half edges (packet LG5)

`EulerBridge` bounds the contour of a Mullin datum.  The cut maps `m^L`, `m^R` of Lemma 2.19 are
arbitrary closed rotation systems (half edges allowed, no spanning tree is assumed), and what is
needed for them is the classical bound `V - E + F ≤ 2` for a connected one, with half edges not
counted as edges.  This file proves it from DLQG1's `eulerChar_le_two_of_isConnected`: every half
edge `d` gets a pendant partner dart `d'` (a new singleton vertex), which turns the system into a
`CombinatorialMap`; faces are unchanged and the pendant adds one vertex and one edge.

* `RotSys m`: `dom` is duplicate-free, `α̂` is an involution of `dom`, `σ̂` is a permutation of `dom`.
* `RConn m`: some dart reaches every dart by `σ̂`, `α̂` steps.
* `RotSys.orbCount_sig_add_phi_le`: `V + F ≤ ⌊E⌋ + 2` (`E` = non-fixed darts of `α̂` over `2`).
* `RotSys.two_dvd_nfc`: the number of non-fixed darts of `α̂` is even.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST DirectedDistances.PlanarMap Equiv

variable {D : Type} [DecidableEq D]

/-- A closed rotation system: duplicate-free darts, `α̂` an involution of `dom`, `σ̂` a permutation
of `dom`. -/
structure RotSys (m : MData D) : Prop where
  nodup : m.dom.Nodup
  alp_mem : ∀ d ∈ m.dom, m.alp d ∈ m.dom
  alp_alp : ∀ d ∈ m.dom, m.alp (m.alp d) = d
  permSig : PermOn m m.sig

/-- Connectedness of a rotation system: some dart reaches every dart by `σ̂`- and `α̂`-steps. -/
def RConn (m : MData D) : Prop :=
  ∃ d₀ ∈ m.dom, ∀ d ∈ m.dom,
    Relation.ReflTransGen (fun x y => y = m.sig x ∨ y = m.alp x) d₀ d

/-- The number of darts that are not fixed by `α̂`. -/
def nfcOf (m : MData D) : ℕ := (m.dom.filter fun d => m.alp d ≠ d).length

variable {m : MData D}

namespace RotSys

theorem permAlp (h : RotSys m) : PermOn m m.alp :=
  ⟨h.alp_mem, fun d hd e he hh => by
    have := congrArg m.alp hh
    rwa [h.alp_alp d hd, h.alp_alp e he] at this⟩

theorem permPhi (h : RotSys m) : PermOn m m.phi :=
  ⟨fun d hd => h.permSig.1 _ (h.alp_mem d hd), fun d hd e he hh =>
    h.permAlp.2 d hd e he (h.permSig.2 _ (h.alp_mem d hd) _ (h.alp_mem e he) hh)⟩

theorem phi_mem (h : RotSys m) {d : D} (hd : d ∈ m.dom) : m.phi d ∈ m.dom := h.permPhi.1 d hd

end RotSys

/-! ### The doubled system -/

/-- The darts of `m` as a type. -/
abbrev HA (m : MData D) : Type := {d // d ∈ m.dom}

/-- The half edges of `m`. -/
abbrev HH (m : MData D) : Type := {a : HA m // m.alp a.1 = a.1}

/-- The carrier of the doubled system: the darts, and one pendant dart per half edge. -/
abbrev HD (m : MData D) : Type := HA m ⊕ HH m

noncomputable instance (m : MData D) : Fintype (HH m) := Fintype.ofFinite _

section Doubled

variable (h : RotSys m)

/-- The edge involution of the doubled system: a half edge is paired with its pendant. -/
def alpH : HD m → HD m
  | .inl a => if ha : m.alp a.1 = a.1 then .inr ⟨a, ha⟩ else .inl ⟨m.alp a.1, h.alp_mem _ a.2⟩
  | .inr b => .inl b.1

theorem alpH_invol : Function.Involutive (alpH h) := by
  intro x
  rcases x with a | b
  · by_cases ha : m.alp a.1 = a.1
    · simp [alpH, ha]
    · have ha' : ¬ m.alp (m.alp a.1) = m.alp a.1 := by
        rw [h.alp_alp _ a.2]; exact fun e => ha e.symm
      simp only [alpH, ha, ha', dite_false]
      exact congrArg Sum.inl (Subtype.ext (h.alp_alp _ a.2))
  · simp [alpH, b.2]

theorem alpH_ne (x : HD m) : alpH h x ≠ x := by
  rcases x with a | b
  · by_cases ha : m.alp a.1 = a.1
    · simp [alpH, ha]
    · simp only [alpH, ha, dite_false]
      intro hh
      exact ha (congrArg Subtype.val (Sum.inl.inj hh))
  · simp [alpH]

/-- The rotation of the doubled system: the inverse of `σ̂` on the darts (so that the face
permutation of the combinatorial map is `σ̂ ∘ α̂`), the identity on the pendant darts. -/
noncomputable def rotH : Perm (HD m) :=
  Equiv.sumCongr (h.permSig.toPerm)⁻¹ (1 : Perm (HH m))

/-- The doubled system as a `CombinatorialMap`. -/
noncomputable def MH : CombinatorialMap (HD m) where
  edgeInv := (alpH_invol h).toPerm
  edgeInv_invol := fun d => alpH_invol h d
  edgeInv_ne := fun d => alpH_ne h d
  rot := rotH h

theorem rotH_inl (a : HA m) : rotH h (.inl a) = .inl ((h.permSig.toPerm)⁻¹ a) := rfl

theorem rotH_inr (b : HH m) : rotH h (.inr b) = .inr b := rfl

theorem rotH_pow_inl (k : ℕ) (a : HA m) :
    (rotH h ^ k) (.inl a) = .inl (((h.permSig.toPerm)⁻¹ ^ k) a) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih, rotH_inl]

theorem rotH_pow_inr (k : ℕ) (b : HH m) : (rotH h ^ k) (.inr b) = .inr b := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, ih, rotH_inr]

theorem rotHinv_inl (a : HA m) : (rotH h)⁻¹ (.inl a) = .inl (h.permSig.toPerm a) := by
  rw [Perm.inv_eq_iff_eq, rotH_inl]
  simp

theorem rotHinv_inr (b : HH m) : (rotH h)⁻¹ (.inr b) = .inr b := by
  rw [Perm.inv_eq_iff_eq, rotH_inr]

theorem faceSuccH_apply (x : HD m) : (MH h).faceSucc x = (rotH h)⁻¹ (alpH h x) := rfl

theorem faceSuccH_inl_of_half (a : HA m) (ha : m.alp a.1 = a.1) :
    (MH h).faceSucc (.inl a) = .inr ⟨a, ha⟩ := by
  rw [faceSuccH_apply]
  simp only [alpH, ha, dite_true]
  rw [rotHinv_inr]

theorem faceSuccH_inl_of_ne (a : HA m) (ha : ¬ m.alp a.1 = a.1) :
    (MH h).faceSucc (.inl a) = .inl ⟨m.phi a.1, h.phi_mem a.2⟩ := by
  rw [faceSuccH_apply]
  simp only [alpH, ha, dite_false]
  rw [rotHinv_inl]
  exact congrArg Sum.inl (Subtype.ext rfl)

theorem faceSuccH_inr (b : HH m) :
    (MH h).faceSucc (.inr b) = .inl ⟨m.phi b.1.1, h.phi_mem b.1.2⟩ := by
  rw [faceSuccH_apply]
  simp only [alpH]
  rw [rotHinv_inl]
  refine congrArg Sum.inl (Subtype.ext ?_)
  change m.sig b.1.1 = m.sig (m.alp b.1.1)
  rw [b.2]

/-- Forgetting the pendant darts. -/
def piH : HD m → HA m
  | .inl a => a
  | .inr b => b.1

theorem piH_face (x : HD m) :
    (piH ((MH h).faceSucc x)).1 = m.phi (piH x).1 ∨ piH ((MH h).faceSucc x) = piH x := by
  rcases x with a | b
  · by_cases ha : m.alp a.1 = a.1
    · right; rw [faceSuccH_inl_of_half h a ha]; rfl
    · left; rw [faceSuccH_inl_of_ne h a ha]; rfl
  · left; rw [faceSuccH_inr]; rfl

theorem sameCycle_faceH (a : HA m) :
    (MH h).faceSucc.SameCycle (.inl a) (.inl ⟨m.phi a.1, h.phi_mem a.2⟩) := by
  by_cases ha : m.alp a.1 = a.1
  · have e : (Sum.inl ⟨m.phi a.1, h.phi_mem a.2⟩ : HD m) =
        (MH h).faceSucc ((MH h).faceSucc (.inl a)) := by
      rw [faceSuccH_inl_of_half h a ha, faceSuccH_inr]
    rw [e, Perm.sameCycle_apply_right, Perm.sameCycle_apply_right]
  · have e : (Sum.inl ⟨m.phi a.1, h.phi_mem a.2⟩ : HD m) = (MH h).faceSucc (.inl a) := by
      rw [faceSuccH_inl_of_ne h a ha]
    rw [e, Perm.sameCycle_apply_right]

end Doubled

/-! ### Counting -/

section Count

variable (h : RotSys m)
include h

theorem natCard_HA : Nat.card (HA m) = m.dom.length := natCard_mem_list h.nodup

theorem natCard_HH :
    Nat.card (HH m) = (m.dom.filter fun d => m.alp d = d).length := by
  rw [← natCard_mem_list (h.nodup.filter _)]
  refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (fun d => d ∈ m.dom)
    (fun d => m.alp d = d)).trans (Equiv.subtypeEquivRight ?_))
  intro x
  simp

theorem length_dom_eq_nfcOf_add : m.dom.length = nfcOf m + (m.dom.filter fun d => m.alp d = d).length := by
  have := List.length_eq_length_filter_add (l := m.dom) (fun d => decide (m.alp d ≠ d))
  rw [this]
  unfold nfcOf
  congr 1
  rw [List.filter_congr (p := fun x => !decide (m.alp x ≠ x)) (q := fun d => decide (m.alp d = d)) (fun d _ => by simp)]

theorem faces_geH : m.orbCount m.phi ≤ (MH h).numFaces := by
  classical
  have h1 : m.orbCount m.phi = Nat.card (Quot fun x y : HA m => ∃ k, m.phi^[k] x.1 = y.1) :=
    orbCount_eq_card h.nodup h.permPhi
  have h2 : (MH h).numFaces = Nat.card (CombinatorialMap.FaceQuotient (MH h)) := by
    unfold CombinatorialMap.numFaces
    convert (Nat.card_eq_fintype_card (α := CombinatorialMap.FaceQuotient (MH h))).symm
  rw [h1, h2]
  have hfw : ∀ k (a : HA m), (MH h).faceSucc.SameCycle (.inl a) (.inl ⟨m.phi^[k] a.1,
      h.permPhi.iterate_mem a.2 k⟩) := by
    intro k
    induction k with
    | zero => intro a; exact Perm.SameCycle.refl _ _
    | succ k ih =>
      intro a
      have e : (Sum.inl ⟨m.phi^[k + 1] a.1, h.permPhi.iterate_mem a.2 (k + 1)⟩
          : HD m) = (Sum.inl ⟨m.phi (m.phi^[k] a.1),
            h.phi_mem (h.permPhi.iterate_mem a.2 k)⟩ : HD m) := by
        refine congrArg Sum.inl (Subtype.ext ?_)
        exact Function.iterate_succ_apply' _ _ _
      rw [e]
      exact (ih a).trans (sameCycle_faceH h _)
  have hpi : ∀ k (x : HD m), ∃ j, (piH (((MH h).faceSucc ^ k) x)).1 = m.phi^[j] (piH x).1 := by
    intro k
    induction k with
    | zero => intro x; exact ⟨0, by simp⟩
    | succ k ih =>
      intro x
      obtain ⟨j, hj⟩ := ih x
      rw [pow_succ', Perm.mul_apply]
      rcases piH_face h (((MH h).faceSucc ^ k) x) with h3 | h3
      · exact ⟨j + 1, by rw [h3, hj, Function.iterate_succ_apply']⟩
      · exact ⟨j, by rw [h3, hj]⟩
  let Ψ : (Quot fun x y : HA m => ∃ k, m.phi^[k] x.1 = y.1) → CombinatorialMap.FaceQuotient (MH h) :=
    Quot.lift (fun a => (Quotient.mk (Perm.SameCycle.setoid (MH h).faceSucc) (Sum.inl a : HD m)))
      (by
        rintro a a' ⟨k, hk⟩
        apply Quotient.sound
        have := hfw k a
        have e : (⟨m.phi^[k] a.1, h.permPhi.iterate_mem a.2 k⟩ : HA m) = a' :=
          Subtype.ext hk
        rw [e] at this
        exact this)
  have hΨ : Function.Injective Ψ := by
    intro q q'
    induction q using Quot.ind
    induction q' using Quot.ind
    rename_i a a'
    intro hq
    have hq' : (MH h).faceSucc.SameCycle (.inl a) (.inl a') := Quotient.exact hq
    obtain ⟨k, hk⟩ := hq'.exists_nat_pow_eq
    obtain ⟨j, hj⟩ := hpi k (.inl a)
    rw [hk] at hj
    exact Quot.sound ⟨j, hj.symm⟩
  exact Nat.card_le_card_of_injective Ψ hΨ

theorem sameCycle_rotH_inl (a a' : HA m) :
    (rotH h).SameCycle (.inl a) (.inl a') ↔ h.permSig.toPerm.SameCycle a a' := by
  rw [sameCycle_iff_nat, ← Perm.sameCycle_inv, sameCycle_iff_nat]
  simp only [rotH_pow_inl, Sum.inl.injEq]

theorem not_sameCycle_rotH_inl_inr (a : HA m) (b : HH m) :
    ¬ (rotH h).SameCycle (.inl a) (.inr b) := by
  rw [sameCycle_iff_nat]
  rintro ⟨k, hk⟩
  rw [rotH_pow_inl] at hk
  exact Sum.inl_ne_inr hk

theorem sameCycle_rotH_inr (b b' : HH m) :
    (rotH h).SameCycle (.inr b) (.inr b') ↔ b = b' := by
  rw [sameCycle_iff_nat]
  simp only [rotH_pow_inr, Sum.inr.injEq]
  exact ⟨fun ⟨_, hk⟩ => hk, fun hb => ⟨0, hb⟩⟩

theorem vertices_geH : m.orbCount m.sig + Nat.card (HH m) ≤ (MH h).numVertices := by
  classical
  have h1 : m.orbCount m.sig = Nat.card (Quotient (Perm.SameCycle.setoid h.permSig.toPerm)) :=
    orbCount_eq_cycCount h.nodup h.permSig
  have h2 : (MH h).numVertices = Nat.card (CombinatorialMap.VertexQuotient (MH h)) := by
    unfold CombinatorialMap.numVertices
    convert (Nat.card_eq_fintype_card (α := CombinatorialMap.VertexQuotient (MH h))).symm
  rw [h1, h2, ← Nat.card_sum]
  let Φ : Quotient (Perm.SameCycle.setoid h.permSig.toPerm) ⊕ HH m →
      CombinatorialMap.VertexQuotient (MH h) :=
    Sum.elim
      (Quotient.map (sa := Perm.SameCycle.setoid h.permSig.toPerm)
        (sb := Perm.SameCycle.setoid (MH h).rot)
        (fun a => (Sum.inl a : HD m)) (fun a a' haa => (sameCycle_rotH_inl h a a').2 haa))
      (fun b => Quotient.mk (Perm.SameCycle.setoid (MH h).rot) (Sum.inr b : HD m))
  have hΦ : Function.Injective Φ := by
    rintro (q | b) (q' | b') hq
    · induction q using Quotient.ind
      induction q' using Quotient.ind
      rename_i a a'
      have : (rotH h).SameCycle (.inl a) (.inl a') := Quotient.exact hq
      exact congrArg Sum.inl (Quotient.sound ((sameCycle_rotH_inl h a a').1 this))
    · induction q using Quotient.ind
      rename_i a
      exact absurd (Quotient.exact hq) (not_sameCycle_rotH_inl_inr h a b')
    · induction q' using Quotient.ind
      rename_i a'
      exact absurd (Quotient.exact hq).symm (not_sameCycle_rotH_inl_inr h a' b)
    · exact congrArg Sum.inr ((sameCycle_rotH_inr h b b').1 (Quotient.exact hq))
  exact Nat.card_le_card_of_injective Φ hΦ

theorem two_mul_edgesH : 2 * (MH h).numEdges = Nat.card (HA m) + Nat.card (HH m) := by
  rw [CombinatorialMap.two_mul_numEdges, ← Nat.card_eq_fintype_card, Nat.card_sum]

/-! ### Connectedness -/

theorem edgeInv_MH (x : HD m) : (MH h).edgeInv x = alpH h x := rfl

theorem rot_MH (x : HD m) : (MH h).rot x = rotH h x := rfl

theorem connected_MH (hc : RConn m) : (MH h).IsConnected := by
  have hsymm : ∀ x y : HD m, (fun x y : HD m => y = (MH h).rot x ∨ y = (MH h).rot.symm x ∨
      y = (MH h).edgeInv x ∨ y = (MH h).edgeInv.symm x) x y → (fun x y : HD m =>
      y = (MH h).rot x ∨ y = (MH h).rot.symm x ∨
      y = (MH h).edgeInv x ∨ y = (MH h).edgeInv.symm x) y x := by
    intro x y hxy
    rcases hxy with e | e | e | e
    · exact Or.inr (Or.inl (by rw [e]; simp))
    · exact Or.inl (by rw [e]; simp)
    · exact Or.inr (Or.inr (Or.inr (by rw [e]; simp)))
    · exact Or.inr (Or.inr (Or.inl (by rw [e]; simp)))
  obtain ⟨d₀, hd₀, hreach⟩ := hc
  let root : HD m := .inl ⟨d₀, hd₀⟩
  have hdarts : ∀ d, Relation.ReflTransGen (fun x y => y = m.sig x ∨ y = m.alp x) d₀ d →
      ∃ hd : d ∈ m.dom, Relation.ReflTransGen (fun x y : HD m => y = (MH h).rot x ∨
        y = (MH h).rot.symm x ∨ y = (MH h).edgeInv x ∨ y = (MH h).edgeInv.symm x) root
        (.inl ⟨d, hd⟩) := by
    intro d hr
    induction hr with
    | refl => exact ⟨hd₀, Relation.ReflTransGen.refl⟩
    | @tail b c _ hstep ih =>
      obtain ⟨hb, hrb⟩ := ih
      rcases hstep with rfl | rfl
      · refine ⟨h.permSig.1 _ hb, hrb.tail (Or.inr (Or.inl ?_))⟩
        rw [show (MH h).rot.symm = (rotH h)⁻¹ from rfl, rotHinv_inl]
        rfl
      · by_cases ha : m.alp b = b
        · have : (Sum.inl ⟨m.alp b, h.alp_mem _ hb⟩ : HD m) = .inl ⟨b, hb⟩ :=
            congrArg Sum.inl (Subtype.ext ha)
          exact ⟨h.alp_mem _ hb, by rw [this]; exact hrb⟩
        · refine ⟨h.alp_mem _ hb, hrb.tail (Or.inr (Or.inr (Or.inl ?_)))⟩
          rw [edgeInv_MH]
          simp [alpH, ha]
  have hall : ∀ x : HD m, Relation.ReflTransGen (fun x y : HD m => y = (MH h).rot x ∨
      y = (MH h).rot.symm x ∨ y = (MH h).edgeInv x ∨ y = (MH h).edgeInv.symm x) root x := by
    intro x
    rcases x with a | b
    · obtain ⟨hd, hr⟩ := hdarts a.1 (hreach a.1 a.2)
      exact hr
    · obtain ⟨hd, hr⟩ := hdarts b.1.1 (hreach b.1.1 b.1.2)
      refine hr.tail (Or.inr (Or.inr (Or.inl ?_)))
      rw [edgeInv_MH]
      simp [alpH, b.2]
  have hback : ∀ x y, Relation.ReflTransGen (fun x y : HD m => y = (MH h).rot x ∨
      y = (MH h).rot.symm x ∨ y = (MH h).edgeInv x ∨ y = (MH h).edgeInv.symm x) x y →
      Relation.ReflTransGen (fun x y : HD m => y = (MH h).rot x ∨
      y = (MH h).rot.symm x ∨ y = (MH h).edgeInv x ∨ y = (MH h).edgeInv.symm x) y x := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hr ih => exact Relation.ReflTransGen.head (hsymm _ _ hr) ih
  intro d e
  exact (hback _ _ (hall d)).trans (hall e)

/-- **The Euler bound for a connected rotation system with half edges**: `V + F ≤ E + 2`, half
edges not counted as edges. -/
theorem orbCount_sig_add_phi_le (hc : RConn m) :
    m.orbCount m.sig + m.orbCount m.phi ≤ nfcOf m / 2 + 2 := by
  obtain ⟨d₀, hd₀, -⟩ := id hc
  have hne : Nonempty (HD m) := ⟨.inl ⟨d₀, hd₀⟩⟩
  have hE := eulerChar_le_two_of_isConnected (MH h) (connected_MH h hc)
  have h1 := faces_geH h
  have h2 := vertices_geH h
  have h3 := two_mul_edgesH h
  have h4 := natCard_HA h
  have h5 := natCard_HH h
  have h6 := length_dom_eq_nfcOf_add h
  unfold CombinatorialMap.eulerChar at hE
  omega

end Count

/-! ### Parity of the dart count of the edges -/

theorem natCard_nonfixed (h : RotSys m) :
    Nat.card {a : HA m // m.alp a.1 ≠ a.1} = nfcOf m := by
  rw [nfcOf, ← natCard_mem_list (h.nodup.filter _)]
  refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (fun d => d ∈ m.dom)
    (fun d => m.alp d ≠ d)).trans (Equiv.subtypeEquivRight ?_))
  intro x
  simp

/-- The number of darts that `α̂` moves is even: they are paired into edges. -/
theorem RotSys.two_dvd_nfcOf (h : RotSys m) : 2 ∣ nfcOf m := by
  classical
  let τ : Perm (HA m) := h.permAlp.toPerm
  have hτ : τ ^ 2 = 1 := by
    ext x
    simp only [pow_two, Perm.mul_apply, Perm.coe_one, id]
    exact h.alp_alp _ x.2
  have h2 := Equiv.Perm.two_dvd_card_support hτ
  have e : nfcOf m = τ.support.card := by
    rw [← natCard_nonfixed h, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext x
    simp [τ, Equiv.Perm.mem_support, PermOn.toPerm_apply_coe, Subtype.ext_iff]
  rw [e]; exact h2

end DirectedUST.Mullin
