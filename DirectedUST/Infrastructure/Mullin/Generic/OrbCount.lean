module

public import DirectedUST.Infrastructure.Mullin.Generic.Orbit
public import DirectedDistances.PlanarMap.PermutationSplice
public import DirectedDistances.PlanarMap.PermutationSplitCount

/-!
# The number of orbits of a permutation of the dart list, and its changes under surgery

* `orbCount_eq_card`: `MData.orbCount f` is the number of classes of the relation
  `∃ k, f^[k] x = y` on `{d // d ∈ m.dom}`.
* `cycCount σ` is the number of cycles (`SameCycle` classes) of a permutation of a finite type;
  `orbCount_eq_cycCount` identifies it with `orbCount` after the transfer `PermOn.toPerm`.
* Delta lemmas (all stated for list-bounded data, derived from `cycCount` statements for
  `Equiv.Perm`, which reuse the DLQG1 splice/split counts):
  - `orbCount_fresh_fixed`: appending a fresh dart with `f' n = n` adds one orbit;
  - `orbCount_insert_after`: splicing a fresh dart `n` after `a` (`f' a = n`, `f' n = f a`) keeps
    the number of orbits;
  - `orbCount_swap_split` / `orbCount_swap_merge`: exchanging the images of two darts
    (`f' = f ∘ swap a b`) adds one orbit if `a`, `b` lie in one orbit, removes one otherwise;
  - `orbCount_pair_fixed`: pairing two fixed points removes one orbit;
  - `orbCount_fresh_pair`: appending two fresh darts forming a 2-cycle adds one orbit.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

/-! ### Cycle counts of permutations -/

/-- The number of cycles (orbits, fixed points included) of a permutation. -/
noncomputable def cycCount {α : Type*} (σ : Equiv.Perm α) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))

theorem cycCount_eq_fintypeCard {α : Type*} (σ : Equiv.Perm α)
    [Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ))] :
    cycCount σ = Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) :=
  Nat.card_eq_fintype_card

theorem sameCycle_iff_nat {α : Type*} [Finite α] (σ : Equiv.Perm α) (x y : α) :
    σ.SameCycle x y ↔ ∃ k : ℕ, (σ ^ k) x = y := by
  constructor
  · intro h; exact h.exists_nat_pow_eq
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [zpow_natCast]; exact hk⟩

/-- The cycle count is invariant under conjugation by a bijection. -/
theorem cycCount_congr {α β : Type*} [Finite α] [Finite β] (e : α ≃ β)
    (σ : Equiv.Perm α) (τ : Equiv.Perm β) (h : ∀ x, τ (e x) = e (σ x)) :
    cycCount σ = cycCount τ := by
  have hpow : ∀ (k : ℕ) x, (τ ^ k) (e x) = e ((σ ^ k) x) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h, ih]
  unfold cycCount
  refine Nat.card_congr (Quotient.congr e ?_)
  intro x y
  change σ.SameCycle x y ↔ τ.SameCycle (e x) (e y)
  rw [sameCycle_iff_nat, sameCycle_iff_nat]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, hpow k x⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, e.injective ?_⟩
    rw [← hpow, hk]

/-! ### `orbCount` is the number of orbits -/

theorem nodup_eraseDups {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ l : List α, l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons]
    have ih := nodup_eraseDups (as.filter fun b => !b == a)
    refine List.nodup_cons.2 ⟨?_, ih⟩
    rw [List.mem_eraseDups, List.mem_filter]
    simp
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem length_eraseDups_eq_card {α : Type*} [DecidableEq α] (l : List α) :
    l.eraseDups.length = l.toFinset.card := by
  rw [← List.toFinset_card_of_nodup (nodup_eraseDups l)]
  congr 1
  ext a
  simp [List.mem_eraseDups]

variable {D : Type} [DecidableEq D] {m : MData D} {f : D → D}

/-- `orbCount` is the number of cycles of `f` on the darts of `m`: the number of classes of
`x ~ y ↔ ∃ k, f^[k] x = y`.  (Form chosen because it is the statement of design Appendix A;
`orbCount_eq_cycCount` gives the `Equiv.Perm` form used for the delta lemmas.) -/
theorem orbCount_eq_card (hnd : m.dom.Nodup) (hf : PermOn m f) :
    m.orbCount f =
      Nat.card (Quot fun x y : {d // d ∈ m.dom} => ∃ k, f^[k] x.1 = y.1) := by
  let Φ : (Quot fun x y : {d // d ∈ m.dom} => ∃ k, f^[k] x.1 = y.1) → ℕ :=
    Quot.lift (fun x => m.orbKey f x.1)
      (fun x y h => (orbKey_eq_iff hnd hf x.2 y.2).2 h)
  have hΦ : Function.Injective Φ := by
    intro a b
    refine Quot.inductionOn a (fun x => Quot.inductionOn b (fun y h => ?_))
    exact Quot.sound ((orbKey_eq_iff hnd hf x.2 y.2).1 h)
  have hrange : Set.range Φ = ↑(m.dom.map (m.orbKey f)).toFinset := by
    ext n
    constructor
    · rintro ⟨q, rfl⟩
      induction q using Quot.ind with
      | mk x => simpa using ⟨x.1, x.2, rfl⟩
    · intro hn
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hn)
      exact ⟨Quot.mk _ ⟨d, hd⟩, rfl⟩
  have h1 : Nat.card (Quot fun x y : {d // d ∈ m.dom} => ∃ k, f^[k] x.1 = y.1) =
      Nat.card (Set.range Φ) := Nat.card_congr (Equiv.ofInjective Φ hΦ)
  rw [h1, hrange]
  unfold MData.orbCount
  rw [length_eraseDups_eq_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- The number of orbits as the cycle count of the transferred permutation. -/
theorem orbCount_eq_cycCount (hnd : m.dom.Nodup) (hf : PermOn m f) :
    m.orbCount f = cycCount hf.toPerm := by
  rw [orbCount_eq_card hnd hf]
  unfold cycCount
  refine Nat.card_congr (Quot.congrRight ?_)
  intro x y
  exact (hf.sameCycle_toPerm_iff x y).symm

/-! ### Cycle-count deltas for permutations of a finite type -/

section CycDelta

open DirectedDistances.PlanarMap

variable {β : Type*} [Finite β] [DecidableEq β]

omit [DecidableEq β] in
/-- Adding a fixed point adds one cycle. -/
theorem cycCount_optionExtend (σ : Equiv.Perm β) :
    cycCount (optionExtend σ) = cycCount σ + 1 := by
  let _ : Fintype β := Fintype.ofFinite β
  have h := optionExtend_orbit_count σ
  rw [← cycCount_eq_fintypeCard, ← cycCount_eq_fintypeCard] at h
  exact h

/-- Splicing a fresh point into a cycle keeps the number of cycles. -/
theorem cycCount_insertAfterFresh (σ : Equiv.Perm β) (a : β) :
    cycCount (insertAfterFresh σ a) = cycCount σ := by
  let _ : Fintype β := Fintype.ofFinite β
  have h := insertAfterFresh_orbit_count σ a
  rw [← cycCount_eq_fintypeCard, ← cycCount_eq_fintypeCard] at h
  exact h

/-- Exchanging the images of two points of one cycle splits it: one more cycle. -/
theorem cycCount_mul_swap_of_sameCycle (σ : Equiv.Perm β) {a b : β} (hab : a ≠ b)
    (hs : σ.SameCycle a b) : cycCount (σ * Equiv.swap a b) = cycCount σ + 1 := by
  let _ : Fintype β := Fintype.ofFinite β
  have h := sameCycle_split_orbit_count σ hab hs
  rw [← cycCount_eq_fintypeCard, ← cycCount_eq_fintypeCard] at h
  exact h

/-- If `a`, `b` are in different cycles, exchanging their images merges the two cycles. -/
theorem sameCycle_mul_swap_of_not_sameCycle (σ : Equiv.Perm β) {a b : β}
    (hs : ¬ σ.SameCycle a b) : (σ * Equiv.swap a b).SameCycle a b := by
  set g := σ * Equiv.swap a b with hg
  have hab : a ≠ b := fun h => hs (h ▸ Equiv.Perm.SameCycle.refl σ a)
  have hperiodic : b ∈ Function.periodicPts (⇑σ) := by
    refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
    change (⇑σ)^[orderOf σ] b = b
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl
  set p := Function.minimalPeriod (⇑σ) b with hp
  have hppos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hperiodic
  have hga : g a = σ b := by simp [hg]
  have hnotA : ∀ j : ℕ, (σ ^ j) b ≠ a := by
    intro j hj
    exact hs ((Equiv.Perm.SameCycle.symm ⟨(j : ℤ), by simpa using hj⟩))
  have hnotB : ∀ j : ℕ, 1 ≤ j → j < p → (σ ^ j) b ≠ b := by
    intro j hj1 hjp hjb
    apply Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega) hjp
    change (⇑σ)^[j] b = b
    rw [← Equiv.Perm.coe_pow]; exact hjb
  have hclaim : ∀ j : ℕ, 1 ≤ j → j ≤ p → (g ^ j) a = (σ ^ j) b := by
    intro j hj1 hjp
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simp [hga]
      · have ih' := ih hjpos (by omega)
        have h1 : (σ ^ j) b ≠ a := hnotA j
        have h2 : (σ ^ j) b ≠ b := hnotB j hjpos (by omega)
        rw [pow_succ', Equiv.Perm.mul_apply, ih', hg, Equiv.Perm.mul_apply,
          Equiv.swap_apply_of_ne_of_ne h1 h2, pow_succ', Equiv.Perm.mul_apply]
  refine ⟨(p : ℤ), ?_⟩
  rw [zpow_natCast, hclaim p hppos le_rfl]
  have := Function.iterate_minimalPeriod (f := ⇑σ) (x := b)
  rw [← Equiv.Perm.coe_pow] at this
  exact this

theorem cycCount_mul_swap_of_not_sameCycle (σ : Equiv.Perm β) {a b : β}
    (hs : ¬ σ.SameCycle a b) : cycCount (σ * Equiv.swap a b) + 1 = cycCount σ := by
  have hab : a ≠ b := fun h => hs (h ▸ Equiv.Perm.SameCycle.refl σ a)
  have h := cycCount_mul_swap_of_sameCycle (σ * Equiv.swap a b) hab
    (sameCycle_mul_swap_of_not_sameCycle σ hs)
  rw [mul_assoc, Equiv.swap_mul_self, mul_one] at h
  exact h.symm

end CycDelta

/-! ### Delta lemmas for list-bounded data -/

section Deltas

open DirectedDistances.PlanarMap

variable {D : Type} [DecidableEq D] {m m' : MData D} {f f' : D → D}

omit [DecidableEq D] in
/-- A function that corresponds, under a bijection `e`, to a permutation `P` of a finite type is a
permutation of the dart list. -/
theorem PermOn.of_equiv {α : Type*} (e : α ≃ {d // d ∈ m'.dom}) (P : Equiv.Perm α)
    (h : ∀ o, f' (e o).1 = (e (P o)).1) : PermOn m' f' := by
  refine ⟨fun d hd => ?_, fun d hd d' hd' hh => ?_⟩
  · obtain ⟨o, ho⟩ := e.surjective ⟨d, hd⟩
    have h1 := h o
    rw [ho] at h1
    rw [show f' d = (e (P o)).1 from h1]
    exact (e (P o)).2
  · obtain ⟨o, ho⟩ := e.surjective ⟨d, hd⟩
    obtain ⟨o', ho'⟩ := e.surjective ⟨d', hd'⟩
    have h1 := h o
    have h2 := h o'
    rw [ho] at h1
    rw [ho'] at h2
    have h3 : e (P o) = e (P o') := Subtype.ext (h1.symm.trans (hh.trans h2))
    have h4 : o = o' := P.injective (e.injective h3)
    subst h4
    have := congrArg Subtype.val (ho.symm.trans ho')
    exact this

/-- The number of orbits of `f'` is the cycle count of any permutation `P` corresponding to it
under a bijection. -/
theorem orbCount_of_equiv {α : Type*} [Finite α] (hnd' : m'.dom.Nodup)
    (e : α ≃ {d // d ∈ m'.dom}) (P : Equiv.Perm α)
    (h : ∀ o, f' (e o).1 = (e (P o)).1) : m'.orbCount f' = cycCount P := by
  have hf' := PermOn.of_equiv e P h
  rw [orbCount_eq_cycCount hnd' hf']
  exact (cycCount_congr e P hf'.toPerm (fun x => Subtype.ext (h x))).symm

/-- Appending a fresh dart `n`: `{d // d ∈ m.dom} ∪ {n} ≃ {d // d ∈ m'.dom}`. -/
def freshEquiv {n : D} (hdom : m'.dom = m.dom ++ [n]) (hn : n ∉ m.dom) :
    Option {d // d ∈ m.dom} ≃ {d // d ∈ m'.dom} where
  toFun o := o.elim ⟨n, by rw [hdom]; simp⟩ (fun x => ⟨x.1, by rw [hdom]; simp [x.2]⟩)
  invFun y := if h : y.1 ∈ m.dom then some ⟨y.1, h⟩ else none
  left_inv o := by
    cases o with
    | none => simp [hn]
    | some x => simp [x.2]
  right_inv y := by
    by_cases h : y.1 ∈ m.dom
    · simp [h]
    · have hy : y.1 = n := by
        have h2 : y.1 ∈ m.dom ++ [n] := by rw [← hdom]; exact y.2
        simpa [h] using h2
      simp only [h, dite_false, Option.elim_none]
      exact Subtype.ext hy.symm

@[simp] theorem freshEquiv_none {n : D} (hdom : m'.dom = m.dom ++ [n]) (hn : n ∉ m.dom) :
    (freshEquiv hdom hn none).1 = n := rfl

@[simp] theorem freshEquiv_some {n : D} (hdom : m'.dom = m.dom ++ [n]) (hn : n ∉ m.dom)
    (x : {d // d ∈ m.dom}) : (freshEquiv hdom hn (some x)).1 = x.1 := rfl

omit [DecidableEq D] in
theorem nodup_fresh {n : D} (hnd : m.dom.Nodup) (hn : n ∉ m.dom)
    (hdom : m'.dom = m.dom ++ [n]) : m'.dom.Nodup := by
  rw [hdom]
  simp only [List.nodup_append, hnd, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
    List.nodup_nil, and_self, true_and]
  intro a ha b hb hab
  rw [List.mem_singleton] at hb
  exact hn (hb ▸ hab ▸ ha)

/-- The identity bijection when the dart lists coincide. -/
def sameDomEquiv (hdom : m'.dom = m.dom) : {d // d ∈ m.dom} ≃ {d // d ∈ m'.dom} :=
  Equiv.subtypeEquivRight (fun x => by rw [hdom])

omit [DecidableEq D] in
@[simp] theorem sameDomEquiv_coe (hdom : m'.dom = m.dom) (x : {d // d ∈ m.dom}) :
    (sameDomEquiv hdom x).1 = x.1 := rfl

/-! #### A fresh fixed point -/

theorem fresh_fixed_h {n : D} (hf : PermOn m f) (hdom : m'.dom = m.dom ++ [n]) (hn : n ∉ m.dom)
    (hold : ∀ d ∈ m.dom, f' d = f d) (hnew : f' n = n) :
    ∀ o, f' (freshEquiv hdom hn o).1 = (freshEquiv hdom hn (optionExtend hf.toPerm o)).1 := by
  intro o
  cases o with
  | none => simp [hnew]
  | some x => simp [hold x.1 x.2, PermOn.toPerm_apply_coe]

theorem permOn_fresh_fixed {n : D} (hf : PermOn m f) (hdom : m'.dom = m.dom ++ [n])
    (hn : n ∉ m.dom) (hold : ∀ d ∈ m.dom, f' d = f d) (hnew : f' n = n) : PermOn m' f' :=
  PermOn.of_equiv (freshEquiv hdom hn) (optionExtend hf.toPerm)
    (fresh_fixed_h hf hdom hn hold hnew)

/-- Appending a fresh fixed point adds one orbit. -/
theorem orbCount_fresh_fixed {n : D} (hnd : m.dom.Nodup) (hf : PermOn m f)
    (hdom : m'.dom = m.dom ++ [n]) (hn : n ∉ m.dom)
    (hold : ∀ d ∈ m.dom, f' d = f d) (hnew : f' n = n) :
    m'.orbCount f' = m.orbCount f + 1 := by
  rw [orbCount_of_equiv (nodup_fresh hnd hn hdom) (freshEquiv hdom hn) _
    (fresh_fixed_h hf hdom hn hold hnew), cycCount_optionExtend, orbCount_eq_cycCount hnd hf]

/-! #### Splicing a fresh dart into a cycle -/

theorem insert_after_h {n a : D} (hf : PermOn m f) (hdom : m'.dom = m.dom ++ [n])
    (hn : n ∉ m.dom) (ha : a ∈ m.dom) (hold : ∀ d ∈ m.dom, d ≠ a → f' d = f d)
    (hna : f' a = n) (hnn : f' n = f a) :
    ∀ o, f' (freshEquiv hdom hn o).1 =
      (freshEquiv hdom hn (insertAfterFresh hf.toPerm ⟨a, ha⟩ o)).1 := by
  intro o
  cases o with
  | none =>
    rw [insertAfterFresh_apply_right]
    simpa [PermOn.toPerm_apply_coe] using hnn
  | some x =>
    by_cases hx : x = ⟨a, ha⟩
    · subst hx
      rw [insertAfterFresh_apply_left]
      simpa using hna
    · rw [insertAfterFresh_apply_of_ne _ _ _ hx]
      have hxa : x.1 ≠ a := fun h => hx (Subtype.ext h)
      simp [hold x.1 x.2 hxa, PermOn.toPerm_apply_coe]

theorem permOn_insert_after {n a : D} (hf : PermOn m f) (hdom : m'.dom = m.dom ++ [n])
    (hn : n ∉ m.dom) (ha : a ∈ m.dom) (hold : ∀ d ∈ m.dom, d ≠ a → f' d = f d)
    (hna : f' a = n) (hnn : f' n = f a) : PermOn m' f' :=
  PermOn.of_equiv (freshEquiv hdom hn) (insertAfterFresh hf.toPerm ⟨a, ha⟩)
    (insert_after_h hf hdom hn ha hold hna hnn)

/-- Splicing a fresh dart `n` into the cycle of `a`, right after `a`, keeps the number of
orbits.  (Splicing before `b` is the case `a := f⁻¹ b`.) -/
theorem orbCount_insert_after {n a : D} (hnd : m.dom.Nodup) (hf : PermOn m f)
    (hdom : m'.dom = m.dom ++ [n]) (hn : n ∉ m.dom) (ha : a ∈ m.dom)
    (hold : ∀ d ∈ m.dom, d ≠ a → f' d = f d) (hna : f' a = n) (hnn : f' n = f a) :
    m'.orbCount f' = m.orbCount f := by
  rw [orbCount_of_equiv (nodup_fresh hnd hn hdom) (freshEquiv hdom hn) _
    (insert_after_h hf hdom hn ha hold hna hnn), cycCount_insertAfterFresh,
    orbCount_eq_cycCount hnd hf]

/-! #### Exchanging the images of two darts -/

theorem swap_h {a b : D} (hf : PermOn m f) (hdom : m'.dom = m.dom)
    (ha : a ∈ m.dom) (hb : b ∈ m.dom)
    (hold : ∀ d ∈ m.dom, d ≠ a → d ≠ b → f' d = f d)
    (hfa : f' a = f b) (hfb : f' b = f a) :
    ∀ x, f' (sameDomEquiv hdom x).1 =
      (sameDomEquiv hdom ((hf.toPerm * Equiv.swap (⟨a, ha⟩ : {d // d ∈ m.dom}) ⟨b, hb⟩) x)).1 := by
  intro x
  by_cases hxa : x = ⟨a, ha⟩
  · subst hxa
    simpa [PermOn.toPerm_apply_coe] using hfa
  · by_cases hxb : x = ⟨b, hb⟩
    · subst hxb
      simpa [PermOn.toPerm_apply_coe] using hfb
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb]
      have h1 : x.1 ≠ a := fun h => hxa (Subtype.ext h)
      have h2 : x.1 ≠ b := fun h => hxb (Subtype.ext h)
      simp [hold x.1 x.2 h1 h2, PermOn.toPerm_apply_coe]

theorem permOn_swap {a b : D} (hf : PermOn m f) (hdom : m'.dom = m.dom)
    (ha : a ∈ m.dom) (hb : b ∈ m.dom)
    (hold : ∀ d ∈ m.dom, d ≠ a → d ≠ b → f' d = f d)
    (hfa : f' a = f b) (hfb : f' b = f a) : PermOn m' f' :=
  PermOn.of_equiv (sameDomEquiv hdom) (hf.toPerm * Equiv.swap (⟨a, ha⟩ : {d // d ∈ m.dom}) ⟨b, hb⟩)
    (swap_h hf hdom ha hb hold hfa hfb)

/-- Exchanging the images of two darts of one orbit splits it: one more orbit. -/
theorem orbCount_swap_split {a b : D} (hnd : m.dom.Nodup) (hf : PermOn m f)
    (hdom : m'.dom = m.dom) (ha : a ∈ m.dom) (hb : b ∈ m.dom) (hab : a ≠ b)
    (hold : ∀ d ∈ m.dom, d ≠ a → d ≠ b → f' d = f d)
    (hfa : f' a = f b) (hfb : f' b = f a) (hsame : ∃ k, f^[k] a = b) :
    m'.orbCount f' = m.orbCount f + 1 := by
  have hnd' : m'.dom.Nodup := by rw [hdom]; exact hnd
  rw [orbCount_of_equiv hnd' (sameDomEquiv hdom) _ (swap_h hf hdom ha hb hold hfa hfb),
    cycCount_mul_swap_of_sameCycle _ (fun h => hab (congrArg Subtype.val h))
      ((hf.sameCycle_toPerm_iff ⟨a, ha⟩ ⟨b, hb⟩).2 hsame), orbCount_eq_cycCount hnd hf]

/-- Exchanging the images of two darts of different orbits merges them: one orbit fewer. -/
theorem orbCount_swap_merge {a b : D} (hnd : m.dom.Nodup) (hf : PermOn m f)
    (hdom : m'.dom = m.dom) (ha : a ∈ m.dom) (hb : b ∈ m.dom)
    (hold : ∀ d ∈ m.dom, d ≠ a → d ≠ b → f' d = f d)
    (hfa : f' a = f b) (hfb : f' b = f a) (hdiff : ¬ ∃ k, f^[k] a = b) :
    m'.orbCount f' + 1 = m.orbCount f := by
  have hnd' : m'.dom.Nodup := by rw [hdom]; exact hnd
  rw [orbCount_of_equiv hnd' (sameDomEquiv hdom) _ (swap_h hf hdom ha hb hold hfa hfb),
    orbCount_eq_cycCount hnd hf]
  exact cycCount_mul_swap_of_not_sameCycle _
    (fun h => hdiff ((hf.sameCycle_toPerm_iff ⟨a, ha⟩ ⟨b, hb⟩).1 h))

/-- Pairing two distinct fixed points (e.g. two half edges of an involution) into a 2-cycle
removes one orbit. -/
theorem orbCount_pair_fixed {a b : D} (hnd : m.dom.Nodup) (hf : PermOn m f)
    (hdom : m'.dom = m.dom) (ha : a ∈ m.dom) (hb : b ∈ m.dom) (hab : a ≠ b)
    (hfa : f a = a) (hfb : f b = b)
    (hold : ∀ d ∈ m.dom, d ≠ a → d ≠ b → f' d = f d)
    (hpa : f' a = b) (hpb : f' b = a) :
    m'.orbCount f' + 1 = m.orbCount f := by
  refine orbCount_swap_merge hnd hf hdom ha hb hold (by rw [hpa, hfb]) (by rw [hpb, hfa]) ?_
  rintro ⟨k, hk⟩
  have : f^[k] a = a := Function.iterate_fixed hfa k
  exact hab (this.symm.trans hk)

/-- Appending two fresh darts forming a 2-cycle (a new edge) adds one orbit. -/
theorem orbCount_fresh_pair {n₁ n₂ : D} (hnd : m.dom.Nodup) (hf : PermOn m f)
    (hdom : m'.dom = m.dom ++ [n₁, n₂]) (hn₁ : n₁ ∉ m.dom) (hn₂ : n₂ ∉ m.dom) (hne : n₁ ≠ n₂)
    (hold : ∀ d ∈ m.dom, f' d = f d) (h1 : f' n₁ = n₂) (h2 : f' n₂ = n₁) :
    m'.orbCount f' = m.orbCount f + 1 := by
  let m₁ : MData D := { m with dom := m.dom ++ [n₁] }
  let f₁ : D → D := fun d => if d = n₁ then n₁ else f d
  have hdom₁ : m₁.dom = m.dom ++ [n₁] := rfl
  have hold₁ : ∀ d ∈ m.dom, f₁ d = f d := by
    intro d hd
    have : d ≠ n₁ := fun h => hn₁ (h ▸ hd)
    simp [f₁, this]
  have hf₁ : PermOn m₁ f₁ := permOn_fresh_fixed hf hdom₁ hn₁ hold₁ (by simp [f₁])
  have hnd₁ : m₁.dom.Nodup := nodup_fresh hnd hn₁ hdom₁
  have c1 : m₁.orbCount f₁ = m.orbCount f + 1 :=
    orbCount_fresh_fixed hnd hf hdom₁ hn₁ hold₁ (by simp [f₁])
  have hn₂' : n₂ ∉ m₁.dom := by simp [hdom₁, hn₂, hne.symm]
  let m₂ : MData D := { m with dom := m₁.dom ++ [n₂] }
  let f₂ : D → D := fun d => if d = n₂ then n₂ else f₁ d
  have hdom₂ : m₂.dom = m₁.dom ++ [n₂] := rfl
  have hold₂ : ∀ d ∈ m₁.dom, f₂ d = f₁ d := by
    intro d hd
    have : d ≠ n₂ := fun h => hn₂' (h ▸ hd)
    simp [f₂, this]
  have hf₂ : PermOn m₂ f₂ := permOn_fresh_fixed hf₁ hdom₂ hn₂' hold₂ (by simp [f₂])
  have hnd₂ : m₂.dom.Nodup := nodup_fresh hnd₁ hn₂' hdom₂
  have c2 : m₂.orbCount f₂ = m₁.orbCount f₁ + 1 :=
    orbCount_fresh_fixed hnd₁ hf₁ hdom₂ hn₂' hold₂ (by simp [f₂])
  have hdomm : m'.dom = m₂.dom := by rw [hdom, hdom₂, hdom₁]; simp
  have ha : n₁ ∈ m₂.dom := by simp [hdom₂, hdom₁]
  have hb : n₂ ∈ m₂.dom := by simp [hdom₂]
  have hfa : f₂ n₁ = n₁ := by simp [f₂, f₁, hne]
  have hfb : f₂ n₂ = n₂ := by simp [f₂]
  have key := orbCount_pair_fixed (m' := m') (f' := f') hnd₂ hf₂ hdomm ha hb hne hfa hfb (by
    intro d hd hd1 hd2
    have hdm : d ∈ m.dom := by simpa [hdom₂, hdom₁, hd1, hd2] using hd
    rw [hold d hdm]
    simp [f₂, f₁, hd1, hd2]) h1 h2
  omega

end Deltas

end DirectedUST.Mullin
