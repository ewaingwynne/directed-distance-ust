module

public import DirectedUST.Internal.Thm110.Sign
public import DirectedUST.Infrastructure.Mated.Stretch
public import DirectedUST.Frozen.MatedMeandric.InstQuiverMeandricPoint
public import DirectedUST.Frozen.MatedMeandric.InstQuiverOpenMeandricVertex
public import DirectedUST.Infrastructure.Mated.Dyck
public import DirectedUST.Frozen.Probability.UniformMeandricSystem
public import DirectedUST.Frozen.Probability.InstMeasurableSpaceMeandricSystem

/-!
# Meandric systems from Dyck sign pairs (packet T10)

`meandricOfSigns n s` is the pair of arc diagrams (7.7) of a pair `s` of Dyck sign vectors
(junk off `DyckPair n`).  `uniformMeandricSystem_eq`: the uniform meandric system is the law of
`meandricOfSigns n s` for `s` drawn from `signMeasure (2n)` conditioned on `DyckPair n`.
`openOfPoint`, `sdpE_meandric_eq_open`: on `DyckPair n`, `MS_n` and `IMS_{0,2n}` of the sign
walks have the same directed distances (points `pt + 1`).
-/

@[expose] public section

noncomputable section

namespace DirectedUST.Internal.Thm110

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Mated
open scoped ENNReal

theorem catalan_pos_aux (n : ℕ) : 0 < catalan n := by
  by_contra h0
  have h1 := catalan_ge n
  have : catalan n = 0 := by omega
  rw [this] at h1
  simp at h1

theorem nonempty_dyckSign (n : ℕ) : Nonempty (DyckSign n) := by
  have : 0 < Nat.card (DyckSign n) := by rw [card_dyckSign]; exact catalan_pos_aux n
  exact (Nat.card_pos_iff.mp this).1

/-- The pair of arc diagrams of a pair of Dyck sign vectors. -/
def arcPair (n : ℕ) (p : DyckSign n × DyckSign n) : MeandricSystem n :=
  (arcOfDyck p.1, arcOfDyck p.2)

theorem arcPair_bijective (n : ℕ) : Function.Bijective (arcPair n) :=
  (arcOfDyck_bijective n).prodMap (arcOfDyck_bijective n)

open Classical in
/-- The meandric system of a pair of sign vectors, defined on `DyckPair n` by (7.7); junk
elsewhere. -/
def meandricOfSigns (n : ℕ) (s : SignPair (2 * n)) : MeandricSystem n :=
  if h : s ∈ DyckPair n then arcPair n (dyckPairEquiv n ⟨s, h⟩)
  else arcPair n (Classical.choice (nonempty_dyckSign n), Classical.choice (nonempty_dyckSign n))

/-- The bijection `DyckPair n ≃ MeandricSystem n`. -/
def dyckPairMeandric (n : ℕ) : DyckPair n ≃ MeandricSystem n :=
  (dyckPairEquiv n).trans (Equiv.ofBijective _ (arcPair_bijective n))

theorem meandricOfSigns_of_mem (n : ℕ) {s : SignPair (2 * n)} (h : s ∈ DyckPair n) :
    meandricOfSigns n s = dyckPairMeandric n ⟨s, h⟩ := by
  simp [meandricOfSigns, h, dyckPairMeandric]

theorem ncard_dyckPair_inter (n : ℕ) (Bad : Set (MeandricSystem n)) :
    (DyckPair n ∩ meandricOfSigns n ⁻¹' Bad).ncard = Bad.ncard := by
  have : DyckPair n ∩ meandricOfSigns n ⁻¹' Bad =
      Subtype.val '' ((dyckPairMeandric n).symm '' Bad) := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨h, hb⟩
      exact ⟨⟨s, h⟩, ⟨_, by rwa [meandricOfSigns_of_mem n h] at hb, by simp⟩, rfl⟩
    · rintro ⟨⟨t, ht⟩, ⟨M, hM, hMt⟩, rfl⟩
      refine ⟨ht, ?_⟩
      rw [meandricOfSigns_of_mem n ht]
      have : (dyckPairMeandric n) ⟨t, ht⟩ = M := by rw [← hMt]; simp
      rw [this]; exact hM
  rw [this, Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_image_of_injective _ (dyckPairMeandric n).symm.injective]

theorem measurableSet_dyckPair (n : ℕ) : MeasurableSet (DyckPair n) :=
  MeasurableSet.of_discrete

instance (n : ℕ) : Finite (MeandricSystem n) := by
  unfold MeandricSystem ArcDiagram; infer_instance

theorem ncard_univ_meandric (n : ℕ) :
    (Set.univ : Set (MeandricSystem n)).ncard = catalan n ^ 2 := by
  rw [← Nat.card_coe_set_eq, Nat.card_univ]
  unfold MeandricSystem
  rw [Nat.card_prod, card_arcDiagram, sq]

/-- The uniform meandric system is the conditional law of the sign pair given `DyckPair n`,
pushed through `meandricOfSigns`. -/
theorem uniformMeandricSystem_eq (n : ℕ) (Bad : Set (MeandricSystem n)) :
    uniformMeandricSystem n Bad =
      (signMeasure (2 * n))[| DyckPair n] (meandricOfSigns n ⁻¹' Bad) := by
  have hq0 : (4⁻¹ : ℝ≥0∞) ^ (2 * n) ≠ 0 := by simp
  have hqt : (4⁻¹ : ℝ≥0∞) ^ (2 * n) ≠ ⊤ := by simp
  have hC : ((catalan n ^ 2 : ℕ) : ℝ≥0∞) ≠ 0 := by
    have := catalan_pos_aux n
    simp only [ne_eq, Nat.cast_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true]
    omega
  have hCt : ((catalan n ^ 2 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [cond_apply (measurableSet_dyckPair n), signMeasure_apply, signMeasure_apply,
    ncard_dyckPair, ncard_dyckPair_inter]
  have hfin := Fintype.ofFinite (MeandricSystem n)
  have hcard : Fintype.card (MeandricSystem n) = catalan n ^ 2 := by
    rw [← Nat.card_eq_fintype_card, ← ncard_univ_meandric n, Set.ncard_univ]
  rw [uniformMeandricSystem, uniformOn_univ, hcard,
    Measure.count_apply_finite' (Set.toFinite Bad) (MeasurableSpace.measurableSet_top),
    ENNReal.mul_inv (Or.inl hC) (Or.inl hCt)]
  rw [mul_assoc, ← Set.ncard_eq_toFinset_card Bad (Set.toFinite Bad)]
  have key : ((4⁻¹ : ℝ≥0∞) ^ (2 * n))⁻¹ *
      ((Bad.ncard : ℝ≥0∞) * 4⁻¹ ^ (2 * n)) =
      Bad.ncard := by
    rw [mul_comm (Bad.ncard : ℝ≥0∞), ← mul_assoc, ENNReal.inv_mul_cancel hq0 hqt, one_mul]
  rw [key, div_eq_mul_inv, mul_comm]

/-- The point `pt + 1` of the meandric system, as a vertex of `IMS_{0,2n}`. -/
def openOfPoint {n : ℕ} (SL SR : ℤ → ℤ) {M : MeandricSystem n} (a : MeandricPoint M) :
    OpenMeandricVertex SL SR 0 (2 * n) :=
  ⟨(a.pt : ℤ) + 1, by omega, by have := a.pt.2; omega⟩

/-- The inverse of `openOfPoint`. -/
def pointOfOpen {n : ℕ} (SL SR : ℤ → ℤ) (M : MeandricSystem n)
    (v : OpenMeandricVertex SL SR 0 (2 * n)) : MeandricPoint M :=
  ⟨⟨(v.val - 1).toNat, by have := v.lo_lt; have := v.le_hi; omega⟩⟩

/-- Points of `MS_n` correspond to vertices of `IMS_{0,2n}` by `pt ↦ pt + 1`. -/
def pointEquivOpen {n : ℕ} (SL SR : ℤ → ℤ) (M : MeandricSystem n) :
    MeandricPoint M ≃ OpenMeandricVertex SL SR 0 (2 * n) where
  toFun := openOfPoint SL SR
  invFun := pointOfOpen SL SR M
  left_inv a := by
    obtain ⟨a⟩ := a
    simp only [pointOfOpen, openOfPoint, MeandricPoint.mk.injEq]
    ext; simp
  right_inv v := by
    obtain ⟨v, h1, h2⟩ := v
    simp only [pointOfOpen, openOfPoint, OpenMeandricVertex.mk.injEq]
    omega

theorem pointEquivOpen_adj {n : ℕ} (SL SR : ℤ → ℤ) (M : MeandricSystem n)
    (h1 : ∀ i j : Fin (2 * n), (M.1.1 i = j ∧ i < j) ↔
      IsMeandricArc SL ((i : ℕ) + 1 : ℤ) ((j : ℕ) + 1 : ℤ))
    (h2 : ∀ i j : Fin (2 * n), (M.2.1 i = j ∧ i < j) ↔
      IsMeandricArc SR ((i : ℕ) + 1 : ℤ) ((j : ℕ) + 1 : ℤ))
    (a b : MeandricPoint M) :
    Nonempty (a ⟶ b) ↔ Nonempty (pointEquivOpen SL SR M a ⟶ pointEquivOpen SL SR M b) := by
  have hlt : a.pt < b.pt ↔ (pointEquivOpen SL SR M a).val < (pointEquivOpen SL SR M b).val := by
    simp only [pointEquivOpen, Equiv.coe_fn_mk, openOfPoint]
    rw [Fin.lt_def]
    omega
  constructor
  · rintro ⟨e, hab, he0, he1, he2⟩
    refine ⟨⟨e, hlt.mp hab, fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
    · have := he0 h
      simp only [pointEquivOpen, Equiv.coe_fn_mk, openOfPoint]
      omega
    · have := (h1 a.pt b.pt).mp ⟨he1 h, hab⟩
      simpa [pointEquivOpen, openOfPoint] using this
    · have := (h2 a.pt b.pt).mp ⟨he2 h, hab⟩
      simpa [pointEquivOpen, openOfPoint] using this
  · rintro ⟨e, hab, he0, he1, he2⟩
    refine ⟨⟨e, hlt.mpr hab, fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
    · have := he0 h
      simp only [pointEquivOpen, Equiv.coe_fn_mk, openOfPoint] at this
      omega
    · have := he1 h
      have h3 := (h1 a.pt b.pt).mpr (by simpa [pointEquivOpen, openOfPoint] using this)
      simpa [pointEquivOpen, openOfPoint] using h3.1
    · have := he2 h
      have h3 := (h2 a.pt b.pt).mpr (by simpa [pointEquivOpen, openOfPoint] using this)
      simpa [pointEquivOpen, openOfPoint] using h3.1

theorem meandricOfSigns_fst {n : ℕ} {s : SignPair (2 * n)} (hs : s ∈ DyckPair n) :
    (meandricOfSigns n s).1 = arcOfDyck ⟨fun i => (s i).1, hs.1⟩ := by
  rw [meandricOfSigns_of_mem n hs]; rfl

theorem meandricOfSigns_snd {n : ℕ} {s : SignPair (2 * n)} (hs : s ∈ DyckPair n) :
    (meandricOfSigns n s).2 = arcOfDyck ⟨fun i => (s i).2, hs.2⟩ := by
  rw [meandricOfSigns_of_mem n hs]; rfl

/-- On `DyckPair n`, the directed distance in `MS_n` between points `a, b` equals the directed
distance in `IMS_{0,2n}` of the sign walks between the points `pt + 1`. -/
theorem sdpE_meandric_eq_open {n : ℕ} {s : SignPair (2 * n)} (hs : s ∈ DyckPair n)
    (a b : MeandricPoint (meandricOfSigns n s)) :
    sdpE a b = sdpE (openOfPoint (signWalk fun i => (s i).1) (signWalk fun i => (s i).2) a)
      (openOfPoint (signWalk fun i => (s i).1) (signWalk fun i => (s i).2) b) := by
  have h1 : ∀ i j : Fin (2 * n), ((meandricOfSigns n s).1.1 i = j ∧ i < j) ↔
      IsMeandricArc (signWalk fun i => (s i).1) ((i : ℕ) + 1 : ℤ) ((j : ℕ) + 1 : ℤ) := by
    intro i j
    rw [meandricOfSigns_fst hs]
    exact arcOfDyck_spec ⟨fun i => (s i).1, hs.1⟩ i j
  have h2 : ∀ i j : Fin (2 * n), ((meandricOfSigns n s).2.1 i = j ∧ i < j) ↔
      IsMeandricArc (signWalk fun i => (s i).2) ((i : ℕ) + 1 : ℤ) ((j : ℕ) + 1 : ℤ) := by
    intro i j
    rw [meandricOfSigns_snd hs]
    exact arcOfDyck_spec ⟨fun i => (s i).2, hs.2⟩ i j
  exact (sdpE_eq_of_adj_iff (pointEquivOpen _ _ (meandricOfSigns n s))
    (pointEquivOpen_adj _ _ _ h1 h2) a b).symm

theorem openOfPoint_le_iff {n : ℕ} (SL SR : ℤ → ℤ) {M : MeandricSystem n}
    (a b : MeandricPoint M) :
    a.pt ≤ b.pt ↔ (openOfPoint SL SR a).val ≤ (openOfPoint SL SR b).val := by
  simp only [openOfPoint, Fin.le_def]
  omega

/-- Existential statements about ordered pairs of points transfer to `IMS_{0,2n}`. -/
theorem exists_point_iff {n : ℕ} {s : SignPair (2 * n)} (hs : s ∈ DyckPair n)
    (R : ℝ≥0∞ → Prop) :
    (∃ a b : MeandricPoint (meandricOfSigns n s), a.pt ≤ b.pt ∧ R (sdpE a b)) ↔
      ∃ a b : OpenMeandricVertex (signWalk fun i => (s i).1) (signWalk fun i => (s i).2) 0
        (2 * n),
        a.val ≤ b.val ∧ R (sdpE a b) := by
  constructor
  · rintro ⟨a, b, hab, h⟩
    exact ⟨_, _, (openOfPoint_le_iff _ _ a b).mp hab, by rwa [← sdpE_meandric_eq_open hs]⟩
  · rintro ⟨a, b, hab, h⟩
    let f := pointEquivOpen (signWalk fun i => (s i).1) (signWalk fun i => (s i).2)
      (meandricOfSigns n s)
    have ea : openOfPoint (signWalk fun i => (s i).1) (signWalk fun i => (s i).2) (f.symm a) =
        a := f.apply_symm_apply a
    have eb : openOfPoint (signWalk fun i => (s i).1) (signWalk fun i => (s i).2) (f.symm b) =
        b := f.apply_symm_apply b
    refine ⟨f.symm a, f.symm b, ?_, ?_⟩
    · rw [openOfPoint_le_iff (signWalk fun i => (s i).1) (signWalk fun i => (s i).2), ea, eb]
      exact hab
    · rw [sdpE_meandric_eq_open hs, ea, eb]
      exact h

/-- Universal statements about ordered pairs of points transfer to `IMS_{0,2n}`. -/
theorem forall_point_iff {n : ℕ} {s : SignPair (2 * n)} (hs : s ∈ DyckPair n)
    (R : ℝ≥0∞ → Prop) :
    (∀ a b : MeandricPoint (meandricOfSigns n s), a.pt ≤ b.pt → R (sdpE a b)) ↔
      ∀ a b : OpenMeandricVertex (signWalk fun i => (s i).1) (signWalk fun i => (s i).2) 0
        (2 * n),
        a.val ≤ b.val → R (sdpE a b) := by
  have := exists_point_iff hs (fun x => ¬ R x)
  constructor
  · intro h a b hab
    by_contra hR
    exact (this.mpr ⟨a, b, hab, hR⟩).elim fun a' ⟨b', hab', hR'⟩ => hR' (h a' b' hab')
  · intro h a b hab
    by_contra hR
    obtain ⟨a', b', hab', hR'⟩ := this.mp ⟨a, b, hab, hR⟩
    exact hR' (h a' b' hab')

end DirectedUST.Internal.Thm110
