module

public import DirectedUST.Infrastructure.Mated.Stretch
public import DirectedUST.Infrastructure.Mated.Window
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Topology.Order.Compact

/-!
# Countable-time events for the mated-CRT map (packet T4)

For `m : ℕ`, `TIdx m` is the countable set of rational times in `[0, m]` and `TPath m = TIdx m → ℝ`
carries the product σ-algebra.  Replacing the infima over `[a, b]` of the edge condition (1.11)
by infima over the rational times in `[a, b]` gives:

* `infT`, `matedCondT`, the quiver `CRTVQ x y` (same shape as `MatedCRTVertex`);
* the events `crtUp T`, `crtLow τ` (the two events of the one-window bounds), which are measurable
  (`measurableSet_crtUp`, `measurableSet_crtLow`) because they only depend on a finite adjacency
  pattern of countable infima of coordinates;
* `sdpE_crt_eq_crtQ`: for paths continuous on `[0, m]` the countable infima are the infima of the
  images of the compact intervals, hence `sdpE` of the frozen `MatedCRTVertex` quiver is the `sdpE`
  of `CRTVQ`.
-/

@[expose] public section

noncomputable section

namespace DirectedUST.Internal.Thm112

open MeasureTheory Set Quiver DirectedDistances
open scoped ENNReal NNReal

/-- Rational times in `[0, m]`. -/
abbrev TIdx (m : ℕ) : Type := {q : ℚ // 0 ≤ q ∧ q ≤ m}

/-- Paths sampled at the rational times of `[0, m]`, with the product σ-algebra. -/
abbrev TPath (m : ℕ) : Type := TIdx m → ℝ

/-- The restriction of a path `ℝ≥0 → ℝ` to the rational times of `[0, m]`. -/
def restrictT (m : ℕ) (B : ℝ≥0 → ℝ) : TPath m := fun q => B ((q.1 : ℝ)).toNNReal

/-- The restriction of a path `ℝ → ℝ` to the rational times of `[0, m]`. -/
def restrictR (m : ℕ) (g : ℝ → ℝ) : TPath m := fun q => g (q.1 : ℝ)

/-- The infimum of a countable-time path over the rational times in `[a, b]`
(`0` if there are none or the path is unbounded below there). -/
def infT {m : ℕ} (x : TPath m) (a b : ℝ) : ℝ :=
  ⨅ q : {q : TIdx m // a ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ b}, x q.1

/-- The edge condition (1.11) for a countable-time path. -/
def matedCondT {m : ℕ} (x : TPath m) (i j : ℤ) : Prop :=
  max (infT x ((i : ℝ) - 1) i) (infT x ((j : ℝ) - 1) j) ≤ infT x (i : ℝ) ((j : ℝ) - 1)

/-- The vertices `1..m` of the countable-time mated-CRT map. -/
structure CRTVQ {m : ℕ} (_x _y : TPath m) where
  val : ℤ
  pos : 0 < val
  le : val ≤ m

instance instQuiverCRTVQ {m : ℕ} (x y : TPath m) : Quiver (CRTVQ x y) where
  Hom a b := {e : Fin 2 // a.val < b.val ∧ (e = 0 → matedCondT x a.val b.val) ∧
    (e = 1 → matedCondT y a.val b.val)}

/-- The large-distance event: some pair `(1, m)` is at `sdpE`-distance at least `T`. -/
def crtUp {m : ℕ} (T : ℝ≥0∞) (x y : TPath m) : Prop :=
  ∃ a b : CRTVQ x y, a.val = 1 ∧ b.val = m ∧ T ≤ sdpE a b

/-- The small-distance event: all ordered pairs are at `sdpE`-distance below `τ`. -/
def crtLow {m : ℕ} (τ : ℝ≥0∞) (x y : TPath m) : Prop :=
  ∀ a b : CRTVQ x y, a.val ≤ b.val → sdpE a b < τ

/-! ### Measurability -/

theorem measurable_infT {m : ℕ} (a b : ℝ) : Measurable fun x : TPath m => infT x a b := by
  unfold infT
  exact Measurable.iInf fun q => measurable_pi_apply q.1

theorem measurableSet_matedCondT {m : ℕ} (i j : ℤ) :
    MeasurableSet {x : TPath m | matedCondT x i j} :=
  measurableSet_le (((measurable_infT _ _).max (measurable_infT _ _))) (measurable_infT _ _)

/-- The pattern as a Boolean array. -/
def patternB {m : ℕ} (p : TPath m × TPath m) : Fin m × Fin m → Bool × Bool := by
  classical
  exact fun ij => (decide (matedCondT p.1 ((ij.1 : ℕ) + 1) ((ij.2 : ℕ) + 1)),
    decide (matedCondT p.2 ((ij.1 : ℕ) + 1) ((ij.2 : ℕ) + 1)))

theorem measurable_patternB (m : ℕ) : Measurable (patternB (m := m)) := by
  classical
  refine measurable_pi_iff.2 fun ij => Measurable.prodMk ?_ ?_
  · refine measurable_to_bool ?_
    have h : MeasurableSet ((fun p : TPath m × TPath m => p.1) ⁻¹'
        {x : TPath m | matedCondT x ((ij.1 : ℕ) + 1) ((ij.2 : ℕ) + 1)}) :=
      (measurableSet_matedCondT _ _).preimage measurable_fst
    convert h using 1
    ext p; simp
  · refine measurable_to_bool ?_
    have h : MeasurableSet ((fun p : TPath m × TPath m => p.2) ⁻¹'
        {x : TPath m | matedCondT x ((ij.1 : ℕ) + 1) ((ij.2 : ℕ) + 1)}) :=
      (measurableSet_matedCondT _ _).preimage measurable_snd
    convert h using 1
    ext p; simp

/-- Adjacency patterns agree on the vertices `1..m`. -/
def PatEq {m : ℕ} (p p' : TPath m × TPath m) : Prop :=
  ∀ i j : ℤ, 0 < i → i ≤ m → 0 < j → j ≤ m →
    (matedCondT p.1 i j ↔ matedCondT p'.1 i j) ∧ (matedCondT p.2 i j ↔ matedCondT p'.2 i j)

theorem patEq_of_patternB {m : ℕ} {p p' : TPath m × TPath m} (h : patternB p = patternB p') :
    PatEq p p' := by
  classical
  intro i j hi hi' hj hj'
  have key := congrFun h (⟨(i - 1).toNat, by omega⟩, ⟨(j - 1).toNat, by omega⟩)
  have e1 : (((i - 1).toNat : ℕ) : ℤ) + 1 = i := by omega
  have e2 : (((j - 1).toNat : ℕ) : ℤ) + 1 = j := by omega
  simp only [patternB, Prod.mk.injEq, decide_eq_decide, e1, e2] at key
  exact key

theorem PatEq.symm {m : ℕ} {p p' : TPath m × TPath m} (h : PatEq p p') : PatEq p' p :=
  fun i j a b c d => by
    have := h i j a b c d
    exact ⟨this.1.symm, this.2.symm⟩

/-- Vertex identification of two countable-time quivers by the label. -/
def vertexEquiv {m : ℕ} (x y x' y' : TPath m) : CRTVQ x y ≃ CRTVQ x' y' where
  toFun a := ⟨a.val, a.pos, a.le⟩
  invFun a := ⟨a.val, a.pos, a.le⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sdpE_vertexEquiv {m : ℕ} {x y x' y' : TPath m} (h : PatEq (x, y) (x', y'))
    (a b : CRTVQ x y) :
    sdpE (vertexEquiv x y x' y' a) (vertexEquiv x y x' y' b) = sdpE a b := by
  refine Mated.sdpE_eq_of_adj_iff (vertexEquiv x y x' y') ?_ a b
  intro a b
  have := h a.val b.val a.pos a.le b.pos b.le
  constructor
  · rintro ⟨⟨k, h1, h2, h3⟩⟩
    exact ⟨⟨k, h1, fun hk => this.1.1 (h2 hk), fun hk => this.2.1 (h3 hk)⟩⟩
  · rintro ⟨⟨k, h1, h2, h3⟩⟩
    exact ⟨⟨k, h1, fun hk => this.1.2 (h2 hk), fun hk => this.2.2 (h3 hk)⟩⟩

theorem crtUp_of_patEq {m : ℕ} {T : ℝ≥0∞} {p p' : TPath m × TPath m} (h : PatEq p p')
    (hp : crtUp T p.1 p.2) : crtUp T p'.1 p'.2 := by
  obtain ⟨a, b, ha, hb, hT⟩ := hp
  refine ⟨vertexEquiv _ _ _ _ a, vertexEquiv _ _ _ _ b, ha, hb, ?_⟩
  rwa [sdpE_vertexEquiv h]

theorem crtLow_of_patEq {m : ℕ} {τ : ℝ≥0∞} {p p' : TPath m × TPath m} (h : PatEq p p')
    (hp : crtLow τ p.1 p.2) : crtLow τ p'.1 p'.2 := by
  intro a b hab
  have e := sdpE_vertexEquiv h.symm a b
  have := hp (vertexEquiv _ _ _ _ a) (vertexEquiv _ _ _ _ b) hab
  rwa [sdpE_vertexEquiv h.symm] at this

/-- An event invariant under equality of adjacency patterns is measurable. -/
theorem measurableSet_of_patEq {m : ℕ} {A : Set (TPath m × TPath m)}
    (hA : ∀ p p', PatEq p p' → p ∈ A → p' ∈ A) : MeasurableSet A := by
  have : A = patternB ⁻¹' (patternB '' A) := by
    ext p
    refine ⟨fun hp => ⟨p, hp, rfl⟩, ?_⟩
    rintro ⟨q, hq, hqp⟩
    exact hA q p (patEq_of_patternB hqp) hq
  rw [this]
  exact measurable_patternB m (Set.toFinite _).measurableSet

theorem measurableSet_crtUp (m : ℕ) (T : ℝ≥0∞) :
    MeasurableSet {p : TPath m × TPath m | crtUp T p.1 p.2} :=
  measurableSet_of_patEq fun _ _ h hp => crtUp_of_patEq h hp

theorem measurableSet_crtLow (m : ℕ) (τ : ℝ≥0∞) :
    MeasurableSet {p : TPath m × TPath m | crtLow τ p.1 p.2} :=
  measurableSet_of_patEq fun _ _ h hp => crtLow_of_patEq h hp

/-! ### Continuous paths: countable infima are infima of images -/

/-- For `g` continuous on `[0, m]`, the infimum over rational times in `[a, b] ⊆ [0, m]` is the
infimum of the image of `[a, b]` (when `[a, b]` contains a rational). -/
theorem infT_restrictR_eq_sInf {m : ℕ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 (m : ℝ))) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ m) (hab : a ≤ b) (hq : a < b ∨ (a = b ∧ ∃ q : ℚ, (q : ℝ) = a)) :
    infT (restrictR m g) a b = sInf (g '' Icc a b) := by
  have hsub : Icc a b ⊆ Icc 0 (m : ℝ) := Icc_subset_Icc ha hb
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) (hg.mono hsub)
  have hleast : IsLeast (g '' Icc a b) (g x0) :=
    ⟨⟨x0, hx0, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
  rw [hleast.csInf_eq]
  -- a rational in `[a, b]`
  have hne : Nonempty {q : TIdx m // a ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ b} := by
    rcases hq with hlt | ⟨rfl, q, hqa⟩
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have h0 : (0 : ℝ) ≤ q := ha.trans hq1.le
      have h1 : (q : ℝ) ≤ m := hq2.le.trans hb
      exact ⟨⟨⟨q, by exact_mod_cast h0, by exact_mod_cast h1⟩, hq1.le, hq2.le⟩⟩
    · have h0 : (0 : ℝ) ≤ q := hqa ▸ ha
      have h1 : (q : ℝ) ≤ m := hqa ▸ hb
      exact ⟨⟨⟨q, by exact_mod_cast h0, by exact_mod_cast h1⟩, hqa.ge, hqa.le⟩⟩
  have hbdd : BddBelow (Set.range fun q : {q : TIdx m // a ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ b} =>
      restrictR m g q.1) :=
    ⟨g x0, by rintro _ ⟨q, rfl⟩; exact hmin ⟨q.2.1, q.2.2⟩⟩
  unfold infT
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.1 ((hg.mono hsub) x0 hx0) ε hε
    have : ∃ q : {q : TIdx m // a ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ b}, |(q.1.1 : ℝ) - x0| < δ := by
      rcases hq with hlt | ⟨rfl, q, hqa⟩
      · have hlt' : max a (x0 - δ) < min b (x0 + δ) := by
          rw [max_lt_iff, lt_min_iff, lt_min_iff]
          refine ⟨⟨hlt, ?_⟩, ?_, by linarith⟩
          · linarith [hx0.1]
          · linarith [hx0.2]
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt'
        rw [max_lt_iff] at hq1
        rw [lt_min_iff] at hq2
        have h0 : (0 : ℝ) ≤ q := ha.trans hq1.1.le
        have h1 : (q : ℝ) ≤ m := hq2.1.le.trans hb
        refine ⟨⟨⟨q, by exact_mod_cast h0, by exact_mod_cast h1⟩, hq1.1.le, hq2.1.le⟩, ?_⟩
        rw [abs_lt]; constructor <;> linarith [hq1.2, hq2.2]
      · have hx : x0 = a := le_antisymm hx0.2 hx0.1
        have h0 : (0 : ℝ) ≤ q := hqa ▸ ha
        have h1 : (q : ℝ) ≤ m := hqa ▸ hb
        refine ⟨⟨⟨q, by exact_mod_cast h0, by exact_mod_cast h1⟩, hqa.ge, hqa.le⟩, ?_⟩
        rw [hx, hqa]; simpa using hδ
    obtain ⟨q, hqδ⟩ := this
    have hd := hcont ⟨q.2.1, q.2.2⟩ (by rwa [Real.dist_eq])
    rw [Real.dist_eq, abs_lt] at hd
    have := ciInf_le hbdd q
    simp only [restrictR] at this ⊢
    linarith [hd.2]
  · exact le_ciInf fun q => hmin ⟨q.2.1, q.2.2⟩

theorem matedCond_iff_matedCondT {m : ℕ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 (m : ℝ)))
    {i j : ℤ} (hi : 0 < i) (hij : i < j) (hj : j ≤ m) :
    matedCond g i j ↔ matedCondT (restrictR m g) i j := by
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
  have e1 : infT (restrictR m g) ((i : ℝ) - 1) i = sInf (g '' Icc ((i : ℝ) - 1) i) :=
    infT_restrictR_eq_sInf hg (by linarith) (by linarith) (by linarith) (Or.inl (by linarith))
  have e2 : infT (restrictR m g) ((j : ℝ) - 1) j = sInf (g '' Icc ((j : ℝ) - 1) j) :=
    infT_restrictR_eq_sInf hg (by linarith) hj' (by linarith) (Or.inl (by linarith))
  have e3 : infT (restrictR m g) (i : ℝ) ((j : ℝ) - 1) = sInf (g '' Icc (i : ℝ) ((j : ℝ) - 1)) :=
    infT_restrictR_eq_sInf hg (by linarith) (by linarith) (by linarith)
      (by
        rcases lt_or_eq_of_le (show (i : ℝ) ≤ (j : ℝ) - 1 by linarith) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, (i : ℚ), by simp⟩)
  unfold matedCond matedCondT
  rw [e1, e2, e3]

/-- The identification of the frozen vertices with the countable-time vertices. -/
def crtVertexEquiv {m : ℕ} (g h : ℝ → ℝ) :
    MatedCRTVertex g h 0 m ≃ CRTVQ (restrictR m g) (restrictR m h) where
  toFun a := ⟨a.val, a.lo_lt, a.le_hi⟩
  invFun a := ⟨a.val, a.pos, a.le⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For paths continuous on `[0, m]`, the directed distance in the frozen quiver
`MatedCRTVertex g h 0 m` is the directed distance in the countable-time quiver `CRTVQ`. -/
theorem sdpE_crt_eq_crtQ {m : ℕ} {g h : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 (m : ℝ)))
    (hh : ContinuousOn h (Icc 0 (m : ℝ))) (a b : MatedCRTVertex g h 0 m) :
    sdpE a b = sdpE (⟨a.val, a.lo_lt, a.le_hi⟩ : CRTVQ (restrictR m g) (restrictR m h))
      ⟨b.val, b.lo_lt, b.le_hi⟩ := by
  refine (Mated.sdpE_eq_of_adj_iff (crtVertexEquiv g h) ?_ a b).symm
  intro a b
  constructor
  · rintro ⟨⟨k, h1, h2, h3⟩⟩
    exact ⟨⟨k, h1, fun hk => (matedCond_iff_matedCondT hg a.lo_lt h1 b.le_hi).1 (h2 hk),
      fun hk => (matedCond_iff_matedCondT hh a.lo_lt h1 b.le_hi).1 (h3 hk)⟩⟩
  · rintro ⟨⟨k, h1, h2, h3⟩⟩
    exact ⟨⟨k, h1, fun hk => (matedCond_iff_matedCondT hg a.lo_lt h1 b.le_hi).2 (h2 hk),
      fun hk => (matedCond_iff_matedCondT hh a.lo_lt h1 b.le_hi).2 (h3 hk)⟩⟩

/-- `restrictT` of a path indexed by `ℝ≥0` is `restrictR` of its extension to `ℝ`
(`t ↦ B t.toNNReal`). -/
theorem restrictT_eq_restrictR (m : ℕ) (B : ℝ≥0 → ℝ) :
    restrictT m B = restrictR m (fun t => B t.toNNReal) := rfl

/-- `sdpE_crt_eq_crtQ` in the form used for processes indexed by `ℝ≥0`. -/
theorem sdpE_crt_eq_crtQ_nnreal {m : ℕ} {L R : ℝ≥0 → ℝ} (hL : ContinuousOn L {t | t ≤ (m : ℝ≥0)})
    (hR : ContinuousOn R {t | t ≤ (m : ℝ≥0)})
    (a b : MatedCRTVertex (fun t => L t.toNNReal) (fun t => R t.toNNReal) 0 m) :
    sdpE a b = sdpE (⟨a.val, a.lo_lt, a.le_hi⟩ : CRTVQ (restrictT m L) (restrictT m R))
      ⟨b.val, b.lo_lt, b.le_hi⟩ := by
  have key : ∀ {B : ℝ≥0 → ℝ}, ContinuousOn B {t | t ≤ (m : ℝ≥0)} →
      ContinuousOn (fun t : ℝ => B t.toNNReal) (Icc 0 (m : ℝ)) := fun hB =>
    hB.comp continuous_real_toNNReal.continuousOn fun t ht => by
      simpa [Real.toNNReal_le_iff_le_coe] using ht.2
  exact sdpE_crt_eq_crtQ (key hL) (key hR) a b

end DirectedUST.Internal.Thm112

end
