module

public import DirectedUST.Frozen.Probability.SdpE
public import DirectedUST.Frozen.MatedMeandric.InstQuiverOpenMeandricVertex
public import DirectedUST.Frozen.MatedMeandric.InstQuiverMatedCRTVertex
public import DirectedUST.Frozen.MatedMeandric.InstQuiverMatedVertex
public import DirectedUST.Frozen.MatedMeandric.MatedVertex_toOpenMeandric
public import DirectedUST.Frozen.MatedMeandric.MatedVertex_toMatedCRT

/-!
# Stretch lemmas for the directed distance `sdpE` (packet MT1)

Generic comparison lemmas (no Mullin procedure, no probability) used to compare the discrete mated
map, the open meandric system and the mated-CRT map (`SEC7-design.md` §2.2):

* `sdpE_eq_of_adj_iff`: a vertex equivalence preserving adjacency preserves `sdpE`;
* `sdpE_le_mul_of_adj`: if `φ` maps every arrow to a pair at distance `≤ K`, then
  `sdpE (φ a) (φ b) ≤ K * sdpE a b` (`sdpE_le_of_adj` for `K = 1`);
* `two_sided_of_stretch`: two one-sided stretch bounds give the two-sided comparison of `CompEvent`;
* `openEquiv`, `crtEquiv`: the identifications `MatedVertex xs 0 n ≃ OpenMeandricVertex SL SR 0 n`
  and `≃ MatedCRTVertex L R 0 n` by the integer label.
-/

@[expose] public section

namespace DirectedUST.Mated

open Quiver DirectedDistances
open scoped ENNReal

universe u v u' v'

section Generic

variable {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]

theorem sdpE_triangle (a b c : V) : sdpE a c ≤ sdpE a b + sdpE b c := by
  unfold sdpE
  rw [← ENat.toENNReal_add]
  exact ENat.toENNReal_le.mpr (sdp_triangle a b c)

theorem sdpE_self (a : V) : sdpE a a = 0 := by simp [sdpE]

theorem sdpE_le_length {a b : V} (p : Path a b) : sdpE a b ≤ (p.length : ℝ≥0∞) := by
  unfold sdpE
  have := sdp_le_length p
  have h2 := ENat.toENNReal_le.mpr this
  simpa using h2

theorem sdpE_eq_top_of_not_reachable {a b : V} (h : ¬ Reachable a b) : sdpE a b = ⊤ := by
  simp [sdpE, sdp_eq_top_iff_not_reachable.mpr h]

theorem exists_path_length_eq_sdpE {a b : V} (h : Reachable a b) :
    ∃ p : Path a b, (p.length : ℝ≥0∞) = sdpE a b := by
  obtain ⟨p, hp⟩ := exists_length_eq_sdp h
  refine ⟨p, ?_⟩
  unfold sdpE
  rw [← hp]
  simp

theorem sdpE_le_one_of_hom {a b : V} (e : a ⟶ b) : sdpE a b ≤ 1 := by
  simpa using sdpE_le_length (Path.nil.cons e)

theorem sdpE_map_path_le (φ : V → W) (K : ℝ≥0∞)
    (h : ∀ x y : V, Nonempty (x ⟶ y) → sdpE (φ x) (φ y) ≤ K) {a b : V} (p : Path a b) :
    sdpE (φ a) (φ b) ≤ K * (p.length : ℝ≥0∞) := by
  induction p with
  | nil => simp [sdpE_self]
  | @cons b c p e ih =>
    calc sdpE (φ a) (φ c) ≤ sdpE (φ a) (φ b) + sdpE (φ b) (φ c) := sdpE_triangle _ _ _
      _ ≤ K * (p.length : ℝ≥0∞) + K := add_le_add ih (h _ _ ⟨e⟩)
      _ = K * ((p.cons e).length : ℝ≥0∞) := by
        simp [Path.length_cons, mul_add]

/-- Stretch lemma: if every arrow `x ⟶ y` of `V` is sent by `φ` to a pair of `W` at `sdpE`-distance
at most `K ≠ 0`, then `sdpE (φ a) (φ b) ≤ K * sdpE a b` for all `a b`. -/
theorem sdpE_le_mul_of_adj (φ : V → W) (K : ℝ≥0∞) (hK : K ≠ 0)
    (h : ∀ x y : V, Nonempty (x ⟶ y) → sdpE (φ x) (φ y) ≤ K) (a b : V) :
    sdpE (φ a) (φ b) ≤ K * sdpE a b := by
  by_cases hr : Reachable a b
  · obtain ⟨p, hp⟩ := exists_path_length_eq_sdpE hr
    rw [← hp]
    exact sdpE_map_path_le φ K h p
  · rw [sdpE_eq_top_of_not_reachable hr, ENNReal.mul_top hK]
    exact le_top

theorem sdpE_le_of_adj (φ : V → W)
    (h : ∀ x y : V, Nonempty (x ⟶ y) → sdpE (φ x) (φ y) ≤ 1) (a b : V) :
    sdpE (φ a) (φ b) ≤ sdpE a b := by
  simpa using sdpE_le_mul_of_adj φ 1 one_ne_zero h a b

/-- An adjacency-preserving vertex equivalence preserves `sdpE`. -/
theorem sdpE_eq_of_adj_iff (f : V ≃ W)
    (h : ∀ a b : V, Nonempty (a ⟶ b) ↔ Nonempty (f a ⟶ f b)) (a b : V) :
    sdpE (f a) (f b) = sdpE a b := by
  have h1 : ∀ x y : V, Nonempty (x ⟶ y) → sdpE (f x) (f y) ≤ 1 := fun x y hxy => by
    obtain ⟨e⟩ := (h x y).mp hxy
    exact sdpE_le_one_of_hom e
  have h2 : ∀ x y : W, Nonempty (x ⟶ y) → sdpE (f.symm x) (f.symm y) ≤ 1 := fun x y hxy => by
    have : Nonempty (f (f.symm x) ⟶ f (f.symm y)) := by simpa using hxy
    obtain ⟨e⟩ := (h _ _).mpr this
    exact sdpE_le_one_of_hom e
  apply le_antisymm
  · simpa using sdpE_le_of_adj f h1 a b
  · have := sdpE_le_of_adj f.symm h2 (f a) (f b)
    simpa using this

end Generic

/-- Two one-sided stretch bounds `x ≤ K y`, `y ≤ K x` give the two-sided comparison
`K⁻¹ x ≤ y ≤ K x` (the form of `CompEvent`). -/
theorem two_sided_of_stretch {K : ℝ} (hK : 0 < K) {x y : ℝ≥0∞}
    (h1 : x ≤ ENNReal.ofReal K * y) (h2 : y ≤ ENNReal.ofReal K * x) :
    ENNReal.ofReal K⁻¹ * x ≤ y ∧ y ≤ ENNReal.ofReal K * x := by
  refine ⟨?_, h2⟩
  have hK0 : ENNReal.ofReal K ≠ 0 := by simpa using hK
  have hKt : ENNReal.ofReal K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hinv : ENNReal.ofReal K⁻¹ = (ENNReal.ofReal K)⁻¹ := ENNReal.ofReal_inv_of_pos hK
  rw [hinv, ENNReal.inv_mul_le_iff hK0 hKt]
  exact h1

/-! ### The identifications by the integer label -/

/-- `MatedVertex xs 0 n ≃ OpenMeandricVertex SL SR 0 n` by the integer label. -/
def openEquiv (xs : List Step) (n : ℕ) (SL SR : ℤ → ℤ) :
    MatedVertex xs 0 n ≃ OpenMeandricVertex SL SR 0 n where
  toFun a := a.toOpenMeandric SL SR
  invFun b := ⟨b.val.toNat, by have := b.lo_lt; omega, by have := b.le_hi; omega⟩
  left_inv a := by
    cases a; simp [MatedVertex.toOpenMeandric]
  right_inv b := by
    cases b with
    | mk val lo_lt le_hi =>
      simp only [MatedVertex.toOpenMeandric, OpenMeandricVertex.mk.injEq]
      omega

/-- `MatedVertex xs 0 n ≃ MatedCRTVertex L R 0 n` by the integer label. -/
def crtEquiv (xs : List Step) (n : ℕ) (L R : ℝ → ℝ) :
    MatedVertex xs 0 n ≃ MatedCRTVertex L R 0 n where
  toFun a := a.toMatedCRT L R
  invFun b := ⟨b.val.toNat, by have := b.lo_lt; omega, by have := b.le_hi; omega⟩
  left_inv a := by
    cases a; simp [MatedVertex.toMatedCRT]
  right_inv b := by
    cases b with
    | mk val lo_lt le_hi =>
      simp only [MatedVertex.toMatedCRT, MatedCRTVertex.mk.injEq]
      omega

@[simp] theorem openEquiv_val (xs : List Step) (n : ℕ) (SL SR : ℤ → ℤ) (a : MatedVertex xs 0 n) :
    ((openEquiv xs n SL SR) a).val = a.val := rfl

@[simp] theorem crtEquiv_val (xs : List Step) (n : ℕ) (L R : ℝ → ℝ) (a : MatedVertex xs 0 n) :
    ((crtEquiv xs n L R) a).val = a.val := rfl

end DirectedUST.Mated
