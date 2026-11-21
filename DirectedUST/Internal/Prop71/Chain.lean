module

public import DirectedUST.Infrastructure.Mullin.Orientation.IncreasingCut
public import DirectedUST.Infrastructure.Mullin.Orientation.DualArrow
public import DirectedUST.Internal.Prop71.Arrow
public import DirectedUST.Internal.Prop71.ResultA
public import DirectedUST.Internal.Prop71.Degree

/-!
# The time chain of a geodesic and the chain bound (packet P71c)

* `geodesic_time_chain`: the time chain of a geodesic `u_0 → u_n` of `(m_n, E_n)` with the
  consecutive pairs `(a j, b j)` carrying an arrow `a_j* → b_j*` of the discrete mated map
  (`SEC7-design` §3.3; Result B).
* `sdpE_first_last_le`: Proposition 7.1 (b), deterministic form: if no red vertex has more than
  `D` triangles then `sdp(1*, n*) ≤ D (sdp(u_0, u_n) + 1)`.
-/

@[expose] public section

namespace DirectedUST.Internal

open Quiver DirectedDistances DirectedUST DirectedUST.Mullin DirectedUST.Mated
open scoped ENNReal

/-- **`geodesic_time_chain`** (Result B along a geodesic).  With `k = sdp(u_0, u_n)` there are
times `0 = b 0 ≤ a 1 < b 1 ≤ a 2 < … < b k ≤ a (k+1) = n` with `u_{b j} = u_{a (j+1)}`, such that
for `1 ≤ j ≤ k` with `0 < a j` there is an arrow `a_j* → b_j*` of the discrete mated map, and
`a j = 0` only for `j = 1`, `b 1 = 1`. -/
theorem geodesic_time_chain (xs : List Step) :
    ∃ (k : ℕ) (a b : ℕ → ℕ),
      (k : ℕ∞) = DirectedDistances.sdp (MullinVertex.u xs 0) (MullinVertex.u xs (Fin.last _)) ∧
      b 0 = 0 ∧ a (k + 1) = xs.length ∧
      (∀ j, j ≤ k → b j ≤ a (j + 1)) ∧
      (∀ j, 1 ≤ j → j ≤ k → a j < b j ∧ b j ≤ xs.length) ∧
      (∀ j, j ≤ k → uIdx xs (b j) = uIdx xs (a (j + 1))) ∧
      (∀ j, 1 ≤ j → j ≤ k → 0 < a j → ∀ x y : MatedVertex xs 0 xs.length,
        x.val = a j → y.val = b j → Nonempty (x ⟶ y)) ∧
      (∀ j, 1 ≤ j → j ≤ k → a j = 0 → j = 1 ∧ b 1 = 1) := by
  obtain ⟨k, a, b, hk, hb0, hak, hba, hab, hu, hd⟩ := geodesic_tpair_chain xs
  refine ⟨k, a, b, hk, hb0, hak, hba, hab, hu, ?_, ?_⟩
  · intro j h1 h2 ha x y hx hy
    obtain ⟨d, hd1, hd2⟩ := hd j h1 h2
    have hbn := (hab j h1 h2).2
    have := (tpair_iff_dualArrow xs (a := a j) (b := b j) ha hbn).1 ⟨d, hd1, hd2⟩
    rw [matedVertex_nonempty_hom_iff xs le_rfl x y, hx, hy]
    refine ⟨(hab j h1 h2).1, ?_⟩
    rcases this with ⟨h, -⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · intro j h1 h2 h0
    obtain ⟨d, hd1, hd2⟩ := hd j h1 h2
    have hbn := (hab j h1 h2).2
    have hlt := (hab j h1 h2).1
    have hj1 : j = 1 := by
      by_contra hne
      have hj2 : 2 ≤ j := by omega
      have h3 := hba (j - 1) (by omega)
      have h4 := (hab (j - 1) (by omega) (by omega)).1
      rw [show j - 1 + 1 = j by omega, h0] at h3
      omega
    subst hj1
    refine ⟨rfl, ?_⟩
    have hcl : tpair xs d = (0, b 1) := by rw [hd2, h0]
    have hr : isBlack d = false := by
      by_contra hbl
      have hbl' : isBlack d = true := by simpa using hbl
      have hmem := (exists_black_dart_iff xs 0 (b 1)).1 ⟨d, hd1, hbl', hcl⟩
      exact absurd hmem.1 (by simp)
    exact ((exists_red_dart_iff xs 0 (b 1)).1 ⟨d, hd1, hr, hcl⟩).1

/-- One block of the chain bound: two triangles at a common red vertex are at distance
`≤ D - 1` when no red vertex has more than `D` triangles. -/
theorem sdpE_block_le (xs : List Step) (D : ℕ) (hD : maxTriDeg xs ≤ D)
    (x y : MatedVertex xs 0 xs.length) (hxy : x.val ≤ y.val) (v : ℕ)
    (hx : v = uIdx xs (x.val - 1) ∨ v = uIdx xs x.val)
    (hy : v = uIdx xs (y.val - 1) ∨ v = uIdx xs y.val) :
    sdpE x y + 1 ≤ (D : ℝ≥0∞) := by
  have hvr : v < (MullinTriangulation.ofWalk xs).vred.length ∧
      (MullinTriangulation.ofWalk xs).vred[v]? = some true := by
    have h := uIdx_red xs (x.val)
    have h' := uIdx_red xs (x.val - 1)
    rcases hx with rfl | rfl
    · exact ⟨(List.getElem?_eq_some_iff.1 h').1, h'⟩
    · exact ⟨(List.getElem?_eq_some_iff.1 h).1, h⟩
  have hx' : v ∈ triVerts xs x.val :=
    (triVerts_red_iff xs x.lo_lt x.le_hi hvr.2).2 hx
  have hy' : v ∈ triVerts xs y.val :=
    (triVerts_red_iff xs y.lo_lt y.le_hi hvr.2).2 hy
  have h1 := result_A_path xs hvr.2 x y hxy hx' hy'
  have h2 : triDeg xs v ≤ D := by
    refine le_trans ?_ hD
    unfold maxTriDeg
    exact Finset.le_sup (f := triDeg xs) (Finset.mem_filter.2 ⟨Finset.mem_range.2 hvr.1, hvr.2⟩)
  exact h1.trans (by exact_mod_cast h2)

/-- **`sdpE_first_last_le`** (Proposition 7.1 (b), deterministic form): if no red vertex of `t_n`
has more than `D` triangles, then `sdp(1*, n*) ≤ D (sdp(u_0, u_n) + 1)`. -/
theorem sdpE_first_last_le (xs : List Step) (D : ℕ) (hD : maxTriDeg xs ≤ D)
    (a b : MatedVertex xs 0 xs.length) (ha : a.val = 1) (hb : b.val = xs.length) :
    sdpE a b ≤ (D : ℝ≥0∞) *
      (sdpE (MullinVertex.u xs 0) (MullinVertex.u xs (Fin.last _)) + 1) := by
  obtain ⟨k, A, B, hk, hB0, hAk, hBA, hAB, hu, hmat, hz⟩ := geodesic_time_chain xs
  have hsd : sdpE (MullinVertex.u xs 0) (MullinVertex.u xs (Fin.last _)) = (k : ℝ≥0∞) := by
    unfold sdpE; rw [← hk]; simp
  rw [hsd]
  have hn1 : 1 ≤ xs.length := by have := b.lo_lt; omega
  -- the mated vertex at a time `1 ≤ t ≤ n`
  let mk : (t : ℕ) → 1 ≤ t → t ≤ xs.length → MatedVertex xs 0 xs.length :=
    fun t h1 h2 => ⟨t, h1, h2⟩
  -- distance from `1*` to `b_j*`
  have key : ∀ j, 1 ≤ j → j ≤ k → ∀ x : MatedVertex xs 0 xs.length, x.val = B j →
      sdpE a x ≤ (j : ℝ≥0∞) * D := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro hk1 x hx
      by_cases h0 : A 1 = 0
      · obtain ⟨-, hb1⟩ := hz 1 le_rfl hk1 h0
        have : a = x := matedVertex_ext (by rw [ha, hx, hb1])
        subst this
        simp [sdpE_self]
      · have hA1 : 1 ≤ A 1 := by omega
        have hAn := (hAB 1 le_rfl hk1)
        let y : MatedVertex xs 0 xs.length := mk (A 1) hA1 (by omega)
        have h1 : sdpE a y + 1 ≤ D := by
          refine sdpE_block_le xs D hD a y (by simp [y, mk, ha]; omega) (uIdx xs 0)
            (Or.inl (by simp [ha])) ?_
          have := hu 0 (by omega)
          rw [hB0] at this
          exact Or.inr (by simpa [y, mk] using this)
        have h2 : sdpE y x ≤ 1 := by
          obtain ⟨e⟩ := hmat 1 le_rfl hk1 (by omega) y x rfl hx
          exact sdpE_le_one_of_hom e
        calc sdpE a x ≤ sdpE a y + sdpE y x := sdpE_triangle _ _ _
          _ ≤ sdpE a y + 1 := by gcongr
          _ ≤ D := h1
          _ = ((1 : ℕ) : ℝ≥0∞) * D := by simp
    | succ j hj ih =>
      intro hk1 x hx
      have hjk : j ≤ k := by omega
      have hAB' := hAB (j + 1) (by omega) hk1
      have hBA' := hBA j hjk
      have hAB'' := hAB j hj hjk
      let w : MatedVertex xs 0 xs.length := mk (B j) (by omega) hAB''.2
      let y : MatedVertex xs 0 xs.length := mk (A (j + 1)) (by omega) (by omega)
      have h0 := ih hjk w rfl
      have h1 : sdpE w y + 1 ≤ D := by
        refine sdpE_block_le xs D hD w y (by simp [w, y, mk]; omega) (uIdx xs (B j))
          (Or.inr rfl) (Or.inr ?_)
        simpa [y, mk] using hu j hjk
      have h2 : sdpE y x ≤ 1 := by
        obtain ⟨e⟩ := hmat (j + 1) (by omega) hk1 (by omega) y x rfl hx
        exact sdpE_le_one_of_hom e
      calc sdpE a x ≤ sdpE a y + sdpE y x := sdpE_triangle _ _ _
        _ ≤ (sdpE a w + sdpE w y) + 1 := by gcongr; exact sdpE_triangle _ _ _
        _ = sdpE a w + (sdpE w y + 1) := by ring
        _ ≤ (j : ℝ≥0∞) * D + D := by gcongr
        _ = ((j + 1 : ℕ) : ℝ≥0∞) * D := by push_cast; ring
  -- the last block
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    have h1 : sdpE a b + 1 ≤ D := by
      refine sdpE_block_le xs D hD a b (by omega) (uIdx xs 0) (Or.inl (by simp [ha])) ?_
      have := hu 0 le_rfl
      rw [hB0, zero_add, hAk] at this
      exact Or.inr (by rw [hb, ← this])
    calc sdpE a b ≤ sdpE a b + 1 := le_self_add
      _ ≤ D := h1
      _ = (D : ℝ≥0∞) * ((0 : ℕ) + 1 : ℝ≥0∞) := by simp
  · let w : MatedVertex xs 0 xs.length := mk (B k) (by have := hAB k hkpos le_rfl; omega) (hAB k hkpos le_rfl).2
    have h0 := key k hkpos le_rfl w rfl
    have h1 : sdpE w b + 1 ≤ D := by
      refine sdpE_block_le xs D hD w b (by simp [w, mk]; have := hBA k le_rfl; omega) (uIdx xs (B k))
        (Or.inr rfl) (Or.inr ?_)
      have := hu k le_rfl
      rw [hAk] at this
      rw [hb, ← this]
    calc sdpE a b ≤ sdpE a w + sdpE w b := sdpE_triangle _ _ _
      _ ≤ (k : ℝ≥0∞) * D + D := by
        gcongr
        exact le_trans le_self_add h1
      _ = (D : ℝ≥0∞) * ((k : ℝ≥0∞) + 1) := by ring

end DirectedUST.Internal
