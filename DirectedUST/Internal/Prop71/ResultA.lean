module

public import DirectedUST.Internal.Prop71.TriVerts

/-!
# Result A (packet P71b)

`result_A`: two consecutive triangles `Δ_N`, `Δ_{N'}` (`N < N'`, no triangle strictly between) at a
red vertex `v` are joined by an arrow `N* → N'*` of the discrete mated map: either `N' = N + 1`
(green) or `(N, N')` is an arc of `L` (red).  The proof: `u_{N-1} = v = u_{N'}` and no `u_k = v` for
`N ≤ k < N'`, so by `u_eq_level` and `level_eq_u` the walk `L` stays strictly above `L(N')` on
`[N, N'-1]`.  `result_A_path`: hence `sdp(a*, b*) + 1 ≤ deg(v)` for two triangles at `v`.
-/

@[expose] public section

namespace DirectedUST.Internal

open Quiver DirectedDistances DirectedUST DirectedUST.Mullin DirectedUST.Mated
open scoped ENNReal

/-- **Result A**: consecutive triangles at a red vertex are joined by a dual arrow. -/
theorem result_A (xs : List Step) {v : ℕ}
    (hv : (MullinTriangulation.ofWalk xs).vred[v]? = some true)
    (a b : MatedVertex xs 0 xs.length) (hab : a.val < b.val)
    (ha : v ∈ triVerts xs a.val) (hb : v ∈ triVerts xs b.val)
    (hbetween : ∀ j, a.val < j → j < b.val → v ∉ triVerts xs j) : Nonempty (a ⟶ b) := by
  rw [matedVertex_nonempty_hom_iff xs le_rfl a b]
  refine ⟨hab, ?_⟩
  have h1 := a.lo_lt
  have h2 := b.le_hi
  set N := a.val with hN
  set N' := b.val with hN'
  by_cases hnext : N' = N + 1
  · exact Or.inl hnext
  right; left
  have hbt : ∀ j, N < j → j < N' → ¬ (v = uIdx xs (j - 1) ∨ v = uIdx xs j) := fun j hj1 hj2 hc =>
    hbetween j hj1 hj2 ((triVerts_red_iff xs (by omega) (by omega) hv).2 hc)
  have hA := (triVerts_red_iff xs (by omega) (by omega) hv).1 ha
  have hB := (triVerts_red_iff xs (by omega) (by omega) hv).1 hb
  have hnP : ∀ k, N ≤ k → k < N' → uIdx xs k ≠ v := by
    intro k hk1 hk2 hk
    rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
    · exact hbt (N + 1) (by omega) (by omega) (Or.inl (by simpa using hk.symm))
    · exact hbt k hlt hk2 (Or.inr hk.symm)
  have hPN : v = uIdx xs (N - 1) := by
    rcases hA with h | h
    · exact h
    · exact absurd h.symm (hnP N le_rfl (by omega))
  have hPN' : v = uIdx xs N' := by
    rcases hB with h | h
    · exact absurd h.symm (hnP (N' - 1) (by omega) (by omega))
    · exact h
  obtain ⟨hL, hmin⟩ := u_eq_level xs (by omega : N - 1 ≤ N') h2 (hPN.symm.trans hPN')
  refine ⟨by exact_mod_cast hab, ?_, ?_⟩
  · have : ((N : ℤ) - 1) = ((N - 1 : ℕ) : ℤ) := by omega
    rw [this, coordL_natCast, coordL_natCast]; exact hL
  · intro k hk1 hk2
    lift k to ℕ using (by omega)
    have hk1' : N ≤ k := by exact_mod_cast hk1
    have hk2' : k ≤ N' - 1 := by omega
    rw [coordL_natCast, coordL_natCast]
    have hge := hmin k (by omega) (by omega)
    rcases lt_or_eq_of_le hge with h | h
    · rw [← hL]; exact h
    · exfalso
      have := level_eq_u xs (by omega : N - 1 ≤ k) (by omega) h
        (fun r hr1 hr2 => hmin r hr1 (by omega))
      exact hnP k hk1' (by omega) (this.symm.trans hPN.symm)


/-- The number of triangles `Δ_j`, `a ≤ j ≤ m`, at `v` (a counting helper for `result_A_path`). -/
def incCount (xs : List Step) (v a m : ℕ) : ℕ :=
  ((Finset.Icc a m).filter fun j => v ∈ triVerts xs j).card

theorem incCount_succ_le (xs : List Step) (v a m' m : ℕ) (ham : a ≤ m) (hm : m' < m) (hv : v ∈ triVerts xs m) :
    incCount xs v a m' + 1 ≤ incCount xs v a m := by
  unfold incCount
  have hsub : insert m ((Finset.Icc a m').filter fun j => v ∈ triVerts xs j) ⊆
      (Finset.Icc a m).filter fun j => v ∈ triVerts xs j := by
    intro j hj
    rw [Finset.mem_insert] at hj
    rcases hj with rfl | hj
    · simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨ham, le_rfl⟩, hv⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      exact ⟨⟨hj.1.1, by omega⟩, hj.2⟩
  have hnot : m ∉ (Finset.Icc a m').filter fun j => v ∈ triVerts xs j := by
    simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  have := Finset.card_le_card hsub
  rwa [Finset.card_insert_of_notMem hnot] at this


theorem matedVertex_ext {xs : List Step} {lo hi : ℕ} {a b : MatedVertex xs lo hi}
    (h : a.val = b.val) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

theorem incCount_self_pos (xs : List Step) {v a : ℕ} (h : v ∈ triVerts xs a) :
    1 ≤ incCount xs v a a := by
  unfold incCount
  apply Finset.card_pos.2
  exact ⟨a, by simp [h]⟩

theorem result_A_path_aux (xs : List Step) {v : ℕ}
    (hv : (MullinTriangulation.ofWalk xs).vred[v]? = some true)
    (a : MatedVertex xs 0 xs.length) (ha : v ∈ triVerts xs a.val) :
    ∀ m : ℕ, ∀ b : MatedVertex xs 0 xs.length, b.val = m → a.val ≤ m → v ∈ triVerts xs m →
      sdpE a b + 1 ≤ (incCount xs v a.val m : ℝ≥0∞) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro b hbm ham hvm
  rcases Nat.eq_or_lt_of_le ham with h | hlt
  · have hb : a = b := matedVertex_ext (by rw [hbm]; exact h)
    subst hb
    rw [sdpE_self, zero_add]
    have := incCount_self_pos xs ha
    rw [← h]
    exact_mod_cast this
  · have hne : a.val ∈ (Finset.Ico a.val m).filter fun j => v ∈ triVerts xs j := by
      simp [hlt, ha]
    set S := (Finset.Ico a.val m).filter fun j => v ∈ triVerts xs j with hS
    set m' := S.max' ⟨_, hne⟩ with hm'
    have hm'S : m' ∈ S := Finset.max'_mem S ⟨_, hne⟩
    simp only [hS, Finset.mem_filter, Finset.mem_Ico] at hm'S
    obtain ⟨⟨hm1, hm2⟩, hm3⟩ := hm'S
    have hbetween : ∀ j, m' < j → j < m → v ∉ triVerts xs j := by
      intro j hj1 hj2 hj
      have : j ∈ S := by simp only [hS, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨by omega, hj2⟩, hj⟩
      have := Finset.le_max' S j this
      omega
    have hb1 : 0 < m' := by have := a.lo_lt; omega
    have hb2 : m' ≤ xs.length := by have := b.le_hi; omega
    let b' : MatedVertex xs 0 xs.length := ⟨m', hb1, hb2⟩
    have harr : Nonempty (b' ⟶ b) :=
      result_A xs hv b' b (by simp [b', hbm]; exact hm2) hm3 (by rw [hbm]; exact hvm)
        (fun j h1 h2 => hbetween j h1 (by rw [hbm] at h2; exact h2))
    obtain ⟨e⟩ := harr
    have h1 := sdpE_le_one_of_hom e
    have h2 := ih m' hm2 b' rfl hm1 hm3
    have h3 := sdpE_triangle a b' b
    have h4 := incCount_succ_le xs v a.val m' m (by omega) hm2 hvm
    have h5 : sdpE a b ≤ sdpE a b' + 1 := h3.trans (by gcongr)
    calc sdpE a b + 1 ≤ (sdpE a b' + 1) + 1 := by gcongr
      _ ≤ (incCount xs v a.val m' : ℝ≥0∞) + 1 := by gcongr
      _ ≤ (incCount xs v a.val m : ℝ≥0∞) := by exact_mod_cast h4

/-- **Result A, path form**: two triangles `Δ_a`, `Δ_b` (`a ≤ b`) at a red vertex `v` satisfy
`sdp(a*, b*) + 1 ≤ deg(v)`. -/
theorem result_A_path (xs : List Step) {v : ℕ}
    (hv : (MullinTriangulation.ofWalk xs).vred[v]? = some true)
    (a b : MatedVertex xs 0 xs.length) (hab : a.val ≤ b.val)
    (ha : v ∈ triVerts xs a.val) (hb : v ∈ triVerts xs b.val) :
    sdpE a b + 1 ≤ (triDeg xs v : ℝ≥0∞) := by
  refine (result_A_path_aux xs hv a ha b.val b rfl hab hb).trans ?_
  have : incCount xs v a.val b.val ≤ triDeg xs v := by
    unfold incCount triDeg
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    exact ⟨⟨by have := a.lo_lt; omega, by have := b.le_hi; omega⟩, hj.2⟩
  exact_mod_cast this

end DirectedUST.Internal
