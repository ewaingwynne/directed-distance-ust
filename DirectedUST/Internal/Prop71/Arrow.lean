module

public import DirectedUST.Infrastructure.Mullin.Orientation.DualArrow
public import DirectedUST.Infrastructure.Mullin.Orientation.Endpoints
public import DirectedUST.Infrastructure.Mated.Adequacy
public import DirectedUST.Internal.Prop71.Level
public import DirectedUST.Frozen.MullinMap.MullinVertex_u
public import DirectedUST.Frozen.MullinMap.InstQuiverMullinVertex

/-!
# Proposition 7.1 (a): a dual arrow projects to a directed edge of the Mullin map (packet P71a)

`uOf xs a = u_a`, the vertex of the Mullin map `m_n` attached to the triangle `a*` of the dual map
(`MullinVertex.u xs ⟨a, _⟩`, the form used by the first conjunct of `prop_7_1`).

* `uOf_adj`: each dual arrow `a* → b*` gives `sdpE (u_a) (u_b) ≤ 1` in the Mullin map.  By the
  arrow criterion (7.4)-(7.6) the arrow is green (`b = a + 1`: the step `b` is an `E`/`W` step and
  `u_a → u_b` is its red dart, or an `N`/`S` step and `u_a = u_b`), red (an arc of `L`:
  `u_{b-1} = u_a` and the red dart `u_{b-1} → u_b` of the `n1` step `b`)
  or blue (an arc of `R`: the black dart
  with time pair `(a, b)`).
* `sdpE_u_le`: hence `sdpE (u_a) (u_b) ≤ sdpE a* b*` (`sdpE_le_of_adj`).
-/

@[expose] public section

namespace DirectedUST.Internal

open Quiver DirectedDistances DirectedUST DirectedUST.Mullin DirectedUST.Mated
open scoped ENNReal

/-- `u_a`, the vertex of the Mullin map attached to the triangle `a*`. -/
def uOf (xs : List Step) (a : MatedVertex xs 0 xs.length) : MullinVertex xs :=
  MullinVertex.u xs ⟨a.val, Nat.lt_succ_of_le a.le_hi⟩

theorem uOf_val (xs : List Step) (a : MatedVertex xs 0 xs.length) :
    (uOf xs a).val = uIdx xs a.val :=
  mullinVertex_u_val xs _

theorem mullinVertex_val_ext {xs : List Step} {v w : MullinVertex xs} (h : v.val = w.val) :
    v = w := by
  cases v; cases w
  simp only [MullinVertex.mk.injEq] at h
  subst h; rfl

/-- A dart of the orientation with time pair `(s, t)` is an arrow `u_s → u_t`. -/
theorem sdpE_le_one_of_dart (xs : List Step) {x : MDart} (hx : x ∈ orientation xs)
    (v w : MullinVertex xs) (hv : v.val = uIdx xs (tpair xs x).1)
    (hw : w.val = uIdx xs (tpair xs x).2) : sdpE v w ≤ 1 :=
  sdpE_le_one_of_hom (⟨x, hx, by rw [tpair_tail hx, hv]; rfl, by rw [tpair_head hx, hw]; rfl⟩ :
    v ⟶ w)

theorem uIdx_succ_of_lazy (xs : List Step) {i : ℕ} {y : Step} (h : xs[i]? = some y)
    (hy : y = Step.e2 ∨ y = Step.n2) : uIdx xs (i + 1) = uIdx xs i := by
  unfold uIdx
  rw [List.take_add_one, h]
  simp only [Option.toList_some]
  unfold uV
  rcases hy with rfl | rfl
  · exact ofWalk_snoc_e2_u _
  · exact ofWalk_snoc_n2_u _

/-- A red arc `(a, b)` of `L` has `u_a = u_{b-1}`. -/
theorem uIdx_eq_of_redArc (xs : List Step) {a b : ℕ} (hb : b ≤ xs.length) (ha : 1 ≤ a)
    (h : IsMeandricArc (coordL xs) a b) : uIdx xs a = uIdx xs (b - 1) := by
  obtain ⟨hlt, hR, hmin⟩ := h
  have hlt' : a < b := by exact_mod_cast hlt
  have ea : ((a : ℤ) - 1) = ((a - 1 : ℕ) : ℤ) := by omega
  rw [ea, coordL_natCast, coordL_natCast] at hR
  have hm : ∀ k, a ≤ k → k ≤ b - 1 → Lpos xs b < Lpos xs k := fun k h1 h2 => by
    have := hmin k (by exact_mod_cast h1) (by omega)
    rwa [coordL_natCast, coordL_natCast] at this
  have s1 := coordL_step xs ((a - 1 : ℕ) : ℤ)
  have s2 := coordL_step xs ((b - 1 : ℕ) : ℤ)
  have e1 : (((a - 1 : ℕ) : ℤ) + 1) = (a : ℤ) := by omega
  have e2 : (((b - 1 : ℕ) : ℤ) + 1) = (b : ℤ) := by omega
  rw [e1, coordL_natCast, coordL_natCast] at s1
  rw [e2, coordL_natCast, coordL_natCast] at s2
  have m1 := hm a le_rfl (by omega)
  have m2 := hm (b - 1) (by omega) le_rfl
  rw [abs_le] at s1 s2
  have hLa : Lpos xs a = Lpos xs b + 1 := by omega
  have hLb : Lpos xs (b - 1) = Lpos xs b + 1 := by omega
  apply level_eq_u xs (by omega) (by omega) (by omega)
  intro r hr1 hr2
  have := hm r hr1 hr2
  omega

/-- Each dual arrow `a* → b*` projects to a directed edge (or a point) of the Mullin map. -/
theorem uOf_adj (xs : List Step) (a b : MatedVertex xs 0 xs.length) (h : Nonempty (a ⟶ b)) :
    sdpE (uOf xs a) (uOf xs b) ≤ 1 := by
  rw [matedVertex_nonempty_hom_iff xs le_rfl] at h
  obtain ⟨hlt, hg | hr | hb⟩ := h
  · -- green
    have ha1 : 1 ≤ a.val := a.lo_lt
    have hb' := b.le_hi
    have hi : a.val < xs.length := by omega
    have hy : xs[a.val]? = some xs[a.val] := List.getElem?_eq_getElem hi
    have hbb : b.val - 1 = a.val := by omega
    by_cases hc : xs[a.val] = Step.e1 ∨ xs[a.val] = Step.n1
    · obtain ⟨x, hx, -, ht⟩ := (exists_red_dart_iff xs a.val b.val).2
        ⟨hg, hb', by rw [hbb, hy]; rcases hc with h | h <;> simp [h]⟩
      refine sdpE_le_one_of_dart xs hx _ _ ?_ ?_
      · rw [uOf_val, ht]
      · rw [uOf_val, ht]
    · have hc' : xs[a.val] = Step.e2 ∨ xs[a.val] = Step.n2 := by
        generalize xs[a.val] = y at hc
        cases y <;> simp_all
      have := uIdx_succ_of_lazy xs hy hc'
      have heq : uOf xs a = uOf xs b := by
        apply mullinVertex_val_ext
        rw [uOf_val, uOf_val, hg, this]
      rw [heq, sdpE_self]
      exact zero_le_one
  · -- red
    have ha1 : 1 ≤ a.val := a.lo_lt
    have hb' := b.le_hi
    obtain ⟨x, hx, -, ht⟩ := exists_red_dart_of_redArc xs hb' hr ha1
    refine sdpE_le_one_of_dart xs hx _ _ ?_ ?_
    · rw [uOf_val, ht]; exact uIdx_eq_of_redArc xs hb' ha1 hr
    · rw [uOf_val, ht]
  · -- blue
    have ha1 : 1 ≤ a.val := a.lo_lt
    have hb' := b.le_hi
    obtain ⟨x, hx, -, ht⟩ := (exists_black_dart_iff xs a.val b.val).2
      ((blackPairs_iff_blueArc xs ha1 hb').2 hb)
    refine sdpE_le_one_of_dart xs hx _ _ ?_ ?_
    · rw [uOf_val, ht]
    · rw [uOf_val, ht]

/-- **Proposition 7.1 (a), deterministic form**: `sdp_{m}(u_a, u_b) ≤ sdp_{DM}(a*, b*)`. -/
theorem sdpE_u_le (xs : List Step) (a b : MatedVertex xs 0 xs.length) :
    sdpE (uOf xs a) (uOf xs b) ≤ sdpE a b :=
  sdpE_le_of_adj (uOf xs) (fun x y h => uOf_adj xs x y h) a b

end DirectedUST.Internal
