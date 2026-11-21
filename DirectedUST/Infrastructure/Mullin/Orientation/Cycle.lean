module

public import DirectedUST.Infrastructure.Mullin.Generic.DualTree
public import DirectedUST.Infrastructure.Mullin.Generic.TreeContour

/-!
# Simple cycles of a Mullin map, left and right faces (packet TP1, part 1)

`IsSimpleCycle h C`: a nonempty closed chain of full darts with pairwise distinct vertices and
edges.  `FReach` is the closure of a seed set of faces under dual steps across edges off `C`;
`LHat`, `RHat` are the closures of the left and right faces of the darts of `C`, and `IsCW h C`
says that the external face is in `LHat`.  This file also contains the cycle API used by the
parity potential: the dart/edge injectivity, `OnC` (the edge of a dart lies on `C`), the vertex
rigidity `fan_onC`, and the even-cut lemma `sum_cutInd` (a cycle meets every vertex cut evenly).
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {D : Type} [DecidableEq D] {m : MData D}

/-- a simple cycle of full darts: closed chain (head of `C[i]` = tail of `C[i+1]`), distinct
vertices, distinct edges -/
structure IsSimpleCycle (h : m.IsMullin) (C : List D) : Prop where
  ne_nil : C ≠ []
  mem_dom : ∀ x ∈ C, x ∈ m.dom ∧ m.alp x ≠ x
  chain : ∀ i (hi : i < C.length), vt h (m.alp C[i]) =
    vt h (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))
  vertices_nodup : (C.map (vt h)).Nodup
  edges_nodup : (C.map fun x => s(x, m.alp x)).Nodup

/-- faces reachable from a seed set by dual steps across edges not in `C` -/
inductive FReach (h : m.IsMullin) (C : List D) (S : Set (Fc h)) : Fc h → Prop
  | seed {f} : f ∈ S → FReach h C S f
  | step {f} (x : D) : FReach h C S f → x ∈ m.dom → fc h x = f → x ∉ C → m.alp x ∉ C →
      FReach h C S (fc h (m.alp x))

/-- faces on the left of `C` (the left faces of its darts and everything reachable from them) -/
def LHat (h : m.IsMullin) (C : List D) : Set (Fc h) :=
  {f | FReach h C {g | ∃ x ∈ C, fc h x = g} f}

/-- faces on the right of `C` -/
def RHat (h : m.IsMullin) (C : List D) : Set (Fc h) :=
  {f | FReach h C {g | ∃ x ∈ C, fc h (m.alp x) = g} f}

/-- `C` is clockwise: the external face (the face of the corner `c1`) is on its left -/
def IsCW (h : m.IsMullin) (C : List D) : Prop := fc h m.c1 ∈ LHat h C

/-- the edge of the dart `x` lies on `C` -/
def OnC (m : MData D) (C : List D) (x : D) : Prop := x ∈ C ∨ m.alp x ∈ C

/-! ### Indicators in `ZMod 2` -/

open scoped Classical in
/-- the indicator of a proposition, in `ZMod 2` -/
noncomputable def cind (P : Prop) : ZMod 2 := if P then 1 else 0

omit [DecidableEq D] in
theorem cind_pos {P : Prop} (hP : P) : cind P = 1 := by simp [cind, hP]

omit [DecidableEq D] in
theorem cind_neg {P : Prop} (hP : ¬ P) : cind P = 0 := by simp [cind, hP]

omit [DecidableEq D] in
theorem zmod2_eq_of_add_eq_zero {a b : ZMod 2} (e : a + b = 0) : a = b := by
  revert a b; decide

omit [DecidableEq D] in
theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

omit [DecidableEq D] in
theorem cind_add_eq_zero_iff {P Q : Prop} : cind P + cind Q = 0 ↔ (P ↔ Q) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [cind_pos, cind_neg, hP, hQ, zmod2_one_add_one]

omit [DecidableEq D] in
theorem cind_add_eq_one {P Q : Prop} (hPQ : ¬ (P ↔ Q)) : cind P + cind Q = 1 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp_all [cind_pos, cind_neg]

omit [DecidableEq D] in
theorem cind_not_add {P : Prop} : cind (¬ P) + cind P = 1 := by
  by_cases hP : P <;> simp [cind_pos, cind_neg, hP]

omit [DecidableEq D] in
/-- over a duplicate-free list, the indicators of `x = y` add up to the indicator of `y ∈ l`. -/
theorem sum_cind_eq {l : List D} (hl : l.Nodup) (y : D) :
    (l.map fun x => cind (x = y)).sum = cind (y ∈ l) := by
  induction l with
  | nil => simp [cind_neg]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons, ih hl.2]
    by_cases hay : a = y
    · subst hay
      simp [cind_pos, cind_neg, hl.1]
    · have : y ∈ a :: l ↔ y ∈ l := by simp [Ne.symm hay]
      simp [cind_neg hay, this]

/-! ### Even cuts -/

/-- the indicator that the dart `x` crosses the vertex cut `S` -/
noncomputable def cutInd (h : m.IsMullin) (S : Vtx h → Prop) (x : D) : ZMod 2 :=
  cind (S (vt h x)) + cind (S (vt h (m.alp x)))

omit [DecidableEq D] in
theorem sum_shift (f : ℕ → ZMod 2) (N : ℕ) :
    ∑ i ∈ Finset.range N, f ((i + 1) % N) = ∑ i ∈ Finset.range N, f i := by
  rcases N with _ | M
  · simp
  · rw [Finset.sum_range_succ, Finset.sum_range_succ' f M, Nat.mod_self]
    have : ∑ i ∈ Finset.range M, f ((i + 1) % (M + 1)) = ∑ i ∈ Finset.range M, f (i + 1) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Nat.mod_eq_of_lt (by simpa using Nat.succ_lt_succ (Finset.mem_range.1 hi))]
    rw [this]

omit [DecidableEq D] in
theorem list_sum_range {α : Type*} (l : List α) (g : α → ZMod 2) (d : α) :
    (l.map g).sum = ∑ i ∈ Finset.range l.length, g (l.getD i d) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ih, add_comm]
    simp

namespace IsSimpleCycle

variable {h : m.IsMullin} {C : List D}

/-- A simple cycle meets every vertex cut an even number of times. -/
theorem sum_cutInd (hC : IsSimpleCycle h C) (S : Vtx h → Prop) :
    (C.map (cutInd h S)).sum = 0 := by
  classical
  have hN : 0 < C.length := List.length_pos_iff.2 hC.ne_nil
  let F : ℕ → ZMod 2 := fun i => cind (S (vt h (C.getD i m.c1)))
  have h1 : (C.map (cutInd h S)).sum =
      ∑ i ∈ Finset.range C.length, (F i + F ((i + 1) % C.length)) := by
    rw [list_sum_range C _ m.c1]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < C.length := Finset.mem_range.1 hi
    have hj : (i + 1) % C.length < C.length := Nat.mod_lt _ hN
    simp only [cutInd, F, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
      List.getElem?_eq_getElem hj, Option.getD_some]
    rw [hC.chain i hi']
  rw [h1, Finset.sum_add_distrib, sum_shift F C.length]
  exact CharTwo.add_self_eq_zero _


variable {h : m.IsMullin} {C : List D}

theorem nodup (hC : IsSimpleCycle h C) : C.Nodup :=
  List.Nodup.of_map _ hC.edges_nodup

theorem edge_inj (hC : IsSimpleCycle h C) {x y : D} (hx : x ∈ C) (hy : y ∈ C)
    (e : s(x, m.alp x) = s(y, m.alp y)) : x = y :=
  List.inj_on_of_nodup_map hC.edges_nodup hx hy e

theorem alp_not_mem (hC : IsSimpleCycle h C) {x : D} (hx : x ∈ C) : m.alp x ∉ C := by
  intro hax
  have hd := (hC.mem_dom x hx).1
  have := hC.edge_inj hx hax (by rw [h.alp_alp hd]; exact Sym2.eq_swap)
  exact (hC.mem_dom x hx).2 this.symm

theorem onC_alp (h : m.IsMullin) {x : D} (hx : x ∈ m.dom) (h' : OnC m C x) :
    OnC m C (m.alp x) := by
  rcases h' with h' | h'
  · exact Or.inr (by rw [h.alp_alp hx]; exact h')
  · exact Or.inl h'

omit [DecidableEq D] in
/-- the position of a dart of `C` -/
theorem exists_idx {x : D} (hx : x ∈ C) : ∃ i, ∃ hi : i < C.length, C[i] = x :=
  List.getElem_of_mem hx

theorem vt_inj (hC : IsSimpleCycle h C) {i j : ℕ} (hi : i < C.length) (hj : j < C.length)
    (e : vt h C[i] = vt h C[j]) : i = j := by
  have hn := hC.vertices_nodup
  have : (C.map (vt h))[i]'(by simpa using hi) = (C.map (vt h))[j]'(by simpa using hj) := by
    simpa using e
  exact (List.Nodup.getElem_inj_iff hn).1 this

omit [DecidableEq D] in
theorem succ_mod_inj {N i j : ℕ} (hi : i < N) (hj : j < N) (e : (i + 1) % N = (j + 1) % N) :
    i = j := by
  rcases Nat.lt_or_ge (i + 1) N with h1 | h1 <;> rcases Nat.lt_or_ge (j + 1) N with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at e; omega
  · have : j + 1 = N := by omega
    rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at e; omega
  · have : i + 1 = N := by omega
    rw [Nat.mod_eq_of_lt h2, this, Nat.mod_self] at e; omega
  · omega

/-- the only darts of `C`-edges at the head of `C[i]` are `α C[i]` and `C[i+1]`. -/
theorem fan_onC (hC : IsSimpleCycle h C) {i : ℕ} (hi : i < C.length) {w : D} (hwd : w ∈ m.dom)
    (hv : vt h w = vt h (m.alp C[i])) (hon : OnC m C w) :
    w = m.alp C[i] ∨ w = C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
  have hN : 0 < C.length := by omega
  rw [hC.chain i hi] at hv
  rcases hon with hw | hw
  · obtain ⟨l, hl, rfl⟩ := exists_idx hw
    have := hC.vt_inj hl (Nat.mod_lt _ hN) hv
    right; simp only [← this]
  · obtain ⟨l, hl, hlw⟩ := exists_idx hw
    have hww : w = m.alp C[l] := by rw [hlw, h.alp_alp hwd]
    rw [hww, hC.chain l hl] at hv
    have := succ_mod_inj hl hi (hC.vt_inj (Nat.mod_lt _ hN) (Nat.mod_lt _ hN) hv)
    subst this
    left; exact hww

end IsSimpleCycle

end DirectedUST.Mullin
