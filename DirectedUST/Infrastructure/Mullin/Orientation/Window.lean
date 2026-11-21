module

public import DirectedUST.Infrastructure.Mullin.Orientation.TimePairs

/-!
# The window theorem and Lemma 2.21 (packet TP4)

The window orientation `E_{c,d}` is the orientation of the window walk `(xs.take d).drop c`, its
vertices being identified with those of `m_{0,d}` only through time labels (`TOPO-design.md` §3.2).
`window_tpairSet` is the AUTO-4 rule at the level of (kind, time pair) sets: shifted by `c`, the
darts of `E_{c,d}` are the darts of `E_{0,n}` whose time pair `(a, b)` satisfies `c ≤ a < b ≤ d` for
red darts and `c < a < b ≤ d` for black darts.  `lemma_2_21`: `E_{0,a}` and `E_{a,∞}` are disjoint.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

/-- the window rule of `E_{c,d}` (AUTO-4): a red dart needs `c ≤ a`, a black dart `c < a`, and
`b ≤ d` for the time pair `(a, b)`. -/
def InWindow (c d : ℕ) (x : MDart) (p : ℕ × ℕ) : Prop :=
  (match x with
    | .inl _ => c ≤ p.1
    | .inr _ => c < p.1) ∧ p.2 ≤ d

/-- the set `S` shifted by `c` in both time coordinates -/
def shiftSet (c : ℕ) (S : Set (Bool × ℕ × ℕ)) : Set (Bool × ℕ × ℕ) :=
  {q | ∃ r ∈ S, q = (r.1, r.2.1 + c, r.2.2 + c)}

theorem window_getElem? (xs : List Step) {c d i : ℕ} (hcd : c ≤ d) (hd : d ≤ xs.length)
    (hi : i < d - c) : ((xs.take d).drop c)[i]? = xs[c + i]? := by
  rw [List.getElem?_drop, List.getElem?_take_of_lt (by omega)]

theorem window_length (xs : List Step) {c d : ℕ} (hcd : c ≤ d) (hd : d ≤ xs.length) :
    ((xs.take d).drop c).length = d - c := by simp; omega

theorem window_Rw (xs : List Step) {c d : ℕ} (hcd : c ≤ d) (hd : d ≤ xs.length) :
    ∀ j, j ≤ d - c → Rw ((xs.take d).drop c) j = Rw xs (c + j) - Rw xs c := by
  intro j
  induction j with
  | zero => intro _; simp [Rw_zero]
  | succ j ih =>
    intro hj
    have h1 : ((xs.take d).drop c)[j]? = xs[c + j]? := window_getElem? xs hcd hd (by omega)
    have hlt : c + j < xs.length := by omega
    have h2 : xs[c + j]? = some xs[c + j] := List.getElem?_eq_getElem hlt
    rw [Rw_succ _ (h1.trans h2), show c + (j + 1) = (c + j) + 1 by omega, Rw_succ xs h2, ih (by omega)]
    ring


theorem redTimes_window (xs : List Step) {c d : ℕ} (hcd : c ≤ d) (hd : d ≤ xs.length) (j : ℕ) :
    j ∈ redTimes ((xs.take d).drop c) ↔ (1 ≤ j ∧ j ≤ d - c ∧ c + j ∈ redTimes xs) := by
  unfold redTimes
  simp only [Set.mem_ofPred_eq, window_length xs hcd hd]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, by omega, by omega, ?_⟩
    rwa [window_getElem? xs hcd hd (by omega), show c + (j - 1) = c + j - 1 by omega] at h3
  · rintro ⟨h1, h2, -, -, h3⟩
    refine ⟨h1, h2, ?_⟩
    rwa [window_getElem? xs hcd hd (by omega), show c + (j - 1) = c + j - 1 by omega]

theorem blackPairs_window (xs : List Step) {c d : ℕ} (hcd : c ≤ d) (hd : d ≤ xs.length)
    (p : ℕ × ℕ) :
    p ∈ blackPairs ((xs.take d).drop c) ↔
      (1 ≤ p.1 ∧ p.2 ≤ d - c ∧ (p.1 + c, p.2 + c) ∈ blackPairs xs) := by
  obtain ⟨a, b⟩ := p
  unfold blackPairs
  simp only [Set.mem_ofPred_eq, window_length xs hcd hd]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨h1, h3, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · rwa [window_getElem? xs hcd hd (by omega), show c + (a - 1) = a + c - 1 by omega] at h4
    · rwa [window_getElem? xs hcd hd (by omega), show c + (b - 1) = b + c - 1 by omega] at h5
    · rw [window_Rw xs hcd hd _ (by omega), window_Rw xs hcd hd _ (by omega)] at h6
      rw [show a + c - 1 = c + (a - 1) by omega, show b + c = c + b by omega]
      omega
    · intro j hj hj'
      have := h7 (j - c) (by omega) (by omega)
      rw [window_Rw xs hcd hd _ (by omega), window_Rw xs hcd hd _ (by omega)] at this
      rw [show b + c = c + b by omega]
      rw [show c + (j - c) = j by omega] at this
      omega
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨h1, by omega, h2, ?_, ?_, ?_, ?_⟩
    · rwa [window_getElem? xs hcd hd (by omega), show c + (a - 1) = a + c - 1 by omega]
    · rwa [window_getElem? xs hcd hd (by omega), show c + (b - 1) = b + c - 1 by omega]
    · rw [window_Rw xs hcd hd _ (by omega), window_Rw xs hcd hd _ (by omega)]
      rw [show a + c - 1 = c + (a - 1) by omega, show b + c = c + b by omega] at h8
      omega
    · intro j hj hj'
      have := h9 (j + c) (by omega) (by omega)
      rw [window_Rw xs hcd hd _ (by omega), window_Rw xs hcd hd _ (by omega)]
      rw [show b + c = c + b by omega, show j + c = c + j by omega] at this
      omega


/-- **Window theorem** (AUTO-4): the (kind, time pair) set of the orientation of the window walk
`(xs.take d).drop c`, shifted by `c`, is the set of those oriented darts of `xs` that lie in the
window `[c, d]` (red darts `c ≤ a < b ≤ d`, black darts `c < a < b ≤ d`). -/
theorem window_tpairSet (xs : List Step) (c d : ℕ) (hcd : c ≤ d) (hd : d ≤ xs.length) :
    shiftSet c (tpairSet ((xs.take d).drop c)) =
      {q | ∃ x ∈ orientation xs, q = (isBlack x, tpair xs x) ∧ InWindow c d x (tpair xs x)} := by
  ext q
  rw [tpairSet_eq]
  simp only [shiftSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases hr with ⟨j, hj, rfl⟩ | ⟨p, hp, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := (redTimes_window xs hcd hd j).1 hj
      have hmem : (false, c + j - 1, c + j) ∈ tpairSet xs := by
        rw [tpairSet_eq]; exact Or.inl ⟨c + j, h3, rfl⟩
      obtain ⟨x, hx, hq⟩ := hmem
      have hq1 : isBlack x = false := (Prod.mk.inj hq).1.symm
      have hq2 : tpair xs x = (c + j - 1, c + j) := (Prod.mk.inj hq).2.symm
      refine ⟨x, hx, ?_, ?_⟩
      · simp only [hq1, hq2]
        rw [show j - 1 + c = c + j - 1 by omega, show j + c = c + j by omega]
      · cases x with
        | inl d0 => simp only [InWindow, hq2]; omega
        | inr a => simp [isBlack] at hq1
    · obtain ⟨h1, h2, h3⟩ := (blackPairs_window xs hcd hd p).1 hp
      have hmem : (true, p.1 + c, p.2 + c) ∈ tpairSet xs := by
        rw [tpairSet_eq]; exact Or.inr ⟨(p.1 + c, p.2 + c), h3, rfl⟩
      obtain ⟨x, hx, hq⟩ := hmem
      have hq1 : isBlack x = true := (Prod.mk.inj hq).1.symm
      have hq2 : tpair xs x = (p.1 + c, p.2 + c) := (Prod.mk.inj hq).2.symm
      refine ⟨x, hx, ?_, ?_⟩
      · simp only [hq1, hq2]
      · cases x with
        | inl d0 => simp [isBlack] at hq1
        | inr a => simp only [InWindow, hq2]; omega
  · rintro ⟨x, hx, rfl, hw⟩
    have hm := mem_dictSet_of_orientation hx
    rcases hm with ⟨j, hj, hq⟩ | ⟨p, hp, hq⟩
    · have hq1 : isBlack x = false := (Prod.mk.inj hq).1
      have hq2 : tpair xs x = (j - 1, j) := (Prod.mk.inj hq).2
      have hw' : c ≤ j - 1 ∧ j ≤ d := by
        cases x with
        | inl d0 => simp only [InWindow, hq2] at hw; exact hw
        | inr a => simp [isBlack] at hq1
      have hjj := hj
      obtain ⟨hj1, hj2, -⟩ := hjj
      refine ⟨(false, j - c - 1, j - c), Or.inl ⟨j - c, ?_, rfl⟩, ?_⟩
      · refine (redTimes_window xs hcd hd _).2 ⟨by omega, by omega, ?_⟩
        rw [show c + (j - c) = j by omega]; exact hj
      · rw [hq1, hq2]
        show (false, j - 1, j) = (false, j - c - 1 + c, j - c + c)
        simp only [Prod.mk.injEq, true_and]; omega
    · have hq1 : isBlack x = true := (Prod.mk.inj hq).1
      have hq2 : tpair xs x = (p.1, p.2) := (Prod.mk.inj hq).2
      have hw' : c < p.1 ∧ p.2 ≤ d := by
        cases x with
        | inl d0 => simp [isBlack] at hq1
        | inr a => simp only [InWindow, hq2] at hw; exact hw
      have hp' := hp
      obtain ⟨hp1, hp2, hp3, -⟩ := hp'
      refine ⟨(true, p.1 - c, p.2 - c), Or.inr ⟨(p.1 - c, p.2 - c), ?_, rfl⟩, ?_⟩
      · refine (blackPairs_window xs hcd hd _).2 ⟨show 1 ≤ p.1 - c by omega,
          show p.2 - c ≤ d - c by omega, ?_⟩
        simp only [show p.1 - c + c = p.1 by omega, show p.2 - c + c = p.2 by omega]
        exact hp
      · rw [hq1, hq2]
        show (true, p.1, p.2) = (true, p.1 - c + c, p.2 - c + c)
        simp only [Prod.mk.injEq, true_and]; omega

/-- **Lemma 2.21**: `E_{0,a}` and `E_{a,∞}` are disjoint as (kind, time pair) sets. -/
theorem lemma_2_21 (xs : List Step) (a : ℕ) (ha : a ≤ xs.length) :
    Disjoint (tpairSet (xs.take a)) (shiftSet a (tpairSet (xs.drop a))) := by
  rw [Set.disjoint_left]
  intro q hq1 hq2
  have h1 : q.2.2 ≤ a := by
    rw [tpairSet_eq] at hq1
    rcases hq1 with ⟨j, ⟨-, hj, -⟩, rfl⟩ | ⟨p, ⟨-, -, hp, -⟩, rfl⟩
    · simp only [List.length_take] at hj
      show j ≤ a; omega
    · simp only [List.length_take] at hp
      show p.2 ≤ a; omega
  have h2 : a < q.2.2 := by
    obtain ⟨r, hr, rfl⟩ := hq2
    rw [tpairSet_eq] at hr
    rcases hr with ⟨j, ⟨hj, -, -⟩, rfl⟩ | ⟨p, ⟨hp, hp2, -⟩, rfl⟩
    · show a < j + a; omega
    · show a < p.2 + a; omega
  omega

end DirectedUST.Mullin
