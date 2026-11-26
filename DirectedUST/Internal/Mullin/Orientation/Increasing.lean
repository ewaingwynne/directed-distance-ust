module

public import DirectedUST.Infrastructure.Mullin.Orientation.Endpoints
public import DirectedUST.Internal.Prop71.Level

/-!
# Lemma 2.13, walk-level core: time pairs increase along simple directed paths (packet TP6a-F)

The oriented darts of `m_n` are the *time arrows* of the walk (`IsTimeArrow`: a red arrow
`(j - 1, j)` for an `e1`/`n1` step `j`, a black arrow `(a, b)` for a matched `e2`/`n2` pair), a dart
with time pair `(a, b)` points from `u_a` to `u_b` (`tpair_tail`, `tpair_head`), and
`u_s = u_t` iff `L(s) = L(t)` and `L ≥ L(s)` on `[s, t]` (`u_eq_level`, `level_eq_u`).  Lemma 2.13
(`paper.txt:L1340-1437`) is therefore a statement about the walk, and this file proves it without
any planar topology, from three facts:

* `uAt_noncross`: the partition of the times `0, …, n` into the visits of the vertices is
  non-crossing;
* `arrow_under`: a time arrow whose tail time lies strictly under a time arrow `(a, b)`
  (`a < c < b`) has its head time `< b` (non-crossing of the matched pairs);
* `open_not_under`: the time of an unmatched `e2` step is under no time arrow.

A *time path* (`TimePath`) is a sequence of time arrows `(a i, b i)`, `1 ≤ i ≤ k`, with
`u_{b i} = u_{a (i+1)}`, pairwise distinct vertices `u_{b 0}, …, u_{b k}`, starting at a start
time `b 0` (`IsStartTime`), that is

* a cut time (`IsCutTime`: no vertex is visited both before and after it; every strict record-low
  time of `L` is one, `RecordLow.isCutTime`: the first visits of `x¹` and of the yellow arc), or
* a purple time (`IsPurpleTime`: no time arrow straddles it and no unmatched `e2` step precedes
  it; every strict record-low time of `R` is one, `RecordLowR.isPurpleTime`: the unmatched `n2`
  steps, i.e. the tails of the lower-right half edges).

`TimePath.incr`: if the last vertex is a vertex of the upper boundary (`TimeTarget`: a vertex whose
last visit is never undercut by `L`, e.g. the apex `u_n`, or the tail of an unmatched `e2` step),
then `b i ≤ a (i+1)` for all `i < k`.  `TimePath.last_le_open` is claim (Z) of the spike: if the
last vertex is the tail of an unmatched `e2` step `s`, then `b k ≤ s`.

Proof of `incr`: at a first violation `a (j+1) < b j`, the time `a (j+1)` is a visit of `u_{b j}`
before `b j`, hence lies on the enclosed side of the arrows `1, …, j` (`Enclosed`: under one of
them, or before a purple start time; `visit_enclosed`); by `arrow_under` and non-crossing every
later vertex of the path has all its visits on the enclosed side and inside `(a (j+1), b j)`
(`trapped`), which is impossible for a target vertex.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST DirectedUST.Internal

/-! ### Visits of a vertex -/

theorem uAt_eq_uIdx (xs : List Step) (t : ℕ) : uAt xs t = uIdx xs t := rfl

/-- `u_a = u_b` forces `L(a) = L(b)` and `L ≥ L(a)` on `[a, b]`. -/
theorem uAt_level (xs : List Step) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ xs.length)
    (h : uAt xs a = uAt xs b) :
    Lpos xs a = Lpos xs b ∧ ∀ r, a ≤ r → r ≤ b → Lpos xs a ≤ Lpos xs r :=
  u_eq_level xs hab hb h

/-- The converse of `uAt_level`. -/
theorem uAt_of_level (xs : List Step) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ xs.length)
    (hL : Lpos xs a = Lpos xs b) (hmin : ∀ r, a ≤ r → r ≤ b → Lpos xs a ≤ Lpos xs r) :
    uAt xs a = uAt xs b :=
  level_eq_u xs hab hb hL hmin

/-- The visits of the vertices form a non-crossing partition of the times `0, …, n`. -/
theorem uAt_noncross (xs : List Step) {s r t r' : ℕ} (hsr : s < r) (hrt : r < t)
    (ht : t ≤ xs.length) (hr' : r' < s ∨ (t < r' ∧ r' ≤ xs.length))
    (hst : uAt xs s = uAt xs t) (hrr : uAt xs r = uAt xs r') : uAt xs r = uAt xs s := by
  obtain ⟨h1, h2⟩ := uAt_level xs (by omega : s ≤ t) ht hst
  have h6 := h2 r (by omega) (by omega)
  rcases hr' with hr' | ⟨hr', hr'n⟩
  · obtain ⟨h3, h4⟩ := uAt_level xs (by omega : r' ≤ r) (by omega) hrr.symm
    have h5 := h4 s (by omega) (by omega)
    exact (uAt_of_level xs (by omega : s ≤ r) (by omega) (by omega)
      (fun q hq1 hq2 => h2 q hq1 (by omega))).symm
  · obtain ⟨h3, h4⟩ := uAt_level xs (by omega : r ≤ r') hr'n hrr
    have h5 := h4 t (by omega) (by omega)
    have e : uAt xs r = uAt xs t :=
      uAt_of_level xs (by omega) ht (by omega) (fun q hq1 hq2 => h4 q hq1 (by omega))
    rw [e, hst]

/-- A strict record-low time of `L`: the first visit of `x¹` (`β = 0`) or of a vertex of the yellow
arc. -/
def RecordLow (xs : List Step) (β : ℕ) : Prop :=
  β ≤ xs.length ∧ ∀ t, t < β → Lpos xs β < Lpos xs t

theorem recordLow_zero (xs : List Step) : RecordLow xs 0 := ⟨Nat.zero_le _, fun _ h => by omega⟩

/-- A cut time: no vertex is visited both before `β` and at or after `β`. -/
def IsCutTime (xs : List Step) (β : ℕ) : Prop :=
  β ≤ xs.length ∧ ∀ t' t, t' < β → β ≤ t → t ≤ xs.length → uAt xs t' ≠ uAt xs t

/-- No vertex is visited both before and after a strict record-low time. -/
theorem RecordLow.isCutTime {xs : List Step} {β : ℕ} (h : RecordLow xs β) : IsCutTime xs β := by
  refine ⟨h.1, fun t' t h1 h2 h3 he => ?_⟩
  have h4 := (uAt_level xs (by omega) h3 he).2 β (by omega) h2
  have h5 := h.2 t' h1
  omega

/-! ### Time arrows -/

/-- The time pairs of the oriented darts: `(j - 1, j)` for an `e1`/`n1` step `j` (red), a matched
`e2`/`n2` pair (black). -/
def IsTimeArrow (xs : List Step) (p : ℕ × ℕ) : Prop :=
  (p.2 = p.1 + 1 ∧ p.2 ∈ redTimes xs) ∨ p ∈ blackPairs xs

theorem IsTimeArrow.lt {xs : List Step} {p : ℕ × ℕ} (h : IsTimeArrow xs p) :
    p.1 < p.2 ∧ p.2 ≤ xs.length := by
  rcases h with ⟨h1, -, h2, -⟩ | ⟨-, h1, h2, -⟩
  · exact ⟨by omega, h2⟩
  · exact ⟨h1, h2⟩

/-- The time pair of an oriented dart is a time arrow. -/
theorem isTimeArrow_tpair {xs : List Step} {x : MDart} (hx : x ∈ orientation xs) :
    IsTimeArrow xs (tpair xs x) := by
  rcases mem_dictSet_of_orientation hx with ⟨j, hj, he⟩ | ⟨p, hp, he⟩
  · left
    have e : tpair xs x = (j - 1, j) := (Prod.mk.inj he).2
    have hj1 : 1 ≤ j := hj.1
    rw [e]
    exact ⟨by change j = j - 1 + 1; omega, hj⟩
  · right
    have e : tpair xs x = (p.1, p.2) := (Prod.mk.inj he).2
    rw [e]
    exact hp

/-- A time arrow whose tail time is strictly under the time arrow `(a, b)` ends before `b`. -/
theorem arrow_under {xs : List Step} {a b c d : ℕ} (hp : IsTimeArrow xs (a, b))
    (hq : IsTimeArrow xs (c, d)) (hac : a < c) (hcb : c < b) : d < b := by
  rcases hp with ⟨hp1, -⟩ | ⟨-, -, -, -, hpn, -, hpm⟩
  · simp only at hp1; omega
  · simp only at hpn hpm
    rcases hq with ⟨hq1, -, -, hq2⟩ | ⟨hq0, -, -, -, -, hqR, hqm⟩
    · simp only at hq1 hq2
      by_contra hcon
      have e : d = b := by omega
      rw [e, hpn] at hq2
      rcases hq2 with h | h <;> simp at h
    · simp only at hq0 hqR hqm
      by_contra hcon
      have h1 := hpm (c - 1) (by omega) (by omega)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hcon) with h | h
      · have h2 := hqm b (by omega) h
        omega
      · rw [h] at h1
        omega

/-- `s` is the time of an unmatched `e2` step (an open blue half edge of `m_n`, based at `u_s`). -/
def IsOpenAt (xs : List Step) (s : ℕ) : Prop :=
  1 ≤ s ∧ s ≤ xs.length ∧ xs[s - 1]? = some Step.e2 ∧
    ∀ i, s ≤ i → i ≤ xs.length → Rw xs s ≤ Rw xs i

/-- The time of an unmatched `e2` step is under no time arrow. -/
theorem open_not_under {xs : List Step} {a b s : ℕ} (hp : IsTimeArrow xs (a, b))
    (hs : IsOpenAt xs s) (has : a < s) (hsb : s < b) : False := by
  rcases hp with ⟨hp1, -⟩ | ⟨-, -, hb, -, -, -, hpm⟩
  · simp only at hp1; omega
  · simp only at hb hpm
    have h1 := hpm s (by omega) hsb
    have h2 := hs.2.2.2 b (by omega) hb
    omega

/-- A purple time: no time arrow starts before `β` and ends at or after `β`, and no unmatched
`e2` step occurs before `β`.  The times of the unmatched `n2` steps (the tails of the lower-right
half edges) are purple times, `RecordLowR.isPurpleTime`. -/
def IsPurpleTime (xs : List Step) (β : ℕ) : Prop :=
  β ≤ xs.length ∧ (∀ a b, IsTimeArrow xs (a, b) → a < β → b < β) ∧ ∀ s, IsOpenAt xs s → β ≤ s

/-- A strict record-low time of `R`: `0`, or the time of an unmatched `n2` step. -/
def RecordLowR (xs : List Step) (c : ℕ) : Prop :=
  c ≤ xs.length ∧ ∀ t, t < c → Rw xs c < Rw xs t

theorem RecordLowR.isPurpleTime {xs : List Step} {c : ℕ} (h : RecordLowR xs c) :
    IsPurpleTime xs c := by
  refine ⟨h.1, fun a b hab hac => ?_, fun s hs => ?_⟩
  · rcases hab with ⟨h1, -, -, h4⟩ | ⟨h0, -, -, -, -, hR, hm⟩
    · simp only at h1 h4
      subst h1
      simp only [Nat.add_sub_cancel] at h4
      by_contra hcon
      have hc : c = a + 1 := by omega
      subst hc
      have h5 := h.2 a hac
      rcases h4 with h4 | h4
      · have := Rw_succ xs h4
        simp [Step.vec] at this
        omega
      · have := Rw_succ xs h4
        simp [Step.vec] at this
        omega
    · simp only at h0 hR hm
      by_contra hcon
      have h1 := h.2 (a - 1) (by omega)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hcon) with hlt | rfl
      · have := hm c (by omega) hlt
        omega
      · omega
  · by_contra hcon
    have h1 := h.2 s (Nat.lt_of_not_le hcon)
    have h2 := hs.2.2.2 c (by omega) h.1
    omega

/-- The admissible start times of a time path: cut times (yellow starts) and purple times (starts
at the tail of a lower-right half edge). -/
def IsStartTime (xs : List Step) (β : ℕ) : Prop := IsCutTime xs β ∨ IsPurpleTime xs β

theorem IsStartTime.le {xs : List Step} {β : ℕ} (h : IsStartTime xs β) : β ≤ xs.length :=
  h.elim (fun h => h.1) (fun h => h.1)

/-! ### Time paths -/

/-- A simple directed path of `(m_n, E_n)` in time coordinates: time arrows `(a i, b i)`,
`1 ≤ i ≤ k`, linked through the vertices (`u_{b i} = u_{a (i+1)}`), with pairwise distinct vertices
`u_{b 0}, …, u_{b k}`, started at a start time `b 0`. -/
structure TimePath (xs : List Step) (k : ℕ) (a b : ℕ → ℕ) : Prop where
  start : IsStartTime xs (b 0)
  arrow : ∀ i, 1 ≤ i → i ≤ k → IsTimeArrow xs (a i, b i)
  link : ∀ i, i < k → uAt xs (b i) = uAt xs (a (i + 1))
  simple : ∀ i j, i ≤ k → j ≤ k → uAt xs (b i) = uAt xs (b j) → i = j

/-- The vertices of the upper boundary, in time coordinates: a vertex with a visit `s` after which
`L` never goes below `L(s)` (the apex `u_n` with `s = n`, the vertices of the red arc), or the tail
of an unmatched `e2` step. -/
def TimeTarget (xs : List Step) (v : ℕ) : Prop :=
  (∃ s, s ≤ xs.length ∧ uAt xs s = v ∧ ∀ t, s ≤ t → t ≤ xs.length → Lpos xs s ≤ Lpos xs t) ∨
    ∃ s, IsOpenAt xs s ∧ uAt xs s = v

theorem timeTarget_apex (xs : List Step) : TimeTarget xs (uAt xs xs.length) :=
  Or.inl ⟨xs.length, le_rfl, rfl, fun t h1 h2 => by rw [show t = xs.length by omega]⟩

namespace TimePath

variable {xs : List Step} {k : ℕ} {a b : ℕ → ℕ}

theorem lt (h : TimePath xs k a b) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k) :
    a i < b i ∧ b i ≤ xs.length :=
  (h.arrow i h1 h2).lt

theorem b_le (h : TimePath xs k a b) {i : ℕ} (h2 : i ≤ k) : b i ≤ xs.length := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact h.start.le
  · exact (h.lt hi h2).2

/-- The times of the first `j` arrows are increasing. -/
def Incr (a b : ℕ → ℕ) (j : ℕ) : Prop := ∀ i, i < j → b i ≤ a (i + 1)

theorem b_mono (h : TimePath xs k a b) {j : ℕ} (hj : j ≤ k) (hinc : Incr a b j) :
    ∀ i' i, i ≤ i' → i' ≤ j → b i ≤ b i' := by
  intro i'
  induction i' with
  | zero => intro i hi _; rw [show i = 0 by omega]
  | succ m ih =>
    intro i hi hm
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · exact le_rfl
    · have h1 := ih i (by omega) (by omega)
      have h2 := hinc m (by omega)
      have h3 := (h.lt (i := m + 1) (by omega) (by omega)).1
      omega

theorem a_mono (h : TimePath xs k a b) {j : ℕ} (hj : j ≤ k) (hinc : Incr a b j) {i l : ℕ}
    (hil : i + 1 ≤ l) (hl : l ≤ j) : a (i + 1) ≤ a l := by
  rcases Nat.eq_or_lt_of_le hil with rfl | hlt
  · exact le_rfl
  · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    have h1 := h.b_mono hj hinc l' (i + 1) (by omega) (by omega)
    have h2 := hinc l' (by omega)
    have h3 := (h.lt (i := i + 1) (by omega) (by omega)).1
    omega

/-- Position of a time `c ∈ [b 0, b m)` relative to an increasing sequence of arrows. -/
theorem classify {a b : ℕ → ℕ} {j : ℕ} (hinc : Incr a b j) :
    ∀ m, m ≤ j → ∀ c, b 0 ≤ c → c < b m →
      ∃ i, i < m ∧ (c = b i ∨ (b i < c ∧ c < a (i + 1)) ∨ c = a (i + 1) ∨
        (a (i + 1) < c ∧ c < b (i + 1))) := by
  intro m
  induction m with
  | zero => intro _ c h1 h2; omega
  | succ m ih =>
    intro hm c h1 h2
    by_cases hc : c < b m
    · obtain ⟨i, hi, hcase⟩ := ih (by omega) c h1 hc
      exact ⟨i, by omega, hcase⟩
    · refine ⟨m, by omega, ?_⟩
      have h3 := hinc m (by omega)
      omega

/-- The time `c` lies strictly under one of the arrows `1, …, j`. -/
def Under (a b : ℕ → ℕ) (j c : ℕ) : Prop := ∃ i, 1 ≤ i ∧ i ≤ j ∧ a i < c ∧ c < b i

/-- The time `c` is on the enclosed side of the first `j` arrows: under one of them, or (purple
start) before the start time. -/
def Enclosed (xs : List Step) (a b : ℕ → ℕ) (j c : ℕ) : Prop :=
  Under a b j c ∨ (c < b 0 ∧ IsPurpleTime xs (b 0))

theorem b_zero_le_a (h : TimePath xs k a b) {j : ℕ} (hj : j ≤ k) (hinc : Incr a b j) {l : ℕ}
    (hl1 : 1 ≤ l) (hl2 : l ≤ j) : b 0 ≤ a l := by
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  have h1 := h.b_mono hj hinc l' 0 (by omega) (by omega)
  have h2 := hinc l' (by omega)
  omega

/-- A visit of `u_{b j}` before the time `b j` is on the enclosed side of the arrows `1, …, j`. -/
theorem visit_enclosed (h : TimePath xs k a b) {j : ℕ} (hj : j ≤ k) (hinc : Incr a b j) {c : ℕ}
    (hc : c < b j) (hu : uAt xs c = uAt xs (b j)) : Enclosed xs a b j c := by
  have hbj := h.b_le hj
  by_cases h0 : b 0 ≤ c
  · left
    obtain ⟨i, hi, hcase⟩ := classify hinc j le_rfl c h0 hc
    have hne : uAt xs (b j) ≠ uAt xs (b i) := fun e => by
      have := h.simple j i hj (by omega) e
      omega
    rcases hcase with rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩
    · exact absurd hu.symm hne
    · have h3 := (h.lt (i := i + 1) (by omega) (by omega)).1
      have h4 := h.b_mono hj hinc j (i + 1) (by omega) le_rfl
      have := uAt_noncross xs h1 h2 (by omega) (Or.inr ⟨by omega, hbj⟩) (h.link i (by omega)) hu
      exact absurd (hu.symm.trans this) hne
    · exact absurd (hu.symm.trans (h.link i (by omega)).symm) hne
    · exact ⟨i + 1, by omega, by omega, h1, h2⟩
  · rcases h.start with hcut | hp
    · exact absurd hu (hcut.2 _ _ (Nat.lt_of_not_le h0)
        (h.b_mono hj hinc j 0 (by omega) le_rfl) hbj)
    · exact Or.inr ⟨Nat.lt_of_not_le h0, hp⟩

/-- If one visit `d` of a vertex off the first `j` arrows is on their enclosed side and inside the
block `(a', b j)` of `u_{b j}`, then so are all its visits. -/
theorem spread (h : TimePath xs k a b) {j : ℕ} (hj : j ≤ k) (hinc : Incr a b j) {a' d : ℕ}
    (ha' : uAt xs a' = uAt xs (b j)) (had : a' < d) (hdb : d < b j) (hd : Enclosed xs a b j d)
    (hoff : ∀ i, i ≤ j → uAt xs d ≠ uAt xs (b i)) {c : ℕ} (hc : c ≤ xs.length)
    (hcd : uAt xs c = uAt xs d) : a' < c ∧ c < b j ∧ Enclosed xs a b j c := by
  have hbj := h.b_le hj
  have hdn : d ≤ xs.length := by omega
  have hoffc : ∀ i, i ≤ j → uAt xs c ≠ uAt xs (b i) := fun i hi => hcd ▸ hoff i hi
  have h1 : a' < c ∧ c < b j := by
    by_contra hcon
    rcases Nat.lt_trichotomy c a' with hlt | rfl | hgt
    · exact hoff j le_rfl
        ((uAt_noncross xs had hdb hbj (Or.inl hlt) ha' hcd.symm).trans ha')
    · exact hoffc j le_rfl ha'
    · rcases Nat.lt_trichotomy c (b j) with hlt2 | rfl | hgt2
      · exact hcon ⟨hgt, hlt2⟩
      · exact hoffc j le_rfl rfl
      · exact hoff j le_rfl
          ((uAt_noncross xs had hdb hbj (Or.inr ⟨hgt2, hc⟩) ha' hcd.symm).trans ha')
  refine ⟨h1.1, h1.2, ?_⟩
  by_cases h0 : b 0 ≤ c
  · left
    obtain ⟨i, hi, hcase⟩ := classify hinc j le_rfl c h0 h1.2
    rcases hcase with rfl | ⟨h2, h3⟩ | rfl | ⟨h2, h3⟩
    · exact absurd rfl (hoffc i (by omega))
    · have h4 := (h.lt (i := i + 1) (by omega) (by omega)).1
      have h5 := h.b_mono hj hinc j (i + 1) (by omega) le_rfl
      have hout : d < b i ∨ (a (i + 1) < d ∧ d ≤ xs.length) := by
        rcases hd with ⟨l, hl1, hl2, hl3, hl4⟩ | ⟨hd0, -⟩
        · by_cases hli : l ≤ i
          · left
            have := h.b_mono hj hinc i l hli (by omega)
            omega
          · right
            have := h.a_mono hj hinc (i := i) (l := l) (by omega) hl2
            exact ⟨by omega, hdn⟩
        · left
          have := h.b_mono hj hinc i 0 (by omega) (by omega)
          omega
      have := uAt_noncross xs h2 h3 (by omega) hout (h.link i (by omega)) hcd
      exact absurd this (hoffc i (by omega))
    · exact absurd (h.link i (by omega)).symm (hoffc i (by omega))
    · exact ⟨i + 1, by omega, by omega, h2, h3⟩
  · rcases hd with ⟨l, hl1, hl2, hl3, hl4⟩ | ⟨-, hp⟩
    · rcases h.start with hcut | hp
      · have := h.b_zero_le_a hj hinc hl1 hl2
        exact absurd hcd (hcut.2 _ _ (Nat.lt_of_not_le h0) (by omega) hdn)
      · exact Or.inr ⟨Nat.lt_of_not_le h0, hp⟩
    · exact Or.inr ⟨Nat.lt_of_not_le h0, hp⟩

/-- After a first violation `a (j+1) < b j`, every later vertex of the path has all its visits on
the enclosed side of the arrows `1, …, j` and inside `(a (j+1), b j)`. -/
theorem trapped (h : TimePath xs k a b) {j : ℕ} (hj : j < k) (hinc : Incr a b j)
    (hv : a (j + 1) < b j) :
    ∀ m, j < m → m ≤ k → ∀ c, c ≤ xs.length → uAt xs c = uAt xs (b m) →
      a (j + 1) < c ∧ c < b j ∧ Enclosed xs a b j c := by
  have hjk : j ≤ k := by omega
  have hlink := h.link j hj
  -- one step: an arrow `m` whose tail time is on the enclosed side and inside the block
  have key : ∀ m, j < m → m ≤ k → Enclosed xs a b j (a m) → a (j + 1) ≤ a m → a m < b j →
      ∀ c, c ≤ xs.length → uAt xs c = uAt xs (b m) →
        a (j + 1) < c ∧ c < b j ∧ Enclosed xs a b j c := by
    intro m hm1 hm2 henc hlo hhi c hc hcu
    have h2 := (h.lt (i := m) (by omega) hm2).1
    have hoff : ∀ i', i' ≤ j → uAt xs (b m) ≠ uAt xs (b i') := fun i' hi' e => by
      have := h.simple m i' hm2 (by omega) e
      omega
    rcases henc with ⟨i, hi1, hi2, hi3, hi4⟩ | ⟨h0, hp⟩
    · have h1 := arrow_under (h.arrow i hi1 (by omega)) (h.arrow m (by omega) hm2) hi3 hi4
      have h3 := h.b_mono hjk hinc j i hi2 le_rfl
      exact h.spread hjk hinc hlink.symm (d := b m) (by omega) (by omega)
        (Or.inl ⟨i, hi1, hi2, by omega, h1⟩) hoff hc hcu
    · have h1 := hp.2.1 _ _ (h.arrow m (by omega) hm2) h0
      have h3 := h.b_mono hjk hinc j 0 (by omega) le_rfl
      exact h.spread hjk hinc hlink.symm (d := b m) (by omega) (by omega)
        (Or.inr ⟨h1, hp⟩) hoff hc hcu
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro hm2
    exact key (j + 1) (by omega) hm2 (h.visit_enclosed hjk hinc hv hlink.symm) le_rfl hv
  | succ m hm ih =>
    intro hm2
    have h1 := (h.lt (i := m + 1) (by omega) hm2).1
    have h2 := (h.lt (i := m + 1) (by omega) hm2).2
    obtain ⟨h3, h4, h5⟩ := ih (by omega) (a (m + 1)) (by omega) (h.link m (by omega)).symm
    exact key (m + 1) (by omega) hm2 h5 (by omega) h4

/-- An unmatched `e2` step is not on the enclosed side. -/
theorem not_enclosed_open (h : TimePath xs k a b) {j : ℕ} (hj : j ≤ k) {s : ℕ}
    (hs : IsOpenAt xs s) (he : Enclosed xs a b j s) : False := by
  rcases he with ⟨l, hl1, hl2, hl3, hl4⟩ | ⟨h0, hp⟩
  · exact open_not_under (h.arrow l hl1 (by omega)) hs hl3 hl4
  · have := hp.2.2 s hs
    omega

/-- **Lemma 2.13, time form.**  Along a time path that starts at a start time (a cut time, e.g. the
first visit of `x¹` or of a vertex of the yellow arc, or a purple time, e.g. the time of an
unmatched `n2` step) and ends at a vertex of the upper boundary, the time pairs increase:
`b i ≤ a (i+1)` (for `i = 0`: the first dart leaves at or after the start time). -/
theorem incr (h : TimePath xs k a b) (ht : TimeTarget xs (uAt xs (b k))) :
    ∀ i, i < k → b i ≤ a (i + 1) := by
  have hall : ∀ j, j ≤ k → Incr a b j := by
    intro j
    induction j with
    | zero => intro _ i hi; omega
    | succ j ih =>
      intro hj i hi
      have hinc := ih (by omega)
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with hlt | rfl
      · exact hinc i hlt
      · by_contra hcon
        have hv : a (i + 1) < b i := Nat.lt_of_not_le hcon
        have htr := h.trapped (by omega : i < k) hinc hv k (by omega) le_rfl
        have hbi := h.b_le (by omega : i ≤ k)
        rcases ht with ⟨s, hs, hsu, hsm⟩ | ⟨s, hs, hsu⟩
        · obtain ⟨h1, h2, -⟩ := htr s hs hsu
          obtain ⟨h3, h4⟩ := uAt_level xs (by omega : a (i + 1) ≤ b i) hbi
            (h.link i (by omega)).symm
          have h5 := h4 s (by omega) (by omega)
          have h6 := hsm (b i) (by omega) hbi
          have e : uAt xs s = uAt xs (b i) :=
            uAt_of_level xs (by omega) hbi (by omega) (fun r hr1 hr2 => hsm r hr1 (by omega))
          have := h.simple k i le_rfl (by omega) (hsu.symm.trans e)
          omega
        · exact h.not_enclosed_open (by omega) hs (htr s hs.2.1 hsu).2.2
  exact fun i hi => hall k le_rfl i hi

/-- **Claim (Z).**  A time path that ends at the tail of an unmatched `e2` step `s` arrives there
before `s`. -/
theorem last_le_open (h : TimePath xs k a b) {s : ℕ} (hs : IsOpenAt xs s)
    (hsu : uAt xs s = uAt xs (b k)) : b k ≤ s := by
  by_contra hcon
  have hinc : Incr a b k := h.incr (Or.inr ⟨s, hs, hsu⟩)
  exact h.not_enclosed_open le_rfl hs
    (h.visit_enclosed le_rfl hinc (Nat.lt_of_not_le hcon) hsu)

end TimePath

end DirectedUST.Mullin
