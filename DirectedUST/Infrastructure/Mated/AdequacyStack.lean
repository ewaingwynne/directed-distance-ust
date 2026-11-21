module

public import DirectedUST.Infrastructure.Mated.LevelSet
public import DirectedUST.Infrastructure.Mullin.Procedure.Stacks

/-!
# Unmatched-step stacks of the coordinate walks (packet MT3, combinatorial half)

For the walk `xs`, `adqStk up dn xs` is the stack (most recent first) of the times of the unmatched
`up` steps: reading the steps, `up` at time `t` pushes `t`, `dn` pops (nothing happens on the empty
stack), every other step is lazy.  The invariant `AdqLev` says that the stack is the list of the
last up-crossings of the levels `m, m+1, …, S n - 1` (`m` the running minimum), and
`isMeandricArc_snoc_iff` identifies the arcs of the coordinate walk ending at the new time `n + 1`
with the pop of that stack.  `adqPset xs` is the literal (7.6) pair set of the walk `xs`
(`adqPset_snoc`: its recursion).
-/

@[expose] public section

namespace DirectedUST.Mated

open DirectedUST

/-- The stack of unmatched `up` steps of the reversed list (most recent step first). -/
def adqStkR (up dn : Step) : List Step → List ℕ
  | [] => []
  | x :: r =>
    if x = up then (r.length + 1) :: adqStkR up dn r
    else if x = dn then (adqStkR up dn r).tail else adqStkR up dn r

/-- The stack (most recent first) of the times `t ≥ 1` of the unmatched `up` steps of `xs`. -/
def adqStk (up dn : Step) (xs : List Step) : List ℕ := adqStkR up dn xs.reverse

theorem adqStk_nil (up dn : Step) : adqStk up dn [] = [] := rfl

theorem adqStk_snoc_up {up dn x : Step} (xs : List Step) (h : x = up) :
    adqStk up dn (xs ++ [x]) = (xs.length + 1) :: adqStk up dn xs := by
  simp [adqStk, adqStkR, h]

theorem adqStk_snoc_dn {up dn x : Step} (xs : List Step) (hud : up ≠ dn) (h : x = dn) :
    adqStk up dn (xs ++ [x]) = (adqStk up dn xs).tail := by
  have : x ≠ up := fun h' => hud (h'.symm.trans h)
  simp [adqStk, adqStkR, h, hud.symm]

theorem adqStk_snoc_other {up dn x : Step} (xs : List Step) (h1 : x ≠ up) (h2 : x ≠ dn) :
    adqStk up dn (xs ++ [x]) = adqStk up dn xs := by
  simp [adqStk, adqStkR, h1, h2]

/-- The level structure of a stack: `adqStkLev T n m h st` says that `st` (most recent first) consists
of times `i ∈ [1, n]` with `T (i-1) = h - 1`, `T k ≥ h` on `[i, n]`, then recursively for `h - 1`,
and `h = m` at the bottom. -/
def adqStkLev (T : ℕ → ℤ) (n : ℕ) (m : ℤ) : ℤ → List ℕ → Prop
  | h, [] => h = m
  | h, i :: st => 1 ≤ i ∧ i ≤ n ∧ T (i - 1) = h - 1 ∧ (∀ k, i ≤ k → k ≤ n → h ≤ T k) ∧
      adqStkLev T n m (h - 1) st

theorem adqStkLev_h {T : ℕ → ℤ} {n : ℕ} {m : ℤ} :
    ∀ {st : List ℕ} {h : ℤ}, adqStkLev T n m h st → h = m + st.length
  | [], h, hh => by simpa [adqStkLev] using hh
  | i :: st, h, hh => by
    have := adqStkLev_h hh.2.2.2.2
    simp only [List.length_cons]
    push_cast
    omega

theorem adqStkLev_ext {T T' : ℕ → ℤ} {n : ℕ} {m : ℤ} (hT : ∀ k, k ≤ n → T' k = T k) :
    ∀ {st : List ℕ} {h : ℤ}, adqStkLev T n m h st → h ≤ T' (n + 1) →
      adqStkLev T' (n + 1) m h st
  | [], h, hh, _ => hh
  | i :: st, h, hh, hle => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hh
    refine ⟨h1, by omega, by rw [hT _ (by omega)]; exact h3, ?_,
      adqStkLev_ext hT h5 (by omega)⟩
    intro k hk1 hk2
    rcases Nat.lt_or_ge k (n + 1) with hk | hk
    · rw [hT k (by omega)]; exact h4 k hk1 (by omega)
    · have : k = n + 1 := by omega
      subst this; exact hle

/-- The coordinate-walk data used by the stack invariant: `S xs` is the walk of `xs` (as a function
on `ℤ`), lazy outside `up, dn`, constant to the left of `0`, with the append behaviour of
`coordL`, `coordR`. -/
structure AdqCoord (up dn : Step) (S : List Step → ℤ → ℤ) : Prop where
  nil : ∀ k, S [] k = 0
  neg : ∀ xs k, k ≤ 0 → S xs k = S xs 0
  old : ∀ xs x (k : ℤ), k ≤ xs.length → S (xs ++ [x]) k = S xs k
  new : ∀ xs x, S (xs ++ [x]) (xs.length + 1) =
    S xs xs.length + (if x = up then 1 else if x = dn then -1 else 0)

/-- The invariant: the stack is the level structure above the running minimum `m`. -/
def AdqLev (up dn : Step) (S : List Step → ℤ → ℤ) (xs : List Step) : Prop :=
  ∃ m : ℤ, (∀ k : ℕ, k ≤ xs.length → m ≤ S xs k) ∧
    adqStkLev (fun k => S xs k) xs.length m (S xs xs.length) (adqStk up dn xs)

variable {up dn : Step} {S : List Step → ℤ → ℤ}

theorem adqLev_nil (hS : AdqCoord up dn S) : AdqLev up dn S [] := by
  refine ⟨0, ?_, ?_⟩
  · intro k _; simp [hS.nil]
  · simp [adqStk_nil, adqStkLev, hS.nil]

theorem adqLev_snoc (hS : AdqCoord up dn S) (hud : up ≠ dn) {xs : List Step}
    (hL : AdqLev up dn S xs) (x : Step) : AdqLev up dn S (xs ++ [x]) := by
  obtain ⟨m, hm, hlev⟩ := hL
  have hold : ∀ k : ℕ, k ≤ xs.length → S (xs ++ [x]) k = S xs k := fun k hk =>
    hS.old xs x k (by exact_mod_cast hk)
  have hnew := hS.new xs x
  have hlen : (xs ++ [x]).length = xs.length + 1 := by simp
  have hcast : (((xs.length + 1 : ℕ)) : ℤ) = (xs.length : ℤ) + 1 := by push_cast; ring
  have hT : ∀ k, k ≤ xs.length → (fun k : ℕ => S (xs ++ [x]) k) k = (fun k : ℕ => S xs k) k :=
    fun k hk => hold k hk
  have hnew2 : S (xs ++ [x]) ((xs.length + 1 : ℕ) : ℤ) =
      S xs xs.length + (if x = up then 1 else if x = dn then -1 else 0) := by
    rw [hcast]; exact hnew
  simp only [AdqLev, hlen]
  by_cases hx1 : x = up
  · have hd : (if x = up then (1 : ℤ) else if x = dn then -1 else 0) = 1 := by simp [hx1]
    rw [hd] at hnew2
    refine ⟨m, ?_, ?_⟩
    · intro k hk
      rcases Nat.lt_or_ge k (xs.length + 1) with h | h
      · rw [hold k (by omega)]; exact hm k (by omega)
      · have : k = xs.length + 1 := by omega
        subst this
        rw [hnew2]; have := hm xs.length le_rfl; omega
    · rw [adqStk_snoc_up xs hx1, hnew2]
      refine ⟨by omega, le_rfl, ?_, ?_, ?_⟩
      · simp only [Nat.add_sub_cancel]; rw [hold _ le_rfl]; ring
      · intro k hk1 hk2
        have : k = xs.length + 1 := by omega
        subst this; show _ ≤ S (xs ++ [x]) ((xs.length + 1 : ℕ) : ℤ)
        rw [hnew2]
      · have := adqStkLev_ext hT hlev (h := S xs xs.length)
          (by show _ ≤ S (xs ++ [x]) ((xs.length + 1 : ℕ) : ℤ); rw [hnew2]; omega)
        simpa using this
  · by_cases hx2 : x = dn
    · have hd : (if x = up then (1 : ℤ) else if x = dn then -1 else 0) = -1 := by
        simp [hx2, hud.symm]
      rw [hd] at hnew2
      rw [adqStk_snoc_dn xs hud hx2]
      cases hst : adqStk up dn xs with
      | nil =>
        rw [hst] at hlev
        have hh : S xs xs.length = m := hlev
        refine ⟨m - 1, ?_, ?_⟩
        · intro k hk
          rcases Nat.lt_or_ge k (xs.length + 1) with h | h
          · rw [hold k (by omega)]; have := hm k (by omega); omega
          · have : k = xs.length + 1 := by omega
            subst this; rw [hnew2]; omega
        · simp only [List.tail_nil, adqStkLev]
          rw [hnew2]; omega
      | cons i st' =>
        rw [hst] at hlev
        have hlen' := adqStkLev_h hlev
        refine ⟨m, ?_, ?_⟩
        · intro k hk
          rcases Nat.lt_or_ge k (xs.length + 1) with h | h
          · rw [hold k (by omega)]; exact hm k (by omega)
          · have : k = xs.length + 1 := by omega
            subst this; rw [hnew2]
            simp only [List.length_cons] at hlen'; push_cast at hlen'
            have : (0 : ℤ) ≤ st'.length := by positivity
            omega
        · simp only [List.tail_cons]
          have := adqStkLev_ext hT hlev.2.2.2.2 (h := S xs xs.length - 1)
            (by show _ ≤ S (xs ++ [x]) ((xs.length + 1 : ℕ) : ℤ); rw [hnew2]; omega)
          show adqStkLev (fun k : ℕ => S (xs ++ [x]) k) (xs.length + 1) m
            (S (xs ++ [x]) ((xs.length + 1 : ℕ) : ℤ)) st'
          have e : S (xs ++ [x]) ((xs.length + 1 : ℕ) : ℤ) = S xs xs.length - 1 := by
            rw [hnew2]; ring
          rw [e]; exact this
    · have hd : (if x = up then (1 : ℤ) else if x = dn then -1 else 0) = 0 := by simp [hx1, hx2]
      rw [hd] at hnew2
      refine ⟨m, ?_, ?_⟩
      · intro k hk
        rcases Nat.lt_or_ge k (xs.length + 1) with h | h
        · rw [hold k (by omega)]; exact hm k (by omega)
        · have : k = xs.length + 1 := by omega
          subst this; rw [hnew2]
          have := hm xs.length le_rfl; omega
      · rw [adqStk_snoc_other xs hx1 hx2]
        have := adqStkLev_ext hT hlev (h := S xs xs.length)
          (by show _ ≤ S (xs ++ [x]) ((xs.length + 1 : ℕ) : ℤ); rw [hnew2]; omega)
        show adqStkLev (fun k : ℕ => S (xs ++ [x]) k) (xs.length + 1) m
          (S (xs ++ [x]) ((xs.length + 1 : ℕ) : ℤ)) (adqStk up dn xs)
        rw [hnew2, add_zero]; exact this

theorem adqLev_all (hS : AdqCoord up dn S) (hud : up ≠ dn) (xs : List Step) : AdqLev up dn S xs := by
  induction xs using List.reverseRecOn with
  | nil => exact adqLev_nil hS
  | append_singleton xs x ih => exact adqLev_snoc hS hud ih x

/-! ### Arcs ending at the new time -/

theorem isMeandricArc_snoc_iff (hS : AdqCoord up dn S) (hud : up ≠ dn) (xs : List Step) (x : Step)
    (i : ℤ) :
    IsMeandricArc (S (xs ++ [x])) i ((xs.length : ℤ) + 1) ↔
      x = dn ∧ ∃ t : ℕ, (adqStk up dn xs).head? = some t ∧ (t : ℤ) = i := by
  obtain ⟨m, hm, hlev⟩ := adqLev_all hS hud xs
  have hold : ∀ k : ℤ, k ≤ xs.length → S (xs ++ [x]) k = S xs k := fun k hk => hS.old xs x k hk
  have hnew := hS.new xs x
  have hdn : x = dn → S (xs ++ [x]) ((xs.length : ℤ) + 1) = S xs xs.length - 1 := by
    intro hxdn
    have : x ≠ up := fun h' => hud (h'.symm.trans hxdn)
    have hd : (if x = up then (1 : ℤ) else if x = dn then -1 else 0) = -1 := by
      simp [hxdn, hud.symm]
    rw [hnew, hd]; ring
  constructor
  · rintro ⟨hlt, hi, hk⟩
    have hxdn : x = dn := by
      by_contra hne
      have hd : (if x = up then (1 : ℤ) else if x = dn then -1 else 0) ≥ 0 := by
        by_cases h1 : x = up
        · simp [h1]
        · simp [h1, hne]
      have := hk xs.length (by omega) (by omega)
      rw [hold (xs.length : ℤ) le_rfl] at this
      omega
    refine ⟨hxdn, ?_⟩
    have hnew' := hdn hxdn
    have hi1 : 1 ≤ i := by
      by_contra hneg
      have h0 := hk 0 (by omega) (by omega)
      rw [hS.neg _ (i - 1) (by omega)] at hi
      omega
    lift i to ℕ using (by omega)
    have hin : i ≤ xs.length := by omega
    have hi' : S xs ((i - 1 : ℕ) : ℤ) = S xs xs.length - 1 := by
      have e1 := hold ((i - 1 : ℕ) : ℤ) (by omega)
      have e2 : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
      rw [← e1, e2, hi, hnew']
    have hk' : ∀ k : ℕ, i ≤ k → k ≤ xs.length → S xs xs.length - 1 < S xs k := by
      intro k h1 h2
      have := hk k (by exact_mod_cast h1) (by omega)
      rw [hold (k : ℤ) (by exact_mod_cast h2), hnew'] at this
      exact this
    cases hst : adqStk up dn xs with
    | nil =>
      rw [hst] at hlev
      have hh : S xs xs.length = m := hlev
      have := hm (i - 1) (by omega)
      omega
    | cons t st' =>
      rw [hst] at hlev
      obtain ⟨t1, t2, t3, t4, -⟩ := hlev
      beta_reduce at t3 t4
      refine ⟨t, rfl, ?_⟩
      have : i = t := by
        by_contra hne
        rcases Nat.lt_or_ge i t with hlt' | hge
        · have := hk' (t - 1) (by omega) (by omega)
          omega
        · have hgt : t < i := by omega
          have := t4 (i - 1) (by omega) (by omega)
          omega
      exact_mod_cast this.symm
  · rintro ⟨hxdn, t, hhead, rfl⟩
    have hnew' := hdn hxdn
    cases hst : adqStk up dn xs with
    | nil => rw [hst] at hhead; simp at hhead
    | cons t' st' =>
      rw [hst] at hhead hlev
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      obtain ⟨t1, t2, t3, t4, -⟩ := hlev
      beta_reduce at t3 t4
      refine ⟨by omega, ?_, ?_⟩
      · have e : (t' : ℤ) - 1 = ((t' - 1 : ℕ) : ℤ) := by omega
        rw [e, hnew', hold ((t' - 1 : ℕ) : ℤ) (by omega), t3]
      · intro k hk1 hk2
        rw [hold k (by omega), hnew']
        have := t4 k.toNat (by omega) (by omega)
        have e : ((k.toNat : ℕ) : ℤ) = k := by omega
        rw [e] at this
        omega

theorem isMeandricArc_snoc_old (hS : AdqCoord up dn S) (xs : List Step) (x : Step) {i j : ℤ}
    (hj : j ≤ xs.length) :
    IsMeandricArc (S (xs ++ [x])) i j ↔ IsMeandricArc (S xs) i j := by
  have hold : ∀ k : ℤ, k ≤ xs.length → S (xs ++ [x]) k = S xs k := fun k hk => hS.old xs x k hk
  unfold IsMeandricArc
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [hold (i - 1) (by omega), hold j hj] at h2
    refine ⟨h1, h2, fun k hk1 hk2 => ?_⟩
    have := h3 k hk1 hk2
    rwa [hold k (by omega), hold j hj] at this
  · rintro ⟨h1, h2, h3⟩
    rw [← hold (i - 1) (by omega), ← hold j hj] at h2
    refine ⟨h1, h2, fun k hk1 hk2 => ?_⟩
    have := h3 k hk1 hk2
    rwa [← hold k (by omega), ← hold j hj] at this

theorem adqStk_head_bounds (hS : AdqCoord up dn S) (hud : up ≠ dn) (xs : List Step) {t : ℕ}
    (ht : (adqStk up dn xs).head? = some t) : 1 ≤ t ∧ t ≤ xs.length := by
  obtain ⟨m, -, hlev⟩ := adqLev_all hS hud xs
  cases hst : adqStk up dn xs with
  | nil => rw [hst] at ht; simp at ht
  | cons t' st' =>
    rw [hst] at hlev ht
    simp only [List.head?_cons, Option.some.injEq] at ht
    subst ht
    exact ⟨hlev.1, hlev.2.1⟩

/-! ### The coordinate walks `coordL`, `coordR` -/

theorem adqCoord_L : AdqCoord .e1 .n1 coordL where
  nil k := by simp [coordL, Mullin.listWalkAt_eq_foldl]
  neg xs k hk := by simp only [coordL]; congr 2; omega
  old xs x k hk := by
    simp only [coordL]
    rw [Mullin.listWalkAt_snoc_le xs x (by omega)]
  new xs x := by
    simp only [coordL]
    have h : ((xs.length : ℤ) + 1).toNat = xs.length + 1 := by omega
    have h' : ((xs.length : ℤ)).toNat = xs.length := by omega
    rw [h, h', Mullin.listWalkAt_snoc_succ]
    cases x <;> simp [Mullin.posStep, Step.vec]

theorem adqCoord_R : AdqCoord .e2 .n2 coordR where
  nil k := by simp [coordR, Mullin.listWalkAt_eq_foldl]
  neg xs k hk := by simp only [coordR]; congr 2; omega
  old xs x k hk := by
    simp only [coordR]
    rw [Mullin.listWalkAt_snoc_le xs x (by omega)]
  new xs x := by
    simp only [coordR]
    have h : ((xs.length : ℤ) + 1).toNat = xs.length + 1 := by omega
    have h' : ((xs.length : ℤ)).toNat = xs.length := by omega
    rw [h, h', Mullin.listWalkAt_snoc_succ]
    cases x <;> simp [Mullin.posStep, Step.vec]

/-! ### The literal (7.6) pair set and its recursion -/

/-- The set of pairs `(i, j)` of (7.4)-(7.6) for the walk `xs`: `1 ≤ i < j ≤ n` with `j = i + 1`
(green), or an arc of `L` (red), or an arc of `R` (blue). -/
def adqPset (xs : List Step) : Set (ℕ × ℕ) :=
  {p | 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ xs.length ∧
    (p.2 = p.1 + 1 ∨ IsMeandricArc (coordL xs) p.1 p.2 ∨ IsMeandricArc (coordR xs) p.1 p.2)}

/-- The pairs added by the step `x` after the walk `xs` (time `n + 1`). -/
def adqNew (xs : List Step) (x : Step) : Set (ℕ × ℕ) :=
  {p | (1 ≤ xs.length ∧ p = (xs.length, xs.length + 1)) ∨
    (p.2 = xs.length + 1 ∧ ((x = .n1 ∧ (adqStk .e1 .n1 xs).head? = some p.1) ∨
      (x = .n2 ∧ (adqStk .e2 .n2 xs).head? = some p.1)))}

theorem adqPset_snoc (xs : List Step) (x : Step) :
    adqPset (xs ++ [x]) = adqPset xs ∪ adqNew xs x := by
  ext ⟨i, j⟩
  simp only [adqPset, adqNew, Set.mem_ofPred_eq, Set.mem_union, List.length_append,
    List.length_singleton]
  have hL := isMeandricArc_snoc_iff adqCoord_L (by decide) xs x (i : ℤ)
  have hR := isMeandricArc_snoc_iff adqCoord_R (by decide) xs x (i : ℤ)
  have hcj : ((xs.length + 1 : ℕ) : ℤ) = (xs.length : ℤ) + 1 := by push_cast; ring
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rcases Nat.lt_or_ge j (xs.length + 1) with hj | hj
    · left
      refine ⟨h1, h2, by omega, ?_⟩
      have hjl : (j : ℤ) ≤ xs.length := by exact_mod_cast (by omega : j ≤ xs.length)
      rcases h4 with h4 | h4 | h4
      · exact Or.inl h4
      · exact Or.inr (Or.inl ((isMeandricArc_snoc_old adqCoord_L xs x hjl).1 h4))
      · exact Or.inr (Or.inr ((isMeandricArc_snoc_old adqCoord_R xs x hjl).1 h4))
    · right
      have hj' : j = xs.length + 1 := by omega
      subst hj'
      rcases h4 with h4 | h4 | h4
      · left; exact ⟨by omega, Prod.ext (by show i = xs.length; omega) rfl⟩
      · right; refine ⟨rfl, Or.inl ?_⟩
        rw [hcj] at h4
        obtain ⟨hx, t, ht, he⟩ := hL.1 h4
        have : t = i := by exact_mod_cast he
        subst this
        exact ⟨hx, ht⟩
      · right; refine ⟨rfl, Or.inr ?_⟩
        rw [hcj] at h4
        obtain ⟨hx, t, ht, he⟩ := hR.1 h4
        have : t = i := by exact_mod_cast he
        subst this
        exact ⟨hx, ht⟩
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h2, h3 | h3⟩)
    · refine ⟨h1, h2, by omega, ?_⟩
      have hjl : (j : ℤ) ≤ xs.length := by exact_mod_cast h3
      rcases h4 with h4 | h4 | h4
      · exact Or.inl h4
      · exact Or.inr (Or.inl ((isMeandricArc_snoc_old adqCoord_L xs x hjl).2 h4))
      · exact Or.inr (Or.inr ((isMeandricArc_snoc_old adqCoord_R xs x hjl).2 h4))
    · simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨h1, by omega, le_rfl, Or.inl rfl⟩
    · obtain ⟨hx, ht⟩ := h3
      subst h2
      obtain ⟨hb1, hb2⟩ := adqStk_head_bounds adqCoord_L (by decide) xs ht
      refine ⟨hb1, by omega, by omega, Or.inr (Or.inl ?_)⟩
      rw [hcj]
      exact hL.2 ⟨hx, i, ht, rfl⟩
    · obtain ⟨hx, ht⟩ := h3
      subst h2
      obtain ⟨hb1, hb2⟩ := adqStk_head_bounds adqCoord_R (by decide) xs ht
      refine ⟨hb1, by omega, by omega, Or.inr (Or.inr ?_)⟩
      rw [hcj]
      exact hR.2 ⟨hx, i, ht, rfl⟩

end DirectedUST.Mated
