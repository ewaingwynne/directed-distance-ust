module

public import DirectedUST.Infrastructure.Mated.AdequacyStep

/-!
# The pair set of `ofWalk xs` is the literal (7.6) set (packet MT3)

`adq_step`: `AdqInv` is preserved by every step, and the `dualEdge` pair set gains `adqNew xs x`.
`adqInv_all`, `adqDset_ofWalk`: for every walk `xs`, the set of `dualEdge` pairs of `ofWalk xs` is
`adqPset xs`, the set of pairs `(i, j)` with `1 ≤ i < j ≤ n` and `j = i + 1` or an arc of `L` or `R`.
-/

@[expose] public section

namespace DirectedUST.Mated

open DirectedUST DirectedUST.Mullin

theorem StkOK.nil_stack {s : MullinTriangulation} {c : EdgeColor} {st : List ℕ}
    (h : StkOK s [] c st) : st = [] := by
  obtain ⟨reds, ys, h0, h1, h2, h3⟩ := h
  have : reds = [] := by
    cases reds with
    | nil => rfl
    | cons r rs => simp at h0
  subst this; simpa using h3.symm

theorem adqNew_e1 (xs : List Step) :
    adqNew xs .e1 = {q | 1 ≤ xs.length ∧ q = (xs.length, xs.length + 1)} := by
  ext q; simp [adqNew]

theorem adqNew_e2 (xs : List Step) :
    adqNew xs .e2 = {q | 1 ≤ xs.length ∧ q = (xs.length, xs.length + 1)} := by
  ext q; simp [adqNew]

theorem adqNew_n1 (xs : List Step) :
    adqNew xs .n1 = {q | (1 ≤ xs.length ∧ q = (xs.length, xs.length + 1)) ∨
      (q.2 = xs.length + 1 ∧ (adqStk .e1 .n1 xs).head? = some q.1)} := by
  ext q; simp [adqNew]

theorem adqNew_n2 (xs : List Step) :
    adqNew xs .n2 = {q | (1 ≤ xs.length ∧ q = (xs.length, xs.length + 1)) ∨
      (q.2 = xs.length + 1 ∧ (adqStk .e2 .n2 xs).head? = some q.1)} := by
  ext q; simp [adqNew]

theorem adqNew_pop {xs : List Step} {x : Step} {t : ℕ} {stk : List ℕ} (hnew : adqNew xs x = {q | (1 ≤ xs.length ∧ q = (xs.length, xs.length + 1)) ∨
      (q.2 = xs.length + 1 ∧ (t :: stk).head? = some q.1)}) :
    adqNew xs x = {q | (1 ≤ xs.length ∧ q = (xs.length, xs.length + 1)) ∨
      q = (t, xs.length + 1)} := by
  rw [hnew]; ext q
  simp only [Set.mem_ofPred_eq, List.head?_cons, Option.some.injEq]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · right; exact Prod.ext h2.symm h1
  · rintro (h | rfl)
    · exact Or.inl h
    · right; exact ⟨rfl, rfl⟩

theorem adq_step {xs : List Step} (hI : AdqInv xs) (x : Step) :
    AdqInv (xs ++ [x]) ∧
      adqDset (MullinTriangulation.ofWalk (xs ++ [x])) =
        adqDset (MullinTriangulation.ofWalk xs) ∪ adqNew xs x := by
  have hs := ofWalk_wf xs
  have hs'0 := ofWalk_wf (xs ++ [x])
  have hdom := stk_dom hI
  have hE1 := hs.edges_pos
  have hlenapp : (xs ++ [x]).length = xs.length + 1 := by simp
  have hne : xs ++ [x] ≠ [] := by simp
  have hact_simp : (if (xs ++ [x]).length = 0 then (none : Option ℕ) else some (xs ++ [x]).length) =
      some (xs.length + 1) := by simp
  rw [ofWalk_append_singleton] at hs'0
  rcases step_cases (MullinTriangulation.ofWalk xs) (xs.length + 1) x with
    ⟨rfl, hst⟩ | ⟨rfl, hst⟩ | ⟨rfl, p, rest, hl, hp, hst⟩ | ⟨rfl, hn, hst⟩ |
    ⟨rfl, q, rest, hr, hq, hst⟩ | ⟨rfl, hn, hst⟩
  · -- pushL red
    have e : MullinTriangulation.ofWalk (xs ++ [.e1]) =
        (MullinTriangulation.ofWalk xs).pushL (xs.length + 1) .red := by
      rw [ofWalk_append_singleton, hst]
    rw [hst] at hs'0
    obtain ⟨h1, h2, h3, h4, h5⟩ := pushL_step hI .red hs'0
    have ho := pushL_appendOnly (MullinTriangulation.ofWalk xs) (xs.length + 1) .red
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [e, adqStk_snoc_up xs rfl]
      have := (hI.L.mono ho hdom.1).push_same h4
      rw [h5] at this
      exact this
    · rw [e, adqStk_snoc_other xs (by decide) (by decide)]
      exact hI.R.mono ho hdom.2
    · rw [e]; exact h1
    · rw [e, hact_simp, h2]
    · rw [e, h3, adqNew_e1]
  · -- pushR blue
    have e : MullinTriangulation.ofWalk (xs ++ [.e2]) =
        (MullinTriangulation.ofWalk xs).pushR (xs.length + 1) .blue := by
      rw [ofWalk_append_singleton, hst]
    rw [hst] at hs'0
    obtain ⟨h1, h2, h3, h4, h5⟩ := pushR_step hI .blue hs'0
    have ho := pushR_appendOnly (MullinTriangulation.ofWalk xs) (xs.length + 1) .blue
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [e, adqStk_snoc_other xs (by decide) (by decide)]
      exact hI.L.mono ho hdom.1
    · rw [e, adqStk_snoc_up xs rfl]
      have := (hI.R.mono ho hdom.2).push_same h4
      rw [h5] at this
      exact this
    · rw [e]; exact h1
    · rw [e, hact_simp, h2]
    · rw [e, h3, adqNew_e2]
  · -- popL
    have e : MullinTriangulation.ofWalk (xs ++ [.n1]) =
        (MullinTriangulation.ofWalk xs).popL (xs.length + 1) p rest := by
      rw [ofWalk_append_singleton, hst]
    rw [hst] at hs'0
    obtain ⟨h1, h2, h3⟩ := popL_step hI hl hs'0
    have ho := popL_appendOnly (MullinTriangulation.ofWalk xs) (xs.length + 1) p rest
    obtain ⟨st', hst', hpop⟩ := hI.L.pop hl hp
    have hrest : ∀ d ∈ rest, d < 2 * (MullinTriangulation.ofWalk xs).edges.length ∧
        ((MullinTriangulation.ofWalk xs).triOf (dartRev d)).isSome :=
      fun d hd => hdom.1 d (by rw [hl]; exact List.mem_cons_of_mem _ hd)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [e, adqStk_snoc_dn xs (by decide) rfl, hst']
      exact hpop.mono ho hrest
    · rw [e, adqStk_snoc_other xs (by decide) (by decide)]
      exact hI.R.mono ho hdom.2
    · rw [e]; exact h1
    · rw [e, hact_simp, h2]
    · rw [e, h3, adqNew_pop (t := adqPtime (MullinTriangulation.ofWalk xs) p) (stk := st')
        (by rw [adqNew_n1, hst'])]
  · -- pushL yellow
    have e : MullinTriangulation.ofWalk (xs ++ [.n1]) =
        (MullinTriangulation.ofWalk xs).pushL (xs.length + 1) .yellow := by
      rw [ofWalk_append_singleton, hst]
    rw [hst] at hs'0
    obtain ⟨h1, h2, h3, h4, h5⟩ := pushL_step hI .yellow hs'0
    have ho := pushL_appendOnly (MullinTriangulation.ofWalk xs) (xs.length + 1) .yellow
    have hstk : adqStk .e1 .n1 xs = [] := by
      cases hl : (MullinTriangulation.ofWalk xs).lst with
      | nil =>
        have := hI.L
        rw [hl] at this
        exact this.nil_stack
      | cons p rest =>
        exact hI.L.pop_nil hl (hn p (by rw [hl]; rfl))
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [e, adqStk_snoc_dn xs (by decide) rfl, hstk]
      have hc : ((MullinTriangulation.ofWalk xs).pushL (xs.length + 1) .yellow).dcol
          (2 * (MullinTriangulation.ofWalk xs).edges.length) ≠ .red := by rw [h4]; decide
      have := (hstk ▸ hI.L.mono ho hdom.1).push_other hc
      exact this
    · rw [e, adqStk_snoc_other xs (by decide) (by decide)]
      exact hI.R.mono ho hdom.2
    · rw [e]; exact h1
    · rw [e, hact_simp, h2]
    · rw [e, h3, adqNew_n1, hstk]
      ext q; simp
  · -- popR
    have e : MullinTriangulation.ofWalk (xs ++ [.n2]) =
        (MullinTriangulation.ofWalk xs).popR (xs.length + 1) q rest := by
      rw [ofWalk_append_singleton, hst]
    rw [hst] at hs'0
    obtain ⟨h1, h2, h3⟩ := popR_step hI hr hs'0
    have ho := popR_appendOnly (MullinTriangulation.ofWalk xs) (xs.length + 1) q rest
    obtain ⟨st', hst', hpop⟩ := hI.R.pop hr hq
    have hrest : ∀ d ∈ rest, d < 2 * (MullinTriangulation.ofWalk xs).edges.length ∧
        ((MullinTriangulation.ofWalk xs).triOf (dartRev d)).isSome :=
      fun d hd => hdom.2 d (by rw [hr]; exact List.mem_cons_of_mem _ hd)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [e, adqStk_snoc_other xs (by decide) (by decide)]
      exact hI.L.mono ho hdom.1
    · rw [e, adqStk_snoc_dn xs (by decide) rfl, hst']
      exact hpop.mono ho hrest
    · rw [e]; exact h1
    · rw [e, hact_simp, h2]
    · rw [e, h3, adqNew_pop (t := adqPtime (MullinTriangulation.ofWalk xs) q) (stk := st')
        (by rw [adqNew_n2, hst'])]
  · -- pushR purple
    have e : MullinTriangulation.ofWalk (xs ++ [.n2]) =
        (MullinTriangulation.ofWalk xs).pushR (xs.length + 1) .purple := by
      rw [ofWalk_append_singleton, hst]
    rw [hst] at hs'0
    obtain ⟨h1, h2, h3, h4, h5⟩ := pushR_step hI .purple hs'0
    have ho := pushR_appendOnly (MullinTriangulation.ofWalk xs) (xs.length + 1) .purple
    have hstk : adqStk .e2 .n2 xs = [] := by
      cases hr : (MullinTriangulation.ofWalk xs).rst with
      | nil =>
        have := hI.R
        rw [hr] at this
        exact this.nil_stack
      | cons q rest =>
        exact hI.R.pop_nil hr (hn q (by rw [hr]; rfl))
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [e, adqStk_snoc_other xs (by decide) (by decide)]
      exact hI.L.mono ho hdom.1
    · rw [e, adqStk_snoc_dn xs (by decide) rfl, hstk]
      have hc : ((MullinTriangulation.ofWalk xs).pushR (xs.length + 1) .purple).dcol
          (2 * (MullinTriangulation.ofWalk xs).edges.length) ≠ .blue := by rw [h4]; decide
      have := (hstk ▸ hI.R.mono ho hdom.2).push_other hc
      exact this
    · rw [e]; exact h1
    · rw [e, hact_simp, h2]
    · rw [e, h3, adqNew_n2, hstk]
      ext q; simp

theorem adqInv_all (xs : List Step) : AdqInv xs := by
  induction xs using List.reverseRecOn with
  | nil => exact adqInv_nil
  | append_singleton xs x ih => exact (adq_step ih x).1

theorem adqDset_ofWalk (xs : List Step) :
    adqDset (MullinTriangulation.ofWalk xs) = adqPset xs := by
  induction xs using List.reverseRecOn with
  | nil =>
    ext p
    simp only [adqDset, adqPset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩
      simp [MullinTriangulation.dualEdge, MullinTriangulation.ofWalk, MullinTriangulation.triOf,
        MullinTriangulation.init] at hk
    · rintro ⟨h1, h2, h3, -⟩
      simp at h3; omega
  | append_singleton xs x ih =>
    rw [(adq_step (adqInv_all xs) x).2, adqPset_snoc, ih]

end DirectedUST.Mated
