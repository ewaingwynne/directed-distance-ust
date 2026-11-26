module

public import DirectedUST.Infrastructure.Mullin.Geodesic.GlueArcs

/-!
# Replacing a segment of a directed path, and segment bounds along a geodesic (packet LG18b)

`isPath12_replace`: replacing the segment `Q[i..j)` of a directed path `Q : x¹ → x²` by a directed path `R`
joining the vertex of `Q[i]` to the vertex of `Q[j]` (vertex `x²` for `j = |Q|`) is a directed path
`x¹ → x²`.  Consequently (`geo_segment_ge`) a directed path `R` joining the vertices `i < j` of a
directed geodesic `Q` has length at least `j - i`, and if equal the replaced path is again a geodesic.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {D : Type} [DecidableEq D] {m : MData D}

theorem isPath12_replace (h : m.IsMullin) {Q R : List D} (hQ : IsPath12 m Q) (hR : DirPath m R)
    (hRne : R ≠ []) {i j : ℕ} (hij : i < j) (hj : j ≤ Q.length)
    (hs : ∀ x ∈ R.head?, SameVtx m (Q.getD i m.c2) x)
    (he : ∀ y ∈ R.getLast?, SameVtx m (m.alp y) (Q.getD j m.c2)) :
    IsPath12 m (Q.take i ++ R ++ Q.drop j) := by
  obtain ⟨hd, hhead, hlast, -⟩ := hQ
  have hdo := hd.1
  have hch := (dirPath_iff m Q).1 hd |>.2
  have hQdom : ∀ x ∈ Q, x ∈ m.dom := fun x hx => mem_dom_of_mem_orient (hdo x hx)
  have hRdom : ∀ x ∈ R, x ∈ m.dom := fun x hx => mem_dom_of_mem_orient (hR.1 x hx)
  have hchR := (dirPath_iff m R).1 hR |>.2
  have hch' := List.isChain_iff_getElem.1 hch
  have hiQ : i < Q.length := by omega
  have hc1 := h.c1_mem
  have hc2 := h.c2_mem
  have hdomQ : ∀ k (hk : k < Q.length), Q[k] ∈ m.dom := fun k hk => hQdom _ (List.getElem_mem hk)
  have hdomA : ∀ k (hk : k < Q.length), m.alp Q[k] ∈ m.dom := fun k hk => h.alp_mem (hdomQ k hk)
  have hgetD : ∀ k, k ≤ Q.length → Q.getD k m.c2 ∈ m.dom := by
    intro k hk
    by_cases hk' : k < Q.length
    · rw [getD_eq_getElem hk']; exact hdomQ k hk'
    · have : k = Q.length := by omega
      subst this
      simp [List.getD_eq_getElem?_getD]; exact hc2
  obtain ⟨r0, R', rfl⟩ := List.exists_cons_of_ne_nil hRne
  have hr0 : r0 ∈ m.dom := hRdom r0 (by simp)
  have hs' : SameVtx m (Q.getD i m.c2) r0 := hs r0 (by simp)
  have hQi : Q.getD i m.c2 = Q[i] := getD_eq_getElem hiQ
  have hprev : ∀ hi0 : 0 < i, SameVtx m (m.alp (Q[i - 1]'(by omega))) r0 := by
    intro hi0
    have := hch' (i - 1) (by omega)
    simp only [Nat.sub_add_cancel hi0] at this
    exact sameVtx_trans' h (hdomA _ (by omega)) (hdomQ i hiQ) hr0 this (hQi ▸ hs')
  have hlastR : ∀ y ∈ (r0 :: R').getLast?, SameVtx m (m.alp y) (Q.getD j m.c2) := he
  have hRl : ∀ (l : List D), (l ++ (r0 :: R')).getLast? = (r0 :: R').getLast? := by
    intro l
    rw [List.getLast?_append]
    obtain ⟨z, hz⟩ : ∃ z, (r0 :: R').getLast? = some z :=
      Option.ne_none_iff_exists'.1 (by simp)
    rw [hz]; rfl
  refine ⟨(dirPath_iff m _).2 ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact hdo x (List.mem_of_mem_take hx)
      · exact hR.1 x hx
    · exact hdo x (List.mem_of_mem_drop hx)
  · refine List.isChain_append.2 ⟨List.isChain_append.2 ⟨hch.take i, hchR, ?_⟩, hch.drop j, ?_⟩
    · intro x hx y hy
      have hy' : r0 = y := by simpa using hy
      subst hy'
      rw [List.getLast?_take] at hx
      have hi0 : i ≠ 0 := by intro e; simp [e] at hx
      have hq : Q[i - 1]? = some Q[i - 1] := List.getElem?_eq_getElem (by omega)
      simp only [hi0, ↓reduceIte, hq] at hx
      simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hx
      subst hx
      exact hprev (by omega)
    · intro x hx y hy
      rw [List.head?_drop] at hy
      have hjl : j < Q.length := by
        by_contra hn
        rw [List.getElem?_eq_none (by omega)] at hy
        simp at hy
      rw [List.getElem?_eq_getElem hjl] at hy
      simp only [Option.mem_def, Option.some.injEq] at hy
      subst hy
      rw [hRl] at hx
      have := hlastR x hx
      rw [getD_eq_getElem hjl] at this
      exact this
  · intro x hx
    by_cases hi0 : i = 0
    · subst hi0
      simp only [List.take_zero, List.nil_append, List.cons_append, List.head?_cons,
        Option.mem_def, Option.some.injEq] at hx
      subst hx
      have h0 : SameVtx m m.c1 Q[0] := hhead _ (by simp [List.head?_eq_getElem?, List.getElem?_eq_getElem hiQ])
      exact sameVtx_trans' h hc1 (hdomQ 0 hiQ) hr0 h0 (hQi ▸ hs')
    · have hne : (Q.take i) ≠ [] := by
        intro e
        rw [List.take_eq_nil_iff] at e
        rcases e with e | e
        · exact hi0 e
        · simp [e] at hiQ
      rw [List.append_assoc, List.head?_append_of_ne_nil _ hne, List.head?_take] at hx
      simp only [hi0, ↓reduceIte] at hx
      exact hhead x hx
  · intro y hy
    by_cases hjl : j < Q.length
    · have hB : (Q.drop j).getLast? = Q.getLast? := by
        rw [List.getLast?_drop]; simp only [show ¬ Q.length ≤ j by omega, ↓reduceIte]
      rw [List.getLast?_append, hB] at hy
      have hne : Q.getLast? ≠ none := by
        intro e; rw [List.getLast?_eq_none_iff] at e; subst e; simp at hiQ
      obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hne
      rw [hz] at hy
      simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hy
      subst hy
      exact hlast z hz
    · have hjeq : j = Q.length := by omega
      have hB : (Q.drop j).getLast? = none := by
        rw [List.getLast?_drop]; simp only [show Q.length ≤ j by omega, ↓reduceIte]
      rw [List.getLast?_append, hB, Option.none_or, hRl] at hy
      have := hlastR y hy
      rw [hjeq] at this
      have e : Q.getD Q.length m.c2 = m.c2 := by simp [List.getD_eq_getElem?_getD]
      rw [e] at this
      exact this
  · intro h'
    simp at h'

theorem geo_segment_ge (h : m.IsMullin) {Q R : List D} (hQ : IsGeo12 m Q) (hR : DirPath m R)
    (hRne : R ≠ []) {i j : ℕ} (hij : i < j) (hj : j ≤ Q.length)
    (hs : ∀ x ∈ R.head?, SameVtx m (Q.getD i m.c2) x)
    (he : ∀ y ∈ R.getLast?, SameVtx m (m.alp y) (Q.getD j m.c2)) :
    j ≤ i + R.length ∧ (j = i + R.length → IsGeo12 m (Q.take i ++ R ++ Q.drop j)) := by
  have hP := isPath12_replace h hQ.1 hR hRne hij hj hs he
  have hlen : (Q.take i ++ R ++ Q.drop j).length = i + R.length + (Q.length - j) := by
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  have h1 := hQ.2 _ hP
  refine ⟨by omega, fun e => ⟨hP, fun Q' hQ' => ?_⟩⟩
  have := hQ.2 _ hQ'
  omega

end DirectedUST.Mullin
