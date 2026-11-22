module

public import DirectedUST.Internal.Section4.CutLocality

/-!
# Walk transport along a labelled bijection and distances from reachability (packet CM2)

* `lwalk_map_iff`: chains of arrows of two labelled arrow systems correspond under a map `f` that
  commutes with the reversal and identifies same-vertex relations.
* `dist_eq_some_iff_reach`, `dist_eq_of_reach_iff`: `MullinVertex.dist xs a b` is determined by the
  predicates "`b` is reachable from `a` by an oriented walk of length at most `k`".
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin

section Transport

variable {D D' : Type} {E S : D → Prop} {E' : D' → Prop} {tl hd : D → ℕ} {tl' hd' : D' → ℕ}
  {alp : D → D} {f : D → D'}

/-- the data making `f` a labelled correspondence of arrow systems on the dart set `S` -/
structure LabelCorr (S : D → Prop) (E : D → Prop) (E' : D' → Prop) (tl hd : D → ℕ)
    (tl' hd' : D' → ℕ) (alp : D → D) (f : D → D') : Prop where
  arrow_sub : ∀ d, E d → S d
  arrow_surj : ∀ d', E' d' → ∃ d, S d ∧ f d = d'
  arrow_iff : ∀ d, S d → (E d ↔ E' (f d))
  alp_mem : ∀ d, S d → S (alp d)
  hd_eq : ∀ d, S d → hd d = tl (alp d)
  hd_eq' : ∀ d, S d → hd' (f d) = tl' (f (alp d))
  same : ∀ x y, S x → S y → (tl x = tl y ↔ tl' (f x) = tl' (f y))

theorem LabelCorr.fwd (C : LabelCorr S E E' tl hd tl' hd' alp f) {t : D} (ht : S t) :
    ∀ (Q : List D) (s : D), S s → LWalk E tl hd (tl s) (tl t) Q →
      LWalk E' tl' hd' (tl' (f s)) (tl' (f t)) (Q.map f) := by
  intro Q
  induction Q with
  | nil =>
    intro s hs h
    exact (C.same s t hs ht).1 h
  | cons d Q ih =>
    intro s hs h
    obtain ⟨hEd, htl, hQ⟩ := (lwalk_cons).1 h
    have hSd := C.arrow_sub d hEd
    refine (lwalk_cons).2 ⟨(C.arrow_iff d hSd).1 hEd, (C.same d s hSd hs).1 htl, ?_⟩
    rw [C.hd_eq' d hSd]
    rw [C.hd_eq d hSd] at hQ
    exact ih (alp d) (C.alp_mem d hSd) hQ

theorem LabelCorr.bwd (C : LabelCorr S E E' tl hd tl' hd' alp f) {t : D} (ht : S t) :
    ∀ (Q' : List D') (s : D), S s → LWalk E' tl' hd' (tl' (f s)) (tl' (f t)) Q' →
      ∃ Q : List D, LWalk E tl hd (tl s) (tl t) Q ∧ Q.length = Q'.length := by
  intro Q'
  induction Q' with
  | nil =>
    intro s hs h
    exact ⟨[], (C.same s t hs ht).2 h, rfl⟩
  | cons d' Q' ih =>
    intro s hs h
    obtain ⟨hEd', htl, hQ⟩ := (lwalk_cons).1 h
    obtain ⟨d, hSd, rfl⟩ := C.arrow_surj d' hEd'
    rw [C.hd_eq' d hSd] at hQ
    obtain ⟨Q, hQ1, hQ2⟩ := ih (alp d) (C.alp_mem d hSd) hQ
    refine ⟨d :: Q, (lwalk_cons).2 ⟨(C.arrow_iff d hSd).2 hEd', (C.same d s hSd hs).2 htl, ?_⟩, ?_⟩
    · rw [C.hd_eq d hSd]; exact hQ1
    · simp [hQ2]

/-- bounded reachability agrees under a labelled correspondence -/
theorem LabelCorr.reach_iff (C : LabelCorr S E E' tl hd tl' hd' alp f) {s t : D} (hs : S s)
    (ht : S t) (k : ℕ) :
    (∃ Q, LWalk E tl hd (tl s) (tl t) Q ∧ Q.length ≤ k) ↔
      (∃ Q', LWalk E' tl' hd' (tl' (f s)) (tl' (f t)) Q' ∧ Q'.length ≤ k) := by
  constructor
  · rintro ⟨Q, hQ, hk⟩
    exact ⟨Q.map f, C.fwd ht Q s hs hQ, by simpa using hk⟩
  · rintro ⟨Q', hQ', hk⟩
    obtain ⟨Q, hQ, hl⟩ := C.bwd ht Q' s hs hQ'
    exact ⟨Q, hQ, hl ▸ hk⟩

end Transport

section Dist

variable (xs : List Step)

/-- bounded reachability by oriented darts -/
def ReachLe (a b k : ℕ) : Prop := ∃ Q, OWalk xs a b Q ∧ Q.length ≤ k

theorem dist_eq_some_iff_reach {a b : ℕ} (ha : IsVert xs a) (hb : IsVert xs b) (k : ℕ) :
    MullinVertex.dist xs a b = some k ↔ ReachLe xs a b k ∧ ∀ k' < k, ¬ ReachLe xs a b k' := by
  rw [dist_eq_some_iff]
  constructor
  · rintro ⟨-, -, Q, hQ, hl, hmin⟩
    refine ⟨⟨Q, hQ, hl.le⟩, fun k' hk' ⟨Q', hQ', hl'⟩ => ?_⟩
    have := hmin Q' hQ'
    omega
  · rintro ⟨⟨Q, hQ, hl⟩, hno⟩
    have hle : Q.length = k := by
      by_contra hne
      exact hno Q.length (by omega) ⟨Q, hQ, le_rfl⟩
    refine ⟨ha, hb, Q, hQ, hle, fun Q' hQ' => ?_⟩
    by_contra hlt
    exact hno Q'.length (by omega) ⟨Q', hQ', le_rfl⟩

theorem dist_eq_of_reach_iff {xs' : List Step} {a b a' b' : ℕ} (ha : IsVert xs a) (hb : IsVert xs b)
    (ha' : IsVert xs' a') (hb' : IsVert xs' b')
    (h : ∀ k, ReachLe xs a b k ↔ ReachLe xs' a' b' k) :
    MullinVertex.dist xs a b = MullinVertex.dist xs' a' b' := by
  apply Option.ext
  intro k
  rw [dist_eq_some_iff_reach xs ha hb, dist_eq_some_iff_reach xs' ha' hb']
  simp only [h]

end Dist

end DirectedUST.Internal
