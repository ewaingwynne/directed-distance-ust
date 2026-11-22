module

public import DirectedUST.Internal.Lemma219.Arc

/-!
# Adequacy of the literal leftmost arc, part 2: geodesic walks and the lens of two geodesics (LG8)

* `GeoWalk xs k v A`: an indexed walk `A 0, …, A (k-1)` of geodesic arrows from `x¹ = 0` to `v`
  (`GeoWalk.layer`: tail layers `0, …, k-1`); `geoWalk_exists`: every vertex on a geodesic
  `0 → u` is the end of one; `geoWalk_snoc`, `geoWalk_orbit` (the `φ_U`-orbit prefix is one).
* `lens_cycle`: two geodesic walks of the same length to a common vertex `v` with distinct last
  darts bound a simple cycle `C` (up to the last common vertex `t`: `A t, …, A k` followed by
  `α̂ B k, …, α̂ B t`), all of whose darts lie in `D = G ∪ α̂ G`, whose vertices lie on layers
  `≤ k + 1`, and whose only edges at `v` are those of the two last darts.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin

local notation "tlM[" xs "]" => MullinTriangulation.tailM (MullinTriangulation.ofWalk xs)
local notation "hdM[" xs "]" => MullinTriangulation.headM (MullinTriangulation.ofWalk xs)
local notation "alP[" xs "]" => MullinTriangulation.alp (MullinTriangulation.ofWalk xs)
local notation "sgM[" xs "]" => MullinTriangulation.sig (MullinTriangulation.ofWalk xs)
local notation "mdA[" xs "]" => MullinTriangulation.mdarts (MullinTriangulation.ofWalk xs)
local notation "uuM[" xs "]" => MullinTriangulation.u (MullinTriangulation.ofWalk xs)

/-! ### Geodesic walks as indexed families -/

noncomputable section Walk

variable {xs : List Step}

/-- `A 0, …, A (k-1)` is a walk of geodesic arrows from `x¹ = 0` to the vertex `v` (the layers are
then `0, 1, …, k`, see `GeoWalk.layer`).  The real instances: the orbit prefix of `φ_U`
(`geoWalk_orbit`) and the walks produced by `geoWalk_exists`. -/
def GeoWalk (xs : List Step) (k v : ℕ) (A : ℕ → MDart) : Prop :=
  (∀ j, j < k → A j ∈ geoArr xs) ∧
  (0 < k → (MullinTriangulation.ofWalk xs).tailM (A 0) = 0) ∧
  (∀ j, j + 1 < k → (MullinTriangulation.ofWalk xs).tailM (A (j + 1)) =
    (MullinTriangulation.ofWalk xs).headM (A j)) ∧
  (0 < k → (MullinTriangulation.ofWalk xs).headM (A (k - 1)) = v)

theorem GeoWalk.layer {len : ℕ}
    (hlen : MullinVertex.dist xs 0 (MullinTriangulation.ofWalk xs).u = some len)
    {k v : ℕ} {A : ℕ → MDart} (hA : GeoWalk xs k v A) :
    ∀ j, j < k → MullinVertex.dist xs 0 ((MullinTriangulation.ofWalk xs).tailM (A j)) = some j ∧
      MullinVertex.dist xs 0 ((MullinTriangulation.ofWalk xs).headM (A j)) = some (j + 1) := by
  intro j
  induction j with
  | zero =>
    intro hj
    obtain ⟨-, p, -, hp1, hp2⟩ := geoArr_layer hlen (hA.1 0 hj)
    rw [hA.2.1 hj, dist_self xs (Or.inl rfl)] at hp1
    have : p = 0 := (Option.some.inj hp1).symm
    subst this
    exact ⟨dist_self xs (Or.inl rfl) |> fun h => by rw [hA.2.1 hj]; exact h, hp2⟩
  | succ j ih =>
    intro hj
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have ht : (MullinTriangulation.ofWalk xs).tailM (A (j + 1)) =
        (MullinTriangulation.ofWalk xs).headM (A j) := hA.2.2.1 j hj
    obtain ⟨-, p, -, hp1, hp2⟩ := geoArr_layer hlen (hA.1 (j + 1) hj)
    rw [ht, ih2] at hp1
    have : p = j + 1 := (Option.some.inj hp1).symm
    subst this
    exact ⟨by rw [ht]; exact ih2, hp2⟩

/-- the distance from the tail of a geodesic arrow to `u` -/
theorem geoArr_tail_dist {len : ℕ}
    (hlen : MullinVertex.dist xs 0 (MullinTriangulation.ofWalk xs).u = some len) {a : MDart}
    (ha : a ∈ geoArr xs) {p : ℕ}
    (hp : MullinVertex.dist xs 0 ((MullinTriangulation.ofWalk xs).tailM a) = some p) :
    MullinVertex.dist xs ((MullinTriangulation.ofWalk xs).tailM a) (MullinTriangulation.ofWalk xs).u =
      some (len - p) := by
  obtain ⟨hao, p', q, c, h1, h2, h3, h4⟩ := (mem_geodesicArrows_iff xs).1 ha
  rw [hp] at h1; cases h1
  rw [hlen] at h3; cases h3
  have hhd : IsVert xs ((MullinTriangulation.ofWalk xs).headM a) := (isVert_of_mem_orientation xs hao).2
  obtain ⟨-, -, Q, hQ, hl, -⟩ := (dist_eq_some_iff xs _ _ q).1 h2
  have hone : OWalk xs ((MullinTriangulation.ofWalk xs).tailM a)
      ((MullinTriangulation.ofWalk xs).headM a) [a] := lwalk_single.2 ⟨hao, rfl, rfl⟩
  obtain ⟨r, hr, hrle⟩ := exists_dist_le xs (isVert_of_mem_orientation xs hao).1 (isVert_u xs)
    (hone.append hQ)
  simp only [List.length_append, List.length_singleton, hl] at hrle
  obtain ⟨s, hs, hsle⟩ := dist_triangle_le xs hp hr
  rw [hlen] at hs
  have := Option.some.inj hs
  have : r = q + 1 := by omega
  rw [hr, this]
  congr 1
  omega

theorem geoWalk_exists {len : ℕ}
    (hlen : MullinVertex.dist xs 0 (MullinTriangulation.ofWalk xs).u = some len) :
    ∀ k v, MullinVertex.dist xs 0 v = some k → MullinVertex.dist xs v (MullinTriangulation.ofWalk xs).u =
      some (len - k) → k ≤ len → ∃ A, GeoWalk xs k v A := by
  intro k
  induction k with
  | zero =>
    intro v _ _ _
    exact ⟨fun _ => Sum.inl 0, fun j hj => by omega, fun h => by omega, fun j hj => by omega, fun h => by omega⟩
  | succ k ih =>
    intro v hk hv hkl
    obtain ⟨a, ha, hah⟩ := exists_in (xs := xs) (k := k) (j := len - (k + 1)) hlen hk hv (by omega)
    obtain ⟨-, p, -, hp1, hp2⟩ := geoArr_layer hlen ha
    rw [hah] at hp2
    have e : p + 1 = k + 1 := Option.some.inj (hp2.symm.trans hk)
    have hpk : p = k := by omega
    subst hpk
    have hw := geoArr_tail_dist hlen ha hp1
    obtain ⟨A', hA'⟩ := ih _ hp1 hw (by omega)
    refine ⟨fun j => if j < p then A' j else a, ?_, ?_, ?_, ?_⟩
    · intro j hj
      by_cases hjp : j < p
      · simp only [hjp, ↓reduceIte]; exact hA'.1 j hjp
      · simp only [hjp, ↓reduceIte]; exact ha
    · intro _
      by_cases hp0 : 0 < p
      · simp only [hp0, ↓reduceIte]; exact hA'.2.1 hp0
      · have : p = 0 := by omega
        subst this
        simp only [lt_self_iff_false, ↓reduceIte]
        have := (dist_eq_some_iff xs 0 ((MullinTriangulation.ofWalk xs).tailM a) 0).1 hp1
        obtain ⟨-, -, Q, hQ, hl, -⟩ := this
        have : Q = [] := List.length_eq_zero_iff.1 hl
        subst this
        exact hQ.symm
    · intro j hj
      by_cases hjp : j + 1 < p
      · simp only [hjp, show j < p by omega, ↓reduceIte]; exact hA'.2.2.1 j hjp
      · have hjlt : j < p := by omega
        simp only [hjp, hjlt, ↓reduceIte]
        have := hA'.2.2.2 (by omega)
        rw [show p - 1 = j by omega] at this
        exact this.symm
    · intro _
      simp only [Nat.add_sub_cancel, lt_self_iff_false, ↓reduceIte]
      exact hah

end Walk

section AlpFacts

theorem alp_alp_ofWalk (xs : List Step) (hxs : xs ≠ []) {x : MDart}
    (hx : x ∈ (MullinTriangulation.ofWalk xs).mdarts) :
    (MullinTriangulation.ofWalk xs).alp ((MullinTriangulation.ofWalk xs).alp x) = x :=
  (ofWalk_isMullin xs hxs).alp_alp hx

theorem alp_mem_ofWalk (xs : List Step) (hxs : xs ≠ []) {x : MDart}
    (hx : x ∈ (MullinTriangulation.ofWalk xs).mdarts) :
    (MullinTriangulation.ofWalk xs).alp x ∈ (MullinTriangulation.ofWalk xs).mdarts :=
  (ofWalk_isMullin xs hxs).alp_mem hx

theorem headM_alp_ofWalk (xs : List Step) (hxs : xs ≠ []) {x : MDart}
    (hx : x ∈ (MullinTriangulation.ofWalk xs).mdarts) :
    (MullinTriangulation.ofWalk xs).headM ((MullinTriangulation.ofWalk xs).alp x) =
      (MullinTriangulation.ofWalk xs).tailM x := by
  unfold MullinTriangulation.headM
  rw [alp_alp_ofWalk xs hxs hx]

theorem tailM_alp_ofWalk (xs : List Step) (x : MDart) :
    (MullinTriangulation.ofWalk xs).tailM ((MullinTriangulation.ofWalk xs).alp x) =
      (MullinTriangulation.ofWalk xs).headM x := rfl

theorem alp_ne_of_mem_geoArr (xs : List Step) (hxs : xs ≠ []) {a : MDart} (ha : a ∈ geoArr xs) :
    (MullinTriangulation.ofWalk xs).alp a ≠ a :=
  (orient_isOrientationL212 (ofWalk_isMullin xs hxs)).subset _
    ((mem_geodesicArrows_iff xs).1 ha).1 |>.2

end AlpFacts

/-! ### The lens of two geodesic walks -/

noncomputable section LensCycle

variable {xs : List Step}

/-- the darts of the lens cycle of two walks `A`, `B` that agree (in tails) up to index `t`: the
`m` forward darts `A t, …, A (t+m-1)`, then the reverses `α B (t+m-1), …, α B t` -/
def lensDart (xs : List Step) (A B : ℕ → MDart) (t m s : ℕ) : MDart :=
  if s < m then A (t + s) else (MullinTriangulation.ofWalk xs).alp (B (t + (2 * m - 1 - s)))

theorem lensDart_lt {A B : ℕ → MDart} {t m s : ℕ} (hs : s < m) :
    lensDart xs A B t m s = A (t + s) := by simp [lensDart, hs]

theorem lensDart_ge {A B : ℕ → MDart} {t m s : ℕ} (hs : m ≤ s) :
    lensDart xs A B t m s = (MullinTriangulation.ofWalk xs).alp (B (t + (2 * m - 1 - s))) := by
  simp [lensDart, not_lt.2 hs]

/-- the combinatorial data of the lens of two geodesic walks of length `k + 1` to a common vertex:
the last common (tail) vertex `t`. -/
theorem exists_last_common {k : ℕ} {A B : ℕ → MDart} (hA0 : (MullinTriangulation.ofWalk xs).tailM (A 0) = 0)
    (hB0 : (MullinTriangulation.ofWalk xs).tailM (B 0) = 0) :
    ∃ t, t ≤ k ∧ (MullinTriangulation.ofWalk xs).tailM (A t) = (MullinTriangulation.ofWalk xs).tailM (B t) ∧
      ∀ j, t < j → j ≤ k → (MullinTriangulation.ofWalk xs).tailM (A j) ≠ (MullinTriangulation.ofWalk xs).tailM (B j) := by
  classical
  refine ⟨Nat.findGreatest (fun j => (MullinTriangulation.ofWalk xs).tailM (A j) =
      (MullinTriangulation.ofWalk xs).tailM (B j)) k, Nat.findGreatest_le k, ?_, ?_⟩
  · exact Nat.findGreatest_spec (P := fun j => (MullinTriangulation.ofWalk xs).tailM (A j) =
      (MullinTriangulation.ofWalk xs).tailM (B j)) (Nat.zero_le k) (by rw [hA0, hB0])
  · intro j h1 h2
    exact Nat.findGreatest_is_greatest (P := fun j => (MullinTriangulation.ofWalk xs).tailM (A j) =
      (MullinTriangulation.ofWalk xs).tailM (B j)) h1 h2


section LensFacts

variable (hxs : xs ≠ []) {len : ℕ}
  (hlen : MullinVertex.dist xs 0 uuM[xs] = some len) {k v : ℕ} {A B : ℕ → MDart}
  (hA : GeoWalk xs (k + 1) v A) (hB : GeoWalk xs (k + 1) v B) {t : ℕ} (htk : t ≤ k)
  (hteq : tlM[xs] (A t) = tlM[xs] (B t))
  (hmax : ∀ j, t < j → j ≤ k → tlM[xs] (A j) ≠ tlM[xs] (B j)) (hne : A k ≠ B k)

include hA in
theorem lens_A_mem {j : ℕ} (hj : j ≤ k) : A j ∈ mdA[xs] :=
  geoArr_mem_mdarts (hA.1 j (by omega))

include hA hB hmax hne in
theorem lens_A_ne_B {j : ℕ} (hj1 : t ≤ j) (hj2 : j ≤ k) : A j ≠ B j := by
  intro h
  rcases Nat.lt_or_ge j k with hjk | hjk
  · have h1 : t < j + 1 := by omega
    have h2 : j + 1 ≤ k := by omega
    have h3 : j + 1 < k + 1 := by omega
    apply hmax (j + 1) h1 h2
    rw [hA.2.2.1 j h3, hB.2.2.1 j h3, h]
  · obtain rfl : j = k := by omega
    exact hne h


include hxs hlen hA hB htk in
theorem lens_layers {s : ℕ} (hs : s < 2 * (k + 1 - t)) :
    (s < k + 1 - t → lensDart xs A B t (k + 1 - t) s ∈ geoArr xs ∧
      MullinVertex.dist xs 0 (tlM[xs] (lensDart xs A B t (k + 1 - t) s)) = some (t + s) ∧
      MullinVertex.dist xs 0 (hdM[xs] (lensDart xs A B t (k + 1 - t) s)) = some (t + s + 1)) ∧
    (k + 1 - t ≤ s → alP[xs] (lensDart xs A B t (k + 1 - t) s) ∈ geoArr xs ∧
      MullinVertex.dist xs 0 (tlM[xs] (lensDart xs A B t (k + 1 - t) s)) =
        some (t + 2 * (k + 1 - t) - s) ∧
      MullinVertex.dist xs 0 (hdM[xs] (lensDart xs A B t (k + 1 - t) s)) =
        some (t + 2 * (k + 1 - t) - s - 1)) := by
  constructor
  · intro h1
    rw [lensDart_lt h1]
    have := hA.layer hlen (t + s) (by omega)
    exact ⟨hA.1 _ (by omega), this.1, this.2⟩
  · intro h1
    rw [lensDart_ge h1]
    have hj : t + (2 * (k + 1 - t) - 1 - s) < k + 1 := by omega
    have hl := hB.layer hlen _ hj
    have hBd : B (t + (2 * (k + 1 - t) - 1 - s)) ∈ mdA[xs] := geoArr_mem_mdarts (hB.1 _ hj)
    have e1 : tlM[xs] (alP[xs] (B (t + (2 * (k + 1 - t) - 1 - s)))) =
        hdM[xs] (B (t + (2 * (k + 1 - t) - 1 - s))) := rfl
    have e2 : hdM[xs] (alP[xs] (B (t + (2 * (k + 1 - t) - 1 - s)))) =
        tlM[xs] (B (t + (2 * (k + 1 - t) - 1 - s))) := headM_alp_ofWalk xs hxs hBd
    rw [alp_alp_ofWalk xs hxs hBd]
    refine ⟨hB.1 _ hj, ?_, ?_⟩
    · rw [e1, hl.2]; congr 1; omega
    · rw [e2, hl.1]; congr 1; omega


/-- the lens darts with `m = k + 1 - t` -/
abbrev lensC (xs : List Step) (A B : ℕ → MDart) (t k : ℕ) : ℕ → MDart :=
  lensDart xs A B t (k + 1 - t)

include hxs hlen hA hB htk in
theorem lens_headtail {s : ℕ} (hs : s + 1 < 2 * (k + 1 - t)) :
    hdM[xs] (lensC xs A B t k s) = tlM[xs] (lensC xs A B t k (s + 1)) := by
  have hl1 := lens_layers hxs hlen hA hB htk (s := s) (by omega)
  by_cases h1 : s + 1 < k + 1 - t
  · have h0 : s < k + 1 - t := by omega
    unfold lensC; rw [lensDart_lt h0, lensDart_lt h1]
    have := hA.2.2.1 (t + s) (by omega)
    rw [show t + (s + 1) = t + s + 1 by omega]
    exact this.symm
  · by_cases h2 : s + 1 = k + 1 - t
    · have h0 : s < k + 1 - t := by omega
      have h3 : k + 1 - t ≤ s + 1 := by omega
      unfold lensC; rw [lensDart_lt h0, lensDart_ge h3]
      have e1 := hA.2.2.2 (by omega)
      have e2 := hB.2.2.2 (by omega)
      have hBd : B (t + (2 * (k + 1 - t) - 1 - (s + 1))) ∈ mdA[xs] :=
        lens_A_mem (xs := xs) hB (by omega)
      rw [show t + s = k by omega, show t + (2 * (k + 1 - t) - 1 - (s + 1)) = k by omega]
      show hdM[xs] (A k) = hdM[xs] (B k)
      simp only [Nat.add_sub_cancel] at e1 e2
      rw [e1, e2]
    · have h0 : k + 1 - t ≤ s := by omega
      have h3 : k + 1 - t ≤ s + 1 := by omega
      unfold lensC; rw [lensDart_ge h0, lensDart_ge h3]
      have hj : t + (2 * (k + 1 - t) - 1 - s) < k + 1 := by omega
      have hBd : B (t + (2 * (k + 1 - t) - 1 - s)) ∈ mdA[xs] := lens_A_mem (xs := xs) hB (by omega)
      rw [headM_alp_ofWalk xs hxs hBd]
      show tlM[xs] (B (t + (2 * (k + 1 - t) - 1 - s))) = hdM[xs] (B (t + (2 * (k + 1 - t) - 1 - (s + 1))))
      have := hB.2.2.1 (t + (2 * (k + 1 - t) - 1 - (s + 1))) (by omega)
      rw [show t + (2 * (k + 1 - t) - 1 - (s + 1)) + 1 = t + (2 * (k + 1 - t) - 1 - s) by omega] at this
      exact this

include hxs hlen hA hB htk hteq in
theorem lens_close :
    hdM[xs] (lensC xs A B t k (2 * (k + 1 - t) - 1)) = tlM[xs] (lensC xs A B t k 0) := by
  have h3 : k + 1 - t ≤ 2 * (k + 1 - t) - 1 := by omega
  have h0 : 0 < k + 1 - t := by omega
  unfold lensC; rw [lensDart_ge h3, lensDart_lt h0]
  have hBd : B (t + (2 * (k + 1 - t) - 1 - (2 * (k + 1 - t) - 1))) ∈ mdA[xs] :=
    lens_A_mem (xs := xs) hB (by omega)
  rw [headM_alp_ofWalk xs hxs hBd]
  simp only [Nat.sub_self, Nat.add_zero]
  exact hteq.symm


include hxs hlen hA hB htk in
theorem lens_mem {s : ℕ} (hs : s < 2 * (k + 1 - t)) : lensC xs A B t k s ∈ mdA[xs] := by
  by_cases h1 : s < k + 1 - t
  · unfold lensC; rw [lensDart_lt h1]; exact lens_A_mem (xs := xs) hA (by omega)
  · have h3 : k + 1 - t ≤ s := by omega
    unfold lensC; rw [lensDart_ge h3]
    exact alp_mem_ofWalk xs hxs (lens_A_mem (xs := xs) hB (by omega))

include hxs hlen hA hB htk hmax in
theorem lens_tail_inj_aux {s s' : ℕ} (hs : s < k + 1 - t) (hs' : k + 1 - t ≤ s')
    (hs'2 : s' < 2 * (k + 1 - t))
    (h : tlM[xs] (lensC xs A B t k s) = tlM[xs] (lensC xs A B t k s')) : False := by
  have l1 := (lens_layers hxs hlen hA hB htk (s := s) (by omega)).1 hs
  have l2 := (lens_layers hxs hlen hA hB htk (s := s') hs'2).2 hs'
  rw [h, l2.2.1] at l1
  have e := Option.some.inj l1.2.1
  have hBd : B (t + (2 * (k + 1 - t) - 1 - s')) ∈ mdA[xs] := lens_A_mem (xs := xs) hB (by omega)
  have key : tlM[xs] (A (t + s)) = tlM[xs] (B (t + s)) := by
    have h' := h
    unfold lensC at h'
    rw [lensDart_lt hs, lensDart_ge hs'] at h'
    rw [h']
    show hdM[xs] (B (t + (2 * (k + 1 - t) - 1 - s'))) = _
    have := hB.2.2.1 (t + (2 * (k + 1 - t) - 1 - s')) (by omega)
    rw [show t + (2 * (k + 1 - t) - 1 - s') + 1 = t + s by omega] at this
    exact this.symm
  have hs0 : 0 < s := by omega
  exact hmax (t + s) (by omega) (by omega) key

include hxs hlen hA hB htk hmax in
theorem lens_tail_inj {s s' : ℕ} (hs : s < 2 * (k + 1 - t)) (hs' : s' < 2 * (k + 1 - t))
    (h : tlM[xs] (lensC xs A B t k s) = tlM[xs] (lensC xs A B t k s')) : s = s' := by
  have l1 := lens_layers hxs hlen hA hB htk hs
  have l2 := lens_layers hxs hlen hA hB htk hs'
  by_cases c1 : s < k + 1 - t
  · by_cases c2 : s' < k + 1 - t
    · have a1 := (l1.1 c1).2.1
      have a2 := (l2.1 c2).2.1
      rw [h, a2] at a1
      have := Option.some.inj a1
      omega
    · exact (lens_tail_inj_aux hxs hlen hA hB htk hmax c1 (by omega) hs' h).elim
  · by_cases c2 : s' < k + 1 - t
    · exact (lens_tail_inj_aux hxs hlen hA hB htk hmax c2 (by omega) hs h.symm).elim
    · have a1 := (l1.2 (by omega)).2.1
      have a2 := (l2.2 (by omega)).2.1
      rw [h, a2] at a1
      have := Option.some.inj a1
      omega


include hxs hlen hA hB htk hteq hmax hne in
theorem lens_noalp {s s' : ℕ} (hs : s < 2 * (k + 1 - t)) (hs' : s' < 2 * (k + 1 - t)) :
    alP[xs] (lensC xs A B t k s) ≠ lensC xs A B t k s' := by
  intro e
  have hcs := lens_mem hxs hlen hA hB htk hs
  have e1 : tlM[xs] (lensC xs A B t k s') = hdM[xs] (lensC xs A B t k s) := by rw [← e]; rfl
  have e2 : hdM[xs] (lensC xs A B t k s') = tlM[xs] (lensC xs A B t k s) := by
    rw [← e]; exact headM_alp_ofWalk xs hxs hcs
  have e1d := congrArg (MullinVertex.dist xs 0) e1
  have e2d := congrArg (MullinVertex.dist xs 0) e2
  have l1 := lens_layers hxs hlen hA hB htk hs
  have l2 := lens_layers hxs hlen hA hB htk hs'
  by_cases c1 : s < k + 1 - t
  · obtain ⟨-, a1, a2⟩ := l1.1 c1
    by_cases c2 : s' < k + 1 - t
    · obtain ⟨-, b1, b2⟩ := l2.1 c2
      rw [b1, a2] at e1d
      rw [b2, a1] at e2d
      have := Option.some.inj e1d
      have := Option.some.inj e2d
      omega
    · obtain ⟨-, b1, b2⟩ := l2.2 (by omega)
      rw [b1, a2] at e1d
      have h1 := Option.some.inj e1d
      have hj : t + (2 * (k + 1 - t) - 1 - s') = t + s := by omega
      have hs'' : k + 1 - t ≤ s' := by omega
      unfold lensC at e
      rw [lensDart_lt c1, lensDart_ge hs'', hj] at e
      have hAd : A (t + s) ∈ mdA[xs] := lens_A_mem (xs := xs) hA (by omega)
      have hBd : B (t + s) ∈ mdA[xs] := lens_A_mem (xs := xs) hB (by omega)
      have e3 : A (t + s) = B (t + s) := by
        have := congrArg alP[xs] e
        rw [alp_alp_ofWalk xs hxs hAd, alp_alp_ofWalk xs hxs hBd] at this
        exact this
      exact lens_A_ne_B hA hB hmax hne (by omega) (by omega) e3
  · have c1' : k + 1 - t ≤ s := by omega
    obtain ⟨-, a1, a2⟩ := l1.2 c1'
    by_cases c2 : s' < k + 1 - t
    · obtain ⟨-, b1, b2⟩ := l2.1 c2
      rw [b1, a2] at e1d
      have h1 := Option.some.inj e1d
      have hj : t + (2 * (k + 1 - t) - 1 - s) = t + s' := by omega
      unfold lensC at e
      rw [lensDart_lt c2, lensDart_ge c1', hj] at e
      have hAd : A (t + s') ∈ mdA[xs] := lens_A_mem (xs := xs) hA (by omega)
      have hBd : B (t + s') ∈ mdA[xs] := lens_A_mem (xs := xs) hB (by omega)
      have e3 : A (t + s') = B (t + s') := by
        rw [alp_alp_ofWalk xs hxs hBd] at e
        exact e.symm
      exact lens_A_ne_B hA hB hmax hne (by omega) (by omega) e3
    · obtain ⟨-, b1, b2⟩ := l2.2 (by omega)
      rw [b1, a2] at e1d
      rw [b2, a1] at e2d
      have := Option.some.inj e1d
      have := Option.some.inj e2d
      omega


theorem vt_eq_iff_tailM_ofWalk (hxs : xs ≠ []) {x y : MDart} (hx : x ∈ mdA[xs]) (hy : y ∈ mdA[xs]) :
    vt (ofWalk_isMullin xs hxs) x = vt (ofWalk_isMullin xs hxs) y ↔ tlM[xs] x = tlM[xs] y := by
  rw [← sameVtx_iff_vt (ofWalk_isMullin xs hxs) hx hy]
  exact sameVtx_iff_tailM hxs hx hy

include hxs hlen hA hB htk hteq hmax hne in
/-- **The lens cycle of two geodesic walks.** -/
theorem lens_cycle :
    ∃ C : List MDart, IsSimpleCycle (ofWalk_isMullin xs hxs) C ∧ A k ∈ C ∧ alP[xs] (B k) ∈ C ∧
      (∀ x ∈ C, x ∈ geoD xs) ∧
      (∀ x ∈ C, (∃ p, p ≤ k + 1 ∧ MullinVertex.dist xs 0 (tlM[xs] x) = some p) ∧
        (∃ q, q ≤ k + 1 ∧ MullinVertex.dist xs 0 (hdM[xs] x) = some q)) ∧
      (∀ x ∈ mdA[xs], tlM[xs] x = v → (x ∈ C ∨ alP[xs] x ∈ C) →
        x = alP[xs] (A k) ∨ x = alP[xs] (B k)) := by
  have hM := ofWalk_isMullin xs hxs
  have hm : 0 < k + 1 - t := by omega
  have hvl : MullinVertex.dist xs 0 v = some (k + 1) := by
    have := (hA.layer hlen k (by omega)).2
    rwa [show hdM[xs] (A k) = v from by simpa using hA.2.2.2 (by omega)] at this
  have hmemC : ∀ s, s < 2 * (k + 1 - t) → lensC xs A B t k s ∈ mdA[xs] :=
    fun s hs => lens_mem hxs hlen hA hB htk hs
  have hAk : A k = lensC xs A B t k (k - t) := by
    unfold lensC; rw [lensDart_lt (by omega)]; congr 1; omega
  have hBk : alP[xs] (B k) = lensC xs A B t k (k + 1 - t) := by
    unfold lensC; rw [lensDart_ge (by omega)]; congr 2; omega
  refine ⟨(List.range (2 * (k + 1 - t))).map (lensC xs A B t k), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Lens.isSimpleCycle_of_chain hM ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [ne_eq, List.map_eq_nil_iff, List.range_eq_nil]; omega
    · intro x hx
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      have hs' := List.mem_range.1 hs
      refine ⟨hmemC s hs', ?_⟩
      show alP[xs] (lensC xs A B t k s) ≠ lensC xs A B t k s
      by_cases c1 : s < k + 1 - t
      · unfold lensC; rw [lensDart_lt c1]
        exact alp_ne_of_mem_geoArr xs hxs (hA.1 _ (by omega))
      · have c1' : k + 1 - t ≤ s := by omega
        unfold lensC; rw [lensDart_ge c1']
        have hBd : B (t + (2 * (k + 1 - t) - 1 - s)) ∈ mdA[xs] := lens_A_mem (xs := xs) hB (by omega)
        rw [alp_alp_ofWalk xs hxs hBd]
        exact (alp_ne_of_mem_geoArr xs hxs (hB.1 _ (by omega))).symm
    · refine Lens.isChain_range_map _ _ (fun s hs => ?_)
      exact (vt_eq_iff_tailM_ofWalk hxs (alp_mem_ofWalk xs hxs (hmemC s (by omega)))
        (hmemC (s + 1) hs)).2 (lens_headtail hxs hlen hA hB htk hs)
    · intro x hx y hy
      rw [Lens.range_map_getLast? _ (by omega)] at hx
      rw [Lens.range_map_head? _ (by omega)] at hy
      obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hy
      exact (vt_eq_iff_tailM_ofWalk hxs
        (alp_mem_ofWalk xs hxs (hmemC (2 * (k + 1 - t) - 1) (by omega))) (hmemC 0 (by omega))).2
        (lens_close hxs hlen hA hB htk hteq)
    · rw [List.map_map]
      refine List.Nodup.map_on (fun s hs s' hs' h => ?_) List.nodup_range
      have hs2 := List.mem_range.1 hs
      have hs2' := List.mem_range.1 hs'
      exact lens_tail_inj hxs hlen hA hB htk hmax hs2 hs2'
        ((vt_eq_iff_tailM_ofWalk hxs (hmemC s hs2) (hmemC s' hs2')).1 h)
    · intro x hx hx'
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      obtain ⟨s', hs', he⟩ := List.mem_map.1 hx'
      exact lens_noalp hxs hlen hA hB htk hteq hmax hne (List.mem_range.1 hs) (List.mem_range.1 hs') he.symm
  · exact List.mem_map.2 ⟨k - t, List.mem_range.2 (by omega), hAk.symm⟩
  · exact List.mem_map.2 ⟨k + 1 - t, List.mem_range.2 (by omega), hBk.symm⟩
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    have hs' := List.mem_range.1 hs
    have l := lens_layers hxs hlen hA hB htk hs'
    by_cases c1 : s < k + 1 - t
    · exact List.mem_append_left _ (l.1 c1).1
    · refine List.mem_append_right _ (List.mem_map.2 ⟨_, (l.2 (by omega)).1, ?_⟩)
      exact alp_alp_ofWalk xs hxs (hmemC s hs')
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    have hs' := List.mem_range.1 hs
    have l := lens_layers hxs hlen hA hB htk hs'
    by_cases c1 : s < k + 1 - t
    · obtain ⟨-, a1, a2⟩ := l.1 c1
      exact ⟨⟨_, by omega, a1⟩, ⟨_, by omega, a2⟩⟩
    · obtain ⟨-, a1, a2⟩ := l.2 (by omega)
      exact ⟨⟨_, by omega, a1⟩, ⟨_, by omega, a2⟩⟩
  · intro x hx htx hxC
    have hlx := hvl
    rcases hxC with hxC | hxC
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hxC
      have hs' := List.mem_range.1 hs
      have l := lens_layers hxs hlen hA hB htk hs'
      by_cases c1 : s < k + 1 - t
      · obtain ⟨-, a1, -⟩ := l.1 c1
        rw [htx, hvl] at a1
        have := Option.some.inj a1
        omega
      · obtain ⟨-, a1, -⟩ := l.2 (by omega)
        rw [htx, hvl] at a1
        have := Option.some.inj a1
        have hsm : s = k + 1 - t := by omega
        right
        rw [hsm]
        exact hBk.symm
    · obtain ⟨s, hs, he⟩ := List.mem_map.1 hxC
      have hs' := List.mem_range.1 hs
      have l := lens_layers hxs hlen hA hB htk hs'
      have hhv : hdM[xs] (lensC xs A B t k s) = v := by
        rw [he, headM_alp_ofWalk xs hxs hx, htx]
      by_cases c1 : s < k + 1 - t
      · obtain ⟨-, -, a2⟩ := l.1 c1
        rw [hhv, hvl] at a2
        have := Option.some.inj a2
        have hsm : s = k - t := by omega
        left
        have h3 : alP[xs] x = A k := by rw [← he, hsm]; exact hAk.symm
        have := congrArg alP[xs] h3
        rwa [alp_alp_ofWalk xs hxs hx] at this
      · obtain ⟨-, -, a2⟩ := l.2 (by omega)
        rw [hhv, hvl] at a2
        have := Option.some.inj a2
        omega

end LensFacts

end LensCycle

end DirectedUST.Internal
