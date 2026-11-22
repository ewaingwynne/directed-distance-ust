module

public import DirectedUST.Infrastructure.Mullin.Geodesic.Classes
public import DirectedUST.Infrastructure.Mullin.Orientation.IncreasingPath
public import DirectedUST.Infrastructure.Mullin.Orientation.Interface
public import DirectedUST.Infrastructure.Mullin.Infinite.CutPaths
public import DirectedUST.Infrastructure.Mullin.Procedure.IsMullin
public import DirectedUST.Frozen.MullinMap.MullinVertex_dist
public import DirectedUST.Frozen.Geodesic.GeodesicArrows

/-!
# The frozen distance `MullinVertex.dist` as a list-level shortest walk (packet LG6)

`LWalk E tl hd a b Q` is a list `Q` of arrows (darts satisfying `E`) chained through a tail label
`tl` and a head label `hd`: the head of one is the tail of the next.  The frozen quiver
`instQuiverMullinVertex xs` has arrows the darts of `orientation xs` with labels `tailM`, `headM`.

* `owalk_of_path`, `exists_path_of_owalk`: lists of darts versus `Quiver.Path`
  (lengths preserved).
* `dist_eq_some_iff`: `MullinVertex.dist xs a b = some k` iff `a, b` are vertex ids and `k` is the
  length of a shortest list walk of oriented darts from `a` to `b`; `dist_eq_none_iff`.
* `mem_geodesicArrows_iff`, `geodesicArrows_head_dist`, `geodesicArrows_alp_disjoint`: the arrows of
  `geodesicArrows (MullinVertex.dist xs) xs x y` are the oriented darts on some shortest walk
  `x → y`; they raise the layer `d(x, ·)` by exactly one, so no geodesic arrow has its reverse
  geodesic.
* `layer_head_le`, `exists_pred`: the layer function `d(0, ·)`.
* `isGeo12_iff_lwalk`: generic list-level form of `IsGeo12`, given a vertex labelling of an
  intrinsic Mullin data (`SameVtx ↔ equal labels`); the labelling hypothesis for the frozen maps is
  the vertex correspondence of later packets.
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin

section Walk

variable {D : Type}

/-- a chain of arrows `Q` from label `a` to label `b`: the head label of one arrow is the tail
label of the next -/
def LWalk (E : D → Prop) (tl hd : D → ℕ) : ℕ → ℕ → List D → Prop
  | a, b, [] => a = b
  | a, b, x :: Q => E x ∧ tl x = a ∧ LWalk E tl hd (hd x) b Q

variable {E : D → Prop} {tl hd : D → ℕ}

@[simp] theorem lwalk_nil {a b : ℕ} : LWalk E tl hd a b [] ↔ a = b := Iff.rfl

@[simp] theorem lwalk_cons {a b : ℕ} {x : D} {Q : List D} :
    LWalk E tl hd a b (x :: Q) ↔ E x ∧ tl x = a ∧ LWalk E tl hd (hd x) b Q := Iff.rfl

theorem lwalk_append_iff {c : ℕ} (Q₁ Q₂ : List D) :
    ∀ {a : ℕ}, LWalk E tl hd a c (Q₁ ++ Q₂) ↔ ∃ b, LWalk E tl hd a b Q₁ ∧ LWalk E tl hd b c Q₂ := by
  induction Q₁ with
  | nil => intro a; simp
  | cons x Q ih =>
    intro a
    simp only [List.cons_append, lwalk_cons, ih]
    constructor
    · rintro ⟨h1, h2, b, h3, h4⟩; exact ⟨b, ⟨h1, h2, h3⟩, h4⟩
    · rintro ⟨b, ⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, b, h3, h4⟩

theorem LWalk.append {a b c : ℕ} {Q₁ Q₂ : List D} (h₁ : LWalk E tl hd a b Q₁)
    (h₂ : LWalk E tl hd b c Q₂) : LWalk E tl hd a c (Q₁ ++ Q₂) :=
  (lwalk_append_iff Q₁ Q₂).2 ⟨b, h₁, h₂⟩

theorem lwalk_single {a b : ℕ} {x : D} : LWalk E tl hd a b [x] ↔ E x ∧ tl x = a ∧ hd x = b := by
  simp [eq_comm]

end Walk


/-! ### Arrows of the frozen quiver -/

section Frozen

variable (xs : List Step)

/-- chains of oriented darts, labelled by tail and head vertex ids -/
abbrev OWalk (a b : ℕ) (Q : List MDart) : Prop :=
  LWalk (· ∈ orientation xs) (MullinTriangulation.ofWalk xs).tailM
    (MullinTriangulation.ofWalk xs).headM a b Q

theorem isVert_tailM_of_mem_mdarts {x : MDart} (hx : x ∈ (MullinTriangulation.ofWalk xs).mdarts) :
    IsVert xs ((MullinTriangulation.ofWalk xs).tailM x) := by
  have hs := ofWalk_wf xs
  rcases x with d | j
  · obtain ⟨hd, hry⟩ := mem_mdarts_inl.1 hx
    exact (isVert_dtail_dhead_of_ry xs hd hry).1
  · obtain ⟨t, ht, hb, -⟩ := mem_mdarts_inr.1 hx
    have := isVertT_redV hs ht
    have e : (MullinTriangulation.ofWalk xs).tri j = t := by
      rw [← hb]; exact (hs.tri_birth_mem ht).2.2
    change IsVertT (MullinTriangulation.ofWalk xs)
      ((MullinTriangulation.ofWalk xs).redV ((MullinTriangulation.ofWalk xs).tri j))
    rw [e]; exact this

theorem isVert_of_mem_orientation {x : MDart} (hx : x ∈ orientation xs) :
    IsVert xs ((MullinTriangulation.ofWalk xs).tailM x) ∧
      IsVert xs ((MullinTriangulation.ofWalk xs).headM x) := by
  have hxs : xs ≠ [] := by
    rintro rfl
    rw [orientation_nil] at hx
    exact absurd hx (List.not_mem_nil)
  have hM := ofWalk_isMullin xs hxs
  have hdom : x ∈ (MullinTriangulation.ofWalk xs).mdarts := mem_dom_of_mem_orient hx
  refine ⟨isVert_tailM_of_mem_mdarts xs hdom, ?_⟩
  exact isVert_tailM_of_mem_mdarts xs (hM.alp_mem hdom)


/-! ### Lists of darts versus `Quiver.Path` -/

theorem owalk_of_path {a b : MullinVertex xs} (p : Quiver.Path a b) :
    OWalk xs a.val b.val (pathDarts p) := by
  induction p with
  | nil => rw [pathDarts_nil]; rfl
  | @cons b' c p e ih =>
    rw [pathDarts_cons]
    refine LWalk.append ih ?_
    rw [lwalk_single]
    exact ⟨e.2.1, e.2.2.1, e.2.2.2⟩

theorem exists_path_of_owalk : ∀ (Q : List MDart) (a b : MullinVertex xs),
    OWalk xs a.val b.val Q → ∃ p : Quiver.Path a b, p.length = Q.length := by
  intro Q
  induction Q with
  | nil =>
    intro a b h
    have : a = b := MullinVertex.eq_of_val h
    subst this
    exact ⟨Quiver.Path.nil, rfl⟩
  | cons x Q ih =>
    intro a b h
    obtain ⟨hx, ht, hw⟩ := (lwalk_cons).1 h
    let c : MullinVertex xs := ⟨(MullinTriangulation.ofWalk xs).headM x,
      (isVert_of_mem_orientation xs hx).2⟩
    obtain ⟨p, hp⟩ := ih c b hw
    let e : a ⟶ c := ⟨x, hx, ht, rfl⟩
    refine ⟨(Quiver.Hom.toPath e).comp p, ?_⟩
    simp [hp, Quiver.Path.length_comp, Quiver.Path.length_toPath]
    omega

theorem sdp_eq_coe_iff (a b : MullinVertex xs) (k : ℕ) :
    DirectedDistances.sdp a b = (k : ℕ∞) ↔
      ∃ Q, OWalk xs a.val b.val Q ∧ Q.length = k ∧ ∀ Q', OWalk xs a.val b.val Q' → k ≤ Q'.length := by
  constructor
  · intro h
    have hr : Quiver.Reachable a b := by
      by_contra hn
      have := DirectedDistances.sdp_eq_top_iff_not_reachable.2 hn
      rw [h] at this
      exact ENat.natCast_ne_top _ this
    obtain ⟨p, hp⟩ := DirectedDistances.exists_length_eq_sdp hr
    rw [h] at hp
    have hpk : p.length = k := by exact_mod_cast hp
    refine ⟨pathDarts p, owalk_of_path xs p, by rw [pathDarts_length, hpk], ?_⟩
    intro Q' hQ'
    obtain ⟨q, hq⟩ := exists_path_of_owalk xs Q' a b hQ'
    have := DirectedDistances.sdp_le_length q
    rw [h, hq] at this
    exact_mod_cast this
  · rintro ⟨Q, hQ, hk, hmin⟩
    obtain ⟨p, hp⟩ := exists_path_of_owalk xs Q a b hQ
    have h1 : DirectedDistances.sdp a b ≤ (k : ℕ∞) := by
      have := DirectedDistances.sdp_le_length p
      rwa [hp, hk] at this
    have hr : Quiver.Reachable a b := ⟨p⟩
    obtain ⟨q, hq⟩ := DirectedDistances.exists_length_eq_sdp hr
    have h2 : k ≤ q.length := by
      obtain ⟨hh1, hh2⟩ := owalk_of_path xs q, (pathDarts_length q)
      exact hmin _ hh1 |>.trans (by rw [hh2])
    refine le_antisymm h1 ?_
    rw [← hq]
    exact_mod_cast h2

/-- **A0 (distance).**  The frozen `MullinVertex.dist` is the length of a shortest list walk of
oriented darts. -/
theorem dist_eq_some_iff (a b k : ℕ) :
    MullinVertex.dist xs a b = some k ↔ IsVert xs a ∧ IsVert xs b ∧
      ∃ Q, OWalk xs a b Q ∧ Q.length = k ∧ ∀ Q', OWalk xs a b Q' → k ≤ Q'.length := by
  unfold MullinVertex.dist
  by_cases ha : a = 0 ∨ (MullinTriangulation.ofWalk xs).vred[a]? = some true
  · by_cases hb : b = 0 ∨ (MullinTriangulation.ofWalk xs).vred[b]? = some true
    · simp only [ha, hb, dite_true]
      have key := sdp_eq_coe_iff xs ⟨a, ha⟩ ⟨b, hb⟩ k
      constructor
      · intro h
        refine ⟨ha, hb, ?_⟩
        by_cases htop : DirectedDistances.sdp (⟨a, ha⟩ : MullinVertex xs) ⟨b, hb⟩ = ⊤
        · rw [htop] at h; simp at h
        · simp only [htop, ↓reduceIte] at h
          have h' : (DirectedDistances.sdp (⟨a, ha⟩ : MullinVertex xs) ⟨b, hb⟩).toNat = k :=
            Option.some.inj h
          apply key.1
          rw [← h', ENat.natCast_toNat htop]
      · rintro ⟨-, -, hQ⟩
        have := key.2 hQ
        simp only [this]
        simp
    · simp only [hb, dite_false]
      constructor
      · intro h; exact absurd h (by simp)
      · rintro ⟨-, hb', -⟩; exact absurd hb' hb
  · simp only [ha, dite_false]
    constructor
    · intro h; exact absurd h (by simp)
    · rintro ⟨ha', -⟩; exact absurd ha' ha

theorem dist_eq_none_iff (a b : ℕ) :
    MullinVertex.dist xs a b = none ↔ ¬ (IsVert xs a ∧ IsVert xs b ∧ ∃ Q, OWalk xs a b Q) := by
  constructor
  · rintro h ⟨ha, hb, Q, hQ⟩
    -- a shortest walk exists (well-ordering of lengths)
    classical
    have hex : ∃ n, ∃ Q, OWalk xs a b Q ∧ Q.length = n := ⟨_, Q, hQ, rfl⟩
    obtain ⟨Q0, hQ0, hmin⟩ : ∃ Q0, OWalk xs a b Q0 ∧ ∀ Q', OWalk xs a b Q' → Q0.length ≤ Q'.length := by
      obtain ⟨Q0, hQ0, hl⟩ : ∃ Q0, OWalk xs a b Q0 ∧ Q0.length = Nat.find hex := by
        obtain ⟨Q0, h1, h2⟩ := Nat.find_spec hex
        exact ⟨Q0, h1, h2⟩
      exact ⟨Q0, hQ0, fun Q' hQ' => by rw [hl]; exact Nat.find_min' hex ⟨Q', hQ', rfl⟩⟩
    have := (dist_eq_some_iff xs a b Q0.length).2 ⟨ha, hb, Q0, hQ0, rfl, hmin⟩
    rw [h] at this; exact absurd this (by simp)
  · intro h
    by_contra hne
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨ha, hb, Q, hQ, -⟩ := (dist_eq_some_iff xs a b k).1 hk
    exact h ⟨ha, hb, Q, hQ⟩


/-! ### Layers and shortest walks -/

theorem dist_self {a : ℕ} (ha : IsVert xs a) : MullinVertex.dist xs a a = some 0 :=
  (dist_eq_some_iff xs a a 0).2 ⟨ha, ha, [], rfl, rfl, fun _ _ => Nat.zero_le _⟩

/-- a walk between vertex ids bounds the distance from above, and the distance is finite -/
theorem exists_dist_le {a b : ℕ} {Q : List MDart} (ha : IsVert xs a) (hb : IsVert xs b)
    (hQ : OWalk xs a b Q) : ∃ k, MullinVertex.dist xs a b = some k ∧ k ≤ Q.length := by
  cases hd : MullinVertex.dist xs a b with
  | none => exact absurd hd (fun h => (dist_eq_none_iff xs a b).1 h ⟨ha, hb, Q, hQ⟩)
  | some k =>
    obtain ⟨-, -, Q0, hQ0, hk, hmin⟩ := (dist_eq_some_iff xs a b k).1 hd
    exact ⟨k, rfl, hmin Q hQ⟩

/-- triangle inequality for `dist` through an intermediate finite distance -/
theorem dist_triangle_le {a b c p q : ℕ} (hab : MullinVertex.dist xs a b = some p)
    (hbc : MullinVertex.dist xs b c = some q) :
    ∃ r, MullinVertex.dist xs a c = some r ∧ r ≤ p + q := by
  obtain ⟨ha, hb, Q1, hQ1, hl1, -⟩ := (dist_eq_some_iff xs a b p).1 hab
  obtain ⟨-, hc, Q2, hQ2, hl2, -⟩ := (dist_eq_some_iff xs b c q).1 hbc
  obtain ⟨r, hr, hle⟩ := exists_dist_le xs ha hc (hQ1.append hQ2)
  exact ⟨r, hr, by simpa [hl1, hl2] using hle⟩

/-- **Layer step.**  Following an oriented dart raises the layer `d(u, ·)` by at most one. -/
theorem layer_head_le {u p : ℕ} {x : MDart} (hx : x ∈ orientation xs)
    (hp : MullinVertex.dist xs u ((MullinTriangulation.ofWalk xs).tailM x) = some p) :
    ∃ q, MullinVertex.dist xs u ((MullinTriangulation.ofWalk xs).headM x) = some q ∧ q ≤ p + 1 := by
  obtain ⟨hu, ht, Q, hQ, hl, -⟩ := (dist_eq_some_iff xs _ _ p).1 hp
  have hone : OWalk xs ((MullinTriangulation.ofWalk xs).tailM x)
      ((MullinTriangulation.ofWalk xs).headM x) [x] := lwalk_single.2 ⟨hx, rfl, rfl⟩
  obtain ⟨q, hq, hle⟩ := exists_dist_le xs hu (isVert_of_mem_orientation xs hx).2 (hQ.append hone)
  exact ⟨q, hq, by simpa [hl] using hle⟩

/-- **Predecessor.**  A vertex at layer `k + 1` is the head of an oriented dart whose tail is at
layer `k`. -/
theorem exists_pred {u v k : ℕ} (hv : MullinVertex.dist xs u v = some (k + 1)) :
    ∃ x ∈ orientation xs, (MullinTriangulation.ofWalk xs).headM x = v ∧
      MullinVertex.dist xs u ((MullinTriangulation.ofWalk xs).tailM x) = some k := by
  obtain ⟨hu, hvv, Q, hQ, hl, hmin⟩ := (dist_eq_some_iff xs u v (k + 1)).1 hv
  obtain ⟨Q', x, rfl⟩ : ∃ Q' x, Q = Q' ++ [x] := by
    rcases List.eq_nil_or_concat Q with h | ⟨Q', x, h⟩
    · subst h; simp at hl
    · exact ⟨Q', x, by rw [h, List.concat_eq_append]⟩
  obtain ⟨b, hb1, hb2⟩ := (lwalk_append_iff Q' [x]).1 hQ
  obtain ⟨hx, hbt, hhv⟩ := lwalk_single.1 hb2
  have hlen : Q'.length = k := by simpa using hl
  refine ⟨x, hx, hhv, ?_⟩
  have hbv : IsVert xs b := by rw [← hbt]; exact (isVert_of_mem_orientation xs hx).1
  obtain ⟨j, hj, hjle⟩ := exists_dist_le xs hu hbv hb1
  obtain ⟨-, -, Q1, hQ1, hl1, -⟩ := (dist_eq_some_iff xs u b j).1 hj
  have hQ1' : OWalk xs u v (Q1 ++ [x]) := hQ1.append hb2
  have := hmin _ hQ1'
  simp only [List.length_append, List.length_singleton, hl1] at this
  rw [← hbt] at hj
  have : j = k := by omega
  rw [this] at hj; exact hj


/-! ### Geodesic arrows -/

theorem mem_geodesicArrows_iff {x y : ℕ} {a : MDart} :
    a ∈ geodesicArrows (MullinVertex.dist xs) xs x y ↔ a ∈ orientation xs ∧
      ∃ p q c, MullinVertex.dist xs x ((MullinTriangulation.ofWalk xs).tailM a) = some p ∧
        MullinVertex.dist xs ((MullinTriangulation.ofWalk xs).headM a) y = some q ∧
        MullinVertex.dist xs x y = some c ∧ p + 1 + q = c := by
  unfold geodesicArrows
  rw [List.mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    cases h1 : MullinVertex.dist xs x ((MullinTriangulation.ofWalk xs).tailM a) with
    | none => rw [h1] at h; simp at h
    | some p =>
      cases h2 : MullinVertex.dist xs ((MullinTriangulation.ofWalk xs).headM a) y with
      | none => rw [h1, h2] at h; simp at h
      | some q =>
        cases h3 : MullinVertex.dist xs x y with
        | none => rw [h1, h2, h3] at h; simp at h
        | some c =>
          rw [h1, h2, h3] at h
          exact ⟨p, q, c, rfl, rfl, rfl, by simpa using h⟩
  · rintro ⟨p, q, c, h1, h2, h3, h4⟩
    rw [h1, h2, h3]
    simpa using h4

/-- the layer of the head of a geodesic arrow -/
theorem geodesicArrows_head_dist {x y p : ℕ} {a : MDart}
    (ha : a ∈ geodesicArrows (MullinVertex.dist xs) xs x y)
    (hp : MullinVertex.dist xs x ((MullinTriangulation.ofWalk xs).tailM a) = some p) :
    MullinVertex.dist xs x ((MullinTriangulation.ofWalk xs).headM a) = some (p + 1) := by
  obtain ⟨hao, p', q, c, h1, h2, h3, h4⟩ := (mem_geodesicArrows_iff xs).1 ha
  rw [hp] at h1
  cases h1
  obtain ⟨q', hq', hle⟩ := layer_head_le xs hao hp
  obtain ⟨r, hr, hle2⟩ := dist_triangle_le xs hq' h2
  rw [h3] at hr
  cases hr
  have : q' = p + 1 := by omega
  rw [hq', this]

/-- **A0'.**  The geodesic arrows from `x` to `y` are the oriented darts lying on a shortest list
walk `x → y` (for vertex ids `x, y`). -/
theorem mem_geodesicArrows_iff_geodesic {x y : ℕ} (hx : IsVert xs x) (hy : IsVert xs y)
    {a : MDart} :
    a ∈ geodesicArrows (MullinVertex.dist xs) xs x y ↔ a ∈ orientation xs ∧
      ∃ Q₁ Q₂, OWalk xs x y (Q₁ ++ a :: Q₂) ∧
        ∀ Q', OWalk xs x y Q' → (Q₁ ++ a :: Q₂).length ≤ Q'.length := by
  rw [mem_geodesicArrows_iff]
  refine and_congr_right fun hao => ?_
  constructor
  · rintro ⟨p, q, c, h1, h2, h3, h4⟩
    obtain ⟨-, -, Q₁, hQ₁, hl₁, -⟩ := (dist_eq_some_iff xs _ _ p).1 h1
    obtain ⟨-, -, Q₂, hQ₂, hl₂, -⟩ := (dist_eq_some_iff xs _ _ q).1 h2
    obtain ⟨-, -, Q, hQ, hl, hmin⟩ := (dist_eq_some_iff xs _ _ c).1 h3
    have hone : OWalk xs ((MullinTriangulation.ofWalk xs).tailM a)
        ((MullinTriangulation.ofWalk xs).headM a) [a] := lwalk_single.2 ⟨hao, rfl, rfl⟩
    refine ⟨Q₁, Q₂, ?_, fun Q' hQ' => ?_⟩
    · have := (hQ₁.append hone).append hQ₂
      simpa using this
    · have := hmin Q' hQ'
      simp only [List.length_append, List.length_cons]
      omega
  · rintro ⟨Q₁, Q₂, hQ, hmin⟩
    have hsplit : OWalk xs x y ((Q₁ ++ [a]) ++ Q₂) := by simpa using hQ
    obtain ⟨b, hb1, hb2⟩ := (lwalk_append_iff _ _).1 hsplit
    obtain ⟨b', hb1', hb2'⟩ := (lwalk_append_iff Q₁ [a]).1 hb1
    obtain ⟨hao', hbt, hbh⟩ := lwalk_single.1 hb2'
    have hat := isVert_of_mem_orientation xs hao
    subst hbh
    subst hbt
    have hlen : (Q₁ ++ a :: Q₂).length = Q₁.length + 1 + Q₂.length := by simp; omega
    have hdxy : MullinVertex.dist xs x y = some (Q₁ ++ a :: Q₂).length :=
      (dist_eq_some_iff xs x y _).2 ⟨hx, hy, _, hQ, rfl, hmin⟩
    -- minimality of the two parts
    obtain ⟨p, hp, hple⟩ := exists_dist_le xs hx hat.1 hb1'
    obtain ⟨q, hq, hqle⟩ := exists_dist_le xs hat.2 hy hb2
    refine ⟨p, q, _, hp, hq, hdxy, ?_⟩
    obtain ⟨-, -, P₁, hP₁, hlP₁, -⟩ := (dist_eq_some_iff xs _ _ p).1 hp
    obtain ⟨-, -, P₂, hP₂, hlP₂, -⟩ := (dist_eq_some_iff xs _ _ q).1 hq
    have hone : OWalk xs ((MullinTriangulation.ofWalk xs).tailM a)
        ((MullinTriangulation.ofWalk xs).headM a) [a] := lwalk_single.2 ⟨hao, rfl, rfl⟩
    have := hmin _ ((hP₁.append hone).append hP₂)
    simp only [List.length_append, List.length_singleton, hlP₁, hlP₂, hlen] at this
    omega

/-- no geodesic arrow is the reverse of a geodesic arrow -/
theorem geodesicArrows_alp_not_mem {x y : ℕ} {a : MDart}
    (ha : a ∈ geodesicArrows (MullinVertex.dist xs) xs x y) :
    (MullinTriangulation.ofWalk xs).alp a ∉ geodesicArrows (MullinVertex.dist xs) xs x y := by
  intro hb
  have hao := ((mem_geodesicArrows_iff xs).1 ha).1
  have hxs : xs ≠ [] := by
    rintro rfl
    rw [orientation_nil] at hao
    exact absurd hao (List.not_mem_nil)
  have hM := ofWalk_isMullin xs hxs
  have hdom : a ∈ (MullinTriangulation.ofWalk xs).mdarts := mem_dom_of_mem_orient hao
  have haa : (MullinTriangulation.ofWalk xs).alp ((MullinTriangulation.ofWalk xs).alp a) = a :=
    hM.alp_alp hdom
  obtain ⟨-, p, q, c, h1, h2, h3, h4⟩ := (mem_geodesicArrows_iff xs).1 ha
  obtain ⟨hbo, p', q', c', k1, k2, k3, k4⟩ := (mem_geodesicArrows_iff xs).1 hb
  have e1 : (MullinTriangulation.ofWalk xs).tailM ((MullinTriangulation.ofWalk xs).alp a) =
      (MullinTriangulation.ofWalk xs).headM a := rfl
  have e2 : (MullinTriangulation.ofWalk xs).headM ((MullinTriangulation.ofWalk xs).alp a) =
      (MullinTriangulation.ofWalk xs).tailM a := by
    unfold MullinTriangulation.headM; rw [haa]
  rw [e1] at k1
  rw [e2] at k2
  have hh := geodesicArrows_head_dist xs ha h1
  rw [hh] at k1
  cases k1
  have hh' := geodesicArrows_head_dist xs hb (by rw [e1, hh])
  rw [e2, h1] at hh'
  cases hh'

end Frozen

/-! ### `IsGeo12` as a shortest list walk -/

section Generic

variable {D : Type} [DecidableEq D]

omit [DecidableEq D] in
theorem isChain_congr_mem {R S : D → D → Prop} :
    ∀ {l : List D}, (∀ x ∈ l, ∀ y ∈ l, R x y ↔ S x y) → (List.IsChain R l ↔ List.IsChain S l)
  | [], _ => by simp
  | [x], _ => by simp
  | x :: y :: l, h => by
    rw [List.isChain_cons_cons, List.isChain_cons_cons]
    have h1 : R x y ↔ S x y := h x (by simp) y (by simp)
    have h2 := isChain_congr_mem (R := R) (S := S) (l := y :: l)
      (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    rw [h1, h2]

omit [DecidableEq D] in
/-- unfolding of `LWalk` into chain conditions on a list of arrows -/
theorem lwalk_iff_chain {E : D → Prop} {tl hd : D → ℕ} :
    ∀ (Q : List D) (a b : ℕ), LWalk E tl hd a b Q ↔
      (∀ x ∈ Q, E x) ∧ List.IsChain (fun x y => hd x = tl y) Q ∧ (∀ x ∈ Q.head?, tl x = a) ∧
        (∀ y ∈ Q.getLast?, hd y = b) ∧ (Q = [] → a = b)
  | [], a, b => by simp
  | [x], a, b => by simp
  | x :: y :: Q, a, b => by
    rw [lwalk_cons, lwalk_iff_chain (y :: Q) (hd x) b]
    simp only [List.mem_cons, forall_eq_or_imp, List.isChain_cons_cons, List.head?_cons,
      Option.mem_def, Option.some.injEq, forall_eq', List.getLast?_cons_cons, reduceCtorEq,
      false_imp_iff, and_true]
    constructor
    · rintro ⟨hx, rfl, ⟨hy, hQ⟩, hch, hy2, hl⟩
      exact ⟨⟨hx, hy, hQ⟩, ⟨hy2.symm ▸ rfl, hch⟩, rfl, hl⟩
    · rintro ⟨⟨hx, hy, hQ⟩, ⟨h1, hch⟩, h2, hl⟩
      exact ⟨hx, h2, ⟨hy, hQ⟩, hch, h1.symm, hl⟩

variable {m : MData D}

/-- **A0 (generic).**  Given a labelling `τ` of the darts of an intrinsic Mullin data with
`SameVtx ↔ equal labels`, a directed path `x¹ → x²` of `m` is the same as a list walk of oriented
darts between the labels of `c1` and `c2`. -/
theorem isPath12_iff_lwalk (h : m.IsMullin) (τ : D → ℕ)
    (hτ : ∀ x ∈ m.dom, ∀ y ∈ m.dom, SameVtx m x y ↔ τ x = τ y) {Q : List D} :
    IsPath12 m Q ↔
      LWalk (· ∈ m.orient) τ (fun x => τ (m.alp x)) (τ m.c1) (τ m.c2) Q := by
  rw [lwalk_iff_chain]
  have hc1 : m.c1 ∈ m.dom := h.c1_mem
  have hc2 : m.c2 ∈ m.dom := h.c2_mem
  have hQd : ∀ x ∈ Q, x ∈ m.orient → x ∈ m.dom := fun x _ hx => mem_dom_of_mem_orient hx
  unfold IsPath12
  rw [dirPath_iff]
  constructor
  · rintro ⟨⟨hor, hch⟩, hhead, hlast, hnil⟩
    have hdq : ∀ x ∈ Q, x ∈ m.dom := fun x hx => hQd x hx (hor x hx)
    refine ⟨hor, (isChain_congr_mem fun x hx y hy => ?_).1 hch, fun x hx => ?_, fun y hy => ?_,
      fun hQ => ?_⟩
    · exact hτ _ (h.alp_mem (hdq x hx)) y (hdq y hy)
    · exact ((hτ _ hc1 x (hdq x (List.mem_of_mem_head? hx))).1 (hhead x hx)).symm
    · exact (hτ _ (h.alp_mem (hdq y (List.mem_of_mem_getLast? hy))) _ hc2).1 (hlast y hy)
    · exact (hτ _ hc1 _ hc2).1 (hnil hQ)
  · rintro ⟨hor, hch, hhead, hlast, hnil⟩
    have hdq : ∀ x ∈ Q, x ∈ m.dom := fun x hx => hQd x hx (hor x hx)
    refine ⟨⟨hor, (isChain_congr_mem fun x hx y hy => ?_).2 hch⟩, fun x hx => ?_, fun y hy => ?_,
      fun hQ => ?_⟩
    · exact hτ _ (h.alp_mem (hdq x hx)) y (hdq y hy)
    · exact (hτ _ hc1 x (hdq x (List.mem_of_mem_head? hx))).2 (hhead x hx).symm
    · exact (hτ _ (h.alp_mem (hdq y (List.mem_of_mem_getLast? hy))) _ hc2).2 (hlast y hy)
    · exact (hτ _ hc1 _ hc2).2 (hnil hQ)

theorem isGeo12_iff_lwalk (h : m.IsMullin) (τ : D → ℕ)
    (hτ : ∀ x ∈ m.dom, ∀ y ∈ m.dom, SameVtx m x y ↔ τ x = τ y) {Q : List D} :
    IsGeo12 m Q ↔
      LWalk (· ∈ m.orient) τ (fun x => τ (m.alp x)) (τ m.c1) (τ m.c2) Q ∧
        ∀ Q', LWalk (· ∈ m.orient) τ (fun x => τ (m.alp x)) (τ m.c1) (τ m.c2) Q' →
          Q.length ≤ Q'.length := by
  unfold IsGeo12
  simp only [isPath12_iff_lwalk h τ hτ]

end Generic

/-! ### The frozen maps -/

/-- **A0 for the frozen Mullin map.**  If darts at one vertex are exactly the darts with one
`tailM` (the vertex correspondence, proved in a later packet), `IsGeo12` of the frozen map is the
statement that the list is a shortest walk and `MullinVertex.dist 0 u` is its length. -/
theorem isGeo12_iff_dist {xs : List Step} (hxs : xs ≠ [])
    (hτ : ∀ x ∈ (MullinTriangulation.ofWalk xs).mdarts, ∀ y ∈ (MullinTriangulation.ofWalk xs).mdarts,
      SameVtx (MullinTriangulation.ofWalk xs).toData x y ↔
        (MullinTriangulation.ofWalk xs).tailM x = (MullinTriangulation.ofWalk xs).tailM y)
    {Q : List MDart} :
    IsGeo12 (MullinTriangulation.ofWalk xs).toData Q ↔
      OWalk xs 0 (MullinTriangulation.ofWalk xs).u Q ∧
        MullinVertex.dist xs 0 (MullinTriangulation.ofWalk xs).u = some Q.length := by
  have hM := ofWalk_isMullin xs hxs
  rw [isGeo12_iff_lwalk hM (MullinTriangulation.ofWalk xs).tailM hτ]
  have e1 : (MullinTriangulation.ofWalk xs).tailM (MullinTriangulation.ofWalk xs).toData.c1 = 0 :=
    tailM_c1_ofWalk hxs
  have e2 : (MullinTriangulation.ofWalk xs).tailM (MullinTriangulation.ofWalk xs).toData.c2 =
      (MullinTriangulation.ofWalk xs).u := tailM_endM_ofWalk hxs
  rw [e1, e2]
  change OWalk xs 0 _ Q ∧ (∀ Q', OWalk xs 0 _ Q' → Q.length ≤ Q'.length) ↔ _
  rw [dist_eq_some_iff]
  constructor
  · rintro ⟨hQ, hmin⟩
    exact ⟨hQ, Or.inl rfl, isVert_u xs, Q, hQ, rfl, hmin⟩
  · rintro ⟨hQ, -, -, Q0, -, hl, hmin⟩
    exact ⟨hQ, hmin⟩

end DirectedUST.Internal
