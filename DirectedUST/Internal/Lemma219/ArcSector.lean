module

public import DirectedUST.Internal.Lemma219.ArcLens

/-!
# Adequacy of the literal leftmost arc, part 3: the sector property (LM) (packet LG8)

For a nonempty walk `xs`, with `G = geoArr xs`, `D = geoD xs = G ∪ α̂ G`, `φ_U` the frozen face
permutation `phiU xs` of the union of the geodesics and `P_i = φ_U^i (st)`:

* `sector_step_geo`: if `P_0, …, P_i` are geodesic arrows and `i + 1 < len`, then `P_{i+1}` is a
  geodesic arrow (the first `D`-dart clockwise after `α̂ P_i` is not the reverse of a geodesic
  arrow).  *Proof.*  Otherwise it is `α̂ g` with `g ≠ P_i` a geodesic arrow into the head `v` of
  `P_i`; the lens cycle `C` of `P_0 … P_i` and a geodesic ending with `g` (`lens_cycle`) contains
  `P_i` and `α̂ g`; the external face is joined to the left face of `P_i` avoiding `D ⊇ C`
  (`start_freach`, `phiU_freach`: faces of the restriction to `D` are chains of faces avoiding the
  deleted edges), so it is on the left of `C`; but an outgoing geodesic arrow at `v` lies in the
  rotation between `α̂ g` and `α̂ P_i` (`rot_order`), and following geodesic arrows to `u`
  (`forward_freach`) joins the right face of `g` to the corner `C²`, which is on the external face
  (`fc_c2_eq`) -- so the external face is on the right of `C` as well, contradicting the Jordan
  lemma (`jordan_disjoint`).
* `sector_step_en`: if `i + 1 = len`, then `P_{i+1} = en`.  Same lens argument at `v = u`.
* `sector_hyp`: the hypothesis of `arc_eq_of_sector` for the real objects, whence the unconditional
  `leftmostGeodesic_isGeo`, `leftmostGeodesic_mem`, `leftmostGeodesic_sector` (greedy and the sector
  property (LM)), `leftmostGeodesic_en`.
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

/-! ### Rotation positions -/

section Rot

variable {s : MullinTriangulation}

/-- the first `S`-dart clockwise at or after `z` is `σ^k z` for the least `k` -/
theorem firstIn_min {S : List MDart} {z d : MDart} (h : s.firstIn S z = some d) :
    d ∈ S ∧ ∃ k, s.sig^[k] z = d ∧ ∀ j, j < k → s.sig^[j] z ∉ S := by
  unfold MullinTriangulation.firstIn at h
  rw [List.find?_eq_some_iff_append] at h
  obtain ⟨hd, as, bs, hl, hnot⟩ := h
  refine ⟨by simpa using hd, as.length, ?_, ?_⟩
  · have hk : as.length < (iterList s.sig (s.mdarts.length + 2) z).length := by
      rw [hl]; simp
    have := getElem_iterList s.sig (s.mdarts.length + 2) z as.length hk
    rw [← this]
    simp only [hl]
    simp
  · intro j hj hjS
    have hk : j < (iterList s.sig (s.mdarts.length + 2) z).length := by
      rw [hl]; simp; omega
    have h1 := getElem_iterList s.sig (s.mdarts.length + 2) z j hk
    have h2 : (iterList s.sig (s.mdarts.length + 2) z)[j] ∈ as := by
      simp only [hl]
      rw [List.getElem_append_left (by omega)]
      exact List.getElem_mem _
    have := hnot _ h2
    rw [h1] at this
    simp at this
    exact this hjS

theorem firstIn_unique {S : List MDart} {z d : MDart} (h : s.firstIn S z = some d) {k : ℕ}
    (hk : s.sig^[k] z ∈ S) (hmin : ∀ j, j < k → s.sig^[j] z ∉ S) : s.sig^[k] z = d := by
  obtain ⟨-, k1, hk1, hmin1⟩ := firstIn_min h
  rcases lt_trichotomy k k1 with h1 | h1 | h1
  · exact absurd hk (by simpa using hmin1 k h1)
  · rw [h1, hk1]
  · exact absurd (by rw [hk1]; exact (firstIn_min h).1) (hmin k1 h1)



variable {xs : List Step}

/-- the least positive `σ`-power sending `z` to a dart `r` at its vertex has no earlier return
to `z` -/
theorem exists_min_pos (hxs : xs ≠ []) {z r : MDart} (hz : z ∈ mdA[xs]) (hr : r ∈ mdA[xs])
    (ht : tlM[xs] r = tlM[xs] z) :
    ∃ b, 0 < b ∧ sgM[xs]^[b] z = r ∧ (∀ t, 0 < t → t < b → sgM[xs]^[t] z ≠ z) ∧
      ∀ t, 0 < t → t < b → sgM[xs]^[t] z ≠ r := by
  classical
  have hM := ofWalk_isMullin xs hxs
  have hex : ∃ k, 0 < k ∧ sgM[xs]^[k] z = r := by
    refine Lens.exists_pos_iter hM hz ?_ hr
    exact (vt_eq_iff_tailM_ofWalk hxs hz hr).2 ht.symm
  obtain ⟨b, ⟨hb0, hb⟩, hbmin⟩ : ∃ b, (0 < b ∧ sgM[xs]^[b] z = r) ∧
      ∀ j, j < b → ¬ (0 < j ∧ sgM[xs]^[j] z = r) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  refine ⟨b, hb0, hb, ?_, ?_⟩
  · intro t ht0 htb hfix
    have : sgM[xs]^[b - t] z = r := by
      rw [← hb, show b = (b - t) + t by omega, Function.iterate_add_apply, hfix]
      congr 2; omega
    exact hbmin (b - t) (by omega) ⟨by omega, this⟩
  · intro t ht0 htb h
    exact hbmin t htb ⟨ht0, h⟩

theorem rot_order (hxs : xs ≠ []) {S : List MDart} {z0 d r : MDart} (hz0 : z0 ∈ mdA[xs])
    (hd : (MullinTriangulation.ofWalk xs).firstIn S (sgM[xs] z0) = some d) (hr : r ∈ S)
    (hrm : r ∈ mdA[xs]) (hrt : tlM[xs] r = tlM[xs] z0) (hrd : r ≠ d) :
    ∃ a b, 0 < a ∧ a < b ∧ sgM[xs]^[a] z0 = d ∧ sgM[xs]^[b] z0 = r ∧
      (∀ t, 0 < t → t < b → sgM[xs]^[t] z0 ≠ z0) ∧ (∀ t, 0 < t → t < a → sgM[xs]^[t] z0 ∉ S) := by
  obtain ⟨b, hb0, hb, hbz, -⟩ := exists_min_pos hxs hz0 hrm hrt
  obtain ⟨-, k, hk, hmin⟩ := firstIn_min hd
  have hnot : ∀ t, 0 < t → t < k + 1 → sgM[xs]^[t] z0 ∉ S := by
    intro t ht0 htk
    have := hmin (t - 1) (by omega)
    rwa [← Function.iterate_succ_apply, show (t - 1).succ = t by omega] at this
  have hka : sgM[xs]^[k + 1] z0 = d := by
    rw [Function.iterate_succ_apply]; exact hk
  refine ⟨k + 1, b, by omega, ?_, hka, hb, hbz, hnot⟩
  rcases lt_trichotomy b (k + 1) with h1 | h1 | h1
  · exact absurd (hb ▸ hr) (hnot b hb0 h1)
  · exact absurd (by rw [← hb, h1, hka]) hrd
  · exact h1

end Rot

/-! ### Faces along the orbit of `φ_U` -/

noncomputable section Faces

variable {xs : List Step}

theorem geoD_alp_mem (hxs : xs ≠ []) {x : MDart} (hx : x ∈ geoD xs) : alP[xs] x ∈ geoD xs := by
  rcases List.mem_append.1 hx with h | h
  · exact List.mem_append_right _ (List.mem_map.2 ⟨x, h, rfl⟩)
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
    rw [alp_alp_ofWalk xs hxs (geoArr_mem_mdarts hg)]
    exact List.mem_append_left _ hg

theorem geoD_subset (hxs : xs ≠ []) : geoD xs ⊆ (MullinTriangulation.ofWalk xs).toData.dom :=
  fun _ hx => geoD_mem_mdarts hxs hx

/-- one step of the orbit of `φ_U` joins the faces, avoiding every dart list inside `D` -/
theorem phiU_freach (hxs : xs ≠ []) {z : MDart} (hz : z ∈ geoD xs) {C : List MDart}
    (hC : ∀ x ∈ C, x ∈ geoD xs) :
    FReach (ofWalk_isMullin xs hxs) C {fc (ofWalk_isMullin xs hxs) z}
      (fc (ofWalk_isMullin xs hxs) (phiU xs z)) := by
  have := phi_restrict_freach (MullinTriangulation.ofWalk xs).toData (ofWalk_isMullin xs hxs)
    (geoD_subset hxs) (fun x hx => geoD_alp_mem hxs hx) (fun _ => false)
    (MullinTriangulation.ofWalk xs).toData.c1 (MullinTriangulation.ofWalk xs).toData.c2 0 hz hC
  have e : (restrict (MullinTriangulation.ofWalk xs).toData (geoD xs) (fun _ => false)
      (MullinTriangulation.ofWalk xs).toData.c1 (MullinTriangulation.ofWalk xs).toData.c2 0).phi z =
        phiU xs z := by
    rw [restrict_phi, sigOn_toData]
    rfl
  rwa [e] at this

/-- the first `D`-dart at the corner `C¹` is on the external face, avoiding every dart list in `D` -/
theorem start_freach (hxs : xs ≠ []) {st : MDart}
    (hst : (MullinTriangulation.ofWalk xs).firstIn (geoD xs) (MullinTriangulation.ofWalk xs).startM = some st)
    {C : List MDart} (hC : ∀ x ∈ C, x ∈ geoD xs) :
    FReach (ofWalk_isMullin xs hxs) C
      {fc (ofWalk_isMullin xs hxs) (MullinTriangulation.ofWalk xs).toData.c1}
      (fc (ofWalk_isMullin xs hxs) st) := by
  have hM := ofWalk_isMullin xs hxs
  obtain ⟨-, k, hk, hmin⟩ := firstIn_min hst
  have hc1 : (MullinTriangulation.ofWalk xs).toData.c1 ∈ (MullinTriangulation.ofWalk xs).toData.dom :=
    hM.c1_mem
  set y := (MullinTriangulation.ofWalk xs).toData.sigInv (MullinTriangulation.ofWalk xs).toData.c1
    with hy
  have hyd : y ∈ (MullinTriangulation.ofWalk xs).toData.dom := hM.sigInv_mem hc1
  have hsy : (MullinTriangulation.ofWalk xs).toData.sig y = (MullinTriangulation.ofWalk xs).toData.c1 :=
    hM.sig_sigInv hc1
  have key := Lens.fan_freach hM (I := C) hyd (k := k + 1) (by omega) (by
    intro t ht0 htk
    have h1 : (MullinTriangulation.ofWalk xs).toData.sig^[t] y =
        (MullinTriangulation.ofWalk xs).sig^[t - 1] (MullinTriangulation.ofWalk xs).startM := by
      rw [show t = (t - 1) + 1 by omega, Function.iterate_succ_apply]
      show (MullinTriangulation.ofWalk xs).sig^[t - 1] ((MullinTriangulation.ofWalk xs).toData.sig y) = _
      rw [hsy]; rfl
    have hnd := hmin (t - 1) (by omega)
    rw [h1]
    refine ⟨fun h => hnd (hC _ h), fun h => ?_⟩
    have hx : sgM[xs]^[t - 1] (MullinTriangulation.ofWalk xs).startM ∈ mdA[xs] :=
      (tailM_iterate_sig (ofWalk_wf xs) (ofWalk_two_le_edges hxs) hM.c1_mem (t - 1)).2
    have h' : alP[xs] (alP[xs] (sgM[xs]^[t - 1] (MullinTriangulation.ofWalk xs).startM)) ∈ geoD xs :=
      geoD_alp_mem hxs (hC _ h)
    rw [alp_alp_ofWalk xs hxs hx] at h'
    exact hnd h')
  have e1 : fc hM ((MullinTriangulation.ofWalk xs).toData.alp y) = fc hM (MullinTriangulation.ofWalk xs).toData.c1 := by
    rw [← fc_sig hM hyd, hsy]
  have e2 : (MullinTriangulation.ofWalk xs).toData.sig^[k + 1] y = st := by
    rw [Function.iterate_succ_apply, hsy]; exact hk
  rw [e1, e2] at key
  exact key

end Faces

/-! ### Geodesic walks from the orbit, and a walk ending with a given arrow -/

noncomputable section Sec1

variable {xs : List Step}

theorem eq_of_dist_zero {a b : ℕ} (h : MullinVertex.dist xs a b = some 0) : a = b := by
  obtain ⟨-, -, Q, hQ, hl, -⟩ := (dist_eq_some_iff xs a b 0).1 h
  have : Q = [] := List.length_eq_zero_iff.1 hl
  subst this
  exact hQ

theorem geoWalk_snoc {k w : ℕ} {A' : ℕ → MDart} (hA' : GeoWalk xs k w A') (hw0 : k = 0 → w = 0)
    {g : MDart} (hg : g ∈ geoArr xs) (hgt : tlM[xs] g = w) :
    GeoWalk xs (k + 1) (hdM[xs] g) (fun j => if j < k then A' j else g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceIte]; exact hA'.1 j hjk
    · simp only [hjk, ↓reduceIte]; exact hg
  · intro _
    by_cases hk : 0 < k
    · simp only [hk, ↓reduceIte]; exact hA'.2.1 hk
    · have : k = 0 := by omega
      simp only [hk, ↓reduceIte]
      rw [hgt]; exact hw0 this
  · intro j hj
    by_cases hjk : j + 1 < k
    · simp only [hjk, show j < k by omega, ↓reduceIte]; exact hA'.2.2.1 j hjk
    · have hjlt : j < k := by omega
      simp only [hjk, hjlt, ↓reduceIte]
      have := hA'.2.2.2 (by omega)
      rw [show k - 1 = j by omega] at this
      rw [hgt, ← this]
  · intro _
    simp

theorem eq_zero_of_dist_zero_zero {w : ℕ} (h : MullinVertex.dist xs 0 w = some 0) : w = 0 :=
  (eq_of_dist_zero h).symm

/-- the orbit prefix `P_0, …, P_i` of `φ_U` from `st` is a walk of geodesic arrows from `0` -/
theorem geoWalk_orbit (hxs : xs ≠ []) {st : MDart} (hst0 : st ∈ geoArr xs)
    (hst1 : tlM[xs] st = 0) {i : ℕ} (hall : ∀ j, j ≤ i → (phiU xs)^[j] st ∈ geoArr xs) :
    GeoWalk xs (i + 1) (hdM[xs] ((phiU xs)^[i] st)) (fun j => (phiU xs)^[j] st) := by
  refine ⟨fun j hj => hall j (by omega), fun _ => ?_, fun j hj => ?_, fun _ => ?_⟩
  · simpa using hst1
  · obtain ⟨d, hd, htd, -⟩ := phiU_step hxs (hall j (by omega))
    show tlM[xs] ((phiU xs)^[j + 1] st) = hdM[xs] ((phiU xs)^[j] st)
    rw [Function.iterate_succ_apply', hd, htd]
  · simp

end Sec1

/-! ### The forward chain from an outgoing arrow to the external corner `C²` -/

noncomputable section Fwd

variable {xs : List Step}

theorem forward_freach (hxs : xs ≠ []) {len i : ℕ}
    (hlen : MullinVertex.dist xs 0 (MullinTriangulation.ofWalk xs).u = some len) {C : List MDart}
    (hoff : ∀ x ∈ mdA[xs], ∀ ℓ, i + 1 < ℓ → MullinVertex.dist xs 0 (tlM[xs] x) = some ℓ →
      x ∉ C ∧ alP[xs] x ∉ C) :
    ∀ n r, r ∈ geoArr xs → ∀ p, i + 1 ≤ p → MullinVertex.dist xs 0 (tlM[xs] r) = some p →
      len = p + 1 + n →
      FReach (ofWalk_isMullin xs hxs) C {fc (ofWalk_isMullin xs hxs) r}
        (fc (ofWalk_isMullin xs hxs) (MullinTriangulation.ofWalk xs).toData.c2) := by
  have hM := ofWalk_isMullin xs hxs
  intro n
  induction n with
  | zero =>
    intro r hr p hp hpt hl
    obtain ⟨hao, p', q, c, h1, h2, h3, h4⟩ := (mem_geodesicArrows_iff xs).1 hr
    rw [hpt] at h1
    have e1 : p' = p := (Option.some.inj h1).symm
    rw [hlen] at h3
    have e2 : c = len := (Option.some.inj h3).symm
    have hq : q = 0 := by omega
    subst hq
    have hhu : hdM[xs] r = uuM[xs] := eq_of_dist_zero h2
    have hrd : r ∈ mdA[xs] := geoArr_mem_mdarts hr
    have hyd : alP[xs] r ∈ mdA[xs] := alp_mem_ofWalk xs hxs hrd
    have hc2 : (MullinTriangulation.ofWalk xs).toData.c2 ∈ mdA[xs] := hM.c2_mem
    have ht2 : tlM[xs] (MullinTriangulation.ofWalk xs).toData.c2 = uuM[xs] := tailM_endM_ofWalk hxs
    obtain ⟨k, hk0, hk⟩ := Lens.exists_pos_iter hM hyd
      ((vt_eq_iff_tailM_ofWalk hxs hyd hc2).2 (by rw [ht2]; exact hhu)) hc2
    have key := Lens.fan_freach hM (I := C) hyd (k := k) hk0 (by
      intro t ht0 htk
      have hx : sgM[xs]^[t] (alP[xs] r) ∈ mdA[xs] :=
        (tailM_iterate_sig (ofWalk_wf xs) (ofWalk_two_le_edges hxs) hyd t).2
      have hxt : tlM[xs] (sgM[xs]^[t] (alP[xs] r)) = uuM[xs] := by
        rw [(tailM_iterate_sig (ofWalk_wf xs) (ofWalk_two_le_edges hxs) hyd t).1]; exact hhu
      exact hoff (sgM[xs]^[t] (alP[xs] r)) hx len (by omega) (by rw [hxt]; exact hlen))
    rw [show (MullinTriangulation.ofWalk xs).toData.alp (alP[xs] r) = r from
      alp_alp_ofWalk xs hxs hrd, hk] at key
    exact key
  | succ n ih =>
    intro r hr p hp hpt hl
    obtain ⟨hao, p', q, c, h1, h2, h3, h4⟩ := (mem_geodesicArrows_iff xs).1 hr
    rw [hpt] at h1
    have e1 : p' = p := (Option.some.inj h1).symm
    rw [hlen] at h3
    have e2 : c = len := (Option.some.inj h3).symm
    have hrd : r ∈ mdA[xs] := geoArr_mem_mdarts hr
    have hhl := geodesicArrows_head_dist xs hr hpt
    obtain ⟨r', hr', hr't⟩ := exists_out (xs := xs) (k := p + 1) (v := hdM[xs] r) hlen hhl
      (by rw [show len - (p + 1) = q by omega]; exact h2) (by omega)
    have hyd : alP[xs] r ∈ mdA[xs] := alp_mem_ofWalk xs hxs hrd
    have hr'd : r' ∈ mdA[xs] := geoArr_mem_mdarts hr'
    obtain ⟨k, hk0, hk⟩ := Lens.exists_pos_iter hM hyd
      ((vt_eq_iff_tailM_ofWalk hxs hyd hr'd).2 (by rw [hr't]; rfl)) hr'd
    have key := Lens.fan_freach hM (I := C) hyd (k := k) hk0 (by
      intro t ht0 htk
      have hx : sgM[xs]^[t] (alP[xs] r) ∈ mdA[xs] :=
        (tailM_iterate_sig (ofWalk_wf xs) (ofWalk_two_le_edges hxs) hyd t).2
      have hxt : tlM[xs] (sgM[xs]^[t] (alP[xs] r)) = hdM[xs] r := by
        rw [(tailM_iterate_sig (ofWalk_wf xs) (ofWalk_two_le_edges hxs) hyd t).1]; rfl
      exact hoff (sgM[xs]^[t] (alP[xs] r)) hx (p + 1) (by omega) (by rw [hxt]; exact hhl))
    rw [show (MullinTriangulation.ofWalk xs).toData.alp (alP[xs] r) = r from
      alp_alp_ofWalk xs hxs hrd, hk] at key
    have hnext := ih r' hr' (p + 1) (by omega) (by rw [hr't]; exact hhl) (by omega)
    exact FReach.trans (fun g hg => by rw [Set.mem_singleton_iff.1 hg]; exact key) hnext

end Fwd

/-! ### The sector lens -/

noncomputable section Sec2

variable {xs : List Step}

theorem sector_lens (hxs : xs ≠ []) {len : ℕ}
    (hlen : MullinVertex.dist xs 0 uuM[xs] = some len) {i : ℕ} (hi : i + 1 ≤ len) {st : MDart}
    (hst : (MullinTriangulation.ofWalk xs).firstIn (geoD xs) (MullinTriangulation.ofWalk xs).startM = some st)
    (hst0 : st ∈ geoArr xs) (hst1 : tlM[xs] st = 0)
    (hall : ∀ j, j ≤ i → (phiU xs)^[j] st ∈ geoArr xs) {g : MDart} (hg : g ∈ geoArr xs)
    (hgh : hdM[xs] g = hdM[xs] ((phiU xs)^[i] st)) (hne : g ≠ (phiU xs)^[i] st) :
    ∃ C : List MDart, IsSimpleCycle (ofWalk_isMullin xs hxs) C ∧ (phiU xs)^[i] st ∈ C ∧
      alP[xs] g ∈ C ∧ (∀ x ∈ C, x ∈ geoD xs) ∧
      (∀ x ∈ C, (∃ p, p ≤ i + 1 ∧ MullinVertex.dist xs 0 (tlM[xs] x) = some p) ∧
        (∃ q, q ≤ i + 1 ∧ MullinVertex.dist xs 0 (hdM[xs] x) = some q)) ∧
      (∀ x ∈ mdA[xs], tlM[xs] x = hdM[xs] ((phiU xs)^[i] st) → (x ∈ C ∨ alP[xs] x ∈ C) →
        x = alP[xs] ((phiU xs)^[i] st) ∨ x = alP[xs] g) ∧
      fc (ofWalk_isMullin xs hxs) (MullinTriangulation.ofWalk xs).toData.c1 ∈
        LHat (ofWalk_isMullin xs hxs) C := by
  have hM := ofWalk_isMullin xs hxs
  have hA := geoWalk_orbit hxs hst0 hst1 hall
  have hlA := hA.layer hlen i (by omega)
  obtain ⟨-, p, -, hp1, hp2⟩ := geoArr_layer hlen hg
  rw [hgh] at hp2
  have hpi : p = i := by
    have := Option.some.inj (hp2.symm.trans hlA.2)
    omega
  subst hpi
  obtain ⟨B', hB'⟩ := geoWalk_exists hlen p (tlM[xs] g) hp1 (geoArr_tail_dist hlen hg hp1) (by omega)
  have hB := geoWalk_snoc hB' (fun h0 => eq_zero_of_dist_zero_zero (xs := xs) (h0 ▸ hp1)) hg rfl
  rw [hgh] at hB
  set A : ℕ → MDart := fun j => (phiU xs)^[j] st with hAdef
  set B : ℕ → MDart := fun j => if j < p then B' j else g with hBdef
  have hBp : B p = g := by simp [hBdef]
  obtain ⟨t, htk, hteq, hmax⟩ := exists_last_common (xs := xs) (k := p) (A := A) (B := B)
    (hA.2.1 (by omega)) (hB.2.1 (by omega))
  obtain ⟨C, hC, hAC, hBC, hCD, hCl, hCv⟩ := lens_cycle hxs hlen hA hB htk hteq hmax
    (by rw [hBp]; exact fun h => hne h.symm)
  rw [hBp] at hBC hCv
  refine ⟨C, hC, hAC, hBC, hCD, hCl, hCv, ?_⟩
  -- the left chain from the external face to the face of `P_p`
  have hchain : ∀ j, j ≤ p → FReach hM C {fc hM (MullinTriangulation.ofWalk xs).toData.c1}
      (fc hM ((phiU xs)^[j] st)) := by
    intro j
    induction j with
    | zero => intro _; exact start_freach hxs hst hCD
    | succ j ih =>
      intro hj
      have h1 := phiU_freach hxs (List.mem_append_left _ (hall j (by omega))) hCD
      rw [← Function.iterate_succ_apply' (phiU xs)] at h1
      exact FReach.trans (fun g hg => by rw [Set.mem_singleton_iff.1 hg]; exact ih (by omega)) h1
  have h2 := FReach.symm (hchain p le_rfl)
  exact FReach.mono_seed (fun f hf => by
    rw [Set.mem_singleton_iff] at hf
    exact ⟨_, hAC, hf.symm⟩) h2

end Sec2

/-! ### The sector step before the end -/

noncomputable section Sec3

variable {xs : List Step}

theorem fc_c2_eq (hxs : xs ≠ []) :
    fc (ofWalk_isMullin xs hxs) (MullinTriangulation.ofWalk xs).toData.c2 =
      fc (ofWalk_isMullin xs hxs) (MullinTriangulation.ofWalk xs).toData.c1 := by
  have hM := ofWalk_isMullin xs hxs
  obtain ⟨L, R, P, hL, hba, hrest, hc2, -⟩ := outer_face_spec hM
  exact ((fc_eq_iff hM hM.c1_mem hM.c2_mem).2 ⟨L, hc2.symm⟩).symm

theorem hoff_of_layers {C : List MDart} {i : ℕ} (hxs : xs ≠ [])
    (hCl : ∀ x ∈ C, (∃ p, p ≤ i + 1 ∧ MullinVertex.dist xs 0 (tlM[xs] x) = some p) ∧
        (∃ q, q ≤ i + 1 ∧ MullinVertex.dist xs 0 (hdM[xs] x) = some q)) :
    ∀ x ∈ mdA[xs], ∀ ℓ, i + 1 < ℓ → MullinVertex.dist xs 0 (tlM[xs] x) = some ℓ →
      x ∉ C ∧ alP[xs] x ∉ C := by
  intro x hx ℓ hℓ hxl
  constructor
  · intro hxC
    obtain ⟨⟨p, hp, hp'⟩, -⟩ := hCl x hxC
    rw [hxl] at hp'
    have := Option.some.inj hp'
    omega
  · intro hxC
    obtain ⟨-, ⟨q, hq, hq'⟩⟩ := hCl _ hxC
    rw [headM_alp_ofWalk xs hxs hx, hxl] at hq'
    have := Option.some.inj hq'
    omega

theorem sector_step_geo (hxs : xs ≠ []) {len : ℕ}
    (hlen : MullinVertex.dist xs 0 uuM[xs] = some len) {i : ℕ} (hi : i + 1 < len) {st : MDart}
    (hst : (MullinTriangulation.ofWalk xs).firstIn (geoD xs) (MullinTriangulation.ofWalk xs).startM = some st)
    (hst0 : st ∈ geoArr xs) (hst1 : tlM[xs] st = 0)
    (hall : ∀ j, j ≤ i → (phiU xs)^[j] st ∈ geoArr xs) :
    phiU xs ((phiU xs)^[i] st) ∈ geoArr xs := by
  have hM := ofWalk_isMullin xs hxs
  set Pi := (phiU xs)^[i] st with hPi
  obtain ⟨d, hd, htd, hdD, hdm, hfirst⟩ := phiU_step hxs (hall i le_rfl)
  rw [hd]
  by_contra hdG
  obtain ⟨g, hg, hgd⟩ : ∃ g ∈ geoArr xs, alP[xs] g = d := by
    rcases List.mem_append.1 hdD with h | h
    · exact absurd h hdG
    · obtain ⟨g, hg, hgd⟩ := List.mem_map.1 h
      exact ⟨g, hg, hgd⟩
  have hgh : hdM[xs] g = hdM[xs] Pi := by rw [← htd, ← hgd]; rfl
  have hA := geoWalk_orbit hxs hst0 hst1 hall
  have hlA := hA.layer hlen i (by omega)
  have hPiG := hall i le_rfl
  have hPid := geoArr_mem_mdarts hPiG
  -- an outgoing geodesic arrow at the head of `P_i`
  obtain ⟨hao, p1, q1, c1', e1, e2, e3, e4⟩ := (mem_geodesicArrows_iff xs).1 hPiG
  rw [hlA.1] at e1
  have hp1 : p1 = i := (Option.some.inj e1).symm
  rw [hlen] at e3
  have hc1' : c1' = len := (Option.some.inj e3).symm
  obtain ⟨r0, hr0, hr0t⟩ := exists_out (xs := xs) (k := i + 1) (v := hdM[xs] Pi) hlen hlA.2
    (by rw [show len - (i + 1) = q1 by omega]; exact e2) (by omega)
  have hr0d : r0 ∈ mdA[xs] := geoArr_mem_mdarts hr0
  have hz0 : alP[xs] Pi ∈ mdA[xs] := alp_mem_ofWalk xs hxs hPid
  have hr0ne : r0 ≠ d := fun h => hdG (h ▸ hr0)
  have hfirst' : (MullinTriangulation.ofWalk xs).firstIn (geoD xs) (sgM[xs] (alP[xs] Pi)) = some d :=
    hfirst
  obtain ⟨a, b, ha0, hab, hsa, hsb, hnz, hnD⟩ := rot_order hxs hz0 hfirst'
    (List.mem_append_left _ hr0) hr0d (by rw [hr0t]; rfl) hr0ne
  have hgne : g ≠ Pi := by
    rintro rfl
    exact hnz a ha0 (by omega) (by rw [hsa, ← hgd])
  obtain ⟨C, hC, hPiC, hgC, hCD, hCl, hCv, hL⟩ :=
    sector_lens hxs hlen (i := i) (by omega) hst hst0 hst1 hall hg hgh hgne
  -- the right chain
  have hdd : d ∈ mdA[xs] := hdm
  have hfan := Lens.fan_freach hM (I := C) hdd (k := b - a) (by omega) (by
    intro t ht0 htk
    have hx : sgM[xs]^[t] d ∈ mdA[xs] :=
      (tailM_iterate_sig (ofWalk_wf xs) (ofWalk_two_le_edges hxs) hdd t).2
    have hxt : tlM[xs] (sgM[xs]^[t] d) = hdM[xs] Pi := by
      rw [(tailM_iterate_sig (ofWalk_wf xs) (ofWalk_two_le_edges hxs) hdd t).1, ← htd]
    have hxe : sgM[xs]^[t] d = sgM[xs]^[t + a] (alP[xs] Pi) := by
      rw [← hsa, Function.iterate_add_apply]
    have hnot : ¬ (sgM[xs]^[t] d ∈ C ∨ alP[xs] (sgM[xs]^[t] d) ∈ C) := by
      intro hor
      rcases hCv _ hx hxt hor with h | h
      · exact hnz (t + a) (by omega) (by omega) (by rw [← hxe]; exact h)
      · rw [hgd] at h
        have h2 : sgM[xs]^[a] (sgM[xs]^[t] (alP[xs] Pi)) = sgM[xs]^[a] (alP[xs] Pi) := by
          rw [← Function.iterate_add_apply, add_comm, ← hxe, h, hsa]
        have := hM.permOn_sig.iterate_inj a
          (hM.permOn_sig.iterate_mem hz0 t) hz0 h2
        exact hnz t ht0 (by omega) this
    exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩)
  have hsd : sgM[xs]^[b - a] d = r0 := by
    rw [← hsa, ← Function.iterate_add_apply, show b - a + a = b by omega, hsb]
  have hfan' : FReach hM C {fc hM (alP[xs] d)} (fc hM r0) := by rw [← hsd]; exact hfan
  have hoff := hoff_of_layers hxs hCl
  have hfwd := forward_freach hxs hlen hoff (len - (i + 2)) r0 hr0 (i + 1) le_rfl
    (by rw [hr0t]; exact hlA.2) (by omega)
  have hR := FReach.trans (fun g hg => by rw [Set.mem_singleton_iff.1 hg]; exact hfan') hfwd
  rw [fc_c2_eq hxs] at hR
  have hR' : fc hM (MullinTriangulation.ofWalk xs).toData.c1 ∈ RHat hM C :=
    FReach.mono_seed (fun f hf => by
      rw [Set.mem_singleton_iff] at hf
      exact ⟨d, by rw [← hgd]; exact hgC, hf.symm⟩) hR
  exact Set.disjoint_left.1 (jordan_disjoint hM hC) hL hR'

theorem iterate_mod_of_fixed {α : Type*} (f : α → α) {a : ℕ} (ha : 0 < a) {z : α}
    (h : f^[a] z = z) (n : ℕ) : f^[n] z = f^[n % a] z := by
  have hq : ∀ q, f^[a * q] z = z := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, h, ih]
  conv_lhs => rw [← Nat.mod_add_div n a, Function.iterate_add_apply, hq]

theorem sector_step_en (hxs : xs ≠ []) {len : ℕ}
    (hlen : MullinVertex.dist xs 0 uuM[xs] = some len) {i : ℕ} (hi : i + 1 = len) {st en : MDart}
    (hst : (MullinTriangulation.ofWalk xs).firstIn (geoD xs) (MullinTriangulation.ofWalk xs).startM = some st)
    (hen : (MullinTriangulation.ofWalk xs).firstIn (geoD xs) (MullinTriangulation.ofWalk xs).endM = some en)
    (hst0 : st ∈ geoArr xs) (hst1 : tlM[xs] st = 0)
    (hall : ∀ j, j ≤ i → (phiU xs)^[j] st ∈ geoArr xs) :
    phiU xs ((phiU xs)^[i] st) = en := by
  have hM := ofWalk_isMullin xs hxs
  set Pi := (phiU xs)^[i] st with hPi
  obtain ⟨d, hd, htd, hdD, hdm, hfirst⟩ := phiU_step hxs (hall i le_rfl)
  rw [hd]
  have hA := geoWalk_orbit hxs hst0 hst1 hall
  have hlA := hA.layer hlen i (by omega)
  have hPiG := hall i le_rfl
  have hPid := geoArr_mem_mdarts hPiG
  obtain ⟨hao, p1, q1, c1', e1, e2, e3, e4⟩ := (mem_geodesicArrows_iff xs).1 hPiG
  rw [hlA.1] at e1
  have hp1 : p1 = i := (Option.some.inj e1).symm
  rw [hlen] at e3
  have hc1' : c1' = len := (Option.some.inj e3).symm
  have hq1 : q1 = 0 := by omega
  subst hq1
  have hvu : hdM[xs] Pi = uuM[xs] := eq_of_dist_zero e2
  have hz0 : alP[xs] Pi ∈ mdA[xs] := alp_mem_ofWalk xs hxs hPid
  have hz0t : tlM[xs] (alP[xs] Pi) = uuM[xs] := hvu
  have hc2 : (MullinTriangulation.ofWalk xs).toData.c2 ∈ mdA[xs] := hM.c2_mem
  have hc2t : tlM[xs] (MullinTriangulation.ofWalk xs).toData.c2 = uuM[xs] := tailM_endM_ofWalk hxs
  obtain ⟨p, hp0, hsp, hnzp, -⟩ := exists_min_pos hxs hz0 hc2 (by rw [hc2t, hz0t])
  have hfirst' : (MullinTriangulation.ofWalk xs).firstIn (geoD xs) (sgM[xs] (alP[xs] Pi)) = some d :=
    hfirst
  obtain ⟨-, k, hk, hmin⟩ := firstIn_min hfirst'
  have hnotD : ∀ t, 0 < t → t < k + 1 → sgM[xs]^[t] (alP[xs] Pi) ∉ geoD xs := by
    intro t ht0 htk
    have := hmin (t - 1) (by omega)
    rwa [← Function.iterate_succ_apply, show (t - 1).succ = t by omega] at this
  have hsa : sgM[xs]^[k + 1] (alP[xs] Pi) = d := by
    rw [Function.iterate_succ_apply]; exact hk
  by_cases hpa : p ≤ k + 1
  · -- `C²` lies in the sector right after `α̂ P_i`
    have := firstIn_unique hen (z := (MullinTriangulation.ofWalk xs).endM) (k := k + 1 - p) (by
      show sgM[xs]^[k + 1 - p] ((MullinTriangulation.ofWalk xs).toData.c2) ∈ geoD xs
      rw [← hsp, ← Function.iterate_add_apply, show k + 1 - p + p = k + 1 by omega, hsa]
      exact hdD) (by
      intro j hj hjD
      have hjD' : sgM[xs]^[j + p] (alP[xs] Pi) ∈ geoD xs := by
        have : sgM[xs]^[j] ((MullinTriangulation.ofWalk xs).toData.c2) ∈ geoD xs := hjD
        rwa [← hsp, ← Function.iterate_add_apply] at this
      exact hnotD (j + p) (by omega) (by omega) hjD')
    rw [← this]
    show d = sgM[xs]^[k + 1 - p] ((MullinTriangulation.ofWalk xs).toData.c2)
    rw [← hsp, ← Function.iterate_add_apply, show k + 1 - p + p = k + 1 by omega, hsa]
  · have hap : k + 1 < p := by omega
    by_cases hdz : d = alP[xs] Pi
    · -- `α̂ P_i` is the only `D`-dart at `u`
      obtain ⟨-, e, he, hemin⟩ := firstIn_min hen
      have hfix : sgM[xs]^[k + 1] (alP[xs] Pi) = alP[xs] Pi := by rw [hsa, hdz]
      have hmod := iterate_mod_of_fixed sgM[xs] (by omega : 0 < k + 1) hfix
      have hen' : en = sgM[xs]^[e + p] (alP[xs] Pi) := by
        rw [← he, Function.iterate_add_apply, hsp]
        rfl
      have hendD : en ∈ geoD xs := (firstIn_min hen).1
      have hr : (e + p) % (k + 1) = 0 := by
        by_contra hr0
        have := hnotD ((e + p) % (k + 1)) (by omega) (Nat.mod_lt _ (by omega))
        apply this
        rw [← hmod (e + p), ← hen']
        exact hendD
      rw [hen', hmod, hr, hdz]
      rfl
    · exfalso
      have hgd : ∃ g ∈ geoArr xs, alP[xs] g = d := by
        rcases List.mem_append.1 hdD with h | h
        · exfalso
          have hgd := hdz
          -- `d` is a geodesic arrow: impossible, its tail is `u`
          obtain ⟨-, p2, hp2le, hp2, -⟩ := geoArr_layer hlen h
          rw [htd, hvu, hlen] at hp2
          have := Option.some.inj hp2
          omega
        · obtain ⟨g, hg, hgd⟩ := List.mem_map.1 h
          exact ⟨g, hg, hgd⟩
      obtain ⟨g, hg, hgd⟩ := hgd
      have hgh : hdM[xs] g = hdM[xs] Pi := by rw [← htd, ← hgd]; rfl
      have hgne : g ≠ Pi := by
        rintro rfl
        exact hdz hgd.symm
      obtain ⟨C, hC, hPiC, hgC, hCD, hCl, hCv, hL⟩ :=
        sector_lens hxs hlen (i := i) (by omega) hst hst0 hst1 hall hg hgh hgne
      have hdd : d ∈ mdA[xs] := hdm
      have hfan := Lens.fan_freach hM (I := C) hdd (k := p - (k + 1)) (by omega) (by
        intro t ht0 htk
        have hx : sgM[xs]^[t] d ∈ mdA[xs] :=
          (tailM_iterate_sig (ofWalk_wf xs) (ofWalk_two_le_edges hxs) hdd t).2
        have hxt : tlM[xs] (sgM[xs]^[t] d) = hdM[xs] Pi := by
          rw [(tailM_iterate_sig (ofWalk_wf xs) (ofWalk_two_le_edges hxs) hdd t).1, ← htd]
        have hxe : sgM[xs]^[t] d = sgM[xs]^[t + (k + 1)] (alP[xs] Pi) := by
          rw [← hsa]; exact (Function.iterate_add_apply _ t (k + 1) _).symm
        have hnot : ¬ (sgM[xs]^[t] d ∈ C ∨ alP[xs] (sgM[xs]^[t] d) ∈ C) := by
          intro hor
          rcases hCv _ hx hxt hor with h | h
          · exact hnzp (t + (k + 1)) (by omega) (by omega) (by rw [← hxe]; exact h)
          · rw [hgd] at h
            have h2 : sgM[xs]^[k + 1] (sgM[xs]^[t] (alP[xs] Pi)) = sgM[xs]^[k + 1] (alP[xs] Pi) := by
              rw [← Function.iterate_add_apply, add_comm, ← hxe, h, hsa]
            have := hM.permOn_sig.iterate_inj (k + 1)
              (hM.permOn_sig.iterate_mem hz0 t) hz0 h2
            exact hnzp t ht0 (by omega) this
        exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩)
      have hsd : sgM[xs]^[p - (k + 1)] d = (MullinTriangulation.ofWalk xs).toData.c2 := by
        rw [← hsa, ← Function.iterate_add_apply, show p - (k + 1) + (k + 1) = p by omega, hsp]
      have hfan' : FReach hM C {fc hM (alP[xs] d)} (fc hM (MullinTriangulation.ofWalk xs).toData.c2) := by
        rw [← hsd]; exact hfan
      rw [fc_c2_eq hxs] at hfan'
      have hR' : fc hM (MullinTriangulation.ofWalk xs).toData.c1 ∈ RHat hM C :=
        FReach.mono_seed (fun f hf => by
          rw [Set.mem_singleton_iff] at hf
          exact ⟨d, by rw [← hgd]; exact hgC, hf.symm⟩) hfan'
      exact Set.disjoint_left.1 (jordan_disjoint hM hC) hL hR'

end Sec3

/-! ### Adequacy of the literal arc -/

noncomputable section Final

variable {xs : List Step}

theorem start_props (hxs : xs ≠ []) {st : MDart}
    {len : ℕ} (hlen : MullinVertex.dist xs 0 uuM[xs] = some len)
    (hst : (MullinTriangulation.ofWalk xs).firstIn (geoD xs) (MullinTriangulation.ofWalk xs).startM = some st) :
    st ∈ geoArr xs ∧ tlM[xs] st = 0 := by
  have hM := ofWalk_isMullin xs hxs
  obtain ⟨hstD, -⟩ := firstIn_spec hst
  obtain ⟨hst1, -⟩ := firstIn_tail hxs hM.c1_mem hst
  rw [tailM_c1_ofWalk hxs] at hst1
  exact ⟨geoD_tail_zero hlen hstD hst1, hst1⟩

/-- **The sector property (LM), proved.**  Along the orbit of `φ_U` from `st`, every step before `en`
is a geodesic arrow, and the step at `len - 1` lands on `en`. -/
theorem sector_hyp (hxs : xs ≠ []) {len : ℕ}
    (hlen : MullinVertex.dist xs 0 uuM[xs] = some len) {st en : MDart}
    (hst : (MullinTriangulation.ofWalk xs).firstIn (geoD xs) (MullinTriangulation.ofWalk xs).startM = some st)
    (hen : (MullinTriangulation.ofWalk xs).firstIn (geoD xs) (MullinTriangulation.ofWalk xs).endM = some en) :
    ∀ i, i < len → (∀ j, j ≤ i → (phiU xs)^[j] st ∈ geoArr xs) →
      (i + 1 < len → (phiU xs)^[i + 1] st ∈ geoArr xs) ∧ (i + 1 = len → (phiU xs)^[i + 1] st = en) := by
  intro i hi hall
  obtain ⟨hst0, hst1⟩ := start_props hxs hlen hst
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Function.iterate_succ_apply']
    exact sector_step_geo hxs hlen h hst hst0 hst1 hall
  · rw [Function.iterate_succ_apply']
    exact sector_step_en hxs hlen h hst hen hst0 hst1 hall

/-- **Specification of the literal arc for a walk with `d(0, u) = len > 0`.** -/
theorem leftmostGeodesic_spec_pos (hxs : xs ≠ []) {len : ℕ}
    (hlen : MullinVertex.dist xs 0 uuM[xs] = some len) (hpos : len ≠ 0) :
    ∃ (P : List MDart) (st en : MDart), leftmostGeodesic xs = some P ∧ P.length = len ∧
      (∀ p ∈ P, p ∈ geoArr xs ∧ p ∈ mdA[xs] ∧ alP[xs] p ≠ p) ∧
      IsGeo12 (MullinTriangulation.ofWalk xs).toData P ∧
      (MullinTriangulation.ofWalk xs).firstIn (geoD xs) (MullinTriangulation.ofWalk xs).startM = some st ∧
      (MullinTriangulation.ofWalk xs).firstIn (geoArr xs) (MullinTriangulation.ofWalk xs).startM = some st ∧
      P.head? = some st ∧
      (MullinTriangulation.ofWalk xs).firstIn (geoD xs) (MullinTriangulation.ofWalk xs).endM = some en ∧
      (∀ i, i < len → (MullinTriangulation.ofWalk xs).firstIn (geoD xs)
          (sgM[xs] (alP[xs] ((phiU xs)^[i] st))) = some ((phiU xs)^[i + 1] st)) ∧
      (∀ i, i + 1 < len → (MullinTriangulation.ofWalk xs).firstIn (geoArr xs)
          (sgM[xs] (alP[xs] ((phiU xs)^[i] st))) = some ((phiU xs)^[i + 1] st)) ∧
      (phiU xs)^[len] st = en ∧ (∀ i, i < len → (phiU xs)^[i] st ≠ en) ∧
      (∀ i, i < len → P[i]? = some ((phiU xs)^[i] st)) := by
  obtain ⟨st, hst⟩ := exists_geoD_start hxs hlen hpos
  obtain ⟨en, hen⟩ := exists_geoD_end hxs hlen hpos
  obtain ⟨P, hP, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    arc_props_of_sector hxs hlen hpos hst hen (sector_hyp hxs hlen hst hen)
  exact ⟨P, st, en, hP, h1, h2, h3, hst, h5, h4, hen, h6, h7, h8, h9, h10⟩

theorem isGeo12_nil_of_dist_zero (hxs : xs ≠ [])
    (hlen : MullinVertex.dist xs 0 uuM[xs] = some 0) :
    IsGeo12 (MullinTriangulation.ofWalk xs).toData ([] : List MDart) := by
  refine (isGeo12_iff_dist' hxs).2 ⟨?_, by simpa using hlen⟩
  exact eq_of_dist_zero hlen

/-- **Adequacy (A3), `IsGeo12`.**  The frozen leftmost geodesic of a nonempty walk is an actual
directed geodesic `x¹ → x²` of its Mullin map. -/
theorem leftmostGeodesic_isGeo (ℓ r : ℕ) (w : List Step) (_hw : IsA ℓ r w) (hne : w ≠ [])
    {P : List MDart} (hP : leftmostGeodesic w = some P) :
    ∃ m, mullinMap w = .proper m ∧ IsGeo12 m P := by
  refine ⟨(MullinTriangulation.ofWalk w).toData, by simp [mullinMap, hne], ?_⟩
  obtain ⟨len, hlen⟩ := Option.ne_none_iff_exists'.1 (dist_zero_u_ne_none w)
  by_cases h0 : len = 0
  · subst h0
    rw [leftmostGeodesic_unfold_zero hlen rfl] at hP
    obtain rfl := (Option.some.inj hP).symm
    exact isGeo12_nil_of_dist_zero hne hlen
  · obtain ⟨P', st, en, hP', -, -, hgeo, -⟩ := leftmostGeodesic_spec_pos hne hlen h0
    rw [hP'] at hP
    obtain rfl := Option.some.inj hP
    exact hgeo

/-- **Adequacy (A3), membership.**  The frozen arc consists of geodesic arrows (never the reverse
of one), is a list of darts of `M̄` without half edges, and has length `d(0, u)`. -/
theorem leftmostGeodesic_mem (ℓ r : ℕ) (w : List Step) (_hw : IsA ℓ r w) (hne : w ≠ [])
    {P : List MDart} (hP : leftmostGeodesic w = some P) :
    (∀ p ∈ P, p ∈ geodesicArrows (MullinVertex.dist w) w 0 (MullinTriangulation.ofWalk w).u ∧
      p ∈ (MullinTriangulation.ofWalk w).mdarts ∧
      (MullinTriangulation.ofWalk w).alp p ≠ p ∧ (MullinTriangulation.ofWalk w).alp p ∉ P) ∧
    MullinVertex.dist w 0 (MullinTriangulation.ofWalk w).u = some P.length := by
  obtain ⟨len, hlen⟩ := Option.ne_none_iff_exists'.1 (dist_zero_u_ne_none w)
  by_cases h0 : len = 0
  · subst h0
    rw [leftmostGeodesic_unfold_zero hlen rfl] at hP
    obtain rfl := (Option.some.inj hP).symm
    exact ⟨fun p hp => absurd hp (by simp), by simpa using hlen⟩
  · obtain ⟨P', st, en, hP', hl, hmem, -⟩ := leftmostGeodesic_spec_pos hne hlen h0
    rw [hP'] at hP
    obtain rfl := Option.some.inj hP
    refine ⟨fun p hp => ⟨(hmem p hp).1, (hmem p hp).2.1, (hmem p hp).2.2, fun hap => ?_⟩, by rw [hl]; exact hlen⟩
    exact geodesicArrows_alp_not_mem w (hmem p hp).1 (hmem _ hap).1

/-- **Adequacy (A3), greedy and the sector property (LM).**  Writing `D = G ∪ α̂ G`: for consecutive
darts `a, b` of the arc, `b` is the first `D`-dart (equivalently, the first geodesic arrow) clockwise
at or after `σ̂ (α̂ a)` -- no `D`-dart lies strictly between `α̂ a` and `b` in the rotation at the head
of `a`; the first dart is the first `D`-dart (geodesic arrow) at or after the corner `C¹`; and the
first `D`-dart clockwise after `α̂ (last dart)` is the first `D`-dart at or after the corner `C²`. -/
theorem leftmostGeodesic_sector (ℓ r : ℕ) (w : List Step) (_hw : IsA ℓ r w) (hne : w ≠ [])
    {P : List MDart} (hP : leftmostGeodesic w = some P) :
    (∀ i, i + 1 < P.length → ∀ a b, P[i]? = some a → P[i + 1]? = some b →
      (MullinTriangulation.ofWalk w).firstIn
          (geodesicArrows (MullinVertex.dist w) w 0 (MullinTriangulation.ofWalk w).u ++
            (geodesicArrows (MullinVertex.dist w) w 0 (MullinTriangulation.ofWalk w).u).map
              (MullinTriangulation.ofWalk w).alp)
          ((MullinTriangulation.ofWalk w).sig ((MullinTriangulation.ofWalk w).alp a)) = some b ∧
      (MullinTriangulation.ofWalk w).firstIn
          (geodesicArrows (MullinVertex.dist w) w 0 (MullinTriangulation.ofWalk w).u)
          ((MullinTriangulation.ofWalk w).sig ((MullinTriangulation.ofWalk w).alp a)) = some b) ∧
    (∀ b, P.head? = some b →
      (MullinTriangulation.ofWalk w).firstIn
          (geodesicArrows (MullinVertex.dist w) w 0 (MullinTriangulation.ofWalk w).u)
          (MullinTriangulation.ofWalk w).startM = some b) ∧
    (∀ a, P.getLast? = some a → ∃ en,
      (MullinTriangulation.ofWalk w).firstIn
          (geodesicArrows (MullinVertex.dist w) w 0 (MullinTriangulation.ofWalk w).u ++
            (geodesicArrows (MullinVertex.dist w) w 0 (MullinTriangulation.ofWalk w).u).map
              (MullinTriangulation.ofWalk w).alp) (MullinTriangulation.ofWalk w).endM = some en ∧
      (MullinTriangulation.ofWalk w).firstIn
          (geodesicArrows (MullinVertex.dist w) w 0 (MullinTriangulation.ofWalk w).u ++
            (geodesicArrows (MullinVertex.dist w) w 0 (MullinTriangulation.ofWalk w).u).map
              (MullinTriangulation.ofWalk w).alp)
          ((MullinTriangulation.ofWalk w).sig ((MullinTriangulation.ofWalk w).alp a)) = some en) := by
  obtain ⟨len, hlen⟩ := Option.ne_none_iff_exists'.1 (dist_zero_u_ne_none w)
  by_cases h0 : len = 0
  · subst h0
    rw [leftmostGeodesic_unfold_zero hlen rfl] at hP
    obtain rfl := (Option.some.inj hP).symm
    exact ⟨fun i hi => absurd hi (by simp), fun b hb => absurd hb (by simp),
      fun a ha => absurd ha (by simp)⟩
  · obtain ⟨P', st, en, hP', hl, hmem, hgeo, hstD, hstG, hhead, henD, hD, hG, hlast, hne', hP_i⟩ :=
      leftmostGeodesic_spec_pos hne hlen h0
    rw [hP'] at hP
    obtain rfl := Option.some.inj hP
    refine ⟨fun i hi a b ha hb => ?_, fun b hb => ?_, fun a ha => ?_⟩
    · have hi' : i + 1 < len := by omega
      have e1 := hP_i i (by omega)
      have e2 := hP_i (i + 1) hi'
      rw [ha] at e1
      rw [hb] at e2
      obtain rfl := Option.some.inj e1
      obtain rfl := Option.some.inj e2
      exact ⟨hD i (by omega), hG i hi'⟩
    · rw [hhead] at hb
      obtain rfl := Option.some.inj hb
      exact hstG
    · refine ⟨en, henD, ?_⟩
      have hlast' : P'.getLast? = P'[len - 1]? := by
        rw [List.getLast?_eq_getElem?, hl]
      rw [hlast', hP_i (len - 1) (by omega)] at ha
      obtain rfl := Option.some.inj ha
      have := hD (len - 1) (by omega)
      rwa [show len - 1 + 1 = len by omega, hlast] at this

/-- **Adequacy (A3), first occurrence of `en`.**  For a nonempty arc, the `φ_U`-orbit of the first
`D`-dart `st` at `C¹` meets `en` (the first `D`-dart at `C²`) for the first time at index `|P|`. -/
theorem leftmostGeodesic_en (ℓ r : ℕ) (w : List Step) (_hw : IsA ℓ r w) (hne : w ≠ [])
    {P : List MDart} (hP : leftmostGeodesic w = some P) (hPne : P ≠ []) :
    ∃ st en, (MullinTriangulation.ofWalk w).firstIn
        (geodesicArrows (MullinVertex.dist w) w 0 (MullinTriangulation.ofWalk w).u ++
          (geodesicArrows (MullinVertex.dist w) w 0 (MullinTriangulation.ofWalk w).u).map
            (MullinTriangulation.ofWalk w).alp) (MullinTriangulation.ofWalk w).startM = some st ∧
      (MullinTriangulation.ofWalk w).firstIn
        (geodesicArrows (MullinVertex.dist w) w 0 (MullinTriangulation.ofWalk w).u ++
          (geodesicArrows (MullinVertex.dist w) w 0 (MullinTriangulation.ofWalk w).u).map
            (MullinTriangulation.ofWalk w).alp) (MullinTriangulation.ofWalk w).endM = some en ∧
      P.head? = some st ∧ (phiU w)^[P.length] st = en ∧
      ∀ i, i < P.length → (phiU w)^[i] st ≠ en := by
  obtain ⟨len, hlen⟩ := Option.ne_none_iff_exists'.1 (dist_zero_u_ne_none w)
  by_cases h0 : len = 0
  · subst h0
    rw [leftmostGeodesic_unfold_zero hlen rfl] at hP
    exact absurd (Option.some.inj hP).symm hPne
  · obtain ⟨P', st, en, hP', hl, hmem, hgeo, hstD, hstG, hhead, henD, hD, hG, hlast, hne', hP_i⟩ :=
      leftmostGeodesic_spec_pos hne hlen h0
    rw [hP'] at hP
    obtain rfl := Option.some.inj hP
    exact ⟨st, en, hstD, henD, hhead, by rw [hl]; exact hlast, fun i hi => hne' i (by omega)⟩

end Final

end DirectedUST.Internal
