module

public import DirectedUST.Internal.Section6.Classes
public import DirectedUST.Internal.Lemma219.Vertex
public import DirectedUST.Internal.Lemma219.Dist
public import DirectedUST.Infrastructure.Mullin.Generic.TransportGeo
public import DirectedUST.Internal.Prop71.Vertex
public import DirectedUST.Infrastructure.Mullin.Orientation.IncreasingPath
public import DirectedUST.Frozen.Probability.SdpE

/-!
# The distance `sdp(u_0, u_k)` is constant on unmarked-isomorphism classes (packet S6-A)

`sdpEnds xs = sdpE (u_0) (u_k)` for the Mullin map of the walk `xs`.  `sdp_class_invariant`: if
`mullinMap xs` and `mullinMap ys` have isomorphic unmarked data then `sdpEnds xs = sdpEnds ys`.
Proof: `sdpEnds xs` is the length of the geodesic `x¹ → x²` of the intrinsic map
(`isGeo12_iff_dist'`), and geodesics are transported along unmarked isomorphisms
(`Transport.isGeo12_map_iff`).
-/

@[expose] public section

namespace DirectedUST.Internal

open DirectedUST DirectedUST.Mullin
open scoped ENNReal

/-- The directed distance `sdp(u_0, u_k)` of the Mullin map `m_k` of a walk of length `k`. -/
noncomputable def sdpEnds (xs : List Step) : ℝ≥0∞ :=
  sdpE (MullinVertex.u xs 0) (MullinVertex.u xs (Fin.last xs.length))

/-- `ℝ≥0∞`-valued reading of an optional distance (`none` = infinite). -/
def distE : Option ℕ → ℝ≥0∞
  | none => ⊤
  | some n => (n : ℝ≥0∞)

theorem uIdx_length (xs : List Step) : uIdx xs xs.length = (MullinTriangulation.ofWalk xs).u := by
  simp [uIdx, uV]

theorem sdpEnds_eq_distE (xs : List Step) :
    sdpEnds xs = distE (MullinVertex.dist xs 0 (MullinTriangulation.ofWalk xs).u) := by
  have h0 : MullinVertex.u xs 0 = ⟨0, Or.inl rfl⟩ :=
    MullinVertex.eq_of_val (by rw [mullinVertex_u_val]; exact uAt_zero xs)
  have hred := uIdx_red xs xs.length
  rw [uIdx_length] at hred
  have h1 : MullinVertex.u xs (Fin.last xs.length) = ⟨(MullinTriangulation.ofWalk xs).u, Or.inr hred⟩ :=
    MullinVertex.eq_of_val (by rw [mullinVertex_u_val]; exact uIdx_length xs)
  unfold sdpEnds
  rw [h0, h1]
  unfold MullinVertex.dist
  simp only [true_or, dite_true, hred, or_true]
  by_cases htop : DirectedDistances.sdp (⟨0, Or.inl rfl⟩ : MullinVertex xs)
      ⟨(MullinTriangulation.ofWalk xs).u, Or.inr hred⟩ = ⊤
  · simp [sdpE, htop, distE]
  · simp only [htop, ite_false, distE, sdpE]
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
    rw [← hn]; simp

theorem dist_of_iso {xs ys : List Step} (hxs : xs ≠ []) (hys : ys ≠ [])
    (h : (mullinMap xs).UnmarkedIso (mullinMap ys)) {n : ℕ}
    (hd : MullinVertex.dist xs 0 (MullinTriangulation.ofWalk xs).u = some n) :
    MullinVertex.dist ys 0 (MullinTriangulation.ofWalk ys).u = some n := by
  rw [mullinMap_ne_nil hxs, mullinMap_ne_nil hys] at h
  obtain ⟨f, hf⟩ := h
  have hm := (DirectedUST.prop_2_7.1 xs).1
  have hm' := (DirectedUST.prop_2_7.1 ys).1
  rw [mullinMap_ne_nil hxs] at hm
  rw [mullinMap_ne_nil hys] at hm'
  have T := Transport.of_isUnmarkedIso hm hm' hf
  obtain ⟨-, -, Q, hQ, hlen, -⟩ := (dist_eq_some_iff xs 0 _ n).1 hd
  have hG : IsGeo12 (MullinTriangulation.ofWalk xs).toData Q :=
    (isGeo12_iff_dist' hxs).2 ⟨hQ, by rw [hd, hlen]⟩
  have hdom := T.path_subset_dom hG.1
  have hG' := (T.isGeo12_map_iff hdom).2 hG
  obtain ⟨-, hd'⟩ := (isGeo12_iff_dist' hys).1 hG'
  rw [hd', List.length_map, hlen]

/-- **`sdp_class_invariant`**: `sdp(u_0, u_k)` is constant on unmarked-isomorphism classes of the
Mullin maps of walks. -/
theorem sdp_class_invariant {xs ys : List Step}
    (h : (mullinMap xs).UnmarkedIso (mullinMap ys)) : sdpEnds xs = sdpEnds ys := by
  by_cases hxs : xs = []
  · subst hxs
    by_cases hys : ys = []
    · subst hys; rfl
    · rw [mullinMap_nil, mullinMap_ne_nil hys] at h; simp [MMap.UnmarkedIso] at h
  · by_cases hys : ys = []
    · subst hys
      rw [mullinMap_nil, mullinMap_ne_nil hxs] at h; simp [MMap.UnmarkedIso] at h
    · have hm := (DirectedUST.prop_2_7.1 xs).1
      rw [mullinMap_ne_nil hxs] at hm
      have hsymm : (mullinMap ys).UnmarkedIso (mullinMap xs) := mmap_unmarkedIso_symm (by
        rw [mullinMap_ne_nil hxs]; exact hm) h
      rw [sdpEnds_eq_distE, sdpEnds_eq_distE]
      congr 1
      cases hdx : MullinVertex.dist xs 0 (MullinTriangulation.ofWalk xs).u with
      | some n => exact (dist_of_iso hxs hys h hdx).symm
      | none =>
        cases hdy : MullinVertex.dist ys 0 (MullinTriangulation.ofWalk ys).u with
        | none => rfl
        | some n => rw [dist_of_iso hys hxs hsymm hdy] at hdx; exact absurd hdx (by simp)

end DirectedUST.Internal
