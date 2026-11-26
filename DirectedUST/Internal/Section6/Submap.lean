module

public import DirectedUST.Internal.Section6.ClassesSdp
public import DirectedUST.Internal.Section6.Busemann69
public import DirectedUST.Internal.Section5.StepRelations
public import DirectedUST.Internal.Section4.Stages
public import DirectedUST.Infrastructure.Walk.IIDShift

/-!
# Submap monotonicity and stationarity of prefix distances (packet S6-B, (6.15)-(6.16))

* `sdp_prefix_uVtx_le_drop`: for `i ≤ j ≤ n`, `sdp_{m_n}(u_i, u_j) ≤ sdp_{(prefix j).drop i}(u_0, u_{j-i})`:
  first the monotonicity of the prefix maps in `n` (`arr_prefix_mono`), then the window comparison
  `sdp_uVtx_drop_le` (`TimeModel.path_up`);
* `walkLaw_map_prefixList_drop`: the law of `(prefixList ω j).drop i` equals that of
  `prefixList ω (j - i)` (`prefixList_drop` and the shift invariance of the i.i.d. law).
-/

@[expose] public section

open MeasureTheory DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk
open scoped ENNReal

namespace DirectedUST.Internal

/-- Paths of the map of the prefix `m` are paths of the map of the prefix `n ≥ m` between the same
vertex ids, with the same length. -/
theorem exists_path_prefix_mono (Z : ℕ → Step) {m n : ℕ} (h : m ≤ n)
    {a b : MullinVertex (prefixList Z m)} (p : Quiver.Path a b)
    (a' : MullinVertex (prefixList Z n)) (ha : a'.val = a.val) :
    ∀ b' : MullinVertex (prefixList Z n), b'.val = b.val →
      ∃ q : Quiver.Path a' b', q.length = p.length := by
  induction p with
  | nil =>
    intro b' hb
    have : a' = b' := mullinVertex_ext' (ha.trans hb.symm)
    subst this
    exact ⟨Quiver.Path.nil, rfl⟩
  | @cons c d p e ih =>
    intro b' hb
    obtain ⟨x, hx, htl, hhd⟩ := e
    obtain ⟨q, hq⟩ := ih (⟨c.val, isVert_mono Z h c.property⟩ : MullinVertex (prefixList Z n)) rfl
    obtain ⟨h1, h2, h3⟩ := orientation_prefix_stable Z h hx
    refine ⟨q.cons ⟨x, h1, ?_, ?_⟩, by rw [Quiver.Path.length_cons, Quiver.Path.length_cons, hq]⟩
    · exact h2.trans htl
    · exact h3.trans (hhd.trans hb.symm)

theorem uVtx_prefix_val (Z : ℕ → Step) {i m n : ℕ} (hi : i ≤ m) (hm : m ≤ n) :
    (uVtx (prefixList Z n) i).val = (uVtx (prefixList Z m) i).val := by
  simp only [uVtx_val]
  unfold uIdx uV
  rw [prefixList_take' Z (hi.trans hm), prefixList_take' Z hi]

/-- Distances between the vertices `u_i`, `u_j` (`i, j ≤ m ≤ n`) only decrease from the prefix `m`
to the prefix `n`. -/
theorem sdp_prefix_uVtx_mono (Z : ℕ → Step) {i j m n : ℕ} (hi : i ≤ m) (hj : j ≤ m) (hm : m ≤ n) :
    DirectedDistances.sdp (uVtx (prefixList Z n) i) (uVtx (prefixList Z n) j) ≤
      DirectedDistances.sdp (uVtx (prefixList Z m) i) (uVtx (prefixList Z m) j) := by
  refine le_iInf fun p => ?_
  obtain ⟨q, hq⟩ := exists_path_prefix_mono Z hm p (uVtx (prefixList Z n) i)
    (uVtx_prefix_val Z hi hm) (uVtx (prefixList Z n) j) (uVtx_prefix_val Z hj hm)
  exact (DirectedDistances.sdp_le_length q).trans (by exact_mod_cast hq.le)

/-- **Submap monotonicity** ((6.15)): for `i ≤ j ≤ n`,
`sdp_{m_n}(u_i, u_j) ≤ sdp_{(prefix j).drop i}(u_0, u_{j-i})`. -/
theorem sdp_prefix_uVtx_le_drop (Z : ℕ → Step) {i j n : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    DirectedDistances.sdp (uVtx (prefixList Z n) i) (uVtx (prefixList Z n) j) ≤
      DirectedDistances.sdp (uVtx ((prefixList Z j).drop i) 0)
        (uVtx ((prefixList Z j).drop i) (j - i)) := by
  have hlen : ((prefixList Z j).drop i).length = j - i := by
    rw [List.length_drop, prefixList_length]
  have h1 := sdp_prefix_uVtx_mono Z hij le_rfl hjn
  have h2 := sdp_uVtx_drop_le (prefixList Z j) (c := i) (by rw [prefixList_length]; exact hij)
    (s := 0) (t := j - i) (by omega) (by omega)
  rw [Nat.add_zero, Nat.add_sub_cancel' hij] at h2
  exact h1.trans h2

/-- **Submap monotonicity** ((6.15)) in the `sdpEnds` / `MullinVertex.u` notation: for
`i ≤ j ≤ n`, `sdp_{m_n}(u_i, u_j) ≤ sdp_{(prefix j).drop i}(u_0, u_{j-i})`. -/
theorem sdpE_prefix_u_le_sdpEnds_drop (Z : ℕ → Step) (n : ℕ)
    (i j : Fin ((prefixList Z n).length + 1)) (hij : i ≤ j) :
    sdpE (MullinVertex.u (prefixList Z n) i) (MullinVertex.u (prefixList Z n) j) ≤
      sdpEnds ((prefixList Z j.val).drop i.val) := by
  have hjn : j.val ≤ n := by
    have := j.isLt; have h := prefixList_length Z n; omega
  have hu : ∀ t : Fin ((prefixList Z n).length + 1),
      MullinVertex.u (prefixList Z n) t = uVtx (prefixList Z n) t.val :=
    fun t => mullinVertex_ext' (by rw [mullinVertex_u_val]; rfl)
  rw [hu, hu, sdpEnds_eq_sdpE_uVtx, List.length_drop, prefixList_length Z j.val]
  simp only [sdpE]
  exact_mod_cast sdp_prefix_uVtx_le_drop Z (Fin.le_def.1 hij) hjn

/-- **Stationarity** ((6.16)): the law of `(prefixList ω j).drop i` is that of
`prefixList ω (j - i)`. -/
theorem walkLaw_map_prefixList_drop (i j : ℕ) :
    walkLaw.map (fun ω => (prefixList ω j).drop i) =
      walkLaw.map (fun ω => prefixList ω (j - i)) := by
  by_cases hij : i ≤ j
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [Nat.add_sub_cancel_left]
    have h1 : (fun ω : ℕ → Step => (prefixList ω (i + m)).drop i) =
        (fun ω => prefixList ω m) ∘ shiftN i := by
      funext ω; exact prefixList_drop ω i m
    rw [h1, ← Measure.map_map (measurable_prefixList m) (measurable_shiftN i)]
    congr 1
    exact (measurePreserving_shiftN uniformStep i).map_eq
  · have h1 : (fun ω : ℕ → Step => (prefixList ω j).drop i) = fun _ => [] := by
      funext ω; apply List.drop_eq_nil_of_le; rw [prefixList_length]; omega
    have h2 : (fun ω : ℕ → Step => prefixList ω (j - i)) = fun _ => [] := by
      funext ω; rw [show j - i = 0 by omega]; rfl
    rw [h1, h2]

end DirectedUST.Internal
