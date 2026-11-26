module

public import DirectedUST.Internal.Mullin.Orientation.IncreasingPath
public import DirectedUST.Infrastructure.Mullin.Infinite.MonotoneCritical
public import DirectedUST.Internal.Thm15.Core
public import DirectedUST.Frozen.MullinMap.MullinVertex_u
public import DirectedDistances.DirectedPath.Extremal

/-!
# Lemma 2.13 at a cut time of the infinite map, and along a geodesic `u_0 → u_n` (packet TP6a-F)

* `cut_path_lift`: a simple path of the infinite directed map `(m_{0,∞}, E_{0,∞})` that starts in
  `m_{0,T}` (`T` a critical time) and ends at the cut vertex `u_T` is a path of `(m_{0,T}, E_{0,T})`
  with the same vertices (`arrow_leave`, `arr_restrict_critical`, `arr_prefix_mono`);
* `lemma_2_13_cut_of_startTime`, `lemma_2_13_cut_yellow`: Lemma 2.13 for such a path (the form
  consumed by Lemma 3.11; yellow starts are the `x_k`, `k ≤ 0`, and the starts `x_k`, `k > 0`,
  are `u_c` for strict record-low times `c` of `R`, which are purple times);
* `isShortest_vertices_nodup`: a shortest path of a quiver is simple;
* `geodesic_tpair_chain`: the time chain of a geodesic `u_0 → u_n` of `(m_n, E_n)`, the interface of
  Proposition 7.1 (b) (`SEC7-design` §3.3) in time-pair form.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST DirectedUST.Internal DirectedDistances

/-! ### Paths to the cut vertex stay in `m_{0,T}` -/

/-! ### Geodesics from `u_0` to `u_n` -/

/-- A shortest path of a quiver does not repeat a vertex. -/
theorem isShortest_vertices_nodup {V : Type*} [Quiver V] {a : V} :
    ∀ {b : V} (p : Quiver.Path a b), IsShortest p → p.vertices.Nodup := by
  intro b p
  induction p with
  | nil => intro _; simp
  | @cons b c p e ih =>
    intro hs
    have hps : IsShortest p := fun q => by
      have := hs (q.cons e)
      simp only [Quiver.Path.length_cons] at this
      omega
    rw [Quiver.Path.vertices_cons, List.concat_eq_append, List.nodup_append]
    refine ⟨ih hps, by simp, ?_⟩
    intro v hv w hw
    simp only [List.mem_singleton] at hw
    subst hw
    intro hvw
    subst hvw
    obtain ⟨p₁, p₂, rfl⟩ := p.exists_eq_comp_of_mem_vertices hv
    have := hs p₁
    simp only [Quiver.Path.length_cons, Quiver.Path.length_comp] at this
    omega

/-- A chain of arrows between vertices of `m_n` is a path of the quiver `MullinVertex xs`. -/
theorem path_of_rtg {xs : List Step} {a b : ℕ} (h : Relation.ReflTransGen (ArrV xs) a b)
    (a' b' : MullinVertex xs) (ha : a'.val = a) (hb : b'.val = b) :
    Nonempty (Quiver.Path a' b') := by
  induction h generalizing b' with
  | refl =>
    have : a' = b' := MullinVertex.eq_of_val (by rw [ha, hb])
    subst this
    exact ⟨Quiver.Path.nil⟩
  | @tail c d _ hcd ih =>
    obtain ⟨⟨x, hx, hxt, hxh⟩, hcV, -⟩ := hcd
    obtain ⟨q⟩ := ih ⟨c, hcV⟩ rfl
    exact ⟨q.cons ⟨x, hx, hxt, by rw [hb]; exact hxh⟩⟩

/-- `u_n` is reachable from `u_0` in `(m_n, E_n)` (along the boundary arc `ba`). -/
theorem reachable_u_zero_last (xs : List Step) (a b : MullinVertex xs) (ha : a.val = 0)
    (hb : b.val = (MullinTriangulation.ofWalk xs).u) : Nonempty (Quiver.Path a b) := by
  have hs := ofWalk_wf xs
  have h := (chain_reach xs (fun d hd => hs.isRY_lst hd) (MullinTriangulation.ofWalk xs).lst
    (MullinTriangulation.ofWalk xs).act (fun q hq => hq) hs.lchain).1
  rw [dhead_one_eq] at h
  exact path_of_rtg h a b ha hb

/-- **Time chain of a geodesic `u_0 → u_n`** (the interface of Proposition 7.1 (b), `SEC7-design`
§3.3, in time-pair form).  With `k = sdp(u_0, u_n)` there are times
`0 = b 0 ≤ a 1 < b 1 ≤ a 2 < … < b k ≤ a (k+1) = n` such that `u_{b j} = u_{a (j+1)}` and every
`(a j, b j)`, `1 ≤ j ≤ k`, is the time pair of an oriented dart of `m_n`. -/
theorem geodesic_tpair_chain (xs : List Step) :
    ∃ (k : ℕ) (a b : ℕ → ℕ),
      (k : ℕ∞) = sdp (MullinVertex.u xs 0) (MullinVertex.u xs (Fin.last _)) ∧
      b 0 = 0 ∧ a (k + 1) = xs.length ∧
      (∀ j, j ≤ k → b j ≤ a (j + 1)) ∧
      (∀ j, 1 ≤ j → j ≤ k → a j < b j ∧ b j ≤ xs.length) ∧
      (∀ j, j ≤ k → uAt xs (b j) = uAt xs (a (j + 1))) ∧
      (∀ j, 1 ≤ j → j ≤ k → ∃ x ∈ orientation xs, tpair xs x = (a j, b j)) := by
  have h0 : (MullinVertex.u xs 0).val = uAt xs 0 := mullinVertex_u_val xs 0
  have hn : (MullinVertex.u xs (Fin.last _)).val = uAt xs xs.length :=
    mullinVertex_u_val xs (Fin.last _)
  obtain ⟨p0⟩ := reachable_u_zero_last xs (MullinVertex.u xs 0) (MullinVertex.u xs (Fin.last _))
    (by rw [h0, uAt_zero]) (by rw [hn, uAt_length])
  obtain ⟨p, hp⟩ := exists_length_eq_sdp ⟨p0⟩
  have hsimple := isShortest_vertices_nodup p ((isShortest_iff_length_eq_sdp p).2 hp)
  obtain ⟨A, B, hT, hB0, hBk, -, hD⟩ :=
    exists_timePath (Or.inl (recordLow_zero xs).isCutTime) h0.symm p hsimple
  have hinc := hT.incr (by rw [hBk, hn]; exact timeTarget_apex xs)
  set k := p.length with hk
  have hA : ∀ i, i ≤ k → Function.update A (k + 1) xs.length i = A i := fun i hi =>
    Function.update_of_ne (by omega) _ _
  refine ⟨k, Function.update A (k + 1) xs.length, B, hp, hB0, Function.update_self .., ?_, ?_, ?_,
    ?_⟩
  · intro j hj
    rcases Nat.lt_or_eq_of_le hj with h | rfl
    · rw [hA (j + 1) (by omega)]; exact hinc j h
    · rw [Function.update_self]; exact hT.b_le le_rfl
  · intro j h1 h2
    rw [hA j h2]; exact hT.lt h1 h2
  · intro j hj
    rcases Nat.lt_or_eq_of_le hj with h | rfl
    · rw [hA (j + 1) (by omega)]; exact hT.link j h
    · rw [Function.update_self, hBk, hn]
  · intro j h1 h2
    rw [hA j h2]
    have hlen : j - 1 < ((pathDarts p).map (tpair xs)).length := by
      rw [List.length_map, pathDarts_length]; omega
    have hlen' : j - 1 < (pathDarts p).length := by rw [pathDarts_length]; omega
    refine ⟨(pathDarts p)[j - 1], mem_orientation_of_mem_pathDarts p (List.getElem_mem _), ?_⟩
    have e1 : ((pathDarts p).map (tpair xs))[j - 1] = tpair xs (pathDarts p)[j - 1] :=
      List.getElem_map _
    have e2 : ((pathDarts p).map (tpair xs))[j - 1]? =
        ((List.range p.length).map fun i => (A (i + 1), B (i + 1)))[j - 1]? := by rw [hD]
    rw [List.getElem?_eq_getElem hlen, e1, List.getElem?_map,
      List.getElem?_range (by omega : j - 1 < p.length)] at e2
    simp only [Option.map_some, Option.some.injEq] at e2
    rw [e2, show j - 1 + 1 = j by omega]

end DirectedUST.Mullin
