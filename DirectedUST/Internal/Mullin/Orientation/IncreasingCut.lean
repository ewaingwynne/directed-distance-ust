module

public import DirectedUST.Infrastructure.Mullin.Orientation.IncreasingPath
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

/-- A simple path of the infinite map from a vertex of `m_{0,T}` whose only possible visit of the
cut vertex `u_T` is its end is a path of the stage `T` with the same vertices. -/
theorem cut_path_lift (Z : ℕ → Step) {T : ℕ} (hT : IsCriticalAt (prefixList Z T))
    {a : FutureVertex Z} (ha : IsVert (prefixList Z T) a.val) :
    ∀ {c : FutureVertex Z} (p : Quiver.Path a c), p.vertices.Nodup →
      (∀ v ∈ p.vertices, v.val = (MullinTriangulation.ofWalk (prefixList Z T)).u → v = c) →
      ∃ (c' : MullinVertex (prefixList Z T))
        (q : Quiver.Path (⟨a.val, ha⟩ : MullinVertex (prefixList Z T)) c'),
        c'.val = c.val ∧ q.length = p.length ∧
        q.vertices.map (fun v => v.val) = p.vertices.map (fun v => v.val) := by
  intro c p
  induction p with
  | nil => intro _ _; exact ⟨⟨a.val, ha⟩, Quiver.Path.nil, rfl, rfl, rfl⟩
  | @cons c' c p e ih =>
    intro hnd hu
    rw [Quiver.Path.vertices_cons, List.concat_eq_append, List.nodup_append] at hnd
    obtain ⟨hp, -, hdis⟩ := hnd
    have hc : c ∉ p.vertices := fun hmem => hdis c hmem c (by simp) rfl
    have hnou : ∀ v ∈ p.vertices, v.val ≠ (MullinTriangulation.ofWalk (prefixList Z T)).u :=
      fun v hv he => hc (hu v ((Quiver.Path.mem_vertices_cons p e).2 (Or.inl hv)) he ▸ hv)
    obtain ⟨d', q, hd', hql, hqv⟩ := ih hp (fun v hv he => absurd he (hnou v hv))
    have hc'V : IsVert (prefixList Z T) c'.val := by rw [← hd']; exact d'.property
    have hc'u := hnou c' p.end_mem_vertices
    have hcV : IsVert (prefixList Z T) c.val := by
      by_contra hcon
      exact hc'u (arrow_leave Z hT hc'V hcon e)
    have hne : c'.val ≠ c.val := fun he => hc (FutureVertex.ext_val he ▸ p.end_mem_vertices)
    obtain ⟨N, hN⟩ := (nonempty_hom_iff Z c' c).1 ⟨e⟩
    have harr : Arr (prefixList Z T) c'.val c.val := by
      rcases Nat.le_total T N with h | h
      · exact arr_restrict_critical Z hT h hN hc'V hcV hne
      · exact arr_prefix_mono Z h hN
    obtain ⟨x, hx, hxt, hxh⟩ := harr
    refine ⟨⟨c.val, hcV⟩, q.cons ⟨x, hx, by rw [hd']; exact hxt, hxh⟩, rfl, ?_, ?_⟩
    · simp [Quiver.Path.length_cons, hql]
    · simp [Quiver.Path.vertices_cons, hqv]

/-- **Lemma 2.13 at a cut time, time form of the start.**  A simple path of the infinite directed
map from `u_β`, `β` a start time of the stage `T` (a cut time or a purple time), to the cut vertex
`u_T` of a critical time `T` is a simple path of `(m_{0,T}, E_{0,T})` and its time pairs
increase. -/
theorem lemma_2_13_cut_of_startTime (Z : ℕ → Step) {T : ℕ} (hT : IsCriticalAt (prefixList Z T))
    {a : FutureVertex Z} {β : ℕ} (hβ : IsStartTime (prefixList Z T) β)
    (hβa : uAt (prefixList Z T) β = a.val)
    (p : Quiver.Path a (uVert Z T)) (hsimple : p.vertices.Nodup) :
    ∃ (a' b' : MullinVertex (prefixList Z T)) (q : Quiver.Path a' b'),
      a'.val = a.val ∧ b'.val = (uVert Z T).val ∧ q.length = p.length ∧ q.vertices.Nodup ∧
      ((pathDarts q).map (tpair (prefixList Z T))).IsChain (fun u v => u.2 ≤ v.1) := by
  have haV : IsVert (prefixList Z T) a.val := by
    rw [← hβa]; exact Or.inr (uIdx_red (prefixList Z T) β)
  obtain ⟨c', q, hc', hql, hqv⟩ := cut_path_lift Z hT haV p hsimple
    (fun v _ he => FutureVertex.ext_val (he.trans (uVert_val Z T).symm))
  have hqnd : q.vertices.Nodup := by
    have h1 : (p.vertices.map (fun v => v.val)).Nodup :=
      hsimple.map (fun v w h => FutureVertex.ext_val h)
    rw [← hqv] at h1
    exact List.Nodup.of_map _ h1
  refine ⟨_, c', q, rfl, hc', hql, hqnd, ?_⟩
  refine (lemma_2_13_of_startTime (prefixList Z T) q hqnd hβ hβa ?_).1
  rw [hc', uVert_val, ← uAt_length]
  exact timeTarget_apex _

/-- **Lemma 2.13 at a cut time, yellow start** (the consumer form of Lemma 3.11 for the starts
`x_k`, `k ≤ 0`).  A simple path of the infinite directed map from a vertex of
`{x¹} ∪ (yellow arc)` of `m_{0,T}` to the cut vertex `u_T` of a critical time `T` is a simple path
of `(m_{0,T}, E_{0,T})` and its time pairs increase. -/
theorem lemma_2_13_cut_yellow (Z : ℕ → Step) {T : ℕ} (hT : IsCriticalAt (prefixList Z T))
    (hT1 : 1 ≤ T) {a : FutureVertex Z}
    (ha : a.val = (MullinTriangulation.ofWalk (prefixList Z T)).tailM
        (MullinTriangulation.ofWalk (prefixList Z T)).toData.c1 ∨
      a.val ∈ (MullinTriangulation.ofWalk (prefixList Z T)).toData.lowerLeft.flatMap fun x =>
        [(MullinTriangulation.ofWalk (prefixList Z T)).tailM x,
          (MullinTriangulation.ofWalk (prefixList Z T)).headM x])
    (p : Quiver.Path a (uVert Z T)) (hsimple : p.vertices.Nodup) :
    ∃ (a' b' : MullinVertex (prefixList Z T)) (q : Quiver.Path a' b'),
      a'.val = a.val ∧ b'.val = (uVert Z T).val ∧ q.length = p.length ∧ q.vertices.Nodup ∧
      ((pathDarts q).map (tpair (prefixList Z T))).IsChain (fun u v => u.2 ≤ v.1) := by
  have hxs : prefixList Z T ≠ [] := by
    intro h
    have := prefixList_length Z T
    rw [h] at this
    simp at this
    omega
  obtain ⟨β, hβ, hβa⟩ := yellow_start_recordLow hxs ha
  exact lemma_2_13_cut_of_startTime Z hT (Or.inl hβ.isCutTime) hβa p hsimple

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
