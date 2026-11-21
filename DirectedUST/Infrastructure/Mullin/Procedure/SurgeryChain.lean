module

public import DirectedUST.Infrastructure.Mullin.Procedure.PopWF
public import DirectedUST.Infrastructure.Mullin.Procedure.Lookup

/-!
# Chain lemmas for `nextFrom` under a one-corner surgery

Generic facts about the probe chain `rotCW`, `nfStop`, `nextFrom` of a well-formed triangulation, used
by the one-step surgery lemmas.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {s s' : MullinTriangulation}

/-- A `nextFrom` that has not stopped at the first probe equals the `nextFrom` of the probed dart. -/
theorem WF.nextFrom_shift (hs : WF s) (hE : 2 ≤ s.edges.length) {e : ℕ}
    (he : e < 2 * s.edges.length) (hred : s.vred[s.dtail e]! = true)
    (hn : s.nfStop (s.rotCW e) = none) : s.nextFrom e = s.nextFrom (s.rotCW e) := by
  obtain ⟨l1, t1⟩ := hs.rotCW_spec he
  have hred1 : s.vred[s.dtail (s.rotCW e)]! = true := by rw [t1]; exact hred
  rcases hs.nextFrom_stop hE he hred with ⟨r, h1, -⟩ | ⟨-, r, h1, h⟩ | ⟨-, h2, r, h3, h⟩
  · rw [hn] at h1; exact absurd h1 (by simp)
  · rw [h, nextFrom_of_stop1 s (s.rotCW e) h1]
  · rw [h, nextFrom_of_stop2 s (s.rotCW e) h2 h3]

/-- The chain lemma: a one-corner surgery changes `nextFrom` only for the darts whose probe chain
passes through the dart `e0`, whose rotation image is the old active dart `a`. -/
theorem sig_chain (hs : WF s) (hE : 2 ≤ s.edges.length)
    {e0 a : ℕ} {X : MDart} (he0 : e0 < 2 * s.edges.length)
    (he0r : s.vred[s.dtail e0]! = true) (hrot : s.rotCW e0 = a) (hna : s.nfStop a = none)
    (hAg : ∀ f, f < 2 * s.edges.length → s.vred[s.dtail f]! = true → f ≠ e0 →
      s'.rotCW f = s.rotCW f ∧ s'.nfStop (s.rotCW f) = s.nfStop (s.rotCW f))
    (hnew : s'.nfStop (s'.rotCW e0) = some X ∨
      (s'.nfStop (s'.rotCW e0) = none ∧ s'.nfStop (s'.rotCW (s'.rotCW e0)) = some X))
    {f : ℕ} (hf : f < 2 * s.edges.length) (hfr : s.vred[s.dtail f]! = true) :
    (s'.nextFrom f = s.nextFrom f ∧
      ¬ (f = e0 ∨ (s.nfStop (s.rotCW f) = none ∧ s.rotCW f = e0))) ∨
    ((f = e0 ∨ (s.nfStop (s.rotCW f) = none ∧ s.rotCW f = e0)) ∧
      s.nextFrom f = s.nextFrom a ∧ s'.nextFrom f = X) := by
  have ha : a < 2 * s.edges.length := by rw [← hrot]; exact (hs.rotCW_spec he0).1
  have har : s.vred[s.dtail a]! = true := by rw [← hrot, (hs.rotCW_spec he0).2]; exact he0r
  have hsh0 : s.nextFrom e0 = s.nextFrom a := by
    have := hs.nextFrom_shift hE he0 he0r (by rw [hrot]; exact hna)
    rwa [hrot] at this
  by_cases hfe : f = e0
  · subst hfe
    right
    refine ⟨Or.inl rfl, hsh0, ?_⟩
    rcases hnew with h1 | ⟨h1, h2⟩
    · exact nextFrom_of_stop1 s' f h1
    · exact nextFrom_of_stop2 s' f h1 h2
  obtain ⟨hr1, hn1⟩ := hAg f hf hfr hfe
  obtain ⟨l1, t1⟩ := hs.rotCW_spec hf
  have hred1 : s.vred[s.dtail (s.rotCW f)]! = true := by rw [t1]; exact hfr
  rcases hs.nextFrom_stop hE hf hfr with ⟨r, h1, h⟩ | ⟨h1, r, h2, h⟩ | ⟨h1, h2, r, h3, h⟩
  · left
    refine ⟨?_, ?_⟩
    · rw [h]; exact nextFrom_of_stop1 s' f (by rw [hr1, hn1, h1])
    · rintro (h' | ⟨h', -⟩)
      · exact hfe h'
      · rw [h1] at h'; exact absurd h' (by simp)
  · by_cases hg : s.rotCW f = e0
    · exfalso
      rw [hg, hrot, hna] at h2; exact absurd h2 (by simp)
    obtain ⟨hr2, hn2⟩ := hAg _ l1 hred1 hg
    left
    refine ⟨?_, ?_⟩
    · rw [h]
      exact nextFrom_of_stop2 s' f (by rw [hr1, hn1, h1]) (by rw [hr1, hr2, hn2, h2])
    · rintro (h' | ⟨-, h'⟩)
      · exact hfe h'
      · exact hg h'
  · obtain ⟨l2, t2⟩ := hs.rotCW_spec l1
    have hred2 : s.vred[s.dtail (s.rotCW (s.rotCW f))]! = true := by rw [t2, t1]; exact hfr
    by_cases hg2 : s.rotCW (s.rotCW f) = e0
    · exfalso
      rw [hg2, hrot, hna] at h3; exact absurd h3 (by simp)
    by_cases hg : s.rotCW f = e0
    · -- chain f -> e0 -> a -> r1 -> ...
      right
      refine ⟨Or.inr ⟨h1, hg⟩, ?_⟩
      have hrf : s'.rotCW f = e0 := by rw [hr1, hg]
      have hnf : s'.nfStop (s'.rotCW f) = none := by rw [hr1, hn1, h1]
      have hsh : s.nextFrom f = s.nextFrom a := by
        have e1 := hs.nextFrom_shift hE hf hfr h1
        rw [hg] at e1
        rw [e1, hsh0]
      refine ⟨hsh, ?_⟩
      have hrr : s'.rotCW (s'.rotCW f) = s'.rotCW e0 := by rw [hrf]
      rcases hnew with h1' | ⟨h1', h2'⟩
      · exact nextFrom_of_stop2 s' f hnf (by rw [hrr]; exact h1')
      · exact nextFrom_of_stop3 s' f hnf (by rw [hrr]; exact h1')
          (by rw [hrr]; exact h2')
    · obtain ⟨hr2, hn2⟩ := hAg _ l1 hred1 hg
      obtain ⟨hr3, hn3⟩ := hAg _ l2 hred2 hg2
      left
      refine ⟨?_, ?_⟩
      · rw [h]
        exact nextFrom_of_stop3 s' f (by rw [hr1, hn1, h1]) (by rw [hr1, hr2, hn2, h2])
          (by rw [hr1, hr2, hr3, hn3, h3])
      · rintro (h' | ⟨-, h'⟩)
        · exact hfe h'
        · exact hg h'

/-- The active dart itself never passes through `e0` in the sense of `sig_chain`. -/
theorem chain_not_hit_act (hs : WF s) (hE : 2 ≤ s.edges.length) {e0 a : ℕ}
    (ha : a < 2 * s.edges.length) (har : s.vred[s.dtail a]! = true) (hrot : s.rotCW e0 = a)
    (hna : s.nfStop a = none) :
    ¬ (a = e0 ∨ (s.nfStop (s.rotCW a) = none ∧ s.rotCW a = e0)) := by
  rintro (h | ⟨h1, h2⟩)
  · subst h
    refine hs.not_three_none hE ha har ⟨?_, ?_, ?_⟩ <;> simp [hrot, hna]
  · refine hs.not_three_none hE ha har ⟨h1, ?_, ?_⟩
    · rw [h2, hrot]; exact hna
    · rw [h2, hrot, h2]; rw [h2] at h1; exact h1

/-- The chain lemma for a surgery that only inserts a neutral hop on the way to the stop `r0`:
the old chain passes through `e0 -> r0` (a stop with value `X`), the new chain through
`e0 -> a' -> r0`.  Then `nextFrom` is unchanged for every old dart. -/
theorem sig_chain_same {s s' : MullinTriangulation} (hs : WF s) (hs' : WF s')
    (hE : 2 ≤ s.edges.length) (hE' : 2 ≤ s'.edges.length)
    {e0 r0 a' : ℕ} {X : MDart} (hrot : s.rotCW e0 = r0) (hp : s.nfStop r0 = some X)
    (hAg : ∀ f, f < 2 * s.edges.length → s.vred[s.dtail f]! = true → f ≠ e0 →
      s'.rotCW f = s.rotCW f ∧ s'.nfStop (s.rotCW f) = s.nfStop (s.rotCW f))
    (hred' : ∀ f, f < 2 * s.edges.length → s.vred[s.dtail f]! = true →
      s'.vred[s'.dtail f]! = true)
    (hlt' : ∀ f, f < 2 * s.edges.length → f < 2 * s'.edges.length)
    (hnew1 : s'.rotCW e0 = a') (hna' : s'.nfStop a' = none) (hrot' : s'.rotCW a' = r0)
    (hnp : s'.nfStop r0 = some X) {f : ℕ} (hf : f < 2 * s.edges.length)
    (hfr : s.vred[s.dtail f]! = true) : s'.nextFrom f = s.nextFrom f := by
  by_cases hfe : f = e0
  · subst hfe
    rw [nextFrom_of_stop1 s f (by rw [hrot]; exact hp)]
    exact nextFrom_of_stop2 s' f (by rw [hnew1]; exact hna') (by rw [hnew1, hrot']; exact hnp)
  obtain ⟨hr1, hn1⟩ := hAg f hf hfr hfe
  obtain ⟨l1, t1⟩ := hs.rotCW_spec hf
  have hred1 : s.vred[s.dtail (s.rotCW f)]! = true := by rw [t1]; exact hfr
  rcases hs.nextFrom_stop hE hf hfr with ⟨r, h1, h⟩ | ⟨h1, r, h2, h⟩ | ⟨h1, h2, r, h3, h⟩
  · rw [h]; exact nextFrom_of_stop1 s' f (by rw [hr1, hn1, h1])
  · rw [h]
    by_cases hg : s.rotCW f = e0
    · -- old: f -> e0 -> r0 (stop); new: f -> e0 -> a' -> r0
      rw [hg, hrot, hp] at h2
      have hrX : r = X := (Option.some.inj h2).symm
      subst hrX
      exact nextFrom_of_stop3 s' f (by rw [hr1, hn1, h1]) (by rw [hr1, hg, hnew1]; exact hna')
        (by rw [hr1, hg, hnew1, hrot']; exact hnp)
    · obtain ⟨hr2, hn2⟩ := hAg _ l1 hred1 hg
      exact nextFrom_of_stop2 s' f (by rw [hr1, hn1, h1]) (by rw [hr1, hr2, hn2, h2])
  · rw [h]
    obtain ⟨l2, t2⟩ := hs.rotCW_spec l1
    have hred2 : s.vred[s.dtail (s.rotCW (s.rotCW f))]! = true := by rw [t2, t1]; exact hfr
    by_cases hg : s.rotCW f = e0
    · exfalso
      rw [hg, hrot, hp] at h2; exact absurd h2 (by simp)
    obtain ⟨hr2, hn2⟩ := hAg _ l1 hred1 hg
    by_cases hg2 : s.rotCW (s.rotCW f) = e0
    · exfalso
      refine hs'.not_three_none hE' (hlt' f hf) (hred' f hf hfr) ⟨?_, ?_, ?_⟩
      · rw [hr1, hn1, h1]
      · rw [hr1, hr2, hn2, h2]
      · rw [hr1, hr2, hg2, hnew1, hna']
    · obtain ⟨hr3, hn3⟩ := hAg _ l2 hred2 hg2
      exact nextFrom_of_stop3 s' f (by rw [hr1, hn1, h1]) (by rw [hr1, hr2, hn2, h2])
        (by rw [hr1, hr2, hr3, hn3, h3])

end DirectedUST.Mullin
