module

public import DirectedUST.Infrastructure.Mullin.Generic.OrbCount
public import DirectedUST.Frozen.MullinMap.MData_IsMullin

/-!
# Redirecting one dart: orbit counts and chains (packet PR3)

Abstract list-level lemmas for the one-corner surgery of the Mullin procedure: a function `f`
is changed by sending the (unique) preimage of `c` to a fresh dart `n` and `n` to `c`.
-/

@[expose] public section

namespace DirectedUST.Mullin

open DirectedUST

variable {D : Type} [DecidableEq D]

/-- The orbit count depends on the dart list only up to permutation. -/
theorem orbCount_perm {m m' : MData D} {f : D → D} (hp : m.dom.Perm m'.dom) (hnd : m.dom.Nodup)
    (hf : PermOn m f) : m'.orbCount f = m.orbCount f := by
  have hnd' : m'.dom.Nodup := hp.nodup_iff.1 hnd
  let e : {d // d ∈ m.dom} ≃ {d // d ∈ m'.dom} :=
    Equiv.subtypeEquivRight (fun x => hp.mem_iff)
  rw [orbCount_of_equiv hnd' e hf.toPerm (fun o => rfl), orbCount_eq_cycCount hnd hf]

theorem PermOn.surj' {m : MData D} {f : D → D} (hf : PermOn m f) {y : D} (hy : y ∈ m.dom) :
    ∃ x ∈ m.dom, f x = y := by
  obtain ⟨p, hp, -, hfix⟩ := hf.exists_period hy
  refine ⟨f^[p - 1] y, hf.iterate_mem hy _, ?_⟩
  rw [← Function.iterate_succ_apply' f (p - 1) y]
  have : (p - 1).succ = p := by omega
  rw [this]; exact hfix

/-- The function obtained from `f` by redirecting the preimage of `c` to the fresh dart `n`
(and sending `n` to `c`). -/
def redir (f : D → D) (c n : D) (d : D) : D := if d = n then c else if f d = c then n else f d

theorem redir_old {f : D → D} {c n d : D} (hd : d ≠ n) :
    redir f c n d = if f d = c then n else f d := by simp [redir, hd]

theorem redir_new (f : D → D) (c n : D) : redir f c n n = c := by simp [redir]

theorem orbCount_dom_eq {m m' : MData D} {f : D → D} (h : m'.dom = m.dom) :
    m'.orbCount f = m.orbCount f := by
  have hk : m'.orbKey f = m.orbKey f := funext fun x => by simp only [MData.orbKey, MData.orbit, h]
  unfold MData.orbCount
  rw [h, hk]

theorem PermOn.of_perm {m m' : MData D} {f : D → D} (hp : m.dom.Perm m'.dom) (hf : PermOn m f) :
    PermOn m' f :=
  ⟨fun d hd => hp.mem_iff.1 (hf.1 d (hp.mem_iff.2 hd)), fun d hd e he h =>
    hf.2 d (hp.mem_iff.2 hd) e (hp.mem_iff.2 he) h⟩

theorem PermOn.congr_fun {m : MData D} {f g : D → D} (hf : PermOn m f)
    (h : ∀ d ∈ m.dom, f d = g d) : PermOn m g :=
  ⟨fun d hd => (h d hd) ▸ hf.1 d hd, fun d hd e he hh =>
    hf.2 d hd e he (by rw [h d hd, h e he]; exact hh)⟩

theorem orbCount_congr_fun {m : MData D} {f g : D → D} (hnd : m.dom.Nodup) (hf : PermOn m f)
    (h : ∀ d ∈ m.dom, f d = g d) : m.orbCount g = m.orbCount f := by
  have hg := hf.congr_fun h
  rw [orbCount_eq_cycCount hnd hf, orbCount_eq_cycCount hnd hg]
  congr 1
  ext x
  simp [PermOn.toPerm_apply_coe, h x.1 x.2]

/-- Redirecting the preimage of `c` to a fresh dart keeps the permutation property and the number
of orbits. -/
theorem redir_perm {m m' : MData D} {f f' : D → D} (hnd : m.dom.Nodup) (hf : PermOn m f)
    {c n : D} (hc : c ∈ m.dom) (hn : n ∉ m.dom) (hdom : m'.dom = m.dom ++ [n])
    (hold' : ∀ d ∈ m.dom, f' d = redir f c n d) (hnew : f' n = c) :
    PermOn m' f' ∧ m'.orbCount f' = m.orbCount f ∧
      ∃ a ∈ m.dom, f a = c ∧ f' a = n ∧ ∀ d ∈ m.dom, d ≠ a → f' d = f d := by
  obtain ⟨a, ha, hfa⟩ := hf.surj' hc
  have hne : ∀ d ∈ m.dom, d ≠ n := fun d hd h => hn (h ▸ hd)
  have hold : ∀ d ∈ m.dom, d ≠ a → f' d = f d := by
    intro d hd hda
    rw [hold' d hd, redir_old (hne d hd)]
    have : f d ≠ c := fun h => hda (hf.2 d hd a ha (h.trans hfa.symm))
    simp [this]
  have hna : f' a = n := by rw [hold' a ha, redir_old (hne a ha)]; simp [hfa]
  have hnn : f' n = f a := by rw [hnew, hfa]
  refine ⟨permOn_insert_after hf hdom hn ha hold hna hnn, ?_, a, ha, hfa, hna, hold⟩
  exact orbCount_insert_after hnd hf hdom hn ha hold hna hnn

/-- The same for a dart list that is only a permutation of `dom ++ [n]`. -/
theorem redir_perm_perm {m m' : MData D} {f f' : D → D} (hnd : m.dom.Nodup) (hf : PermOn m f)
    {c n : D} (hc : c ∈ m.dom) (hn : n ∉ m.dom) (hdom : m'.dom.Perm (m.dom ++ [n]))
    (hold' : ∀ d ∈ m.dom, f' d = redir f c n d) (hnew : f' n = c) :
    PermOn m' f' ∧ m'.orbCount f' = m.orbCount f ∧
      ∃ a ∈ m.dom, f a = c ∧ f' a = n ∧ ∀ d ∈ m.dom, d ≠ a → f' d = f d := by
  let m1 : MData D := { m' with dom := m.dom ++ [n] }
  obtain ⟨h1, h2, h3⟩ := redir_perm (m' := m1) hnd hf hc hn rfl hold' hnew
  refine ⟨h1.of_perm hdom.symm, ?_, h3⟩
  rw [← h2]
  exact orbCount_perm (m := m1) (m' := m') hdom.symm ((hdom.nodup_iff).1 |> fun _ => by
    exact (List.nodup_append.2 ⟨hnd, List.nodup_singleton n, fun a ha b hb hab => by
      simp only [List.mem_singleton] at hb; subst hb; exact hn (hab ▸ ha)⟩)) h1

end DirectedUST.Mullin
