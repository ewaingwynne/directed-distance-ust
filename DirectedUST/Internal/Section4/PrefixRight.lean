module

public import DirectedUST.Internal.Section4.PrefixRightValue

/-!
# PM-R: the left increments as a function of the prefix at `η_k` (packet S4C)

For `n = η_k`, `k ≥ 1`, and the shifted walk `ω' = θ_n ω`, the increments `D_j`, `j ≤ k`, of the
canonical Busemann function are a measurable function of the prefix `Z|[0,η_k]` and of finitely many
left increments `D'_0, D'_{-1}, …` of the shifted walk (`busemannFn_prefix_right`).

Proof (no topology beyond the walk-level Lemma 2.13):

* `path_split_right` (chain lemma): a simple path from an old start `u_t`, `t ≤ n`, to the apex
  consists of old darts, then new darts, handed over at a vertex `u_s = u_{n+a}`;
* `min_formula_right`: `d(u_t, u_{n+T'}) = min_{s} [d_{E_{0,n}}(u_t, u_s) + d'(x'_{-q_s}, u'_{T'})]`,
  `q_s = L(n) - L(s)`;
* `old_value_eq_right`, `value_new_left`, `value_eq_at_right`: the values `B(m') + Δ` for
  `m' ≤ k` (old, or new left vertices) are determined by the prefix and by `B'(-i)`, `i ≤ NB`;
* `prefix_right_det`: hence the increments; `busemannFn_prefix_right`: `Ψ` is read off by choice
  from the deterministic statement, using only the first `prefixDepthR w j` left increments, hence
  it is measurable.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory DirectedUST DirectedUST.Mullin DirectedUST.Infrastructure.Walk

namespace DirectedUST.Internal

/-- the largest level `max_a (L(n) - L(a))` of a prefix -/
def lvlBound (w : List Step) : ℕ :=
  (Finset.range (w.length + 1)).sup fun a => (Lpos w w.length - Lpos w a).toNat

/-- the number of left increments of the shifted walk on which `incr B j` can depend -/
def prefixDepthR (w : List Step) (j : ℤ) : ℕ := lvlBound w + (1 - j + Lpos w w.length).toNat

theorem lvl_le_lvlBound {w : List Step} {s : ℕ} (hs : s ∈ leftSet w) : lvl w s ≤ lvlBound w :=
  Finset.le_sup (f := fun a => (Lpos w w.length - Lpos w a).toNat)
    (Finset.mem_range.2 (by have := hs.1; omega))

/-- **PM-R, deterministic form**: two walks with the same prefix up to `η_k` and the same first
`prefixDepthR` left increments of the shifted walk have the same increments `D_j`, `j ≤ k`. -/
theorem prefix_right_det (ω₁ ω₂ : ℕ → Step) {k n : ℕ} (hk1 : 1 ≤ k)
    (hk₁ : hitTimeR ω₁ k = some n) (hk₂ : hitTimeR ω₂ k = some n)
    (hw : prefixList ω₁ n = prefixList ω₂ n)
    (g₁ : GoodWalk ω₁) (g₂ : GoodWalk ω₂)
    (g₁' : GoodWalk (shiftN n ω₁)) (g₂' : GoodWalk (shiftN n ω₂))
    {j : ℤ} (hj : j ≤ k)
    (hD : ∀ i < prefixDepthR (prefixList ω₁ n) j,
      incr (busemannFn (shiftN n ω₁)) (-(i : ℤ)) = incr (busemannFn (shiftN n ω₂)) (-(i : ℤ))) :
    incr (busemannFn ω₁) j = incr (busemannFn ω₂) j := by
  set NB := prefixDepthR (prefixList ω₁ n) j with hNB
  obtain ⟨T₁, hC₁, hT₁, hTb₁⟩ := exists_stage_left g₁ g₁' NB
  obtain ⟨T₂, hC₂, hT₂, hTb₂⟩ := exists_stage_left g₂ g₂' NB
  have hβ := busemannFn_eq_of_incr_eq_left g₁' g₂' NB hD
  have hlvl : ∀ s ∈ leftSet (prefixList ω₁ n), lvl (prefixList ω₁ n) s ≤ NB := fun s hs =>
    (lvl_le_lvlBound hs).trans (Nat.le_add_right _ _)
  have hLn : Lpos (prefixList ω₁ n) (prefixList ω₁ n).length = (walkAt ω₁ n).1 := by
    rw [prefixList_length]; exact Lpos_prefixList ω₁ le_rfl
  have hnew : ∀ m' : ℤ, j - 1 ≤ m' → -m' + (walkAt ω₁ n).1 ≤ NB := fun m' hm' => by
    have h1 := Int.self_le_toNat (1 - j + (walkAt ω₁ n).1)
    rw [hNB]; unfold prefixDepthR; rw [hLn]; omega
  have v1 := value_eq_at_right ω₁ ω₂ hk1 hk₁ hk₂ hw g₁ g₂ g₁' g₂' hC₁ hC₂ hT₁ hT₂ hTb₁ hTb₂
    (fun i hi => hβ i hi) hlvl (m' := j) hj (hnew j (by omega))
  have v2 := value_eq_at_right ω₁ ω₂ hk1 hk₁ hk₂ hw g₁ g₂ g₁' g₂' hC₁ hC₂ hT₁ hT₂ hTb₁ hTb₂
    (fun i hi => hβ i hi) hlvl (m' := j - 1) (by omega) (hnew (j - 1) le_rfl)
  unfold incr
  linarith

open Classical in
/-- the value of `incr B j` over the walks with prefix `w` and shifted left increments `σ`, if any -/
noncomputable def prefixValueR (k : ℕ) (w : List Step) (j : ℤ)
    (σ : Fin (prefixDepthR w j) → ℤ) : ℤ :=
  if h : ∃ ω : ℕ → Step, hitTimeR ω k = some w.length ∧ prefixList ω w.length = w ∧
      GoodWalk ω ∧ GoodWalk (shiftN w.length ω) ∧
      ∀ i : Fin (prefixDepthR w j), incr (busemannFn (shiftN w.length ω)) (-((i : ℕ) : ℤ)) = σ i
  then incr (busemannFn h.choose) j else 0

open Classical in
/-- **PM-R** (design §2.3): the increments `j ≤ k` of the canonical Busemann function are a
measurable function of the prefix `Z|[0,η_k]` and of the left increments `(D'_{-i})_{i ≥ 0}` of the
walk shifted at `η_k` (only finitely many of them are used). -/
theorem busemannFn_prefix_right (k : ℕ) (hk : 1 ≤ k) :
    ∃ Ψ : List Step → (ℕ → ℤ) → ℤ → ℤ, (∀ w j, Measurable fun s => Ψ w s j) ∧
      ∀ᵐ ω ∂walkLaw, ∀ n, hitTimeR ω k = some n → ∀ j : ℤ, j ≤ (k : ℤ) →
        incr (busemannFn ω) j =
          Ψ (prefixList ω n) (fun i => incr (busemannFn (shiftN n ω)) (-(i : ℤ))) j := by
  refine ⟨fun w s j => prefixValueR k w j (fun i => s i), fun w j => ?_, ?_⟩
  · have h1 : Measurable fun s : ℕ → ℤ => fun i : Fin (prefixDepthR w j) => s i :=
      measurable_pi_iff.2 fun i => measurable_pi_apply _
    exact (measurable_of_countable (prefixValueR k w j)).comp h1
  · have hall : ∀ᵐ ω ∂walkLaw, ∀ n : ℕ, (simultaneousRunningMinTimes (shiftN n ω)).Infinite ∧
        ∀ j, (xVertex (shiftN n ω) j).isSome := ae_all_iff.2 ae_good_shift
    filter_upwards [DirectedUST.prop_3_5, ae_xVertex_isSome, hall] with ω hS hx hs n hn j hj
    have hlen : (prefixList ω n).length = n := prefixList_length ω n
    generalize hw : prefixList ω n = w at hlen ⊢
    subst hlen
    have hex : ∃ ω' : ℕ → Step, hitTimeR ω' k = some w.length ∧ prefixList ω' w.length = w ∧
        GoodWalk ω' ∧ GoodWalk (shiftN w.length ω') ∧
        ∀ i : Fin (prefixDepthR w j),
          incr (busemannFn (shiftN w.length ω')) (-((i : ℕ) : ℤ)) =
            incr (busemannFn (shiftN w.length ω)) (-((i : ℕ) : ℤ)) :=
      ⟨ω, hn, hw, ⟨hS, hx⟩, ⟨(hs _).1, (hs _).2⟩, fun i => rfl⟩
    unfold prefixValueR
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hex.choose_spec
    exact prefix_right_det ω hex.choose hk hn h1 (hw.trans h2.symm) ⟨hS, hx⟩ h3
      ⟨(hs _).1, (hs _).2⟩ h4 hj
      (fun i hi => by rw [hw] at hi; exact (h5 ⟨i, hi⟩).symm)

end DirectedUST.Internal
