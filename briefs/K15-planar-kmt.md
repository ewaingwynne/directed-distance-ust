# Brief K15: the planar KMT couplings of Prop 7.2 — `exists_kmt_coupling` for the frozen predicates

You are a Sonnet worker for the Lean 4 formalization in `P = ~/directed-distance-ust`. Read `P/CLAUDE.md`,
`P/review/plans/KMT-design.md` §§2.4, 4 (KM5), 6, `P/review/source-audit/S5.md` (§Prop 7.2: R2 1-D reduction of (7.9)), and the
**frozen** definitions you must satisfy (read-only; import them, never edit): `P/DirectedUST/Frozen/Probability/IsCouplingSeq.lean`,
`KMTMoment.lean`, `UniformWalk.lean`, `UniformStep.lean`, `UniformSignPair.lean`, `SignWalk.lean`, `Eucl.lean`,
`P/DirectedUST/Frozen/Walk/{Step,StepVec,WalkPos,ListWalkAt}.lean` (check the exact names in `P/DirectedUST/Frozen/`), and
`P/DirectedUST/Frozen/Brownian/IsBrownianRealOn.lean`. Build on the landed infrastructure (read-only):
`P/DirectedUST/Infrastructure/KMT/{OneDimKernel,OneDim,Skeleton,Rademacher}.lean` (`kmt_1d_kernel`: a Markov kernel `κ` from the
integer skeleton of any Brownian motion to ±1 steps, with uniform marginal and `E exp(b₀ max_j |S_j − B_j|) ≤ K n^{b₁}`) and
`P/DirectedUST/Infrastructure/Brownian/{Planar,Rotation,Wiener}.lean` (`exists_twoSidedPlanarBM_continuous`, `isBrownianReal_rotate`,
`isBrownianReal_wB`, `IsBrownianReal.isBrownianRealOn`). Do not spawn subagents.

Off-frontier reason (recorded in STATUS.md): source-independent KMT infrastructure (R2, AUTO-11); it is the non-vacuity witness
of the frozen anchors `prop_7_2` (conclusion) and `lemma_7_3` (premise), and the coupling the proof of Prop 7.2 uses.

## Goal (bounded)

Prove
```lean
theorem exists_kmt_coupling : ∃ b₀ b₁ : ℝ, 0 < b₀ ∧
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (Z : ∀ n, Ω n → Fin n → DirectedUST.Step) (S : ∀ n, Ω n → Fin n → Bool × Bool)
      (L R : ∀ n, ℝ≥0 → Ω n → ℝ),
      DirectedUST.IsCouplingSeq P Z S L R ∧ DirectedUST.KMTMoment P Z S L R b₀ b₁
```
(adapt binder details to what the frozen definitions require; the statement must use the frozen `IsCouplingSeq` and
`KMTMoment` unchanged). Construction (S5, KMT-design §2.4): on one probability space per `n`, a planar Brownian motion
`(W₁, W₂) = (L, R)`; its 45° rotation `U = (W₁+W₂)/√2`, `V = (W₁−W₂)/√2` (independent Brownian motions, `isBrownianReal_rotate`);
four independent kernel draws `κ(skeleton U)`, `κ(skeleton V)`, `κ(skeleton W₁)`, `κ(skeleton W₂)`; the ℤ²-walk `Z` from the
`(U, V)` signs via the bijection `(+,+) ↦ (1,0)`, `(+,−) ↦ (0,1)`, `(−,+) ↦ (0,−1)`, `(−,−) ↦ (−1,0)` (so `L+R` and `L−R` of
`Z` are the `U`- and `V`-walks and `√2 Z` is the rotation of `(walk_U, walk_V)`; the steps are i.i.d. uniform on `Step`); the
pair `Z̃ = S` from the `(W₁, W₂)` signs. Then `|√2 Z_j − W_j| ≤ |walk_U(j) − U_j| + |walk_V(j) − V_j|` (rotation is an isometry)
and `|Z̃_j − W_j| ≤ |·₁| + |·₂|`; independence of the two coordinate couplings gives the product of two 1-D moment bounds.
Check each `IsCouplingSeq` field against the frozen definition (`uniformWalk n`, product of `uniformSignPair`,
`IsBrownianRealOn n` for `L n` and `R n`, independence of `L n` and `R n` as paths on `[0,n]`).

## Checks

`cd P && export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH" && lake build DirectedUST.Infrastructure.KMT.<Module>`;
`python3 -I tools/leanprobe.py axioms DirectedUST.Infrastructure.KMT.<Module> DirectedUST.Infrastructure.KMT.exists_kmt_coupling`;
`tools/check.sh --quick`. Check `df -h ~` before building.

## Ownership and rules

New file(s) only, under `P/DirectedUST/Infrastructure/KMT/` (e.g. `PlanarStep.lean`, `Planar.lean`; ≤ 1500 lines each). Namespace
`DirectedUST.Infrastructure.KMT`. Hard rules: `P/briefs/_hard_rules.md`, verbatim (importing frozen DEFINITION files is allowed;
never import a DRAFT_SORRY theorem anchor or its provider). **Draft exclusively in `P/.lake/probes/K15/`; copy into `DirectedUST/`
only once it compiles with no `sorry`.** Delete the probe directory at the end. Do not edit existing files; do not touch
`P/graph/`, `P/DEPGRAPH*.md`. Stop condition: land what is sorry-free and report the exact obstruction for the rest.

## Handoff

Files; main statements (verbatim); deviations; build/axiom/gate outputs.
