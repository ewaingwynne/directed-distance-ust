# Cross-slice items for the global review (collected by the orchestrator from slice reviews)

- From review A (F2 note): consumers of `thm:1.6` in slice F (`thm:6.4#regularity-zero`, `eq:6.40`) use the Busemann
  function, whose existence/measurable version is `thm:1.5`; check that a `thm:1.5` edge is present where the AUTO-8
  hypothesis `hB` is discharged.
- From review B: `lem:4.5` and `lem:4.5#mullin-restriction` (slice D) use `def:boltzmannLaw` and need
  `lem:2.18#c-finite` (C_{ℓ,r} ∈ (0,∞)); `lem:4.2#P-plus-k` / `#P-minus-k` cite `lem:2.11`, `lem:2.12` directly — if applied
  to the infinite map they must go through `def:fui-mullin-map#topological-lemmas`.
- Records added by slice reviewers (PROPOSED, reviewer-authored) must be reviewed by the global reviewer:
  B: `def:2.15`, `lem:2.18#l0-identification`, `inv:L1219:cw-convention`, `inv:remark:L1285:endpoint-hypotheses`,
  `inv:remark:L1667:T-information-2.19`.
- From review C: `def:leftmostGeodesic` / `def:2.14#boundary-arc-directed` are scoped to the finite Mullin instance x¹→x²;
  Cors 3.8/3.9 use leftmost geodesics between boundary vertices x_k and u_{T_m}, outside that scope (SOURCE_GAP recorded in
  review C F12) — check the modelling is consistent graph-wide. Reviewer-C-added records (PROPOSED): see the deferred list
  printed by mark_reviewed for slice C (`lem:3.4#shift-invariance`, `prop:3.5#ballot-*` split, `lem:3.11#m1-witness`).
- Review D added `lem:4.2#leftmost-in-submap`, `def:4.1#Pj-determined-by-map` (reset to PROPOSED by the orchestrator: the
  reviewer's EXTRACTOR field carried a suffix that defeated the self-review guard; `tools/mark_reviewed.py` hardened).
- From review E: the explicit Tauberian constant a = −Im(c₂)/√(2π) at ν = 1/2 in `ext:bg25-tauberian` is not printed in the paper; compare with DLQG1/BG25 Prop 6.1 (DLQG1 statement: a = −(ν/Γ(1−ν))/cos(πν/2)·Im c₂).
