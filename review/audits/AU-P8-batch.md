# AU-P8 batch audit: `prop_7_1` and `thm_1_7_2` (fresh Sonnet auditor, 2026-11-21)

Skill: `lean-statement-audit`. No file edited other than this report; probes in `.lake/probes/AU-P8/` deleted. Nothing committed.

## Pin (both anchors)
- Manifest: `thm.prop_7_1.v1` (SEALED, `DirectedUST.prop_7_1`, provider `DirectedUST.Internal.prop_7_1`) and `thm.thm_1_7_2.v1` (SEALED, provider `DirectedUST.Internal.thm_1_7_2`). Source ranges `paper.txt:L4242-4260`, `L464-491`.
- Closure: all 68 `definition_closure` files per anchor re-hashed (sha256): 0 mismatches, so the M1 audits (AU-M1-surface-A/B/C) bind unchanged.
- `python3 -I tools/leanprobe.py abi DirectedUST.Frozen.Anchors.Prop_7_1 DirectedUST.prop_7_1` -> `f3e7ef42...02a9` = manifest; `... Thm_1_7_2 DirectedUST.thm_1_7_2` -> `b5bef58e...d0ae` = manifest.
- `leanprobe regions`: prefix/suffix sha256 equal the manifest for both files. Bodies: `by exact DirectedUST.Internal.prop_7_1 p hp`, `by exact DirectedUST.Internal.thm_1_7_2 X hX hB`.
- `git diff 473c0c8 HEAD -- <both frozen files>`: exactly one line each, `by sorry` -> the `by exact ...` above (proof body only).

## prop_7_1
Source (Universality.tex:28-36, paper.txt:L4242): for every p >= 0 there is c = c(p) such that with probability 1 - O(n^-p): (a) sdp_DM(i*,j*) >= sdp_m(u_i,u_j) for 1 <= i < j <= n; (b) sdp_DM(1*,n*) <= c log n (sdp_m(u_0,u_n) + 1). TeX confirms the parenthesization `c log n * (sdp + 1)`.

Lean reading: `p`, `hp`, then `∃ c, 0 < c ∧` (c after p, one c for both inequalities), failure probability `walkLaw.real {¬(a ∧ b)} =O[atTop] n^{-p}`. `MatedVertex xs 0 |xs|` has val in [1, n] (n = |prefixList ω n|), so (a) quantifies exactly 1 <= i < j <= n with `u_i`, `u_j` the Mullin vertices (`Fin (n+1)` indices i, j); (b) fixes a.val = 1, b.val = n, `u_0`, `u_n` (`Fin.last`), factor `ofReal (c * log n) * (sdpE + 1)` in ℝ≥0∞. The `0 < c` conjunct is only a harmless strengthening (any larger c also works). Degree-bound route (AUTO-9/AUTO-20) is proof-internal; the statement is unchanged.

| # | binder | bin | cite |
|---|---|---|---|
| 1 | `p : ℝ` | SOURCE | "for every p >= 0" |
| 2 | `hp : 0 ≤ p` | SOURCE | same |
| 3 | `∃ c, 0 < c` after p | SOURCE (c = c(p) by quantifier order) | c_pd(p) |
| 4 | `n`, `ω`, `walkLaw.real`, `=O[atTop] n^{-p}` | SOURCE | "1 - O_n(n^-p)" |
| 5 | `a b : MatedVertex .. 0 length`, `a.val < b.val` (a) | TYPING (1 <= i < j <= n) | M1-A 1.6 |
| 6 | `a b`, `a.val = 1`, `b.val = length` (b) | SOURCE (pair 1*, n*) | (7.1) |

Counts: SOURCE 5, STANDING 0, TYPING 1, RULED 0, EXCESS 0.
`DECLARATION_FIDELITY: PASS`

Inhabitation / consumption: transient probe compiled (no errors, only lint warnings): an independently written type with Nat indices `i j`, `1 ≤ i < j ≤ |prefix|`, equal-valued vertices, and `(b)` stated with `Fin.last`, closed by `obtain ⟨c,hc,h⟩ := DirectedUST.prop_7_1 p hp; ⟨c, hc, h.congr_left ..⟩` with an explicit iff of the two (a) forms. Non-triviality: conjunct (a) is deterministic (provider `sdpE_u_le`, matches the paper's "holds almost surely"), conjunct (b) is the probabilistic part and needs the degree bound (`maxTriDeg`) with tail (n+1)(3/4)^k; sdpE is finite on connected pairs, so neither conjunct is vacuous (M1 oracle checks E1/E2 on the closure unchanged).
`SEAL: PASS` (proof-body-only diff; prefix/suffix hashes equal). `lake build DirectedUST.Frozen.Anchors.Prop_7_1 DirectedUST.Frozen.Anchors.Thm_1_7_2 DirectedUST.Internal.Anchors.Prop_7_1 DirectedUST.Internal.Anchors.Thm_1_7_2`: Build completed successfully (7330 jobs; style warnings only).
`AXIOMS: PASS` `leanprobe axioms` -> `["propext","Classical.choice","Quot.sound"]`, nonstandard `[]`; `leanprobe externals` -> externals `[]`, status PROVED.
Provider sanity: `Internal/Anchors/Prop_7_1` assembles `tail_constants` (explicit C = 2(p+1)/log(4/3)+3), `maxTriDeg_tail` (proved, geometric tail), `sdpE_u_le`, `sdpE_first_last_le` (hypothesis `maxTriDeg ≤ D` discharged by the event inclusion `bad ⊆ {2k < maxTriDeg}`). No degree/probability hypothesis is assumed; no sorry/admit/native_decide/maxHeartbeats/opaque/axiom in the 269-module import closure (script scan of non-comment text); no DRAFT anchor or draft provider in the closure (only sealed `Prop_3_5`).
`STATUS: PROVED`

## thm_1_7_2
Source (paper.txt:L464-491): increments X(k)-X(k-1), k >= 1, identically distributed; increments for k <= 0 identically distributed. AUTO-8: stated for every measurable X with a.s. `IsBusemann`.

| # | binder | bin | cite |
|---|---|---|---|
| 1 | `X : (ℕ → Step) → ℤ → ℤ` | RULED | AUTO-8 |
| 2 | `hX : Measurable X` | RULED | AUTO-8 (measurable version, Thm 1.5.2) |
| 3 | `hB : ∀ᵐ ω ∂walkLaw, IsBusemann ω (X ω)` | RULED | AUTO-8 |

Counts: SOURCE 0, STANDING 0, TYPING 0, RULED 3, EXCESS 0.
Conclusion: `∀ k ≥ 1, IdentDistrib (X k - X (k-1)) (X 1 - X 0)` and `∀ k ≤ 0, IdentDistrib (X k - X (k-1)) (X 0 - X (-1))`, both under `walkLaw`: exactly the AUTO-8 shape (all k >= 1 against the k = 1 increment; all k <= 0 against the k = 0 increment); the k = 1 case is the reflexive instance.
`DECLARATION_FIDELITY: PASS`

Inhabitation: transient probe compiled: `obtain ⟨X,hX,hB⟩ := DirectedUST.thm_1_5.2; exact ⟨X, hX, hB, DirectedUST.thm_1_7_2 X hX hB⟩` at the full exact type (existence of measurable Busemann X together with both IdentDistrib claims). So hypotheses are satisfiable via the sealed `thm_1_5`.
`SEAL: PASS` (same checks). `AXIOMS: PASS` (`["propext","Classical.choice","Quot.sound"]`, nonstandard `[]`, externals `[]`, status PROVED).
Provider sanity: `Internal/Anchors/Thm_1_7_2` uses `ae_eq_busemannFn` (via sealed `prop_3_5` and proved uniqueness `isBusemann_unique`), `identDistrib_incr_busemannFn_right/left` (proved from the stopping-time shift, `ae_stopR/L_ne_top`), no conditional helper. Closure scan as above: clean.
`STATUS: PROVED`

## Findings
None blocking. Notes: (1) `prop_7_1` states `0 < c` (harmless strengthening of "there exists c_pd"); (2) the brief's "three anchor modules" was read as the two frozen anchors plus their providers plus `thm_1_5` for the inhabitation probe, all of which build.
