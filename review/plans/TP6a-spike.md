# TP6a spike: Lemma 2.13 (apex form) — evaluated intermediate claims (Sonnet worker, 2026-11-21)

Evaluation on all walks of length ≤ 7 (frozen data dumped from Lean with the TOPO-design Appendix D harness; real simple directed paths from
`lowerVertices` to `u_n`). No Lean was landed by this attempt.

| Claim | Result |
|---|---|
| (T1) at stage `s = b_j`: `e_1..e_j ∈ E_s` with the same time pairs | holds (0 failures) |
| (T1) `x²(m_s) = u_s` | holds |
| (T1) `baSeg(m_s)` is a simple `E_s`-directed chain `x¹ → x²` | holds |
| design §3.4: `Γ = P(u_{a_1}, u_{b_j}) ∪ ba` is a simple cycle | **FAILS**: the path meets `ba` at inner vertices in ≈45% of cases (8328/18307 at n ≤ 6), leaves and rejoins `ba` in 56 cases, starts off `ba(m_s)` in 650 cases |
| corrected: the intersections of `P_{≤j}` with `ba` occur in increasing `ba` order | holds — so `I = ba ∪ P_{≤j}` is a connected edge set with chords, not a cycle |
| corrected (SEP): class of a vertex off `I` = its dual-face class under non-`I` edges; all faces at an off-`I` vertex share one class (fan-style); adjacent off-`I` vertices share a class; a path between different classes meets `I` | holds (0 failures); ≈100 lines on top of `Fan.lean`/`Jordan.lean` |
| `u_n` off `I` lies in the class of the outer face `ext` | holds (44 726 instances) |
| inside case: an `E_s`-out-dart `d` at `x²`, off `ba` and `P`, with head off `I`, has head class ≠ `ext` | holds for **yellow-arc starts** (`x¹` or a yellow-arc vertex; 38 instances); **FAILS** for starts that are tails of lower-right half edges (paper's case (2.17)), e.g. `EEWESWE`, path darts `[5,6]`, j = 1 (stage-6 head is a leaf in the `ext` class): there `I` is not closed, the paper's "bounded component" needs the closure `e_start ∪ ∂R t_n ∪ λ_0` |
| first-hit cycle excluded, stage form: no `E_s`-directed simple path leaves `x²` off `ba` and returns to `ba` | holds (0 hits on 21 844 walks) — the clean statement `no_cw_cycle` should give |
| new crossing-case claim (Z): a simple `E_n` path from `lowerVertices` to the tail `v = u_a` of an unmatched N half edge (time `a`) has last `b_k < a` | holds (26 505 paths) |

**Crossing case via (Z).** With (Z) and (T1), a dart `e_{j+1} = (a, b)` with `a < b_j < b` is excluded: its half edge at time `a` is unmatched at stage
`b_j`, its tail is `u_{b_j}`, so (Z) gives `b_j < a`, contradiction. (Z) is itself topological; a naive induction on `n` does not close (the W-step case
needs that a simple path to `u_{n−1}` cannot continue to the parent `u_n = u_a`).

**Scope findings.** (1) `lowerVertices = {x¹} ∪ yellow arc ∪ tails of lower-right half edges`; the inside-case argument is valid for yellow starts only
without the (2.17) closure, so the first target is a yellow-start version under a distinct name (`lemma_2_13_apex_yellow`); purple starts belong to TP6b.
(2) Restrict the first-hit claim to `j < k`. (3) Remaining: corrected (SEP); the "bounded class" claim for yellow starts (needs a corner argument at
`x²`: `ext` is reached through the `c2` corner); claim (Z); the assembly induction; `lemma_2_13_cut`. Estimate 2.5–4k lines; (Z) and the corner step are
the real risk.

**Consumers.** Prop 7.1 (b) (`geodesic_time_chain`, path `u_0 = x¹ → u_n`: yellow start) and Lemma 3.11 at a cut time (start `x_k`: yellow for k ≤ 0,
purple for k > 0).
