# Errata and deviations

**The comparison with v2 found only minor issues and no major mathematical
mistakes in the main results within the stated scope.** The two local
corrections concern the choice of a root dart and the left endpoint of a
time window. The eleven deviations include proof choices and conventions.
In particular, Proposition 2.7 uses a simple boundary arc. The comparison
covers the walk-encoded models and leaves the two model identifications
described [below](#outside-the-comparison) open in Lean.

Locations refer to [arXiv:2609.22514v2](https://arxiv.org/pdf/2609.22514v2).
We count each grouped choice once, omit editorial misprints, and reserve
errata for source claims independently confirmed to be false. Conventions,
scope restrictions and supplied arguments for true steps count as deviations.
Two local issues were checked independently against the pinned v2 TeX.
Neither changes Theorems 1.5–1.8, 1.10, 1.12, 6.1, 6.2 or 6.4.
The permitted axioms for all of them are `propext`, `Classical.choice` and
`Quot.sound`. The scope of the map constructions is important for interpreting
these claims.

| Source | Errata | Deviations |
| --- | ---: | ---: |
| Borga, Gwynne, and Wang, arXiv:2609.22514v2 | 2 | 11 |

## Directed distances in spanning-tree-decorated planar maps

### Errata

These are local readings of the cited source, supported by the following
examples. The upstream [record of conventions][choices] labels them E2
and E4. The examples are mathematical checks, without formal refutations in Lean.

1. **Theorem 2.2(3), choice of root dart.** For the excursion east, west,
   east, west the tree has two edges and a single face. Both darts into
   the center vertex have this face on the left. To select the root use
   the corner containing the initial active edge. Theorem 6.2 is independent
   of this choice because it takes a maximum over all ordered pairs.
2. **Section 2.7, immediately before Lemma 2.21.** The prefix north, east,
   south produces a black edge with time pair $(1,3)$. Restricting the
   walk to $[1,3]$ retains east and south. The matching north step is lost,
   so that black edge is absent. For a black edge the corrected rule is
   $c\lt a\lt b\le d$. A red edge allows $c=a$. The same distinction applies
   to an infinite window. This changes intermediate edge membership without
   changing Lemma 2.21 or the endpoints of the increment bounds in Theorem 1.7.

### Deviations

The paper declarations in [Challenge.lean](../Challenge.lean) have namespace
`DirectedUST.Palomar`. [Solution.lean](../Solution.lean) uses the proofs
from the pinned formalization.

| # | Location | Kind | Lean statement or definition |
| ---: | --- | --- | --- |
| 1 | Definitions 1.1, 1.4 and Theorem 2.2 | Model and root | `ustWalkLaw`, `thm_1_5`, `thm_6_2` |
| 2 | Definition 2.5(3), Proposition 2.7 | Simple arc and isomorphism | `MData.IsMullin`, `prop_2_7` |
| 3 | Definition 2.17, Lemma 2.18 | Alternative proof | `lemma_2_18_v2` |
| 4 | Definitions 2.14–2.15, Lemma 2.19 | Encoding and conditioning | `lemma_2_19` |
| 5 | Proposition 3.5 | Alternative proof | `prop_3_5` |
| 6 | Theorems 1.5–1.8, Sections 4–5 | Versions and independence | `thm_1_5`, `thm_1_7_1`, `thm_1_8` |
| 7 | Theorem 1.6 | Path convention | `scalingPath`, `thm_1_6` |
| 8 | Theorems 6.1, 6.2, 6.4 | Estimates and proof route | `thm_6_1`, `thm_6_2`, `thm_6_4` |
| 9 | Propositions 7.1–7.2, Lemma 7.3 | Coupling and cell endpoints | `prop_7_1`, `prop_7_2`, `lemma_7_3` |
| 10 | Theorem 1.12 | Outer measure | `thm_1_12` |
| 11 | Section 7.3 | Uniform estimates | `thm_1_10`, `thm_1_12` |

1. **Definitions 1.1 and 1.4, Theorem 2.2(3) and Section 2.7.**
   The finite law `ustWalkLaw` samples a uniform quadrant excursion of length
   $2n$ and builds the map from it. At a cut vertex, a face and terminal vertex
   alone can leave several possible darts. The walk construction distinguishes
   the corner containing the initial active edge. Theorem 6.2 maximizes over
   all ordered pairs and needs no choice of root. The infinite model in
   `thm_1_5` uses the one-sided walk with half edges deleted. Interpreting
   these as statements about abstract decorated maps or a local limit requires
   the additional identifications described below.

2. **Definition 2.5(3) and Proposition 2.7.** The clockwise boundary arc of
   tree edges between the marked corners is read as a simple path. This
   explicitly restricts the class of intrinsic Mullin maps in `MData.IsMullin`.
   A boundary walk can visit a vertex twice, for example on a three-leaf
   star when the walk between two leaves passes through the third.
   The word “arc” can already imply simplicity, so we count this as a
   convention here. Upstream it was labeled E3. The single-vertex map
   has a separate case. The inverse in `prop_2_7`
   recovers the map up to isomorphism and recovers the walk exactly. The proof
   reconstructs from the contour. Lemma 2.10 uses this same class when
   forgetting the two marks.

3. **Definition 2.17 and Lemma 2.18, equations (2.19)–(2.22).**
   V2 sums by length and uses quadrant walk enumeration and Stirling's
   formula. Lean extends each admissible walk by $\ell+1$ left steps.
   The first added step goes below $-\ell$, so no longer admissible walk
   can start with that extension. The corresponding events for an infinite
   walk are disjoint. Their probabilities sum to at most one, giving
   $C_{\ell,r}4^{-(\ell+1)}\le 1$. The declaration `lemma_2_18_v2`
   extracts just finiteness from the stronger result in the pinned project.
   Both parameters range over all natural numbers, including zero.

4. **Definitions 2.14–2.15 and Lemma 2.19.** The leftmost geodesic is
   the specified boundary arc of the union of geodesics. On the right,
   geodesic edges point only in the direction of traversal. The independence
   assertion in `lemma_2_19` factors the joint masses of the two encoding
   walks given the geodesic length. Proposition 2.7 justifies using these
   representatives. The formula includes every natural length. On a null
   conditioning event Mathlib gives the zero measure, so the equality is
   vacuous there.

5. **Proposition 3.5.** For the planar walk, conditioning on which steps
   are horizontal leaves independent one-dimensional simple walks. The
   formal argument uses their probabilities of staying nonnegative to
   bound the probability of a simultaneous minimum at time $n$ below by
   $1/(n+2)$. This replaces the general cone estimate and preserves the
   almost sure conclusion of `prop_3_5`.

6. **Theorems 1.5–1.8 and Sections 4–5.** Theorem `thm_1_5` also supplies
   a measurable version, so the following results can quantify over every
   measurable almost sure version. Theorem `thm_1_7_1` uses mutual
   independence of the entire integer-indexed family. The proof uses
   pathwise shift identities and induction over finite families. Stage
   data are made consistent on the null set where a stopping time is
   infinite. No extra independence or moment assumptions enter `thm_1_8`.

7. **Theorem 1.6.** The scale in `scalingPath` runs through $k+1$ for
   $k$ starting at zero. This avoids a zero time scale. Reversing a path
   with jumps requires left limits to keep the negative branch
   right-continuous. Theorem `thm_1_6` uses the law of this glued path.
   The two compared distance formulas specify local $J_1$ metrics on
   half-line and whole-line paths. The choice and eleven associated targets
   are explained in the [README](../README.md#what-fixes-the-path-space-in-theorem-16).

8. **Theorems 6.1, 6.2 and 6.4, including (6.30) and (6.42).**
   The proofs of `thm_6_1` and `thm_6_2` share a bound before the
   polynomial factor is absorbed. Conditioning on a quadrant excursion
   incurs a polynomial cost. The proof of `thm_6_4` combines the two
   boundary conclusions into a single event. It uses a deterministic
   path estimate and regularity at zero for the stable limit, supplying
   maximal and running-minimum estimates where needed. The constants
   and probability quantifiers have the same roles as in the paper.

9. **Propositions 7.1–7.2 and Lemma 7.3, condition (7.13).**
    The degree estimate for `prop_7_1` counts visits in the finite
    triangulation. The coupling in `prop_7_2` uses a strong approximation
    proved for simple walks. In `lemma_7_3` the threshold depends on
    $p,b_0,b_1$ and works uniformly over couplings satisfying the moment
    condition. The count in `Cond3` includes $j=i_1$ when $i_1\ge 1$
    and always requires $j\ge 1$. Thus every interval $[j-1,j]$ lies
    inside $[0,n]$, even when $i_1=0$.

10. **Theorem 1.12.** Brownian paths need only be continuous almost surely.
    For such versions, measurability of the failure event for the induced
    map is not assumed. The expression `P.real` in `thm_1_12` bounds
    its outer measure. This agrees with probability for measurable events
    and retains the bound for arbitrary allowed versions.

11. **Section 7.3, equations (7.25), (7.27) and (7.32).**
    The proof separates short windows to keep estimates uniform in
    their length, converts a boundary vertex to an indexed pair using
    the first step, and leaves slack in the logarithmic exponent when
    passing from $n$ to $2n$. The resulting exponents in `thm_1_10`
    and `thm_1_12` are still $-5$ and $8$.

## Proof route

The substantive Lean project proves the probabilistic inputs it needs,
including a construction of Brownian motion, the simple-walk strong
approximation and a heavy-tailed functional limit theorem. It uses
DirectedDistances for directed paths, local Skorokhod spaces and selected
independence and Tauberian tools. The wrapper exposes these results through
the listed statements. Comparing a statement and its proof does not certify
each intermediate argument as printed.

## Outside the comparison

The Benjamini–Schramm identification of the infinite map and surjectivity
onto all abstract spanning-tree-decorated maps are outside the Lean results
claimed here. Proposition 2.7 concerns the intrinsic Mullin class in item 2.
The comparison also excludes the older conditional-law claim in Lemma 2.18,
the special identities for $\ell=0$, the supplementary first-passage law,
and any separate claim for the enumeration formulas in the v2 proof.

## References used for comparison

[Version 1](https://arxiv.org/abs/2609.22514v1) is historical context.
The [source comparison][comparison] records the revised statement and proof
of Lemma 2.18, the added Lean paragraph and the shift from v1 equations
(2.25)–(2.29) to v2 (2.23)–(2.27). The older proof graph and original
statement audits use v1 numbering. The [upstream account][results] and
[record of conventions][choices] explain the scope and proof choices.
The [pinned software dependencies](../lake-manifest.json) supply Lean code.
No separate results from their associated papers are proposed for registration.

[comparison]: https://github.com/ewaingwynne/directed-distance-ust/blob/362c2700a117681b6402671a510bd7a5471d5296/review/source-audit/arxiv-v2.md
[results]: https://github.com/ewaingwynne/directed-distance-ust/blob/362c2700a117681b6402671a510bd7a5471d5296/RESULTS.md
[choices]: https://github.com/ewaingwynne/directed-distance-ust/blob/362c2700a117681b6402671a510bd7a5471d5296/ERRATA.md
