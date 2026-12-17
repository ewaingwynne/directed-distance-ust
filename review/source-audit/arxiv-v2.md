# Source comparison for arXiv:2609.22514v2

[Version 2](https://arxiv.org/abs/2609.22514v2) (7 December 2026) revises one mathematical
statement, Lemma 2.18. The [result table](../../RESULTS.md) uses v2 line numbers. The original
[statement audits](../audits/), frozen declarations and [dependency graph](../../DEPGRAPH.md)
refer to [version 1](https://arxiv.org/abs/2609.22514v1) (18 September 2026).
Their references to `paper.txt`, including comments about the printed lemma, concern v1 throughout.

Comparing the 43 labeled theorem, proposition, lemma and corollary statements in the two TeX
archives gives 42 identical statements and one change, labeled `lem:Boltzmann from walk`.
In particular, the main theorems in Sections 1 and 6 have the same statements in both versions.

## Lemma 2.18, page 33

[Definition 2.17](../../source/paper-v2.txt#L1581-L1603) assigns weight $4^{-n}$ to each admissible
Mullin map of size $n$. The [revised lemma](../../source/arxiv-2609.22514v2/prelim.tex#L443-L464)
asserts that the sum $C_{\ell,r}$ of these weights is finite for every $\ell,r\geq 0$,
including the cases in which either parameter is zero.

Under the project's walk convention, [`boltzC`](../../DirectedUST/Frozen/Boltzmann/BoltzC.lean)
sums the weights over walks ending at $(-\ell,-r)$ with both coordinates at their running minima.
The [first conjunct of the sealed theorem](../../DirectedUST/Frozen/Anchors/Lemma_2_18.lean#L58-L63)
gives both positivity and finiteness. The public theorem
[`DirectedUST.lemma_2_18_v2`](../../DirectedUST/ArxivV2/Lemma_2_18.lean)
extracts finiteness for arbitrary `ℓ` and `r`. It has no further hypotheses.
In [Section 4](../../DirectedUST/Internal/Section4/CondExpAlg.lean#L38-L44), the normalization
argument uses positivity and finiteness from that same conjunct.

* **Paper.** Equations (2.19) and (2.20) group walks by length and reverse them to obtain
  quadrant walks from the origin to $(\ell,r)$. The count from [Bousquet-Mélou (2016)](https://arxiv.org/abs/1511.02111) in (2.21)
  and Stirling’s formula (2.22) give a summable $O(n^{-3})$ bound for fixed $\ell,r$.
* **Lean.** [`boltzC_mul_le`](../../DirectedUST/Internal/Lemma218/Finite.lean#L49-L102)
  extends each admissible walk by $\ell+1$ steps to the left. The events that an infinite walk
  starts with these extended walks are pairwise disjoint. Indeed, the first added step goes
  below $-\ell$, so no longer admissible walk can share that next step.
  Summing their probabilities gives $C_{\ell,r} 4^{-(\ell+1)} \leq 1$.
  [`boltzC_lt_top`](../../DirectedUST/Internal/Lemma218/Finite.lean#L104-L109) deduces finiteness.
  This argument requires neither the enumeration formula nor Stirling’s asymptotics.

The corresponding step in the original graph is [`lem:2.18#c-finite`](../../DEPGRAPH.md#L3027-L3046).
The v1 stopping-time argument and the associated [erratum E1](../../ERRATA.md#source-errata)
no longer enter the statement or proof. The identities for $\ell=0$ and the
[restricted first-passage law](../../DirectedUST/Frozen/Anchors/Lemma_2_18_Restricted.lean)
remain supplementary results under [ruling R4](../approvals/M1-M2.md).
The [original audit](../audits/AU-P6-lemma-2-18.md) covers both declarations.

### Checking the v2 statement

With the pinned Lean toolchain and Mathlib cache, build the module and inspect its proof dependencies.

```bash
lake build DirectedUST.ArxivV2.Lemma_2_18
python3 -I tools/leanprobe.py axioms DirectedUST.ArxivV2.Lemma_2_18 DirectedUST.lemma_2_18_v2
python3 -I tools/leanprobe.py externals DirectedUST.ArxivV2.Lemma_2_18 DirectedUST.lemma_2_18_v2
```

Lean 4.36.0-rc2 checked the following type and reported only the three standard axioms
`propext`, `Classical.choice` and `Quot.sound`.

```text
DirectedUST.lemma_2_18_v2 (ℓ r : ℕ) : DirectedUST.boltzC ℓ r < ⊤
```

## Equation numbers in Section 2

Definition 2.17 keeps (2.18). The new proof replaces v1 (2.19)–(2.24) with
[v2 (2.19)–(2.22)](../../source/paper-v2.txt#L1604-L1635). The remaining displays in the
section shift by two. Section 3 starts again at (3.1).

| Display | v1 | v2 |
|---|---|---|
| Conditional factorization in Lemma 2.19 | (2.25) | [(2.23)](../../source/paper-v2.txt#L1808) |
| Walk increments | (2.26) | [(2.24)](../../source/paper-v2.txt#L1824) |
| Oscillation of the two coordinates | (2.27) | [(2.25)](../../source/paper-v2.txt#L1838) |
| Running minimum of the left coordinate | (2.28) | [(2.26)](../../source/paper-v2.txt#L1868) |
| Running minimum of the right coordinate | (2.29) | [(2.27)](../../source/paper-v2.txt#L1873) |

## Source files

The [v2 PDF](../../source/arxiv-2609.22514v2.pdf), [transcript](../../source/paper-v2.txt) and
[TeX files](../../source/arxiv-2609.22514v2/) are pinned in [SHA256SUMS](../../source/SHA256SUMS).
The transcript was produced with Poppler 25.02.0 using `pdftotext -layout -eol unix`.
For formulas, use the TeX files. For figures, use the PDF or the complete arXiv archive.

Comparing the [v1](https://arxiv.org/src/2609.22514v1) and [v2](https://arxiv.org/src/2609.22514v2)
archives gives the following changes.

* [`main.tex`](../../source/arxiv-2609.22514v2/main.tex#L65-L67) loads `xurl` and adds the
  [Lean formalization paragraph on page 2](../../source/paper-v2.txt#L86-L89).
* [`prelim.tex`](../../source/arxiv-2609.22514v2/prelim.tex#L441-L464) clarifies the sentence
  following Definition 2.17 and replaces the statement and proof of Lemma 2.18.
* `reference.bib` adds [BM16] and three arXiv identifiers. The archive drops `main.bbl`
  and its entry in `00README.json`. The other TeX files and all 29 figures are unchanged.
