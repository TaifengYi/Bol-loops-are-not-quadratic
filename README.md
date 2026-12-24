# Table distances for Bol and Moufang loops

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-03-000018.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000018) [![Zenodo DOI 10.5281/zenodo.24750513](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.24750513-0077AA)](https://doi.org/10.5281/zenodo.24750513)

**[Checked by Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000018&version=1).** Lean’s kernel, NanoDa and `con-ron` verified the proofs of all twelve statements at [commit `824372fa`](https://github.com/TaifengYi/Bol-loops-are-not-quadratic/tree/824372fa0f9ff68ab95c73048d958b4f139bbc56).

**Cite the Lean formalization.** Yi Taifeng (2026). *Table distances for Bol and Moufang loops (Lean 4 formalization)*, version 1.0.0. Zenodo. [doi:10.5281/zenodo.24750513](https://doi.org/10.5281/zenodo.24750513)

**Yi Taifeng.** For two loop operations on the same labeled set of size $n$, let $d$ be the number of ordered input pairs on which their products differ. Drápal asked whether a positive constant $c$, independent of the order, can guarantee an isomorphism whenever $d<cn^2$. [Original Loops ’99 question, Problem 1](https://web.archive.org/web/20070610010538/http://www.karlin.mff.cuni.cz/~loops99/problems.ps)

- **Bol loops.** Distinct left Bol tables satisfy $d\ge n$, as do distinct right Bol tables. For every $n=2^{m+1}$ with $m\ge2$, nonisomorphic pairs attain equality. For $m\ge3$ both loops in the pair can fail flexibility, so both are nonassociative and non-Moufang. Their normalized distance $1/n$ rules out a positive quadratic threshold.
- **Moufang loops.** On every finite carrier, $28d<n^2$ guarantees a multiplication-preserving bijection. Thus $c=1/28$ works. The stronger threshold $1/4$ conjectured for Moufang loops of order a power of two remains unresolved by this proof. [Drápal and Vojtěchovský, Conjecture 11.1](https://doi.org/10.1216/rmjm/1181069461)

The manuscript gives both arguments. The dated proof note records the original Bol construction, and the structured metadata identifies the later results. [Manuscript (PDF)](manuscript/bol-moufang-distance.pdf) · [LaTeX source](manuscript/bol-moufang-distance.tex) · [Original note](provenance/bol-loop-distance-2026-11-28.md) · [Provenance](formalization.yaml)

## Formal statements

The Challenge defines the loop axioms, both Bol identities, the middle Moufang identity, table distance, and isomorphism. Both answers to Drápal’s question use the same formal predicate, `BolDistance.Quadratic`. The explicit Moufang estimate uses a finite type. Lean proves that its count of unequal cells agrees with the count on an explicitly enumerated carrier used in the shared predicate. Isomorphisms may permute the labels. [Challenge](Challenge.lean) · [Solution](Solution.lean)

| Compared declaration | Content |
| --- | --- |
| `BolDistance.leftBol_exact_distance` | Nonisomorphic left Bol pair at distance $n$ for each stated order. |
| `BolDistance.proper_leftBol_exact_distance` | Both left Bol loops can fail associativity for $m\ge3$. |
| `BolDistance.rightBol_exact_distance` | Nonisomorphic right Bol pair at distance $n$. |
| `BolDistance.proper_rightBol_exact_distance` | Both right Bol loops can fail associativity for $m\ge3$. |
| `BolDistance.leftBol_not_quadratic` | Failure of quadraticity for left Bol loops and their nonassociative subclass. |
| `BolDistance.rightBol_not_quadratic` | Corresponding failure for right Bol loops. |
| `BolDistance.leftBol_distance_lower_bound` | Distinct left Bol tables differ in at least $n$ entries. |
| `BolDistance.rightBol_distance_lower_bound` | Distinct right Bol tables differ in at least $n$ entries. |
| `MoufangDistance.moufang_isomorphic_of_close_tables` | Produces a multiplication-preserving equivalence under $28d<n^2$. |
| `MoufangDistance.moufang_quadratic` | A single positive real constant guarantees isomorphism at every finite order. |
| `BolDistance.inflexible_leftBol_exact_distance` | Both loops in a single exact-distance left Bol pair can be inflexible and non-Moufang for $m\ge3$. |
| `BolDistance.inflexible_rightBol_exact_distance` | The same strengthening holds for right Bol pairs. |

## Proofs

The Bol examples change a binary extension in just two rows. Their squares distinguish the isomorphism types. Vojtěchovský gave order-eight examples at distance eight from $C_4\times C_2$, and the right-additive extensions of Kinyon, Phillips and Vojtěchovský contain the ambient construction. The exact cell count and the general lower bound are proved separately. [Construction](Algebra.lean) · [Counting](Counting.lean) · [Lower bound](Sharp.lean) · [Order-eight comparison](https://dml.cz/handle/10338.dmlcz/119465) · [Extension lemma](https://doi.org/10.1090/S0002-9947-07-04391-7)

For Moufang loops, the cost of matching two labels is the sum of the Hamming distances between their rows and between their columns. Matching each source label to a target of minimum cost gives a map $\phi$. The Moufang identity bounds the translation errors for products. Averaging over the factorizations of any $x$ bounds its minimum cost by $8d/n$. If $\phi$ failed to preserve a product, two distinct target labels would force combined cost at least $2n$, whereas the product estimate gives at most $56d/n$. This contradicts $28d<n^2$. The same separation argument proves injectivity. Finiteness then gives a bijection. [Translation estimates](Moufang/Translation.lean) · [Averaging and isomorphism](Moufang/Rounding.lean)

## Reproduce the checks

The project pins Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Lake records all nine Git dependencies. [Toolchain](lean-toolchain) · [Manifest](lake-manifest.json)

```sh
lake exe cache get Mathlib.Algebra.Order.Archimedean.Real.Basic Mathlib.Data.Finset.Card Mathlib.InformationTheory.Hamming
lake build
```

Run Comparator on Linux with bubblewrap installed and the toolchain binaries on the search path. [Comparator configuration](comparator.json)

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config comparator.json
```

On 2 December 2026, the combined project built on Windows. Comparator matched all twelve declarations and both the Lean default kernel and NanoDa accepted the Solution export. Independent verified replay with `con-ron` accepted 9,215 declarations. All twelve theorems use exactly `propext`, `Classical.choice`, and `Quot.sound`. The local Windows Comparator ran with its sandbox disabled.

The twelve deliberate placeholders in the Challenge identify the statements for comparison. The Solution and proof modules have zero placeholders and use no custom axioms. The selected project directory is the repository root. Palomar’s metadata validator and the upstream v0.4 schema validated the provenance. The source checks covered all ten Lean modules, the license and the original proof-note digest.

## Authorship and review

GPT-6.2 Astra assisted substantially with developing the mathematical proofs, formalizing them in Lean, and generating the manuscript. The model had access to Exa, Wolfram and Visual Studio Code. Yi Taifeng verified the original Bol construction and checked the proof of the Moufang isomorphism theorem by hand. Lean 4.36.0 verified both main theorems, including the sharp Bol lower bound and the Moufang isomorphism threshold. [Formalization metadata](formalization.yaml)
