# Bol loops are not quadratic

**Yi Taifeng.** For each $m \ge 2$, there are nonisomorphic left Bol loops of order $n=2^{m+1}$ on one set whose multiplication tables differ in exactly $n$ cells. For each $m \ge 3$, both loops can be nonassociative. The same conclusions hold for right Bol loops. Thus the normalized distance is $1/n$ along a family of unbounded order, answering Aleš Drápal’s quadraticity question for Bol loops.

The [manuscript](manuscript/bol-loop-distance.pdf) gives the proof. The [LaTeX source](manuscript/bol-loop-distance.tex), [original proof note](provenance/bol-loop-distance-2026-11-28.md), and [structured provenance](formalization.yaml) accompany the development.

## The mathematical statement

Table distance counts ordered pairs on which two products on the same labeled carrier disagree. Quadraticity means that a single real $c>0$ forces isomorphism whenever the distance is strictly less than $c n^2$, for every finite order and every pair in the class. The proposed products change two rows, in half their entries. Squares distinguish the resulting loops up to arbitrary relabeling. Every two distinct left Bol tables of order $n$ differ in at least $n$ cells. Transposition yields the right Bol bound. The examples attain both bounds.

The independently readable [Challenge](Challenge.lean) spells out the loop axioms, both Bol identities, isomorphism, finite enumeration, distance, and the real-valued quadraticity condition. The selected declarations all belong to `BolDistance`.

| Declaration | Mathematical content |
| --- | --- |
| `leftBol_exact_distance` | A nonisomorphic left Bol pair at distance $n$ for every $m \ge 2$. |
| `proper_leftBol_exact_distance` | Both operations fail associativity for every $m \ge 3$. |
| `rightBol_exact_distance` | The exact-distance family under the right Bol convention. |
| `proper_rightBol_exact_distance` | The right Bol family with both loops nonassociative. |
| `leftBol_not_quadratic` | Failure of quadraticity for left Bol loops and for their nonassociative subclass. |
| `rightBol_not_quadratic` | The corresponding two conclusions for right Bol loops. |
| `leftBol_distance_lower_bound` | The distance between distinct left Bol tables is at least their order. |
| `rightBol_distance_lower_bound` | The same lower bound for distinct right Bol tables. |

[Algebra.lean](Algebra.lean) proves the loop and left Bol identities for the full family of twists, constructs the examples and distinguishes them by squares. [Counting.lean](Counting.lean) proves that the carrier is enumerated exactly once, counts unequal cells, and proves invariance under transposition. [Solution.lean](Solution.lean) assembles the examples, proves the assertions about right Bol loops, and rules out every real $c>0$.

## Reproduce the checks

The project pins Lean 4.36.0 and the matching Mathlib release at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Lake records all nine Git dependencies in the [manifest](lake-manifest.json).

```sh
lake exe cache get Mathlib.Algebra.Order.Archimedean.Real.Basic Mathlib.Data.Finset.Card
lake build
```

On Linux with bubblewrap available, run the project’s [Comparator configuration](comparator.json) from the repository root. Add the pinned toolchain’s binaries to the search path for NanoDa.

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config comparator.json
```

On 2 December 2026, the complete project built on Windows. The eight deliberate placeholders in the Challenge mark the statements to compare. The proof modules have zero placeholders or custom axioms. Each selected Solution theorem reports exactly `propext`, `Classical.choice`, and `Quot.sound`.

The pinned toolchain’s exporter produced fresh Challenge and Solution exports for all eight declarations and the kernel primitives. Lake Comparator accepted the comparison and both the Lean kernel and NanoDa accepted the Solution. A separate `con-ron --jobs=2 --verified` replay accepted 8,178 declarations. The local Comparator used its unsandboxed mode on Windows. Palomar conducts its own isolated build and editorial review.

Palomar’s metadata validator and the upstream `formalization.yaml` v0.4 schema both accepted the provenance. Palomar’s source checks accepted all seven Lean module headers. The submission project directory is the repository root and the configuration path is `comparator.json`.

## Authorship and AI assistance

I used GPT-6.2 Astra for substantial assistance in developing the proof, formalizing it in Lean, and drafting this manuscript. The model had access to Exa, Wolfram, and Visual Studio Code. I verified the original construction. Lean checks both the original results and the lower bound added during revision.

Drápal posed the two questions at Loops ’99. Vojtěchovský gave the distance-eight comparison with the group C₄ × C₂. The ambient extension belongs to the class of right-additive factor sets of Kinyon, Phillips and Vojtěchovský. The Bol manuscript gives sparse equality examples and a general lower bound. [Original problem, p. 1](https://web.archive.org/web/20070610010538/http://www.karlin.mff.cuni.cz/~loops99/problems.ps) · [Order-eight comparison](https://dml.cz/handle/10338.dmlcz/119465) · [Factor-set construction, Lemma 6.3](https://arxiv.org/abs/math/0601363)
