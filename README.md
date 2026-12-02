# Bol loops are not quadratic

**Yi Taifeng.** For each $m \ge 2$, there are nonisomorphic left Bol loops of order $n=2^{m+1}$ on one set whose multiplication tables differ in exactly $n$ cells. For each $m \ge 3$, both loops can be nonassociative. The same conclusions hold for right Bol loops. Thus the normalized distance is $1/n$ along a family of unbounded order, answering Aleš Drápal’s quadraticity question for Bol loops.

The [two-page manuscript](manuscript/bol-loop-distance.pdf) gives the proof. The [LaTeX source](manuscript/bol-loop-distance.tex), [original proof note](provenance/bol-loop-distance-2026-11-28.md), and [structured provenance](formalization.yaml) accompany the development.

## The mathematical statement

Table distance counts ordered pairs on which two products on the same labeled carrier disagree. Quadraticity means that a single real $c>0$ forces isomorphism whenever the distance is strictly less than $c n^2$, for every finite order and every pair in the class. The proposed products change two rows, in half their entries. Squares distinguish the resulting loops up to arbitrary relabeling.

The independently readable [Challenge](Challenge.lean) spells out the loop axioms, both Bol identities, isomorphism, finite enumeration, distance, and the real-valued quadraticity condition. The selected declarations all belong to `BolDistance`.

| Declaration | Mathematical content |
| --- | --- |
| `leftBol_exact_distance` | A nonisomorphic left Bol pair at distance $n$ for every $m \ge 2$. |
| `proper_leftBol_exact_distance` | Both operations fail associativity for every $m \ge 3$. |
| `rightBol_exact_distance` | The exact-distance family under the right Bol convention. |
| `proper_rightBol_exact_distance` | The right Bol family with both loops nonassociative. |
| `leftBol_not_quadratic` | Failure of quadraticity for left Bol loops and for their nonassociative subclass. |
| `rightBol_not_quadratic` | The corresponding two conclusions for right Bol loops. |

[Algebra.lean](Algebra.lean) proves the loop and left Bol identities for the full family of twists, constructs the examples and distinguishes them by squares. [Counting.lean](Counting.lean) proves that the carrier is enumerated exactly once, counts unequal cells, and proves invariance under transposition. [Solution.lean](Solution.lean) assembles the examples, proves the assertions about right Bol loops, and rules out every real $c>0$.

## Reproduce the checks

The project pins Lean 4.36.0 and the matching Mathlib release at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Lake records all nine Git dependencies in the [manifest](lake-manifest.json).

```sh
lake exe cache get Mathlib.Algebra.Order.Archimedean.Real.Basic
lake build
```

On Linux with bubblewrap available, run the project’s [Comparator configuration](comparator.json) from the repository root. Add the pinned toolchain’s binaries to the search path for NanoDa.

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config comparator.json
```

On 2 December 2026, the complete project built on Windows. The six deliberate placeholders in the Challenge mark the statements to compare. The proof modules have zero placeholders or custom axioms. Each selected Solution theorem reports exactly `propext`, `Classical.choice`, and `Quot.sound`.

The pinned toolchain’s exporter produced fresh Challenge and Solution exports for all six declarations and the kernel primitives. Lake Comparator accepted the comparison and both the Lean kernel and NanoDa accepted the Solution. A separate `con-ron --jobs=2 --verified` replay accepted 7,131 declarations. The local Comparator used its unsandboxed mode on Windows. Palomar conducts its own isolated build and editorial review.

Palomar’s metadata validator and the upstream `formalization.yaml` v0.4 schema both accepted the provenance. Palomar’s source checks accepted all five Lean module headers. The submission project directory is the repository root and the configuration path is `comparator.json`.

## Authorship and AI assistance

I used GPT-6.2 Astra for substantial assistance in developing the proof, formalizing it in Lean, and drafting this manuscript. The model had access to Exa, Wolfram, and Visual Studio Code. I verified the proof and take responsibility for the result and its presentation.

The problem was posed by Aleš Drápal at Loops ’99. Petr Vojtěchovský’s Remark 5.5 gives order-eight examples at distance eight from the group $C_4 \times C_2$. The proof note supplies the family of unbounded order formalized here. [Problem list](https://en.wikipedia.org/wiki/List_of_problems_in_loop_theory_and_quasigroup_theory#Are_two_Bol_loops_with_similar_multiplication_tables_isomorphic?) · [Vojtěchovský’s article](https://dml.cz/handle/10338.dmlcz/119465)
