<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda independently checked the proofs. Comparator matched the Lean statements.**

Partial proof of version 4 of the paper. Of the seven numbered theorems in version 4, five (Theorems 1.1, 1.2, 1.3, 1.5, and 8.2, in seven Lean declarations including the two Table 1 variants of Theorem 1.5) follow from cited results alone. **Theorem 8.3 also assumes one step of this paper's own proof**, the uniform estimate for large parallel sections in Appendix E (Subsections E.1–E.5). Theorem 1.4 and Remarks 3.1, 6.1, and 8.1 are not formalized in Lean. All eight Lean statements take their inputs as explicit hypotheses, with zero custom Lean axioms.

| Check | What it checks | Result |
| --- | --- | --- |
| Lean 4 | The kernel checks the proof terms | passed |
| nanoda | An independent kernel checks the exported solution | passed |
| Comparator | The eight proved theorems match the stated Lean declarations in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_polya_initial_ranks_high_dimension/
<!-- LIVE-LINKS-END -->

# Gaps Between Optimal Dirichlet Eigenvalues Decay at Most Polynomially in Every Dimension

Theorem numbers as in version 4 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_polya_initial_ranks_high_dimension).
[Read version 4 on Zenodo](https://doi.org/10.5281/zenodo.25859032).

## Results

All 8 checked statements are proved given explicit hypotheses. Three statements cover Theorem 1.5 and its two Table 1 constants in Section 8. The seven statements for Theorems 1.1, 1.2, 1.3, 1.5, and 8.2 require no step of the paper's own proof as an assumption. The Lean identifiers in `PolyaHighDim.V3` retain the numbering of version 3; the table below and the [claim map](CLAIM_MAP.tsv) map each declaration to version 4 and list its inputs.

| Theorem | Declaration in `PolyaHighDim.V3` | Result | Assumptions |
| --- | --- | --- | --- |
| 1.1 | `theorem_8_1` | Two bounds on successive optimal volume differences and a lower bound on eigenvalue ratios, also for a volume-one minimizer if it exists | Berezin–Li–Yau and Salato |
| 1.2 | `theorem_8_2` | Volume saving on a bounded open set with at least two eigenvalues at most one, losing at most one from this count | Salato |
| 1.3 | `theorem_3_1` | Gaussian overlap comparison, including the converse for `1 ≤ p < d` and the full-dimensional case | Brascamp–Lieb–Luttinger |
| 1.5 | `theorem_1_1` | Strict Dirichlet Pólya bound through rank `(1.825 √d)^d` | Five common inputs below and Peteranderl |
| 1.5 (Table 1) | `theorem_1_1_rs_lw` | Bound through rank `(1.610 √d)^d` | Five common inputs, Read–Schulz and Laptev–Weidl |
| 1.5 (Table 1) | `theorem_1_1_unsliced` | Bound through rank `(1.423 √d)^d` | Five common inputs |
| 8.2 | `theorem_6_1` | Surface-area counting criterion and strict Pólya bound through rank `(c d)^d` for bounded open convex sets of positive volume | Berezin–Li–Yau, Harrell–Hermi, Minkowski's first inequality and the cosine expansion on a box |
| 8.3 | `theorem_7_1` | Strict Pólya bound through rank `(c √(d m))^d` for bounded open sets of positive volume with almost every parallel m-section convex or empty, `1 ≤ m < d` | Five common inputs and the paper's parallel-section estimate |

The rank ranges start at one and hold in sufficiently high dimension. Theorems 1.1 and 1.2 apply in every dimension at least two. For Theorem 1.3, fix a positive semidefinite covariance matrix and `1 ≤ p < d`. The equal-volume ball maximizes the overlap probability for every open set of finite positive volume if and only if the matrix has rank at most `d`. For `p = d` there is no rank restriction. Theorem 1.5 applies to all open sets of finite positive volume.

**Not formalized in version 4.** Four results added in version 4 have no Lean statement in this package:

- **Theorem 1.4** (Section 1): the asymptotic upper bound `e H(a)` for `N_U(E) / (L_{0,d} |U| E^{d/2})` under `R √E ≤ d^{3/2}/a`.
- **Remark 3.1** (Section 3): strict increase without a rate from the regularity of optimal sets.
- **Remark 6.1** (Section 6): the dilation-only lower bound `m_{j+1} - m_j ≥ c_d j^{-d/2}` without the radial deformation.
- **Remark 8.1** (Section 8): the asymptotic limit `2 Φ(-a/4)` of the bound of He, Tang, and Wang and its numerical comparison with `e H(a)`.

## Assumptions

The 11 outside results are passed as explicit theorem parameters and are not proved in this package.

- **Five common rank inputs** are `BerezinLiYau`, `HarrellHermiThm21`, `BrascampLiebLuttingerThm34`, `NemesThm12` and `Darling1983`.
- **Three operator inequalities** are `LT.Peteranderl`, `LT.ReadSchulz` and `LT.LaptevWeidl`. These use finite-rank potentials and orthonormal trials.
- **Two inputs for convex sets** are `ConvexBody.MinkowskiFirst` and `Cubes.CosineExpansion`.
- **The spherical inequality** is `SalatoSphericalTwoPhase`.

For Lemma C.1 (Appendix C.3), Lean uses Darling's 1983 transform of the maximum of a Brownian bridge minus its mean, in the normalization of [Janson (2007), equations (18) and (80)](https://arxiv.org/pdf/0704.2289). This gives a different proof from the Dirichlet Feynman–Kac derivation in Appendix C.3. Darling and Janson are additional references for the formalization.

The one assumed step of the paper is `ParallelSectionStandard.section_fiber_assembly`. It supplies the averaged counting estimate for large sections used in Theorem 8.3 (Appendix E, Subsections E.1–E.5). The [proof guide](WHAT_TO_READ.md) gives the sources, the supporting results proved for Appendix E, and what remains open.

## How to verify

Install [elan](https://github.com/leanprover/elan) and Python 3. Use Linux with `bash`, `sha256sum`, Git and Bubblewrap. The [toolchain](lean-toolchain) selects Lean 4.37.1 and the [manifest](lake-manifest.json) pins Mathlib. From this folder run

```sh
./scripts/check.sh
lake env lean PrintAxioms.lean
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config comparator.json
```

The script ends with `PASS Build, source scan and mapped declaration audit.` The next command prints the eight types and their kernel dependencies. Comparator ends with `Your solution is okay!` The eight open proof bodies in the [comparison statements](RegistryChallenge.lean) are intentional. The [solution](RegistrySolution.lean) imports the proofs independently.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
[THIRD_PARTY.md](THIRD_PARTY.md) identifies the Apache-2.0 code and its authors.
