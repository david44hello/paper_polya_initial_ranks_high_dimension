# Sharp Rank Threshold for Random-Plane Gaussian Rearrangement Inequalities (Theorem 3.1)

Minimal Lean 4 formalization of **Theorem 3.1** (`PolyaHighDim.theorem_3_1`) from version 2 of *High-Dimensional Drums of Any Shape Obey Pólya's (1954) Conjecture at Every Tone up to a Superexponential Rank* (Dave Goel, [doi:10.5281/zenodo.25653673](https://doi.org/10.5281/zenodo.25653673), version 2 [doi:10.5281/zenodo.25677791](https://doi.org/10.5281/zenodo.25677791)).

## What Is in This Repository

- [`lean/`](lean/README.md): self-contained Lean 4 (`v4.37.1`) formalization of `PolyaHighDim.theorem_3_1`, including the standalone challenge [`lean/RegistryChallenge.lean`](lean/RegistryChallenge.lean), solution [`lean/RegistrySolution.lean`](lean/RegistrySolution.lean), comparator configuration [`lean/comparator.json`](lean/comparator.json), registry metadata [`lean/formalization.yaml`](lean/formalization.yaml), and verification script [`lean/scripts/check.sh`](lean/scripts/check.sh).

## Scope of This Comparison

- **Compared theorem (`PolyaHighDim.theorem_3_1`, Section 3, Theorem 3.1):**
  - The abstract states the proper-plane (`1 ≤ p < d`) rank equivalence; Section 3 (Theorem 3.1) adds the full-dimensional `p = d` companion case.
  - For every `d ≥ 1`, `r ≥ 1`, and real symmetric positive semidefinite `r × r` matrix `Q` (`Q.PosSemidef`):
    1. For every `1 ≤ p < d`, the random-plane finite-sample Gaussian overlap inequality `J_{p,Q}(U) ≤ J_{p,Q}(B_R)` (where `B_R` is the equal-volume open ball `|B_R| = |U|`) holds for every open set `U ⊂ ℝ^d` of positive finite Lebesgue measure (`IsFiniteVolOpen U`) **if and only if** `Q.rank ≤ d`.
    2. For `p = d`, `J_{d,Q}(U) ≤ J_{d,Q}(B_R)` holds for every open set `U ⊂ ℝ^d` of positive finite Lebesgue measure, with no rank restriction on `Q`.
  - **Sole external hypothesis:** `BrascampLiebLuttingerThm34` — the specialization of Brascamp, Lieb, and Luttinger (1974), Theorem 3.4 (*J. Funct. Anal.* 17, 227–237), to indicators of a finite-volume open set `U` and independent standard Gaussian vectors — passed explicitly as a theorem parameter; no custom axioms are declared. This external input is stated in Lean as a hypothesis in that specialization, and its proof (including the specialization from the general theorem) is not formalized in Lean. No other step of the paper is assumed.
- **Omitted results of the paper:** The paper's spectral Dirichlet eigenvalue theorems (Theorem 1.1 and its `1.610`/`1.423` variants, Theorem 6.1, Theorem 7.1, Theorem 8.1, and Theorem 8.2) and supporting lemmas (Lemmas 5.1, 7.2, 7.3, 9.1, 9.2, and 10.1) are omitted because their formalizations currently depend on unproved analytic, geometric, and Brownian-bridge interfaces. Those formalizations are not part of this minimal package, which contains only the files for Theorem 3.1.

## Rights

Copyright (C) Dave Goel 2026–now. Licensed under [CC-BY-NC-SA-4.0](LICENSE).
