# Sharp Rank Threshold for Random-Plane Gaussian Rearrangement Inequalities (Theorem 3.1)

Theorem number as in version 2 of *High-Dimensional Drums of Any Shape Obey Pólya's (1954) Conjecture at Every Tone up to a Superexponential Rank* ([doi:10.5281/zenodo.25653673](https://doi.org/10.5281/zenodo.25653673), v2 [doi:10.5281/zenodo.25677791](https://doi.org/10.5281/zenodo.25677791)).

## Result Compared

- **`PolyaHighDim.theorem_3_1` (Section 3, Theorem 3.1):** The abstract states the proper-plane (`1 ≤ p < d`) equivalence, and Section 3 (Theorem 3.1) adds the full-dimensional `p = d` companion case. Assuming only `BrascampLiebLuttingerThm34` (the specialization of Brascamp, Lieb, and Luttinger 1974, Theorem 3.4, *J. Funct. Anal.* 17, 227–237, to indicators of finite-volume open sets and independent standard Gaussian vectors), for every `d ≥ 1`, `r ≥ 1`, and real symmetric positive semidefinite `r × r` matrix `Q` (`Q.PosSemidef`):
  - for every `1 ≤ p < d`, the finite-sample random-plane Gaussian overlap inequality `J_{p,Q}(U) ≤ J_{p,Q}(B_R)` (with equal-volume ball `|B_R| = |U|`) holds for all open sets `U ⊂ ℝ^d` of positive finite Lebesgue measure (`IsFiniteVolOpen U`) **if and only if** `Q.rank ≤ d`;
  - for `p = d`, `J_{d,Q}(U) ≤ J_{d,Q}(B_R)` holds for all `IsFiniteVolOpen U`, with no rank bound on `Q`.

## Assumptions and Omitted Paper Results

- **Sole external hypothesis:** `PolyaHighDim.theorem_3_1` is proved from `BrascampLiebLuttingerThm34` (the special case of Brascamp, Lieb, and Luttinger 1974, Theorem 3.4, for indicators of finite-volume open sets and independent standard Gaussian vectors), passed as a theorem parameter; no custom axioms are declared. This external input is stated in Lean as a hypothesis in the specialization above, and its proof (including the passage from the general theorem to this specialization) is not formalized in Lean. No other step of the paper is assumed, and only Lean's three standard axioms are used.
- **Omitted results of the paper:** The paper's spectral Dirichlet eigenvalue theorems (Theorem 1.1 and its `1.610`/`1.423` variants, Theorem 6.1, Theorem 7.1, Theorem 8.1, and Theorem 8.2) and lemmas (Lemmas 5.1, 7.2, 7.3, 9.1, 9.2, and 10.1) are omitted from this comparison because their formalizations currently rely on unproved analytic, geometric, and Brownian-bridge interfaces. Those formalizations are not part of this minimal package, which contains only the files for Theorem 3.1.

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md), [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv), [`RegistryChallenge.lean`](RegistryChallenge.lean), and [`formalization.yaml`](formalization.yaml).

## How to Verify

Install Lean 4 via [`elan`](https://github.com/leanprover/elan) using the toolchain pinned in [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.37.1`), then run from this folder:

```bash
./scripts/check.sh && lake build RegistryChallenge RegistrySolution && lake env lean PrintAxioms.lean
```

Expected final output: `PASS Build, source scan and mapped declaration audit.`, followed by the declaration check and axiom report showing only Lean's three standard axioms for `PolyaHighDim.theorem_3_1`.

To run the independent statement comparator:

```bash
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config comparator.json
lake comparator --paranoid --config <(jq 'del(.enable_nanoda)' comparator.json)
```

Expected final line from each mode: `Your solution is okay!`

## Rights

Copyright (C) Dave Goel 2026–now. Licensed under [CC-BY-NC-SA-4.0](../LICENSE).
