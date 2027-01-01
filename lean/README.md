<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All six main theorems of version 2 of the paper (eight Lean theorem declarations, including the two §1 variants of Theorem 1.1) are proved, given cited theorems from the literature and steps of this paper's own proof (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | checks every proof step against Lean's kernel | passed |
| nanoda | an independent external proof checker | passed |
| Comparator | the 8 compared theorems match their stated Lean declarations in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_polya_initial_ranks_high_dimension/
<!-- LIVE-LINKS-END -->

# Gaps Between Optimal Dirichlet Eigenvalues Decay at Most Polynomially in Every Dimension

Theorem numbers as in version 2 of the paper.

Section numbers below and the Lean names also follow version 2. Version 4 has a new title and a new order:

| Lean name | Versions 2 and 3 | Version 4 |
| --- | --- | --- |
| `theorem_8_1` | Theorem 8.1 | Theorem 1.1 |
| `theorem_8_2` | Theorem 8.2 | Theorem 1.2 |
| `theorem_3_1` | Theorem 3.1 | Theorem 1.3 |
| `theorem_1_1` and its two variants | Theorem 1.1 | Theorem 1.5 |
| `theorem_6_1` | Theorem 6.1 | Theorem 8.2 |
| `theorem_7_1` | Theorem 7.1 | Theorem 8.3 |

Theorem 1.3 of version 4 is proved from one cited theorem alone. For Theorems 1.1 and 1.2 of version 4, central steps of the paper's own proof (its Sections 4 to 6) are assumed here and not yet proved in Lean, see `TwoPhaseSobolevStandard` below. Theorem 1.4 and Remark 3.1 of version 4 have no Lean statement; relative to version 4 this formalization is partial.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_polya_initial_ranks_high_dimension).

## Results

All eight declarations in [`PolyaHighDim/Paper/Statements.lean`](PolyaHighDim/Paper/Statements.lean) (matched in [`RegistryChallenge.lean`](RegistryChallenge.lean)) are proved using only Lean's three standard axioms, with all external results and background interfaces passed as explicit typed theorem parameters (zero custom axioms):

1. `PolyaHighDim.theorem_1_1` (Theorem 1.1, main `1.825` bound): strict Dirichlet Pólya bound for all integers `1 ≤ n ≤ (1.825 √d)^d` on every open set `U ⊂ ℝ^d` of positive finite volume in sufficiently high dimension `d ≥ d0` (`d0 ≥ 2`).
2. `PolyaHighDim.theorem_1_1_rs_lw` (Theorem 1.1, `1.610` variant in §1): strict Dirichlet Pólya bound for all integers `1 ≤ n ≤ (1.610 √d)^d` on every open set `U ⊂ ℝ^d` of positive finite volume in sufficiently high dimension `d ≥ d0` (`d0 ≥ 2`), using Read–Schulz (2.1) and Laptev–Weidl Theorem 3.1.
3. `PolyaHighDim.theorem_1_1_unsliced` (Theorem 1.1, `1.423` unsliced variant in §1): strict Dirichlet Pólya bound for all integers `1 ≤ n ≤ (1.423 √d)^d` on every open set `U ⊂ ℝ^d` of positive finite volume in sufficiently high dimension `d ≥ d0` (`d0 ≥ 2`), without any operator-valued Lieb–Thirring hypothesis.
4. `PolyaHighDim.theorem_3_1` (Theorem 3.1): for every `d ≥ 1`, `r ≥ 1`, and real symmetric positive semidefinite `r × r` matrix `Q` (`Q.PosSemidef`), the finite-sample Gaussian overlap comparison `J_{p,Q}(U) ≤ J_{p,Q}(B_R)` (where `B_R` is the ball of the same volume as `U`, `|B_R| = |U|`) holds for all open sets `U ⊂ ℝ^d` of positive finite volume if and only if `rank Q ≤ d` (for `1 ≤ p < d`), and holds for all such `U` when `p = d`.
5. `PolyaHighDim.theorem_6_1` (Theorem 6.1): there exist constants `C > 0`, `c > 0`, and `d0 ≥ 5` such that for every `d ≥ d0` and every bounded open convex set `U ⊂ ℝ^d` of positive volume, the surface-area counting criterion holds for every `E > 0` (`C / d ≤ S(U) / (|U| √E) → N_U(E) < L_{0,d} |U| E^{d/2}`) and the strict Dirichlet Pólya bound holds for all integers `1 ≤ n ≤ (c d)^d`.
6. `PolyaHighDim.theorem_7_1` (Theorem 7.1): there exist constants `c > 0` and `d0 ≥ 5` such that for every `d ≥ d0`, every `1 ≤ m < d`, and every bounded open set `U ⊂ ℝ^d` of positive volume whose parallel `m`-sections are convex or empty almost everywhere, the strict Dirichlet Pólya bound holds for all integers `1 ≤ n ≤ (c √(d m))^d`.
7. `PolyaHighDim.theorem_8_1` (Theorem 8.1): in every dimension `d ≥ 2`, there exist constants `c_d > 0` and `c'_d > 0` such that for every `j ≥ 1`, `c_d j^{-(d-1)/2} ≤ m_{j+1} - m_j ≤ m_1` and `1 + c'_d j^{-(d+1)/2} ≤ Λ_{j+1}/Λ_j` (and the same ratio bound for any open volume-1 minimizer of `λ_j`), where `m_j = inf{|U| : N_U(1) ≥ j}` (at `-Δ`-eigenvalue threshold `1`) and `Λ_j = inf{λ_j(U) : |U| = 1}`, assuming neither existence nor regularity of optimal sets.
8. `PolyaHighDim.theorem_8_2` (Theorem 8.2): in every dimension `d ≥ 2`, there exists `b_d > 0` such that every bounded open set `U ⊂ ℝ^d` with `N_U(1) ≥ 2` admits a bounded open set `G̃ ⊂ ℝ^d` retaining `N_{G̃}(1) ≥ N_U(1) - 1` eigenvalues at most `1` and satisfying `|G̃| ≤ |U| - b_d (1 + |U|)^{-(d-1)/2}`.

## Assumptions and Scope

All eight theorems are proved from cited external inputs (Berezin–Li–Yau, Harrell–Hermi, Peteranderl, Read–Schulz, Laptev–Weidl, Brascamp–Lieb–Luttinger, Nemes, and Salato) and — for Theorems 1.1, 6.1, 7.1, 8.1, and 8.2 — from the analytic, geometric, and paper-step interfaces listed below, passed as theorem parameters rather than declared as custom axioms. These external inputs and assumed interfaces are not formalized in Lean.

- **Theorem 3.1 (`PolyaHighDim.theorem_3_1`)** assumes **only** the cited theorem `BrascampLiebLuttingerThm34` (Brascamp, Lieb, and Luttinger 1974, Theorem 3.4) and **zero** analytic or paper-step interfaces.
- **Cited external published/preprint results** (defined in [`PolyaHighDim/Defs/Core.lean`](PolyaHighDim/Defs/Core.lean) and re-exported by [`PolyaHighDim/Inputs/Published.lean`](PolyaHighDim/Inputs/Published.lean)):
  - `BerezinLiYau` — Berezin (1972) and Li–Yau (1983).
  - `HarrellHermiThm21` — Harrell and Hermi (2007), Theorem 2.1, (2.5).
  - `PeteranderlThm1ii` — Peteranderl (2026), Theorem 1(ii), over `OpValuedLTModel`.
  - `ReadSchulz21` — Read and Schulz (2026), eq. (2.1), over `OpValuedLTModel`.
  - `LaptevWeidlThm31` — Laptev and Weidl (1999), Theorem 3.1, over `OpValuedLTModel`.
  - `BrascampLiebLuttingerThm34` — Brascamp, Lieb, and Luttinger (1974), Theorem 3.4.
  - `NemesThm12` — Nemes (2021), Theorem 1.2 and (1.5).
  - `SalatoSphericalTwoPhase` — Salato (2025), Section 5, (39).
- **Analytic, geometric, and paper-step interfaces** (defined in [`PolyaHighDim/Defs/Core.lean`](PolyaHighDim/Defs/Core.lean) and re-exported by [`PolyaHighDim/Inputs/Published.lean`](PolyaHighDim/Inputs/Published.lean) and [`PolyaHighDim/Inputs/Standard.lean`](PolyaHighDim/Inputs/Standard.lean)):
  - `OpValuedLTModel` (used by `theorem_1_1` and `theorem_1_1_rs_lw`): abstract operator-valued Schrödinger Riesz-mean model carrying the variational slicing and dimensional-splitting identities of §2.1.
  - `SectionalHeatBridgeStandard` (used by `theorem_1_1`, `theorem_1_1_rs_lw`, `theorem_1_1_unsliced`, `theorem_7_1`): fixed-plane sectional heat-trace bound by the sampled Gaussian bridge probability (§3).
  - `BrownianBridgeAiryStandard` (used by `theorem_1_1`, `theorem_1_1_rs_lw`, `theorem_1_1_unsliced`, `theorem_7_1`): continuous Brownian bridge, Cameron–Martin tilting (§5), Dirichlet Feynman–Kac Airy trace formula (§5), and fixed-grid ball polar-coordinate weak convergence (§4). Layer-cake conversion, finite-grid approximation (via uniform grids, `dyadic_grid_approx`), and ball-overlap radius monotonicity are proved directly in `BridgeLimitAndRanks.lean`.
  - `ConvexHeatKernelStandard` and `ConvexGeometryStandard` (used only by `theorem_6_1`): convex-domain heat-kernel half-space reflection bound, Euclidean isoperimetry, inner-parallel and four-direction volume-root tangents, projected boundary area rotation average, and the 4D Neumann-cube covering and orthant lattice count of §6.
  - `ParallelSectionStandard` (used only by `theorem_7_1`): the uniform-constant random 4-frame fiber assembly estimate of §§7.1–7.3.
  - `TwoPhaseSobolevStandard` (used only by `theorem_8_1` and `theorem_8_2`): spherical-to-Gaussian scaling limit, 3D radial Gaussian lifting, Lemma 9.1 Gaussian conjugation/cutoff Poincaré bound, highest dense ball selection (§11), and spectral evolution with radial deformation transport (§§9.2–11), restricted to smooth compactly supported nonnegative pointwise-disjoint test functions (`IsSmoothGaussTest`).
- **Proved spectral foundations in [`PolyaHighDim/Proofs/CoreSpectral.lean`](PolyaHighDim/Proofs/CoreSpectral.lean):** bounded exhaustion convergence (`exhaustion_eig_tendsto`) is proved unconditionally; compactness (`dirichletEig0_tendsto_atTop`, which carries an unused `BerezinLiYau` parameter), disjoint-union counting superadditivity at `E = 1` (`dirichletCount_disjoint_union`), bounded-domain reduction of `m_j`, scaling `m_j = Λ_j^{d/2}` (with `m_j = inf{|U| : N_U(1) ≥ j}` at `-Δ`-eigenvalue threshold `1` and `Λ_j = inf{λ_j(U) : |U| = 1}`), Colbois–El Soufi subadditivity (`m_{j+1} - m_j ≤ m_1`), and the full reduction `theorem_8_1_of_cut` of Theorem 8.1 to Theorem 8.2 (with the Theorem 8.2 cutoff) take `BerezinLiYau`.

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for the proof guide, [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the claim-by-claim map, and [`RegistryChallenge.lean`](RegistryChallenge.lean) for the self-contained compared statements.

## How to Verify

Install Lean 4 via [`elan`](https://github.com/leanprover/elan) using the toolchain pinned in [`lean-toolchain`](lean-toolchain) (`leanprover/lean4:v4.37.1`), then run from this folder:

```bash
./scripts/check.sh && lake build RegistryChallenge RegistrySolution && lake env lean PrintAxioms.lean
```

Expected final output: `PASS Build, source scan and mapped declaration audit.`, followed by the declaration checks and axiom reports showing only Lean's three standard axioms for all eight declarations.

To run the independent statement comparator (standard mode with `nanoda`, and `--paranoid` mode):

```bash
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config comparator.json
lake comparator --paranoid --config <(jq 'del(.enable_nanoda)' comparator.json)
```

Expected final line from each mode: `Your solution is okay!`

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [`../LICENSE`](../LICENSE).
