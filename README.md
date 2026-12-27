# High-Dimensional Drums of Any Shape Obey Pólya's (1954) Conjecture at Every Tone up to a Superexponential Rank

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/LTHJV.NZZDV  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25688167  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25653673

## Abstract

Pólya conjectured in 1954 that every Dirichlet eigenvalue of a domain in R^d is at least the value that Weyl's law predicts from its rank and the volume of the domain. We prove this with strict inequality for every open set of finite positive volume and every rank up to (1.825√d)^d, when d exceeds a threshold independent of the set. The proof uses operator-valued Lieb–Thirring inequalities and monotonicity of normalized Riesz means to reduce the count to heat traces on random sections, and samples a Brownian bridge at finitely many times. For 1 ≤ p < d, move a uniformly random point of U by finitely many centered jointly Gaussian displacements in a uniformly random p-plane, with covariance blocks Q_ij I_p in orthonormal coordinates, where plane and displacements are chosen independently of the point. The probability that all moved points lie in U is at most that for the equal-volume ball, for every open U of finite positive volume, if and only if rank Q ≤ d. In large dimensions, combining the general bound with Neumann cuts in four directions gives the range (cd)^d for bounded convex domains, with an absolute constant c > 0, and (c√(dm))^d for bounded open sets whose parallel sections of dimension 1 ≤ m < d are convex or empty almost everywhere. We also study the infimum of the volumes of open sets with at least j eigenvalues not exceeding one. Pólya's conjecture bounds it below by (2π)^d j/ω_d, where ω_d is the volume of the unit ball. In every dimension d ≥ 2 we prove that it increases from j to j+1 by at least c_d j^(−(d−1)/2), where c_d > 0 depends only on d. Hence at fixed volume the infimum of the (j+1)st eigenvalue is strictly larger than that of the jth. We assume neither existence nor regularity of optimal sets.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_polya_initial_ranks_high_dimension/tree/main/lean (checked with `lake comparator` using `nanoda` 0.4.32). **Partial formalization.** All six main theorems of version 3 of the paper (eight Lean theorem declarations, including the two §1 variants of Theorem 1.1) are proved in Lean 4 with no custom axioms, given eight cited results from the literature (Berezin–Li–Yau, Harrell–Hermi, Peteranderl, Read–Schulz, Laptev–Weidl, Brascamp–Lieb–Luttinger, Nemes, and Salato) and — for Theorems 1.1, 6.1, 7.1, 8.1, and 8.2 — analytic, geometric, and paper-step interfaces passed as explicit theorem parameters (not formalized in Lean, and not custom Lean axioms). Theorem 3.1 (`PolyaHighDim.theorem_3_1`) assumes only Brascamp–Lieb–Luttinger (1974) Theorem 3.4 and no paper-step interfaces. See [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the full scope and declaration map.

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_polya_initial_ranks_high_dimension/

## Contents

- `paper/polya_initial_ranks_high_dimension_v3.pdf`: the paper (v3, 24 pages).
- `paper/polya_initial_ranks_high_dimension_v3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_polya_initial_ranks_high_dimension/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_polya_initial_ranks_high_dimension/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 10:35:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981680** (`2026-12-26 11:21:01 UTC`)
- **`v2-lean`** — [`timestamps/v2-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_polya_initial_ranks_high_dimension/blob/main/timestamps/v2-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_polya_initial_ranks_high_dimension/blob/main/timestamps/v2-lean/SHA256SUMS.txt) (27 files: lean/) | RFC 3161 (DigiCert): `2026-12-27 11:57:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981830** (`2026-12-27 12:07:45 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_polya_initial_ranks_high_dimension/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_polya_initial_ranks_high_dimension/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 06:50:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981803** (`2026-12-27 07:03:05 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_polya_initial_ranks_high_dimension/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_polya_initial_ranks_high_dimension/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 13:45:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981847** (`2026-12-27 14:06:07 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
