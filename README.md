# Gaps Between Optimal Dirichlet Eigenvalues Decay at Most Polynomially in Every Dimension

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2027-01-01)  
**Permanent record:** https://mathpreprints.org/LTHJV.NZZDV  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25859032  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25653673  
**Hexagon Math:** https://hexagonmath.org/2612.09361

## Abstract

Among the open sets of given volume in ℝ^d, d ≥ 2, how small can the jth Dirichlet eigenvalue be? The best sets are known only for j ≤ 2, and we know of no earlier lower bound, in terms of j, for the gap between two consecutive optimal values. We prove that these gaps decay at most polynomially in j, in every dimension. In terms of volume, we prove that m_(j+1) − m_j ≥ c_d j^(−(d−1)/2), where c_d > 0 depends only on d, and m_j is the infimum of the volumes of the open sets that have at least j Dirichlet eigenvalues in [0,1]. The proof uses neither existence nor regularity of optimal sets. We also prove a sharp rearrangement theorem. A random point of an open set is moved by finitely many centered jointly Gaussian vectors, which are isotropic in a common random plane of positive dimension less than d. If the matrix of covariances between the vectors has rank at most d, then among all open sets of the same volume the ball has the greatest probability of containing all moved points. For every matrix of higher rank, this fails for some volume. In all sufficiently high dimensions, the theorem gives another proof of Pólya's inequality for the ranks up to (1.825√d)^d, and an explicit upper bound for the number of low eigenvalues.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_polya_initial_ranks_high_dimension/tree/main/lean (checked with Lean 4 and nanoda; statements compared with lake comparator). Partial formalization of version 4 of the paper. Its eight theorem declarations cover six of the seven numbered theorems of version 4: Theorems 1.1, 1.2, 1.3, 1.5 (with its two Table 1 variants for constants 1.610 and 1.423), 8.2, and 8.3. Five of those six theorems (Theorems 1.1, 1.2, 1.3, 1.5, and 8.2, in seven declarations) are proved from cited results in the literature alone, with no custom axioms. Theorem 8.3 (`PolyaHighDim.V3.theorem_7_1`) also assumes one step of this paper's own proof, the uniform estimate for large parallel sections in Appendix E (Subsections E.1–E.5). Theorem 1.4 and Remarks 3.1, 6.1, and 8.1 of version 4 have no Lean statement. Each declaration in `lean/RegistryChallenge.lean` takes its inputs as explicit hypotheses; the Lean names keep the numbering of version 3 (`theorem_8_1` is Theorem 1.1, `theorem_8_2` is Theorem 1.2, `theorem_3_1` is Theorem 1.3, `theorem_1_1` and its two variants are Theorem 1.5 and Table 1, `theorem_6_1` is Theorem 8.2, and `theorem_7_1` is Theorem 8.3). See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the full list of statements, inputs, open gaps, and verification instructions.

Theorem numbers as in version 4 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_polya_initial_ranks_high_dimension/

## Contents

- `paper/polya_initial_ranks_high_dimension_v4.pdf`: the paper (v4, 31 pages).
- `paper/polya_initial_ranks_high_dimension_v4.tex`: its LaTeX source.
- `paper/fig_gap.pdf, paper/fig_threshold.pdf, paper/fig_count.pdf, paper/fig_sketch.pdf`: the figures.
- `lean/`: partial Lean 4 formalization of version 4 (see [`lean/README.md`](lean/README.md)).
- `timestamps/lean_v4/`: cryptographic timestamp proof for `lean/`.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE) and [`lean/THIRD_PARTY.md`](lean/THIRD_PARTY.md).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_polya_initial_ranks_high_dimension/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_polya_initial_ranks_high_dimension/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 10:35:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981680** (`2026-12-26 11:21:01 UTC`)
- **`v2-lean`** — [`timestamps/v2-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_polya_initial_ranks_high_dimension/blob/main/timestamps/v2-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_polya_initial_ranks_high_dimension/blob/main/timestamps/v2-lean/SHA256SUMS.txt) (27 files: earlier v2 lean/ archive) | RFC 3161 (DigiCert): `2026-12-27 11:57:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981830** (`2026-12-27 12:07:45 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_polya_initial_ranks_high_dimension/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_polya_initial_ranks_high_dimension/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 06:50:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981803** (`2026-12-27 07:03:05 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_polya_initial_ranks_high_dimension/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_polya_initial_ranks_high_dimension/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 13:45:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981847** (`2026-12-27 14:06:07 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_polya_initial_ranks_high_dimension/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_polya_initial_ranks_high_dimension/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-01 06:20:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982589** (`2027-01-01 06:36:29 UTC`)
- **`lean_v4`** — [`timestamps/lean_v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_polya_initial_ranks_high_dimension/blob/main/timestamps/lean_v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_polya_initial_ranks_high_dimension/blob/main/timestamps/lean_v4/SHA256SUMS.txt) (2120 files: lean/) | RFC 3161 (DigiCert): `2027-01-01 12:59:33 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982619** (`2027-01-01 13:04:20 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
