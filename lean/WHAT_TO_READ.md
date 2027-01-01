# How to read the Lean proof

Use [version 4 of the paper](https://doi.org/10.5281/zenodo.25859032) and
the namespace `PolyaHighDim.V3` (the Lean declaration names keep the earlier
version 3 numbering). The [claim map](CLAIM_MAP.tsv) lists all eight
statements with their version 4 locators and hypotheses. They cover six of the
seven numbered theorems of version 4 because Theorem 1.5 has three numerical
bounds (including Table 1 in Section 8). **Theorem 8.3 still needs the paper's
own large-section estimate (Appendix E, Subsections E.1–E.5), and Theorem 1.4
together with Remarks 3.1, 6.1, and 8.1 are not formalized in Lean.** The other
five covered theorems (Theorems 1.1, 1.2, 1.3, 1.5, and 8.2) use outside
results alone.

## Where to start

Import [Current](PolyaHighDim/Paper/Current.lean) to see all eight theorems.
All files in the table are under `PolyaHighDim/Paper/`. Read the Lean
statement for the precise hypotheses. Short comments on helper lemmas and
files may omit conditions.

| Version 4 result | Declaration in `PolyaHighDim.V3` | File | Inputs |
| --- | --- | --- | --- |
| 1.1 (Section 1, Section 3) | `theorem_8_1` | [Gaps](PolyaHighDim/Paper/Gaps.lean) | Berezin–Li–Yau and Salato |
| 1.2 (Section 1, Sections 4–6, Appendix A) | `theorem_8_2` | [Gaps](PolyaHighDim/Paper/Gaps.lean) | Salato |
| 1.3 (Section 1, Section 7) | `theorem_3_1` | [Current](PolyaHighDim/Paper/Current.lean) | Brascamp–Lieb–Luttinger |
| 1.5, 1.825 (Section 1, Section 8 Table 1, Appendices B–C) | `theorem_1_1` | [Ranks](PolyaHighDim/Paper/Ranks.lean) | Five common inputs and Peteranderl |
| 1.5, 1.610 (Section 8 Table 1, Appendices B–C) | `theorem_1_1_rs_lw` | [Ranks](PolyaHighDim/Paper/Ranks.lean) | Five common inputs, Read–Schulz and Laptev–Weidl |
| 1.5, 1.423 (Section 8 Table 1, Appendices B–C) | `theorem_1_1_unsliced` | [BridgeResults](PolyaHighDim/Paper/BridgeResults.lean) | Five common inputs |
| 8.2 (Section 8, Appendix D) | `theorem_6_1` | [Current](PolyaHighDim/Paper/Current.lean) | Berezin–Li–Yau, Harrell–Hermi, Minkowski and the cosine expansion |
| 8.3 (Section 8, Appendix E) | `theorem_7_1` | [BridgeResults](PolyaHighDim/Paper/BridgeResults.lean) | Five common inputs and the paper's parallel-section estimate |

[Core](PolyaHighDim/Defs/Core.lean) defines Dirichlet eigenvalues by
minimizing over spaces of smooth, compactly supported real tests. The
count at energy E includes eigenvalues equal to E. [CoreSpectral](PolyaHighDim/Proofs/CoreSpectral.lean)
gives dilation and bounded exhaustion. In Theorem 1.5 bounded exhaustion
allows open sets of finite positive volume even when they are unbounded.
The disjoint-union count and the reduction of Theorem 1.1 to Theorem 1.2
take `BerezinLiYau`. For a concrete example of the domain and test-function
definitions, see `unitBall_isBoundedPosOpen_and_nontrivial` in Core.

[Statements](PolyaHighDim/Paper/Statements.lean) contains the original
deductions in `PolyaHighDim`. [HeatResults](PolyaHighDim/Paper/HeatResults.lean)
supplies the sectional and convex heat estimates for those deductions.
The declarations in the table supply further arguments. Only the table's
hypotheses remain as inputs for the eight compared statements.

## The eleven outside results

The first five are common to the three rank bounds in Theorem 1.5 (Table 1)
and to Theorem 8.3. Core states the first four and the spherical inequality.
The remaining definitions are linked below. Each name denotes a hypothesis
passed to the theorem. A kernel dependency report does not prove a hypothesis.

| Name | Source and use |
| --- | --- |
| `BerezinLiYau` | Berezin (1972) and Li–Yau (1983). Upper bound for the Dirichlet Riesz means at orders at least one. |
| `HarrellHermiThm21` | [Harrell and Hermi (2007), Thm. 2.1, (2.5)](https://arxiv.org/abs/0705.3673). Monotonicity of normalized Riesz means on bounded open sets at orders at least two. |
| `BrascampLiebLuttingerThm34` | Brascamp, Lieb and Luttinger (1974), *J. Funct. Anal.* 17, 227–237, Thm. 3.4. Rearrangement of indicator integrals with Gaussian shifts. |
| `NemesThm12` | [Nemes, Thm. 1.2 and (1.5)](https://arxiv.org/abs/2010.13069). Lower bounds on the magnitudes of the Airy zeros. |
| `Darling1983` | [BridgeTrace](PolyaHighDim/Proofs/BridgeTrace.lean). Laplace transform for the drift-free bridge with law defined in [GridLaw](PolyaHighDim/Proofs/GridLaw.lean). |
| `LT.Peteranderl` | [LTInputs](PolyaHighDim/Proofs/LTInputs.lean). Order one in sufficiently high dimension, for 1.825. |
| `LT.ReadSchulz` | [LTInputs](PolyaHighDim/Proofs/LTInputs.lean). Order one on the line, for 1.610. |
| `LT.LaptevWeidl` | [LTInputs](PolyaHighDim/Proofs/LTInputs.lean). Order 3/2 on the line, for 1.610. |
| `ConvexBody.MinkowskiFirst` | [MixedVolume](PolyaHighDim/Proofs/MixedVolume.lean). First variation and Minkowski's first inequality. |
| `Cubes.CosineExpansion` | [CubeDefs](PolyaHighDim/Proofs/CubeDefs.lean). Scalar cosine expansion on four-dimensional cubes. |
| `SalatoSphericalTwoPhase` | [Salato, §5, (39)](https://arxiv.org/pdf/2506.13473v2#page=18). Spherical inequality for smooth disjoint phases. |

## How the proofs use the inputs

* [GaussianRearrangement](PolyaHighDim/Proofs/GaussianRearrangement.lean)
  proves Theorem 1.3 (Section 7). It factors the covariance and conditions on a
  random projection for the forward direction. For rank above the
  dimension, long ellipsoids give the converse. In full dimension
  Brascamp–Lieb–Luttinger applies directly.
* [HeatDomain](HeatDomain.lean) includes the spectral construction and
  the estimates for reflection and finite observation times.
  [PaperLib](third_party/PaperLib) supplies the domain heat kernel and
  [TauCeti](third_party/TauCeti) supplies analytic and geometric
  dependencies used by these proofs. The build checks all the HeatDomain
  modules, including examples and supporting estimates beyond the ones
  imported by the eight statements.
* [AiryRationalBounds](PolyaHighDim/Proofs/AiryRationalBounds.lean)
  uses Nemes's estimate to bound the Airy sums for the three constants in Table 1.
  [YangGammaTrace](PolyaHighDim/Proofs/YangGammaTrace.lean) relates the
  normalized Riesz means to the heat estimates (Appendix B).
* [LTInputs](PolyaHighDim/Proofs/LTInputs.lean) restricts the operator-valued
  bounds of [Peteranderl, (1.2) and Thm. 1(ii)](https://arxiv.org/pdf/2612.37724#page=2),
  [Read and Schulz, (2.1)](https://arxiv.org/pdf/2609.10478#page=8) and
  [Laptev and Weidl, Thm. 2.1, (2.6)](https://arxiv.org/pdf/math-ph/9903007#page=16)
  to simple positive finite-rank potentials and orthonormal trials. This
  variational consequence is taken as input. For real trials one can complexify,
  apply scalar Jensen to each spectral measure for the convex negative-part
  power, then sum over the orthonormal family and bound by the full trace.
  [LTSlicing](PolyaHighDim/Proofs/LTSlicing.lean) diagonalizes the finite span
  of each family of slices. It selects among fixed frames using measurable
  partitions. [LTConsequences](PolyaHighDim/Proofs/LTConsequences.lean) uses
  the two line estimates on consecutive slices to obtain the codimension-two
  case needed for 1.610. This proof bypasses the general all-codimension lift.
* [SharedHeat](PolyaHighDim/SharedHeat.lean) supplies the finite-grid and
  convex heat comparisons. The library is included with its [source and
  license notes](THIRD_PARTY.md). [GridLimit](PolyaHighDim/Proofs/GridLimit.lean)
  proves the fixed-grid upper limit uniformly over the cutoff scale (Appendix C.2). Its
  exceptional sets control the projected radius and the displacement norms
  separately. [BridgeComplete](PolyaHighDim/Proofs/BridgeComplete.lean) builds
  the continuous bridge, with its area law and Gaussian change of measure.
  [BridgeTrace](PolyaHighDim/Proofs/BridgeTrace.lean) uses the outside Laplace
  transform of the maximum of a bridge minus its mean, from Darling (1983) in
  [Janson, equations (18) and (80)](https://arxiv.org/pdf/0704.2289).
  The drift, layer-cake identity and conversion of normalizations are proved.
  In particular, `bridge_of_darling` supplies the bridge used by
  `lemma_5_1` (for Lemma C.1 in Appendix C.3) in [BridgeLimitAndRanks](PolyaHighDim/Proofs/BridgeLimitAndRanks.lean).
  Darling and Janson are additional references for this formalization.
  The paper derives the same formula with the Dirichlet Feynman–Kac
  formula on the half-line in Appendix C.3. That derivation is not formalized here.
* [MixedVolume](PolyaHighDim/Proofs/MixedVolume.lean) takes the surface area
  measure form of Minkowski's first inequality (Appendix D). See Schneider and Weil,
  [Stochastic and Integral Geometry, Section 14.3](https://www.math.u-szeged.hu/~kevei/tanitas/irodalom/Schneider%20%26%20Weil%20-%20Stochastic%20and%20Integral%20Geometry.pdf#page=607),
  (14.20)–(14.23) and (14.30). The measure on the sphere is viewed in ambient
  space. Testing by the body gives the volume identity. Testing by the unit
  ball gives the derivative in the definition of surface area, since convex
  boundaries have zero volume. The extension to bounded comparison sets and
  the four-frame estimates are proved here.
* [CubeDefs](PolyaHighDim/Proofs/CubeDefs.lean) uses the ordinary scalar
  cosine expansion on four-dimensional boxes. See [Gittins and Larson, (3)](https://arxiv.org/pdf/1703.10249#page=3)
  and [Laugesen, Thm. 4.1, (5.1), (5.3), (9.3)](https://arxiv.org/pdf/1203.2344).
  The input consists of Bessel's bound and the energy expansion with the
  omitted frequencies bounded below by their common cutoff. These apply to
  trial functions without Neumann boundary constraints. [CubeProduct](PolyaHighDim/Proofs/CubeProduct.lean)
  proves the product estimate, including the closed endpoint, using finitely
  many mode constraints, the projected test functions, and a lattice-volume
  comparison. [ConvexComplete](PolyaHighDim/Proofs/ConvexComplete.lean) joins
  these results to the convex heat estimate for Theorem 8.2 (Appendix D).
* [Gaps](PolyaHighDim/Paper/Gaps.lean) obtains both volume results (Theorems 1.1
  and 1.2, Sections 3–6 and Appendix A). Salato's
  [Section 5, (39)](https://arxiv.org/pdf/2506.13473v2#page=18) is taken
  in its smooth-test form. This consequence uses truncation on positive
  level sets, the variational characterization and monotonicity of the
  characteristic exponent. [GaussPerturbation](PolyaHighDim/Proofs/GaussPerturbation.lean)
  proves the perturbation estimate. [PhaseSmall](PolyaHighDim/Proofs/PhaseSmall.lean)
  gives the squared almost-everywhere bound on a subspace of codimension at
  most one. [CutBand](PolyaHighDim/Proofs/CutBand.lean) transfers a strict
  form bound to smooth compact trials. [Stretch](PolyaHighDim/Proofs/Stretch.lean)
  uses a dimensional scale in the radial stretch and a tangential field in the
  plane (Section 5 and Appendix A.2). The result covers the smooth tests and the
  range of hole sizes used in Section 6. [CutReduction](PolyaHighDim/Proofs/CutReduction.lean)
  then obtains the required count and volume. The intermediate results need not
  have the full Sobolev generality of every printed lemma.

## What remains open

[BridgeResults](PolyaHighDim/Paper/BridgeResults.lean) still takes
`ParallelSectionStandard.section_fiber_assembly` for Theorem 8.3
(`PolyaHighDim.V3.theorem_7_1`).
The requirement is a uniform large-section counting estimate averaged
over the frame in Appendix E (Subsections E.1–E.5). It includes the changing
diffusion and chord penalties, cyclic heat comparisons and the integration of
the good and bad sections. This is substantial mathematical work.

In addition, four results introduced in version 4 are outside this Lean package:

* **Theorem 1.4** (Section 1): the asymptotic upper bound `e H(a)` for `N_U(E) / (L_{0,d} |U| E^{d/2})` under `R √E ≤ d^{3/2}/a`.
* **Remark 3.1** (Section 3): strict increase without a rate via the regularity theorem of Kriventsov and Lin and Hadamard's formula.
* **Remark 6.1** (Section 6): the dilation-only lower bound `m_{j+1} - m_j ≥ c_d j^{-d/2}` without the radial deformation.
* **Remark 8.1** (Section 8): the asymptotic limit `2 Φ(-a/4)` of the bound of He, Tang, and Wang and its numerical comparison with `e H(a)`.

No claim of a full proof of Theorem 8.3 or of the entire version 4 paper is made.

[ParallelSections](PolyaHighDim/Proofs/ParallelSections.lean) combines
`section_fiber_assembly` with the unsliced rank bound for small sections. It
also proves the finite inequalities used for the cyclic comparison. The
following modules give further results for Appendix E. They still leave the
uniform estimate open.

* [SectionMoving](PolyaHighDim/Proofs/SectionMoving.lean) proves the pairing, slope and monotonicity arguments
  with explicit moment and spectral hypotheses (Lemma E.1, Appendix E.1).
* [SectionCycleLaw](PolyaHighDim/Proofs/SectionCycleLaw.lean) proves the two marginals of a centered Gaussian walk.
  [CycleCombine](PolyaHighDim/Proofs/CycleCombine.lean) and [SectionCycle](PolyaHighDim/Proofs/SectionCycle.lean) integrate the two-position comparison
  under the pointwise product and opposite-pair bounds (Lemma E.2, Appendix E.2). The operator kernel
  representation and the passage to the continuous semigroup are open.
* [SectionOverlap](PolyaHighDim/Proofs/SectionOverlap.lean) proves the exponential bound for the intersection of
  an expanded convex body with its translate.
* [SectionDeficit](PolyaHighDim/Proofs/SectionDeficit.lean) and [SectionDeficitOpen](PolyaHighDim/Proofs/SectionDeficitOpen.lean) bound the loss of Gaussian
  overlap for a ball and for an open set of equal volume. The good-height
  sets in the paper are merely measurable in general.

## Checking the statements and proofs

Run the [verification commands](README.md#how-to-verify) from this folder.
The [script](scripts/check.sh) verifies the [frozen hashes](FROZEN_STATEMENTS_SHA256SUMS),
scans the Lean sources, builds the default targets and checks the eight reports
from [PrintAxioms](PrintAxioms.lean) against the claim map and the allowed
kernel axioms. The map and [Comparator configuration](comparator.json) name
the same eight declarations in the same order.

[RegistryChallenge](RegistryChallenge.lean) imports only Mathlib. It gives
the definitions, hypotheses and statements with eight open proof bodies.
Lean normally caches auxiliary lemmas within each module. At three boundaries
in this single file, the challenge clears that cache so that Lean generates
the same helper names for numerals and instances as in the separate modules.
The cache is for name reuse. The kernel checks the generated proofs.
[RegistrySolution](RegistrySolution.lean) imports the proofs from Current.
Comparator compares the two Lean presentations and runs the independent
nanoda checker on the exported solution. Checking correspondence with the
printed mathematics requires reading the definitions and statements.

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE)
and the [third-party notices](THIRD_PARTY.md).
