# Third-party code in HeatDomain

The 13 files in `third_party/PaperLib/Geometry/Riemannian/HeatKernel/` come from [Google DeepMind Formal Papers](https://github.com/google-deepmind/formal-papers/tree/da9b15ab8c9721efc19d9b9763e6ece65ddc7db7/PaperLib/Geometry/Riemannian/HeatKernel) at commit `da9b15ab8c9721efc19d9b9763e6ece65ddc7db7`. They retain their copyright, contributor notices and references. See [the Apache 2.0 licence](third_party/LICENSE-PaperLib). This is the import closure of `DomainKernelProperties` within PaperLib. Twelve files are unchanged. `DomainMinimality.lean` extends the supersolution comparison to allow a compact negative region and require the differential inequality only in the open set. It retains the original comparison theorem as a consequence. The modification is marked in the file.

The 1,915 modules under `third_party/TauCeti/` are the transitive imports of the proofs and their dependencies, including PaperLib. They are unchanged from [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8) at commit `8da081f38942c3b2b4930ac863f772106d6ef9d8` and retain their contributor notices. See [the Apache 2.0 licence](third_party/LICENSE-TauCeti). Both source subsets originally targeted Lean 4.37.0. Here they build from source on 4.37.1.

The continuous Brownian motion construction in
[ContinuousBrownian.lean](PolyaHighDim/Proofs/ContinuousBrownian.lean) adapts
the dyadic chaining and extension arguments of the Formal Papers Authors in
[Existence.lean](https://github.com/google-deepmind/formal-papers/blob/da9b15ab8c9721efc19d9b9763e6ece65ddc7db7/PaperLib/Probability/BrownianMotion/Existence.lean).
It uses Mathlib's extension theorem and a fourth-moment argument. The adaptation
retains the source attribution and [Apache 2.0 licence](third_party/LICENSE-PaperLib).

Lake fetches [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) on its original terms. The manifest records all Mathlib dependency revisions.
