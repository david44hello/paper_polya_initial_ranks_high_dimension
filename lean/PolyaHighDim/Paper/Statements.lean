-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Inputs.Published
import PolyaHighDim.Proofs.GaussianRearrangement

/-!
# Formal Statement and Proof of Theorem 3.1

Theorem number matches version 2 of
*High-Dimensional Drums of Any Shape Obey Pólya's (1954) Conjecture at Every Tone up to a
Superexponential Rank*.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Matrix

noncomputable section

namespace PolyaHighDim

/-- **Theorem 3.1:**
Assuming only Brascamp–Lieb–Luttinger Theorem 3.4 (`BrascampLiebLuttingerThm34`), for all
`d ≥ 1`, `r ≥ 1`, and real symmetric positive semidefinite `r × r` matrices `Q` (`Q.PosSemidef`):
(a) for every `1 ≤ p < d`, the Gaussian overlap inequality `J_{p,Q}(U) ≤ J_{p,Q}(B_R)` holds
    for every open set `U ⊂ ℝ^d` of positive finite volume (`IsFiniteVolOpen U`) if and only if
    `Q.rank ≤ d`;
(b) for `p = d`, `J_{d,Q}(U) ≤ J_{d,Q}(B_R)` holds for every `IsFiniteVolOpen U`. -/
theorem theorem_3_1
    (hBLL : BrascampLiebLuttingerThm34)
    {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (Q : Matrix (Fin r) (Fin r) ℝ) (hQ : Q.PosSemidef) :
    (∀ (p : ℕ) (hp1 : 1 ≤ p) (hpd : p < d),
      (∀ (U : Set (Euc d)), IsFiniteVolOpen U →
        gaussOverlapProb p (le_of_lt hpd) Q U ≤
          gaussOverlapProb p (le_of_lt hpd) Q (equalVolBall U)) ↔
      Q.rank ≤ d) ∧
    (∀ (U : Set (Euc d)), IsFiniteVolOpen U →
      gaussOverlapProb d le_rfl Q U ≤ gaussOverlapProb d le_rfl Q (equalVolBall U)) :=
  theorem_3_1_proof hBLL hd hr Q hQ

end PolyaHighDim
