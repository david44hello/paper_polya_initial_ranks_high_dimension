-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Paper.Gaps
public import PolyaHighDim.Proofs.ConvexComplete

/-! Version 3. This module collects the eight statements under
`PolyaHighDim.V3`. Theorem 7.1 retains the parallel-section estimate.
The remaining statements have only named inputs from outside results. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Classical
namespace PolyaHighDim

namespace V3

theorem theorem_3_1
    (hBLL : BrascampLiebLuttingerThm34)
    {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (Q : Matrix (Fin r) (Fin r) ℝ) (hQ : Q.PosSemidef) :
    (∀ (p : ℕ) (_hp1 : 1 ≤ p) (hpd : p < d),
      (∀ (U : Set (Euc d)), IsFiniteVolOpen U →
        gaussOverlapProb p (le_of_lt hpd) Q U ≤
          gaussOverlapProb p (le_of_lt hpd) Q (equalVolBall U)) ↔
      Q.rank ≤ d) ∧
    (∀ (U : Set (Euc d)), IsFiniteVolOpen U →
      gaussOverlapProb d le_rfl Q U ≤ gaussOverlapProb d le_rfl Q (equalVolBall U)) :=
  PolyaHighDim.theorem_3_1 hBLL hd hr Q hQ

theorem theorem_6_1
    (hBLY : BerezinLiYau)
    (hHH : HarrellHermiThm21)
    (hM : ConvexBody.MinkowskiFirst)
    (hCos : Cubes.CosineExpansion) :
    ∃ (C c : ℝ) (d0 : ℕ), 0 < C ∧ 0 < c ∧ 5 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ (U : Set (Euc d)), IsBoundedPosOpen U → Convex ℝ U →
        (∀ E : ℝ, 0 < E →
          C / (d : ℝ) ≤ surfaceArea U / (vol U * Real.sqrt E) →
          (dirichletCount U E : ℝ) < weylConst 0 d * vol U * E ^ ((d : ℝ) / 2)) ∧
        (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (c * (d : ℝ)) ^ d →
          polyaWeylEnergy d (vol U) n < dirichletEig U n) :=
  Heat.theorem_6_1 hBLY hHH (ConvexBody.geometry hBLY hM hCos)

end V3
end PolyaHighDim
