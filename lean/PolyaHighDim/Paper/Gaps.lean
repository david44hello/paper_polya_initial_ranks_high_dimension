-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Paper.Ranks
public import PolyaHighDim.Proofs.Stretch
public import PolyaHighDim.Proofs.RadialMarginLower

/-! Section 8. The common geometric and spectral hypotheses of the earlier
deductions are constructed here. Salato's spherical inequality remains a
named outside input. The optimal-volume calculation uses Berezin–Li–Yau. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Classical
namespace PolyaHighDim

namespace V3

theorem stretch_estimate : Cutting.StretchEstimate :=
  Radial.stretch_of_margin (fun hd hh hh' hR hc hk hp hu hs =>
    Radial.margin_lower hd hh hh' hR hc hk hp hu hs)

theorem two_phase : TwoPhaseSobolevStandard :=
  Cutting.sobolev_of_stretch stretch_estimate

theorem theorem_8_2
    (hSal : SalatoSphericalTwoPhase)
    (d : ℕ) (hd : 2 ≤ d) :
    ∃ b_d : ℝ, 0 < b_d ∧
      ∀ (U : Set (Euc d)), IsOpen U → Bornology.IsBounded U → 2 ≤ dirichletCount U 1 →
        ∃ G_tilde : Set (Euc d),
          IsOpen G_tilde ∧ Bornology.IsBounded G_tilde ∧
          dirichletCount U 1 - 1 ≤ dirichletCount G_tilde 1 ∧
          vol G_tilde ≤ vol U - b_d * (1 + vol U) ^ (-(((d : ℝ) - 1) / 2)) :=
  PolyaHighDim.theorem_8_2 two_phase hSal d hd

theorem theorem_8_1
    (hBLY : BerezinLiYau)
    (hSal : SalatoSphericalTwoPhase)
    (d : ℕ) (hd : 2 ≤ d) :
    ∃ (c_d c'_d : ℝ), 0 < c_d ∧ 0 < c'_d ∧ ∀ j : ℕ, 1 ≤ j →
      (c_d * (j : ℝ) ^ (-(((d : ℝ) - 1) / 2)) ≤ optVolInf d (j + 1) - optVolInf d j ∧
        optVolInf d (j + 1) - optVolInf d j ≤ optVolInf d 1) ∧
      1 + c'_d * (j : ℝ) ^ (-(((d : ℝ) + 1) / 2)) ≤ optEigInf d (j + 1) / optEigInf d j ∧
      (∀ (U : Set (Euc d)), IsFiniteVolOpen U → vol U = 1 →
        dirichletEig U j = optEigInf d j →
        1 + c'_d * (j : ℝ) ^ (-(((d : ℝ) + 1) / 2)) ≤
          dirichletEig U (j + 1) / dirichletEig U j) :=
  PolyaHighDim.theorem_8_1 hBLY two_phase hSal d hd

end V3
end PolyaHighDim
