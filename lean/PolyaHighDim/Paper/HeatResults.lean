-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Paper.Statements
public import PolyaHighDim.SharedHeat

/-! Version 3. The joint heat construction removes the sectional and convex
heat hypotheses in every application. The remaining parameters are explicit. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Matrix
namespace PolyaHighDim.Heat

theorem theorem_1_1
    (M : OpValuedLTModel)
    (hPet : PeteranderlThm1ii M)
    (hBLY : BerezinLiYau)
    (hHH : HarrellHermiThm21)
    (hBLL : BrascampLiebLuttingerThm34)
    (hNemes : NemesThm12)
    (hBB : BrownianBridgeAiryStandard) :
    ∃ d0 : ℕ, 2 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ (U : Set (Euc d)), IsFiniteVolOpen U →
        ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (1.825 * Real.sqrt (d : ℝ)) ^ d →
          polyaWeylEnergy d (vol U) n < dirichletEig U n :=
  PolyaHighDim.theorem_1_1 M hPet hBLY hHH hBLL hNemes sharedSectionalHeat hBB

theorem theorem_1_1_rs_lw
    (M : OpValuedLTModel)
    (hRS : ReadSchulz21 M)
    (hLW : LaptevWeidlThm31 M)
    (hBLY : BerezinLiYau)
    (hHH : HarrellHermiThm21)
    (hBLL : BrascampLiebLuttingerThm34)
    (hNemes : NemesThm12)
    (hBB : BrownianBridgeAiryStandard) :
    ∃ d0 : ℕ, 2 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ (U : Set (Euc d)), IsFiniteVolOpen U →
        ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (1.610 * Real.sqrt (d : ℝ)) ^ d →
          polyaWeylEnergy d (vol U) n < dirichletEig U n :=
  PolyaHighDim.theorem_1_1_rs_lw M hRS hLW hBLY hHH hBLL hNemes sharedSectionalHeat hBB

theorem theorem_1_1_unsliced
    (hBLY : BerezinLiYau)
    (hHH : HarrellHermiThm21)
    (hBLL : BrascampLiebLuttingerThm34)
    (hNemes : NemesThm12)
    (hBB : BrownianBridgeAiryStandard) :
    ∃ d0 : ℕ, 2 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ (U : Set (Euc d)), IsFiniteVolOpen U →
        ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (1.423 * Real.sqrt (d : ℝ)) ^ d →
          polyaWeylEnergy d (vol U) n < dirichletEig U n :=
  PolyaHighDim.theorem_1_1_unsliced hBLY hHH hBLL hNemes sharedSectionalHeat hBB

theorem theorem_6_1
    (hBLY : BerezinLiYau)
    (hHH : HarrellHermiThm21)
    (hConv : ConvexGeometryStandard) :
    ∃ (C c : ℝ) (d0 : ℕ), 0 < C ∧ 0 < c ∧ 5 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ (U : Set (Euc d)), IsBoundedPosOpen U → Convex ℝ U →
        (∀ E : ℝ, 0 < E →
          C / (d : ℝ) ≤ surfaceArea U / (vol U * Real.sqrt E) →
          (dirichletCount U E : ℝ) < weylConst 0 d * vol U * E ^ ((d : ℝ) / 2)) ∧
        (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (c * (d : ℝ)) ^ d →
          polyaWeylEnergy d (vol U) n < dirichletEig U n) :=
  PolyaHighDim.theorem_6_1 hBLY hHH sharedConvexHeat hConv

theorem theorem_7_1
    (hBLY : BerezinLiYau)
    (hHH : HarrellHermiThm21)
    (hBLL : BrascampLiebLuttingerThm34)
    (hNemes : NemesThm12)
    (hBB : BrownianBridgeAiryStandard)
    (hPar : ParallelSectionStandard) :
    ∃ (c : ℝ) (d0 : ℕ), 0 < c ∧ 5 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ (m : ℕ) (_hm1 : 1 ≤ m) (hmd : m < d),
        ∀ (U : Set (Euc d)), IsBoundedPosOpen U →
          (∀ᵐ y : Euc (d - m), Convex ℝ (sectionAt m (le_of_lt hmd) U y)) →
          ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (c * Real.sqrt ((d : ℝ) * (m : ℝ))) ^ d →
            polyaWeylEnergy d (vol U) n < dirichletEig U n :=
  PolyaHighDim.theorem_7_1 hBLY hHH hBLL hNemes sharedSectionalHeat hBB hPar

end PolyaHighDim.Heat
