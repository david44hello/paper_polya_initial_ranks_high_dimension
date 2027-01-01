-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.SectionCycleLaw
public import PolyaHighDim.Proofs.CycleCombine

/-! The integrated two-position estimate on the concrete Gaussian cycle.
The remaining operator inputs are the pointwise Schatten and two-position
bounds for the transverse product, and its relation to the full heat trace. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Classical
namespace PolyaHighDim

namespace Cycle
open Classical

theorem two_positions {r N : ℕ} (hN : 1 ≤ N) (σ : ℝ)
    (H : Set (Euc r)) (hH : MeasurableSet H)
    (f : Euc r → ℝ) (hf : Integrable f) (hfn : ∀ y, 0 ≤ f y)
    (M : Euc r × Euc r → ℝ)
    (hM : Integrable ((H ×ˢ H).indicator M) (pairMeasure r σ))
    (hMn : ∀ y, 0 ≤ M y)
    (S : Euc r × (Fin (2*N) → Fin r → ℝ) → ℝ) (hS : Measurable S)
    (hSn : ∀ᵐ x ∂loopMeasure r N, 0 ≤ S x)
    (hprod : ∀ᵐ x ∂loopMeasure r N,
      S x ≤ (∏ i : Fin (2*N), f (position σ i x)) ^ ((1:ℝ)/(2*N:ℕ)))
    (hpair : ∀ᵐ x ∂loopMeasure r N, ∀ i : Fin (2*N), Real.exp (-2 *
      ((∑ j : Fin (2*N), if position σ j x ∈ H then (0:ℝ) else 1) / (2*N:ℕ))) * S x ≤
        M (position σ i x, position σ (opposite i) x)) :
    (∫ x, S x ∂loopMeasure r N) ≤ (∫ y, f y) ∧
      5 * (∫ x, S x ∂loopMeasure r N) ≤ (∫ y in H ×ˢ H, M y ∂pairMeasure r σ) +
        4 * (∫ y, f y) + 4 * (Real.exp 1 - 1) * (∫ y in Hᶜ, f y) := by
  have hp (i : Fin (2*N)) :
      MeasurePreserving (fun z => (position σ i z, position σ (opposite i) z))
        (loopMeasure r N) (pairMeasure r σ) :=
    ⟨(measurable_position _ _).prodMk (measurable_position _ _), map_position_opposite σ i⟩
  exact combine hN (position σ) (measurePreserving_position σ) hp H hH f hf hfn
    M hM hMn S hS hSn hprod hpair

end Cycle
end PolyaHighDim
