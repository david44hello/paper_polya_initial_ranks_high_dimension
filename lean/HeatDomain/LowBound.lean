-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HeatDomain.LowModes
public import HeatDomain.Smoothing

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
namespace HeatDomain.LowModes

variable {d : ℕ} {U : Set (Space d)}

/-- On every finite spectral band the inverse exponential is defined for every time.
Forward flow for t cancels the part added between s and s+t. -/
theorem heat_evol_add (F : SpectralFlow volume U) (S : Finset ℕ) (s : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (f : L2On volume U) :
    F.heat t (evol F.basis (eigenvalue U) S (s+t) f) =
      evol F.basis (eigenvalue U) S s f := by
  rw [evol, evol, diag, diag, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, F.heat_modes t ht k,
    smul_comm (⟪F.basis k, f⟫_ℝ) (Real.exp (-eigenvalue U k * t)),
    smul_smul, ← Real.exp_add, show (s+t) * eigenvalue U k + -eigenvalue U k * t =
      s * eigenvalue U k by ring]

theorem evol_essential_bound (F : SpectralFlow volume U) (h : RegularData U)
    (S : Finset ℕ) (hS : ∀ k ∈ S, eigenvalue U k ≤ 1)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (f : L2On volume U) :
    ∀ᵐ x ∂volume.restrict U,
      |evol F.basis (eigenvalue U) S s f x| ≤
        Real.sqrt ((4 * Real.pi * (2*t)) ^ (-(d:ℝ) / 2)) * (Real.exp (s+t) * ‖f‖) := by
  have he := F.toFlow.smoothing h ht (evol F.basis (eigenvalue U) S (s+t) f)
  rw [heat_evol_add F S s ht.le f] at he
  exact he.mono fun _ hx => hx.trans (mul_le_mul_of_nonneg_left
    (norm_evol F.basis (eigenvalue U) S hS (add_nonneg hs ht.le) f) (Real.sqrt_nonneg _))

end HeatDomain.LowModes
