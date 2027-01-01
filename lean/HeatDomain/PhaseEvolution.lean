-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HeatDomain.PhaseEnergy
public import HeatDomain.LowModes

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

namespace Modes
variable {h : RegularData U} (M : Modes h) (S : Finset ℕ) (f : HilbertOn U)

theorem evolution_field (s : ℝ) :
    ((LowModes.evol M.b (eigenvalue U) S s f : HilbertOn U) : Space d → ℝ) =ᵐ[volume.restrict U]
      M.field S (fun i => ⟪M.b i,f⟫_ℝ) s := by
  have hm : baseMeasure U = volume.restrict U := by rw [baseMeasure, flat_volume]
  have he := M.linear_combination_ae S (coeff (U := U) (fun i => ⟪M.b i,f⟫_ℝ) s)
  simp only [LowModes.evol, LowModes.diag, smul_smul]
  exact he.filter_mono (ae_mono hm.ge)

/-- Differentiate the positive phase on any finite band. Apply with −f for the negative
phase. The value at time zero equals f when f belongs to the indicated spectral band. -/
theorem evolution_phase_energy (hs : 0 < s) (p : Space d) :
    let w := LowModes.evol M.b (eigenvalue U) S
    ∃ v : W1p0 volume h.opens 2,
      ((W1p.value (v : W1p volume h.opens 2) : Space d → ℝ) =ᵐ[volume.restrict U]
        fun x => max (w s f x) 0) ∧
      HasDerivAt (fun a => ∫ x in U, heatKernel a (x-p) * (max (w a f x) 0)^2)
        (2 * ∫ x in U, heatKernel s (x-p) *
          ‖W1p.gradient (v : W1p volume h.opens 2) x‖ ^ 2) s := by
  intro w
  let c := fun i => ⟪M.b i,f⟫_ℝ
  obtain ⟨v,hv,hd⟩ := M.phase_energy S c hs p
  refine ⟨v, ?_, ?_⟩
  · filter_upwards [hv, M.evolution_field S f s] with x h1 h2
    exact h1.trans (congrArg (fun a => max a 0) h2.symm)
  have he : (fun a => ∫ x in U, heatKernel a (x-p) * (max (w a f x) 0)^2) =
      (fun a => ∫ x in U, heatKernel a (x-p) * (max (M.field S c a x) 0)^2) := by
    ext a
    refine integral_congr_ae ?_
    filter_upwards [M.evolution_field S f a] with x hx
    simp only [w, hx, c]
  rw [he]
  exact hd

end Modes
end HeatDomain
