-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HeatDomain.Cancellation
public import HeatDomain.Green

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}
open scoped Gradient
open InnerProductSpace Laplacian
namespace Modes
variable {h : RegularData U} (M : Modes h) (S : Finset ℕ) (c : ℕ → ℝ)

local notation "H" => W1p volume h.opens 2
local notation "H₀" => W1p0 volume h.opens 2

/-- Taking c or −c gives the two phases of the same finite evolution. -/
theorem phase_energy (hs : 0 < s) (p : Space d) :
    ∃ v : H₀,
      ((W1p.value (v : H) : Space d → ℝ) =ᵐ[volume.restrict U]
        fun x => max (M.field S c s x) 0) ∧
      HasDerivAt (fun a => ∫ x in U, heatKernel a (x-p) * (max (M.field S c a x) 0)^2)
        (2 * ∫ x in U, heatKernel s (x-p) * ‖W1p.gradient (v : H) x‖ ^ 2) s := by
  obtain ⟨w,f,hw,hf,hweak⟩ := M.sobolev_phase S c s
  let v := W1p0.posPart (p := 2) ENNReal.ofNat_ne_top w
  have hv : W1p.value (v : H) =ᵐ[volume.restrict U] fun x => max (M.field S c s x) 0 :=
    pos_value hw
  have hψ : ContDiff ℝ ∞ (fun x : Space d => heatKernel s (x-p)) :=
    (contDiff_heatKernel s).comp (contDiff_id.sub contDiff_const)
  have hid := setIntegral_laplacian_mul_value_sq (Ω := h.opens) h.bounded hψ v
  have he := cancel_mixed (Ω := h.opens) h.bounded w f hweak hs p hid
  refine ⟨v, hv, (M.gaussian_mass_deriv S c hs p).congr_deriv ?_⟩
  refine Eq.trans ?_ he
  refine integral_congr_ae ?_
  filter_upwards [hv, hf] with x hvx hfx
  change heatKernelDt s (x-p) * (max (M.field S c s x) 0)^2 +
    heatKernel s (x-p) * (2 * max (M.field S c s x) 0 * M.velocity S c s x) =
    heatKernelDt s (x-p) * (W1p.value (v : H) x)^2 +
      heatKernel s (x-p) * (2 * W1p.value (v : H) x * f x)
  rw [hvx, hfx]

end Modes
end HeatDomain
