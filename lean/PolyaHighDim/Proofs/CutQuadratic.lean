-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.CutEstimate
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open MeasureTheory TauCeti TauCeti.PDE

namespace PolyaHighDim
namespace Cutting

variable {d : ℕ} {U : Set (Euc d)} (H : HeatDomain.RegularData U) (p : Euc d) (θ : ℝ)

local notation "H₀" => W1p0 volume H.opens 2

/-- The shifted Dirichlet quadratic form at the cutting point. -/
def shiftedQ (v : H₀) : ℝ :=
  ‖W1p.gradient v.val‖ ^ 2 - ‖W1p.value v.val‖ ^ 2 -
    4 * θ * localMass U p (W1p.value v.val)

-- Realize the weighted mass as the diagonal of a continuous bilinear form on H₀.
private theorem localMass_bilinear :
    ∃ B : H₀ →L[ℝ] H₀ →L[ℝ] ℝ, ∀ v : H₀, B v v = localMass U p (W1p.value v.val) := by
  have hc : Continuous (fun x : Euc d => ((1 + ‖x - p‖) ^ 4)⁻¹) := by
    apply Continuous.inv₀
    · fun_prop
    · intro x
      positivity
  have hcoeff := memLp_energyIntegrand_of_continuousOn (ι := Fin d) (mu := volume)
    (Omega := H.opens) (a := fun _ => 0) (b := fun _ => 0) H.bounded.isCompact_closure
    continuousOn_const continuousOn_const hc.continuousOn
  refine ⟨energyFormH1L0 hcoeff, fun v => ?_⟩
  simp [energyFormH1_def, localMass, inv_mul_eq_div, div_mul_eq_mul_div, sq]
  rfl

theorem continuous_shiftedQ : Continuous (shiftedQ H p θ) := by
  obtain ⟨B, hB⟩ := localMass_bilinear H p
  have hmass : Continuous (fun v : H₀ => localMass U p (W1p.value v.val)) :=
    (B.continuous.clm_apply continuous_id).congr hB
  have hval : Continuous (fun v : H₀ => v.val) := continuous_subtypeVal
  exact (((W1p.gradient.continuous.comp hval).norm.pow 2).sub
    ((W1p.value.continuous.comp hval).norm.pow 2)).sub (continuous_const.mul hmass)

theorem shiftedQ_smul (r : ℝ) (v : H₀) :
    shiftedQ H p θ (r • v) = r ^ 2 * shiftedQ H p θ v := by
  obtain ⟨B, hB⟩ := localMass_bilinear H p
  unfold shiftedQ
  rw [← hB, ← hB, Submodule.coe_smul_of_tower]
  simp only [map_smul, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [show (r • B v) v = r * B v v from rfl]
  ring

end Cutting
end PolyaHighDim
