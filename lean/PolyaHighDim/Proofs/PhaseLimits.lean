-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.SharedEvolution
public import TauCeti.Analysis.Sobolev.W1p.ContDiff
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import TauCeti.Analysis.Calculus.Gradient

/-! The weighted mass and gradient integrals are continuous in the Sobolev
norm on a bounded open set. This permits passing the smooth inequality to
disjoint Sobolev tests without moving the cutting point or the time. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE HeatDomain
open scoped ContDiff Gradient InnerProductSpace
namespace PolyaHighDim
namespace Cutting
variable {d : ℕ} {U : Set (Euc d)}

attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p

variable (H : RegularData U) (p : Euc d) (s : ℝ)
local notation "W" => W1p volume H.opens 2
local notation "W₀" => W1p0 volume H.opens 2

def wm (u : W₀) :=
  ∫ x in U, heatKernel s (x - p) * W1p.value (u : W) x ^ 2

def we (u : W₀) :=
  ∫ x in U, heatKernel s (x - p) * ‖W1p.gradient (u : W) x‖ ^ 2

private theorem cont_diag {A : Euc d → Matrix (Fin d) (Fin d) ℝ} {c : Euc d → ℝ}
    (hA : Continuous A) (hc : Continuous c) :
    Continuous fun u : W₀ => energyFormH1 A (fun _ => 0) c (u : W) (u : W) := by
  have hcoeff := memLp_energyIntegrand_of_continuousOn (ι := Fin d) (mu := volume)
    (Omega := H.opens) (a := A) (b := fun _ => 0) (c := c) H.bounded.isCompact_closure
    hA.continuousOn continuousOn_const hc.continuousOn
  have hcont : Continuous (fun u : W => energyFormH1L hcoeff u u) :=
    (energyFormH1L hcoeff).continuous.clm_apply continuous_id
  exact (hcont.comp (continuous_subtypeVal : Continuous fun u : W₀ => u.val)).congr
    fun u => energyFormH1L_apply hcoeff _ _

theorem cont_wm : Continuous (wm H p s) := by
  have hψ : Continuous (fun x : Euc d => heatKernel s (x-p)) :=
    (contDiff_heatKernel s (k := 1)).continuous.comp (continuous_id.sub continuous_const)
  refine (cont_diag H (A := fun _ => 0) continuous_const hψ).congr ?_
  intro u
  simp [wm, energyFormH1_def, sq, mul_assoc]
  rfl

theorem cont_we : Continuous (we H p s) := by
  let _ : DecidableEq (Fin d) := Classical.decEq _
  have hψ : Continuous (fun x : Euc d => heatKernel s (x-p)) :=
    (contDiff_heatKernel s (k := 1)).continuous.comp (continuous_id.sub continuous_const)
  refine (cont_diag H (A := fun x => heatKernel s (x-p) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (c := fun _ => 0) (hψ.smul continuous_const) continuous_const).congr ?_
  intro u
  rw [energyFormH1_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [energyIntegrand_self, Matrix.toQuadraticForm'_smul]
  simp only [jetField_apply, smul_apply, smul_eq_mul, inner_zero_left, zero_mul,
    add_zero]
  exact congrArg (_ * ·) (toQuadraticForm'_one _)

theorem wm_eq (v : W₀) {f : Euc d → ℝ}
    (hv : W1p.value (v : W) =ᵐ[volume.restrict U] f) :
    wm H p s v = ∫ x in U, heatKernel s (x-p) * (f x)^2 := by
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  rw [hx]

theorem we_eq (v : W₀) {f : Euc d → ℝ} (hf : IsSmoothGaussTest f)
    (hv : W1p.value (v : W) =ᵐ[volume.restrict U] f) :
    we H p s v = ∫ x in U, heatKernel s (x-p) * gradSq f x := by
  have hgrad := W1p.gradient_ae_eq_of_contDiffOn (v : W)
    ((hf.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn) hv
  apply integral_congr_ae
  filter_upwards [hgrad] with x hx
  rw [hx, ← (EuclideanSpace.basisFun (Fin d) ℝ).sum_sq_inner_left]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_gradient_left, EuclideanSpace.basisFun_apply]
  rfl

end Cutting
end PolyaHighDim
