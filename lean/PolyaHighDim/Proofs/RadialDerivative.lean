-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.RadialHomeo
public import PolyaHighDim.Proofs.RadialAlgebra
public import PolyaHighDim.Proofs.RadialIntegrate
public import PolyaHighDim.Proofs.RadialJac
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The pullback is normalized by the square root of the exact Jacobian.
Differentiate the product identity before projecting on the radial direction. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient InnerProductSpace
namespace PolyaHighDim.Radial
variable {d : ℕ} {p x : Euc d} {R ε r : ℝ}

variable {G : Set (Euc d)} {v : Euc d → ℝ}

theorem pull_move (p : Euc d) (hR : 0 < R) (he : 0 < ε) (v : Euc d → ℝ) (x : Euc d) :
    move p hR he v (phi p R ε x) = v x / Real.sqrt (J d R ε ‖x-p‖) := by
  unfold move
  rw [← stretch_apply p hR he, Homeomorph.symm_apply_apply]

theorem move_gradient (hd : 2 ≤ d) (hR : 0 < R) (he : 0 < ε)
    (hp : p ∉ G) (hv : v ∈ testFunctions G) (hx : x ≠ p) (z : Euc d) :
    let f := ∇ (move p hR he v) (phi p R ε x)
    inner ℝ (∇ v x) z =
      (ε/2 * ell d R ε ‖x-p‖ * v x) * inner ℝ (unit p x) z +
      Real.sqrt (J d R ε ‖x-p‖) *
        (tau R ε ‖x-p‖ * inner ℝ f z + (lam R ε ‖x-p‖ - tau R ε ‖x-p‖) *
          inner ℝ (unit p x) z * inner ℝ f (unit p x)) := by
  intro f
  have hr : 0 < ‖x-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hJ := J_pos d hR he hr.le
  have hsq := Real.sqrt_pos.mpr hJ
  have hn := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const p).norm_sq.sqrt (pow_ne_zero 2 hr.ne')
  simp only [id_eq, Real.sqrt_sq (norm_nonneg _)] at hn
  have hroot := ((hasDerivAt_J hd hR he hr).sqrt hJ.ne').comp_hasFDerivAt x hn
  have hmv := (move_test p hR he hv hp).1.differentiable (by simp) (phi p R ε x)
  obtain ⟨hphi,hder⟩ := phi_fderiv p hR he hx
  have heq : v = (fun y : Euc d => Real.sqrt (J d R ε ‖y-p‖)) *
      (move p hR he v ∘ phi p R ε) := by
    ext y
    rw [Pi.mul_apply, Function.comp_apply, pull_move, mul_div_cancel₀ _
      (Real.sqrt_pos.mpr (J_pos d hR he (norm_nonneg _))).ne']
  have hmul := hroot.mul (hmv.hasFDerivAt.comp x hphi.hasFDerivAt)
  have hprod := (congrArg (fun w => fderiv ℝ w x) heq).trans hmul.fderiv
  have ht : fderiv ℝ (move p hR he v) (phi p R ε x) (fderiv ℝ (phi p R ε) x z) =
      tau R ε ‖x-p‖ * inner ℝ f z + (lam R ε ‖x-p‖ - tau R ε ‖x-p‖) *
          inner ℝ (unit p x) z * inner ℝ f (unit p x) := by
    rw [hder z, ← inner_gradient_left, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
  rw [inner_gradient_left, hprod]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    Function.comp_apply, smul_eq_mul, pull_move, ht, two_smul, unit, real_inner_smul_left]
  rw [add_comm]
  congr 1
  field_simp
  rw [Real.sq_sqrt hJ.le]
  ring

end PolyaHighDim.Radial
