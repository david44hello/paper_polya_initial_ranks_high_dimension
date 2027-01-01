-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.RadialDefs
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public noncomputable section

namespace PolyaHighDim.Radial

variable {d : ℕ} {R ε : ℝ} {x : Euc d}

/-- Off the center, the derivative stretches radial vectors by `lam` and
tangential vectors by `tau`. -/
theorem phi_fderiv (p : Euc d) (hR : 0 < R) (he : 0 < ε) (hx : x ≠ p) :
    DifferentiableAt ℝ (phi p R ε) x ∧ ∀ v, fderiv ℝ (phi p R ε) x v =
      tau R ε ‖x-p‖ • v +
        ((lam R ε ‖x-p‖ - tau R ε ‖x-p‖) * inner ℝ (unit p x) v) • unit p x := by
  have hr : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hden : 0 < R + ‖x - p‖ := add_pos hR hr
  have hsub := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const p
  have hnorm := hsub.norm_sq.sqrt (pow_ne_zero 2 hr.ne')
  simp only [id_eq, Real.sqrt_sq (norm_nonneg _)] at hnorm
  have hw := (hasDerivAt_inv hden.ne').comp_hasFDerivAt x (hnorm.const_add R)
  have ht := (hw.const_mul ε).const_add 1
  have hφ := (ht.smul hsub).const_add p
  refine ⟨hφ.differentiableAt, fun v => ?_⟩
  have hfd : fderiv ℝ (phi p R ε) x = _ := hφ.fderiv
  rw [hfd]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, id_eq, smul_eq_mul]
  refine congrArg (fun z => tau R ε ‖x-p‖ • v + z) ?_
  rw [unit, real_inner_smul_left, smul_smul]
  congr 1
  unfold lam tau w
  rw [add_sub_add_left_eq_sub, mul_assoc ε R, ← mul_sub]
  field_simp [he.ne']
  ring

private theorem det_radial (hd : 2 ≤ d) (a b : ℝ) (ha : 0 < a)
    (u : Euc d) (hu : ‖u‖ = 1) (f : Euc d →L[ℝ] Euc d)
    (hf : ∀ v, f v = a • v + ((b - a) * inner ℝ u v) • u) :
    f.det = b * a ^ (d - 1) := by
  let B := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let c := (b - a) / a
  have hc : a * c = b - a := mul_div_cancel₀ _ ha.ne'
  -- Factor out the tangential stretch to obtain a rank-one update of the identity.
  have hmat : LinearMap.toMatrix B B f.toLinearMap =
      a • (1 + Matrix.vecMulVec (c • u.ofLp) u.ofLp) := by
    ext i j
    have hb : inner ℝ u (B j) = u j := EuclideanSpace.inner_basisFun_real (Fin d) u j
    have huB : B.repr u i = u i := by simp [B]
    rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hf, hb, map_add,
      map_smul, map_smul, Module.Basis.repr_self]
    simp only [add_apply, smul_apply, Finsupp.single_apply, huB,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      Pi.smul_apply, smul_eq_mul, ← hc, eq_comm]
    ring
  have hdot : dotProduct u.ofLp u.ofLp = 1 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hu, one_pow] using
      real_inner_self_eq_norm_sq u
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix B, hmat, Matrix.det_smul,
    Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow,
    dotProduct_smul, hdot, smul_eq_mul, mul_one, Fintype.card_fin]
  rw [← pow_sub_one_mul (by omega : d ≠ 0) a, mul_assoc, mul_add, hc]
  ring

/-- The Jacobian determinant of the radial stretch away from its center. -/
theorem phi_det (hd : 2 ≤ d) (p : Euc d) (hR : 0 < R) (he : 0 < ε) (hx : x ≠ p) :
    (fderiv ℝ (phi p R ε) x).det = J d R ε ‖x-p‖ := by
  have hφ := (phi_fderiv p hR he hx).2
  have ht := tau_pos hR he (norm_nonneg (x - p))
  exact det_radial hd _ _ ht _ (unit_norm hx) _ hφ

end PolyaHighDim.Radial
