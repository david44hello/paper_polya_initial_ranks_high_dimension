-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import HeatDomain.BridgeSlice

/-! # Rotation and covariance factors for Gaussian grids in a ball -/

@[expose] public noncomputable section

open MeasureTheory Classical
open scoped Matrix
open HeatDomain (Rows Square normals stay sectionShift)

namespace PolyaHighDim

/-- For an open set the probability of staying inside at all grid points depends
on the factor only through its covariance. -/
theorem grid_stay_factor_eq {d p k r : ℕ} (hpk : p + k = d) (O : OrthGroup d)
    {U : Set (Euc d)} (hU : IsOpen U) (A B : Square r) (h : A * Aᵀ = B * Bᵀ) (x : Euc d) :
    stay hpk O U A x = stay hpk O U B x := by
  let f : Rows r p → ℝ := fun w =>
    if ∀ j, x + sectionShift hpk O (w j) ∈ U then 1 else 0
  have hf : Measurable f := by
    unfold f
    refine Measurable.ite ?_ measurable_const measurable_const
    apply IsOpen.measurableSet
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => hU.preimage
      (continuous_const.add ((HeatDomain.continuous_sectionShift hpk O).comp
        (continuous_apply j)))
  let T := fun (M : Square r) (w : Rows r p) (j : Fin r) => ∑ l, M j l • w l
  have hT (M) : Measurable (T M) := by
    refine measurable_pi_iff.mpr fun j => ?_
    exact Finset.measurable_sum _ (by fun_prop)
  have he (M : Square r) : stay hpk O U M x = ∫ w, f w ∂(normals r p).map (T M) := by
    rw [HeatDomain.stay_rows, integral_map (hT M).aemeasurable hf.aestronglyMeasurable]
  have hmap : (normals r p).map (T A) = (normals r p).map (T B) :=
    HeatDomain.map_stdGaussian_matrix_eq_of_mul_transpose_eq r p A B h
  rw [he A, he B, hmap]

/-- Orthogonal transformations preserve membership in every centered ball. -/
theorem grid_actOrth_mem_ball {d : ℕ} (O : OrthGroup d) (x : Euc d) (R : ℝ) :
    actOrth O x ∈ Metric.ball (0 : Euc d) R ↔ x ∈ Metric.ball (0 : Euc d) R := by
  have hx : HeatDomain.pairCoord (Nat.add_zero d) x 0 = x := by
    ext i
    simp [HeatDomain.pairCoord]
  have hn : ‖actOrth O x‖ = ‖x‖ := by
    change ‖HeatDomain.actOrth O x‖ = ‖x‖
    simpa [hx] using HeatDomain.norm_sq_actOrth_pairCoord (Nat.add_zero d) O x 0
  simp only [Metric.mem_ball, dist_zero_right, hn]

/-- On a centered ball, one may fix the first `p` coordinates and use any factor
of the grid covariance in the Gaussian overlap integral. -/
theorem grid_ball_factor {d p r : ℕ} (hp : p ≤ d) (A : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin r) ℝ) (hA : A * Aᵀ = Q) (R : ℝ) :
    gaussOverlapProb p hp Q (Metric.ball (0 : Euc d) R) =
      (vol (Metric.ball (0 : Euc d) R))⁻¹ *
        ∫ x in Metric.ball (0 : Euc d) R, ∫ W,
          (if ∀ j, x + embedFirst d p hp (matVecApply A W j) ∈ Metric.ball (0 : Euc d) R
            then (1 : ℝ) else 0) ∂stdGaussMat r p := by
  let U := Metric.ball (0 : Euc d) R
  let F := fun x : Euc d => ∫ W,
    (if ∀ j, x + embedFirst d p hp (matVecApply A W j) ∈ U then (1 : ℝ) else 0)
    ∂stdGaussMat r p
  have hpk : p + (d - p) = d := Nat.add_sub_of_le hp
  have hQ : psdSqrt Q * (psdSqrt Q)ᵀ = Q := HeatDomain.psdSqrt_mul_transpose_of_factor A hA
  have hU : IsOpen U := Metric.isOpen_ball
  have hO (O : OrthGroup d) : (∫ x in U, stay hpk O U (psdSqrt Q) x) = ∫ x in U, F x := by
    have hμ := HeatDomain.measurePreserving_actOrth O
    have hpre : HeatDomain.actOrth O ⁻¹' U = U := Set.ext fun x => grid_actOrth_mem_ball O x R
    have hm := HeatDomain.stay_measurable hpk O hU (psdSqrt Q)
    have he := setIntegral_map hU.measurableSet hm.aestronglyMeasurable hμ.aemeasurable
    rw [hμ.map_eq, hpre] at he
    rw [he]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change stay hpk O U (psdSqrt Q) (HeatDomain.actOrth O x) = F x
    rw [grid_stay_factor_eq hpk O hU _ A (hQ.trans hA.symm)]
    have hball (y : Euc d) : HeatDomain.actOrth O x + HeatDomain.actOrth O y ∈ U ↔ x + y ∈ U := by
      have hadd : HeatDomain.actOrth O x + HeatDomain.actOrth O y = HeatDomain.actOrth O (x + y) := by
        simp only [HeatDomain.actOrth, WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add]
      rw [hadd]
      exact grid_actOrth_mem_ball O (x + y) R
    simp only [stay, sectionShift, hball]
    rfl
  have := haarProbOd_isProb d
  change (vol U)⁻¹ * (∫ O, (∫ x in U, stay hpk O U (psdSqrt Q) x) ∂haarProbOd d) =
    (vol U)⁻¹ * ∫ x in U, F x
  simp only [hO, integral_const, probReal_univ, one_smul]

end PolyaHighDim
