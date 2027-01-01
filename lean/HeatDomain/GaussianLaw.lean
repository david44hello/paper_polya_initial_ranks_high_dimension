-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeatDomain.Flat
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix Matrix.Module RealInnerProductSpace

namespace HeatDomain

public theorem map_stdGaussian_matrix_eq_of_mul_transpose_eq
    (r p : ℕ) (A B : Matrix (Fin r) (Fin r) ℝ)
    (hAB : A * Aᵀ = B * Bᵀ) :
    let ρ := Measure.pi (fun _ : Fin r => stdGaussian (Space p))
    ρ.map (fun W j => ∑ k, A j k • W k) =
      ρ.map (fun W j => ∑ k, B j k • W k) := by
  intro ρ

  -- Move the matrix across the real inner product.
  have hadj (M : Matrix (Fin r) (Fin r) ℝ)
      (W T : Fin r → Space p) :
      (∑ j, ⟪(M • W) j, T j⟫) =
        ∑ k, ⟪W k, (Mᵀ • T) k⟫ := by
    simp only [Matrix.Module.smul_apply, Matrix.transpose_apply,
      sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    rw [Finset.sum_comm]

  -- The squared norm of the transformed frequency depends only on M Mᵀ.
  have hsq (M : Matrix (Fin r) (Fin r) ℝ)
      (T : Fin r → Space p) :
      (∑ k, ‖(Mᵀ • T) k‖ ^ 2) =
        ∑ j, ⟪((M * Mᵀ) • T) j, T j⟫ := by
    rw [mul_smul, hadj M (Mᵀ • T) T]
    simp only [real_inner_self_eq_norm_sq]

  -- Pull the characteristic function back through the matrix action.
  have hcf (M : Matrix (Fin r) (Fin r) ℝ)
      (t : PiLp 2 (fun _ : Fin r => Space p)) :
      charFun ((ρ.map (fun W => M • W)).map (WithLp.toLp 2)) t =
        charFun (ρ.map (WithLp.toLp 2))
          (WithLp.toLp 2 (Mᵀ • t.ofLp)) := by
    have hM : Measurable (fun W : Fin r → Space p => M • W) := by
      refine measurable_pi_iff.mpr fun j => ?_
      change Measurable
        (fun W : Fin r → Space p => ∑ k, M j k • W k)
      exact Finset.measurable_sum _ (by fun_prop)
    have he : Measurable
        (fun W : Fin r → Space p => WithLp.toLp 2 W) :=
      (MeasurableEquiv.toLp 2 (Fin r → Space p)).measurable
    rw [Measure.map_map he hM, charFun_apply, charFun_apply,
      integral_map (he.comp hM).aemeasurable
        (Measurable.aestronglyMeasurable (by fun_prop)),
      integral_map he.aemeasurable
        (Measurable.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (ae_of_all _ fun W => ?_)
    exact congrArg (fun x : ℝ => Complex.exp (x * Complex.I))
      (hadj M W t.ofLp)

  -- Evaluate the characteristic function of the independent Gaussian rows.
  have hprod (V : Fin r → Space p) :
      charFun (ρ.map (WithLp.toLp 2)) (WithLp.toLp 2 V) =
        Complex.exp (-(↑(∑ k, ‖V k‖ ^ 2) : ℂ) / 2) := by
    dsimp only [ρ]
    rw [charFun_pi]
    change (∏ k, charFun (stdGaussian (Space p)) (V k)) = _
    simp only [charFun_stdGaussian, ← Complex.exp_sum,
      ← Finset.sum_div, Finset.sum_neg_distrib,
      ← Complex.ofReal_pow, ← Complex.ofReal_sum]

  -- Transfer equality back from the Hilbert product to the ordinary Pi type.
  change ρ.map (fun W => A • W) = ρ.map (fun W => B • W)
  refine (MeasurableEquiv.toLp 2 (Fin r → Space p)).map_measurableEquiv_injective
    <| Measure.ext_of_charFun <| funext fun t => ?_
  rw [MeasurableEquiv.coe_toLp, hcf A, hcf B, hprod, hprod,
    hsq A, hsq B, hAB]

end HeatDomain
