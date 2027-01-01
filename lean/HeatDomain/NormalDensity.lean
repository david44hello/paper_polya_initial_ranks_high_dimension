-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeatDomain.Flat
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open MeasureTheory ProbabilityTheory Matrix TauCeti
open scoped Matrix RealInnerProductSpace

namespace HeatDomain

variable {d : ℕ} {t : ℝ}

/-- Convert integration against the heat-kernel density into
a volume integral. This works for both real and complex integrands. -/
private theorem integral_withDensity_heatKernel
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ht : 0 < t) (g : Space d → F) :
    (∫ y, g y ∂volume.withDensity
      (fun x : Space d => ENNReal.ofReal (heatKernel t x))) =
      ∫ y, heatKernel t y • g y := by
  have hm : Measurable
      (fun x : Space d => ENNReal.ofReal (heatKernel t x)) :=
    Measurable.ennreal_ofReal
      (contDiff_heatKernel (E := Space d) (k := 0) t).continuous.measurable
  have hr (x : Space d) :
      (ENNReal.ofReal (heatKernel t x)).toReal = heatKernel t x :=
    ENNReal.toReal_ofReal (heatKernel_pos ht x).le
  simp only [integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), hr]

/-- Scaling a standard Gaussian by `√(2t)` gives the free
heat-kernel measure at time `t`. -/
theorem stdGaussian_map_sqrt_two_mul_eq_heatKernel (ht : 0 < t) :
    (stdGaussian (Space d)).map (Real.sqrt (2 * t) • ·) =
      (volume : Measure (Space d)).withDensity
        (fun y => ENNReal.ofReal (heatKernel t y)) := by
  let : IsProbabilityMeasure
      ((volume : Measure (Space d)).withDensity
        (fun y => ENNReal.ofReal (heatKernel t y))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrable_heatKernel (E := Space d) ht)
        (ae_of_all _ fun y => (heatKernel_pos ht y).le),
      integral_heatKernel ht, ENNReal.ofReal_one]

  apply Measure.ext_of_charFun (E := Space d)
  funext ξ
  rw [charFun_map_smul, charFun_stdGaussian, charFun_apply,
    integral_withDensity_heatKernel ht]

  have hs :
      -(‖Real.sqrt (2 * t) • ξ‖ ^ 2) / 2 = -(t * ‖ξ‖ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.sq_sqrt (by positivity)]
    ring

  have hw := heatKernel_convolution_cexp_inner ht ξ (0 : Space d)
  rw [MeasureTheory.convolution_lsmul_swap] at hw

  calc
    _ = (Real.exp (-(t * ‖ξ‖ ^ 2)) : ℂ) := by
      rw [← hs, Complex.ofReal_exp]
      push_cast
      rfl
    _ = _ := by
      simpa only [zero_sub, heatKernel_neg, inner_zero_right,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        Complex.real_smul, mul_one, real_inner_comm ξ] using hw.symm

/-- A translated Gaussian expectation is integration against
the translated free heat kernel. -/
theorem integral_stdGaussian_eq_integral_heatKernel
    (ht : 0 < t) (z : Space d) (f : Space d → ℝ)
    (hf : Measurable f) :
    (∫ w, f (z + Real.sqrt (2 * t) • w) ∂stdGaussian (Space d)) =
      ∫ y, heatKernel t (y - z) * f y := by
  have hg : Measurable (fun y : Space d => f (z + y)) :=
    hf.comp (show Measurable (fun y : Space d => z + y) by fun_prop)
  calc
    _ = ∫ y, f (z + y)
        ∂(stdGaussian (Space d)).map (Real.sqrt (2 * t) • ·) := by
      rw [integral_map (by fun_prop) hg.aestronglyMeasurable]
    _ = ∫ y, heatKernel t y * f (z + y) := by
      rw [stdGaussian_map_sqrt_two_mul_eq_heatKernel ht]
      simp only [integral_withDensity_heatKernel ht, smul_eq_mul]
    _ = ∫ y, heatKernel t (y - z) * f y := by
      have hcancel (y : Space d) : z + (y - z) = y := by
        rw [add_comm, sub_add_cancel]
      simpa only [hcancel] using
        (integral_sub_right_eq_self (μ := volume)
          (fun y : Space d => heatKernel t y * f (z + y)) z).symm

end HeatDomain
