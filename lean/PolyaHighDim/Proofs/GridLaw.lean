-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.GridProjection
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! The centered bridge is specified solely by its covariance on finite grids.
There is no condition here on expectations of maxima or on any limit in dimension. -/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Matrix RealInnerProductSpace
open Classical
namespace PolyaHighDim

def StandardBridgeLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : Ω → ℝ → ℝ) : Prop :=
  ∀ (r : ℕ) (s : Fin r → ℝ), (∀ i, 0 ≤ s i ∧ s i ≤ 1) → ∀ c : Fin r → ℝ,
    ∃ σ : NNReal, (σ : ℝ) = (∑ i, ∑ j, c i * c j * (min (s i) (s j) - s i * s j)) ∧
      HasLaw (fun w => ∑ i, c i * B w (s i)) (gaussianReal 0 σ) P

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Ω → ℝ → ℝ} {r : ℕ}

private theorem quad_factor {s : Fin r → ℝ}
    {A : Matrix (Fin r) (Fin r) ℝ} (hA : A * Aᵀ = bridgeCovMatrix s)
    (c : Fin r → ℝ) :
    (∑ k, (∑ i, c i * A i k) ^ 2) =
      ∑ i, ∑ j, c i * c j * (min (s i) (s j) - s i * s j) := by
  calc
    _ = ∑ k, ∑ i, ∑ j, (c i * A i k) * (c j * A j k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sq, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      change _ = c i * c j * bridgeCovMatrix s i j
      rw [← hA, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [Matrix.transpose_apply]; ring

omit [IsProbabilityMeasure P] in
private theorem grid_linear_char {X : Ω → Fin r → ℝ}
    (hX : Measurable X) (c : Euc r) :
    charFun ((P.map X).map (WithLp.toLp 2)) c =
      charFun (P.map fun w => ∑ i, c i * X w i) 1 := by
  have he : Measurable (WithLp.toLp 2 (V := Fin r → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin r → ℝ)).measurable
  rw [Measure.map_map he hX, charFun_apply, charFun_apply_real,
    integral_map (he.comp hX).aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
    integral_map (Measurable.aemeasurable (by fun_prop))
      (Measurable.aestronglyMeasurable (by fun_prop))]
  simp only [Function.comp_apply, PiLp.inner_apply,
    Real.inner_apply, Complex.ofReal_one, one_mul, mul_comm]

theorem grid_law_map (hm : ∀ t, Measurable (fun w => B w t))
    (hlaw : StandardBridgeLaw P B) {s : Fin r → ℝ}
    (hs : ∀ i, 0 < s i ∧ s i < 1)
    {A : Matrix (Fin r) (Fin r) ℝ} (hA : A * Aᵀ = bridgeCovMatrix s) :
    (Measure.pi (fun _ : Fin r => gaussianReal 0 1)).map
      (fun z j => ∑ k, A j k * z k) = P.map (fun w j => B w (s j)) := by
  apply (MeasurableEquiv.toLp 2 (Fin r → ℝ)).map_measurableEquiv_injective
  apply Measure.ext_of_charFun
  funext c
  obtain ⟨σ, hσ, hZ⟩ := hlaw r s (fun i => ⟨(hs i).1.le,(hs i).2.le⟩) c
  have hm' : Measurable (fun w j => B w (s j)) := measurable_pi_iff.mpr fun i => hm (s i)
  have hsum : (fun z : Fin r → ℝ => ∑ i, c i * ∑ k, A i k * z k) =
      (fun z => ∑ k, (∑ i, c i * A i k) * z k) := by
    ext z
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [MeasurableEquiv.coe_toLp, grid_linear_char (by fun_prop), grid_linear_char hm',
    hZ.map_eq, hsum, grid_projection_row, charFun_map_mul, charFun_gaussianReal,
    charFun_gaussianReal, ← Complex.ofReal_pow, mul_one,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), hσ, quad_factor hA]
  simp

end PolyaHighDim
