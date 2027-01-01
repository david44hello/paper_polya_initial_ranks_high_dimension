-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core

/-! # Joint Gaussian projections on a finite grid -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace PolyaHighDim

/-- A linear combination of independent standard Gaussians has the law of a single
standard Gaussian scaled by the Euclidean length of the coefficient vector. -/
theorem grid_projection_row {p : ℕ} (a : Fin p → ℝ) :
    (Measure.pi (fun _ : Fin p => gaussianReal 0 1)).map (fun w => ∑ i, a i * w i) =
      (gaussianReal 0 1).map (Real.sqrt (∑ i, a i ^ 2) * ·) := by
  apply Measure.ext_of_charFun
  funext t
  calc
    _ = ∏ i, charFun (gaussianReal 0 1) (a i * t) := by
      rw [charFun_apply_real, integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop)]
      simp_rw [charFun_apply_real, ← integral_fintype_prod_eq_prod]
      simp [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum, mul_left_comm, mul_comm]
    _ = _ := by
      rw [charFun_map_mul]
      simp_rw [charFun_gaussianReal, ← Complex.exp_sum, ← Complex.ofReal_pow, mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (a i))]
      simp [Finset.sum_div, Finset.sum_mul]

/-- Projecting all rows of the standard Gaussian matrix preserves the product law. -/
theorem grid_projection_map {p : ℕ} (r : ℕ) (a : Fin p → ℝ) :
    (stdGaussMat r p).map (fun W k => ∑ i, a i * W k i) =
      (Measure.pi (fun _ : Fin r => gaussianReal 0 1)).map
        (fun z k => Real.sqrt (∑ i, a i ^ 2) * z k) := by
  unfold stdGaussMat
  rw [Measure.pi_map_pi (f := fun _ : Fin r => fun w : Fin p → ℝ => ∑ i, a i * w i)
        (fun _ => Measurable.aemeasurable (by fun_prop)),
      Measure.pi_map_pi (f := fun _ : Fin r => (Real.sqrt (∑ i, a i ^ 2) * ·))
        (fun _ => by fun_prop)]
  simp_rw [grid_projection_row]

/-- Taking the inner product with the embedded grid displacement amounts to
applying the grid matrix to the row projections. -/
theorem grid_projection_inner {d p r : ℕ} (hp : p ≤ d) (x : Euc d)
    (A : Matrix (Fin r) (Fin r) ℝ) (W : Fin r → Fin p → ℝ) (j : Fin r) :
    ⟪x, embedFirst d p hp (matVecApply A W j)⟫_ℝ =
      ∑ k, A j k * (∑ i : Fin p, x (Fin.castLE hp i) * W k i) := by
  calc
    _ = ∑ i : Fin p, x (Fin.castLE hp i) * matVecApply A W j i := by
      simp only [PiLp.inner_apply, Real.inner_apply]
      symm
      refine Fintype.sum_of_injective (Fin.castLE hp) (Fin.castLE_injective hp) _ _ ?_ ?_
      · intro i hi
        have h : ¬ i.val < p := fun h => hi ⟨⟨i.val, h⟩, rfl⟩
        simp [embedFirst, h]
      · intro i
        simp [embedFirst]
    _ = _ := by
      simp only [matVecApply, WithLp.ofLp_toLp, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [mul_left_comm (x _) (A j _)]

/-- The joint projected grid can be integrated using just one standard Gaussian
per row. The formula also holds when the projection of `x` is zero. -/
theorem grid_projection_integral (d p r : ℕ) (hp : p ≤ d) (hp1 : 1 ≤ p) (x : Euc d)
    (A : Matrix (Fin r) (Fin r) ℝ) (f : (Fin r → ℝ) → ℝ) (hf : Measurable f) :
    (∫ W, f (fun j => ⟪x, embedFirst d p hp (matVecApply A W j)⟫_ℝ) ∂(stdGaussMat r p)) =
      ∫ z : Fin r → ℝ, f (fun j => Real.sqrt (∑ i : Fin p, x (Fin.castLE hp i) ^ 2) *
        (∑ k, A j k * z k)) ∂(Measure.pi (fun _ : Fin r => gaussianReal 0 1)) := by
  -- The grid hypotheses include positivity, but the product law works even for an empty row.
  have _ := hp1
  let a : Fin p → ℝ := fun i => x (Fin.castLE hp i)
  let g : (Fin r → ℝ) → ℝ := fun y => f (fun j => ∑ k, A j k * y k)
  have hg : Measurable g := hf.comp (by fun_prop)
  calc
    _ = ∫ y, g y ∂((stdGaussMat r p).map (fun W k => ∑ i, a i * W k i)) := by
      rw [integral_map (Measurable.aemeasurable (by fun_prop)) hg.aestronglyMeasurable]
      simp only [grid_projection_inner, g, a]
    _ = _ := by
      rw [grid_projection_map,
        integral_map (Measurable.aemeasurable (by fun_prop)) hg.aestronglyMeasurable]
      simp only [g, a, Finset.mul_sum, mul_left_comm (A _ _) (Real.sqrt _)]

end PolyaHighDim
