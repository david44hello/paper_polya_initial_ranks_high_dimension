-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
import Mathlib.Data.Matrix.PEquiv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Rotation averages of absolute projections -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Matrix Topology

namespace PolyaHighDim
namespace ConvexBody

variable {d : ℕ}

/-- The integral of the absolute projection in direction `e`. -/
def area (μ : Measure (Euc d)) (e : Euc d) : ℝ :=
  ∫ u, |inner ℝ u e| ∂μ

theorem area_nonneg (μ : Measure (Euc d)) (e : Euc d) : 0 ≤ area μ e :=
  integral_nonneg fun _ => abs_nonneg _

theorem area_continuous (μ : Measure (Euc d)) [IsFiniteMeasure μ]
    (hs : ∀ᵐ u ∂μ, ‖u‖ = 1) : Continuous (area μ) := by
  refine continuous_iff_continuousAt.mpr fun e => ?_
  refine continuousAt_of_dominated (F := fun v u : Euc d => |inner ℝ u v|)
    (bound := fun _ => ‖e‖ + 1) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun _ => (continuous_id.inner continuous_const).abs.aestronglyMeasurable
  · have h : ∀ᶠ v in 𝓝 e, ‖v‖ < ‖e‖ + 1 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (lt_add_one _)
    filter_upwards [h] with v hv
    filter_upwards [hs] with u hu
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_real_inner_le_norm u v).trans (by simpa [hu] using hv.le)
  · exact Eventually.of_forall fun _ => (continuous_const.inner continuous_id).abs.continuousAt

/-- Taking absolute values of the coordinates in a rotated frame preserves the norm. -/
private lemma frame_norm (O : OrthGroup d) (u : Euc d) :
    ‖(WithLp.toLp 2 (fun j => |inner ℝ u (actOrth O (EuclideanSpace.single j 1))|) :
      Euc d)‖ = ‖u‖ := by
  have hcoord (j : Fin d) :
      inner ℝ u (actOrth O (EuclideanSpace.single j 1)) = (u.ofLp ᵥ* O.1) j := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
    simp [actOrth, EuclideanSpace.single]
    rfl
  have h : (u.ofLp ᵥ* O.1) ⬝ᵥ (u.ofLp ᵥ* O.1) = u.ofLp ⬝ᵥ u.ofLp := by
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_vecMul,
      (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp O.2, Matrix.one_mulVec]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simpa [hcoord, dotProduct, sq_abs, sq] using h

/-- Integrate all absolute projections together and bound the norm of the integral. -/
private lemma sum_area_sq_le (μ : Measure (Euc d)) [IsFiniteMeasure μ]
    (hs : ∀ᵐ u ∂μ, ‖u‖ = 1) (O : OrthGroup d) :
    ∑ j : Fin d, area μ (actOrth O (EuclideanSpace.single j 1)) ^ 2 ≤
      (μ.real Set.univ) ^ 2 := by
  let F : Euc d → Euc d := fun u =>
    WithLp.toLp 2 fun j => |inner ℝ u (actOrth O (EuclideanSpace.single j 1))|
  have hc : Continuous F :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
      (continuous_pi fun _ => (continuous_id.inner continuous_const).abs)
  have hb : ∀ᵐ u ∂μ, ‖F u‖ ≤ 1 :=
    hs.mono fun u hu => (frame_norm O u).trans_le hu.le
  have hi : Integrable F μ := (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable hb
  have hcoord (j : Fin d) :
      area μ (actOrth O (EuclideanSpace.single j 1)) = (∫ u, F u ∂μ) j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hi
  have hnorm : ‖∫ u, F u ∂μ‖ ≤ μ.real Set.univ := by
    simpa only [one_mul] using norm_integral_le_of_norm_le_const hb
  simp_rw [hcoord]
  rw [← EuclideanSpace.real_norm_sq_eq]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

private lemma haar_right (d : ℕ) : (haarProbOd d).IsMulRightInvariant := by
  have : IsProbabilityMeasure (haarProbOd d) := haarProbOd_isProb d
  have : (haarProbOd d).IsHaarMeasure := by
    apply Measure.IsHaarMeasure.smul
    · exact ENNReal.inv_ne_zero.mpr isCompact_univ.measure_lt_top.ne
    · exact ENNReal.inv_ne_top.mpr
        (isOpen_univ.measure_ne_zero Measure.haar ⟨1, Set.mem_univ _⟩)
  constructor
  intro O
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- Right multiplication by the transposition of two axes exchanges their columns. -/
private lemma integral_axis_eq (f : Euc d → ℝ) (i j : Fin d) :
    (∫ O : OrthGroup d, f (actOrth O (EuclideanSpace.single i 1)) ∂haarProbOd d) =
      ∫ O : OrthGroup d, f (actOrth O (EuclideanSpace.single j 1)) ∂haarProbOd d := by
  let σ := Equiv.swap i j
  let P : OrthGroup d := ⟨σ.toPEquiv.toMatrix, by
    rw [Matrix.mem_orthogonalGroup_iff, PEquiv.toMatrix_toPEquiv_mul]
    ext k l
    simp [Matrix.one_apply, eq_comm]⟩
  have hP (O : OrthGroup d) : actOrth (O * P) (EuclideanSpace.single i 1) =
      actOrth O (EuclideanSpace.single j 1) := by
    ext k
    simp [actOrth, P, EuclideanSpace.single, PEquiv.mul_toMatrix_toPEquiv, σ]
  have := haar_right d
  simp_rw [← hP]
  exact (integral_mul_right_eq_self (fun O => f (actOrth O (EuclideanSpace.single i 1))) P).symm

/-- The squared projection average on any axis is at most the squared mass divided by
the dimension. -/
theorem area_average (hd : 1 ≤ d) (μ : Measure (Euc d)) [IsFiniteMeasure μ]
    (hs : ∀ᵐ u ∂μ, ‖u‖ = 1) (i : Fin d) :
    (∫ O : OrthGroup d, area μ (actOrth O (EuclideanSpace.single i 1)) ^ 2 ∂haarProbOd d) ≤
      (μ.real Set.univ) ^ 2 / (d : ℝ) := by
  have : IsProbabilityMeasure (haarProbOd d) := haarProbOd_isProb d
  let F (j : Fin d) (O : OrthGroup d) := area μ (actOrth O (EuclideanSpace.single j 1)) ^ 2
  have hi (j : Fin d) : Integrable (F j) (haarProbOd d) := by
    have hc : Continuous (fun O : OrthGroup d => actOrth O (EuclideanSpace.single j 1)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
        (continuous_subtypeVal.matrix_mulVec continuous_const)
    exact (((area_continuous μ hs).comp hc).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d from hd)
  apply (le_div_iff₀ hd').mpr
  calc
    (∫ O, F i O ∂haarProbOd d) * d = ∑ j : Fin d, ∫ O, F j O ∂haarProbOd d := by
      have heq (j : Fin d) : (∫ O, F j O ∂haarProbOd d) = ∫ O, F i O ∂haarProbOd d :=
        integral_axis_eq (fun v => area μ v ^ 2) j i
      simp_rw [heq]
      simp [mul_comm]
    _ = ∫ O, ∑ j : Fin d, F j O ∂haarProbOd d :=
      (integral_finsetSum _ fun j _ => hi j).symm
    _ ≤ ∫ _O : OrthGroup d, (μ.real Set.univ) ^ 2 ∂haarProbOd d :=
      integral_mono (integrable_finsetSum _ fun j _ => hi j) (integrable_const _)
        (sum_area_sq_le μ hs)
    _ = (μ.real Set.univ) ^ 2 := by simp

end ConvexBody
end PolyaHighDim
