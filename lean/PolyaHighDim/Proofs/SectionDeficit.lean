-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.GridProjection
public import PolyaHighDim.Proofs.GridShell

/-! Gaussian escape from the outer shell of a Euclidean ball. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped InnerProductSpace
open Classical

namespace PolyaHighDim

/-- The probability that a standard real Gaussian is at least one. -/
def sectionGaussianTail : ℝ := (gaussianReal 0 1).real (Ici 1)

theorem sectionGaussianTail_pos : 0 < sectionGaussianTail := by
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  intro h
  have hz := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
  simp at hz

variable {p : ℕ} {R σ : ℝ}

/-- At any nonzero point within one standard deviation of the boundary,
an outward projection of at least one standard deviation forces escape. -/
theorem section_deficit_point (hσ : 0 < σ) {x : Euc p}
    (hx : 0 < ‖x‖) (hgap : R ≤ ‖x‖ + σ) :
    (∫ G : Fin p → ℝ, if x + σ • WithLp.toLp 2 G ∈ ball 0 R then (1 : ℝ) else 0
      ∂(Measure.pi (fun _ : Fin p => gaussianReal 0 1))) ≤ 1 - sectionGaussianTail := by
  let μ := Measure.pi (fun _ : Fin p => gaussianReal 0 1)
  let f := fun G : Fin p → ℝ => ∑ i, x i * G i
  have hf : Measurable f := by unfold f; fun_prop
  have hm : MeasurableSet (f ⁻¹' Iio ‖x‖) := measurableSet_Iio.preimage hf
  have hlaw : μ.map f = (gaussianReal 0 1).map (‖x‖ * ·) := by
    simpa only [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg x)]
      using grid_projection_row (WithLp.ofLp x)
  have hpre : (‖x‖ * ·) ⁻¹' Iio ‖x‖ = (Ici (1 : ℝ))ᶜ := by
    ext t
    simp only [mem_preimage, mem_Iio, mem_compl_iff, mem_Ici, not_le]
    conv_lhs => rhs; rw [← mul_one ‖x‖]
    exact mul_lt_mul_iff_right₀ hx
  calc
    _ ≤ ∫ G, (f ⁻¹' Iio ‖x‖).indicator 1 G ∂μ := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun G => ite_nonneg zero_le_one le_rfl)
        ((integrable_const _).indicator hm) (Eventually.of_forall fun G => ?_)
      dsimp only
      split_ifs with h
      · have hinner : ⟪x, WithLp.toLp 2 G⟫_ℝ = f G := by
          simp [PiLp.inner_apply, f, mul_comm]
        have hlt : f G < ‖x‖ := by
          rw [mem_ball, dist_zero_right] at h
          have hb := (real_inner_le_norm x (x + σ • WithLp.toLp 2 G)).trans_lt
            (mul_lt_mul_of_pos_left (h.trans_le hgap) hx)
          rw [inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right, hinner] at hb
          apply lt_of_mul_lt_mul_left _ hσ.le
          nlinarith
        rw [indicator_of_mem (show G ∈ f ⁻¹' Iio ‖x‖ from hlt), Pi.one_apply]
      · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    _ = 1 - sectionGaussianTail := by
      rw [integral_indicator_one hm, measureReal_def, ← Measure.map_apply hf measurableSet_Iio,
        hlaw, Measure.map_apply (by fun_prop) measurableSet_Iio, hpre]
      exact probReal_compl_eq_one_sub measurableSet_Ici

/-- The outer shell of relative volume `1 - exp (-L)` loses at least the
standard Gaussian tail at one under a Gaussian translation. -/
theorem section_deficit_ball (hp : 1 ≤ p) (hR : 0 < R) (hσ : 0 < σ) :
    (∫ x in ball (0 : Euc p) R,
      ∫ G : Fin p → ℝ, if x + σ • WithLp.toLp 2 G ∈ ball 0 R then (1 : ℝ) else 0
        ∂(Measure.pi (fun _ : Fin p => gaussianReal 0 1))) ≤
      vol (ball (0 : Euc p) R) * (1 - sectionGaussianTail *
        (1 - Real.exp (-(min (1 / 2) ((p : ℝ) * σ / (2 * R)))))) := by
  let L := min (1 / 2) ((p : ℝ) * σ / (2 * R))
  let D := closedBall (0 : Euc p) (R * Real.exp (-L / p))
  let U := ball (0 : Euc p) R
  let m := volume.restrict U
  have : IsFiniteMeasure m := ⟨by
    simp only [m, Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have hp' : (0 : ℝ) < p := by positivity
  have hwidth : R ≤ R * Real.exp (-L / p) + σ := by
    have hL : L ≤ (p : ℝ) * σ / (2 * R) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at hL
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-L / p)) hR.le
    have h : R * (L / p) ≤ σ / 2 := by
      field_simp
      linarith
    rw [neg_div, mul_add, mul_neg, mul_one] at he
    rw [neg_div]
    linarith
  have hD : Integrable (D.indicator (1 : Euc p → ℝ)) m :=
    (integrable_const _).indicator measurableSet_closedBall
  calc
    _ ≤ ∫ x, (1 - sectionGaussianTail) + sectionGaussianTail * D.indicator 1 x ∂m := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
        integral_nonneg fun G => ite_nonneg zero_le_one le_rfl)
        ((integrable_const _).add (hD.const_mul _)) (Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ D
      · rw [indicator_of_mem hx, Pi.one_apply, mul_one, sub_add_cancel]
        refine le_trans (integral_mono_of_nonneg
          (Eventually.of_forall fun G => ite_nonneg zero_le_one le_rfl)
          (integrable_const (1 : ℝ)) (Eventually.of_forall fun G => ?_)) ?_
        · dsimp only
          split <;> simp
        · simp
      rw [indicator_of_notMem hx, mul_zero, add_zero]
      simp only [D, mem_closedBall, dist_zero_right, not_le] at hx
      exact section_deficit_point hσ (lt_trans (by positivity) hx)
        (hwidth.trans (add_le_add_left hx.le _))
    _ ≤ vol U * (1 - sectionGaussianTail) +
        sectionGaussianTail * (vol U * Real.exp (-L)) := by
      rw [integral_add (integrable_const _) (hD.const_mul _), integral_const,
        smul_eq_mul, integral_const_mul, integral_indicator_one measurableSet_closedBall]
      have hm : m.real univ = vol U := by
        simp only [m, measureReal_def, Measure.restrict_apply_univ, vol]
      rw [hm, add_le_add_iff_left]
      apply mul_le_mul_of_nonneg_left _ sectionGaussianTail_pos.le
      unfold U
      rw [← Grid.shell_vol hp hR]
      exact ENNReal.toReal_mono measure_closedBall_lt_top.ne (Measure.restrict_le_self _)
    _ = _ := by unfold U L; ring

end PolyaHighDim
