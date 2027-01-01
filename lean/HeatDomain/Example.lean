-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HeatDomain.Trace

@[expose] public noncomputable section
open MeasureTheory Metric
namespace HeatDomain

theorem nested_disks (t : ℝ) (ht : 0 < t) :
    let D := ball (0 : Space 2) 1
    let E := ball (0 : Space 2) 2
    0 < (∫ y in D, kernel D (t/2) 0 y ^ 2) ∧
    (∫ y in D, kernel D (t/2) 0 y ^ 2) ≤ kernel E t 0 0 ∧
    kernel E t 0 0 ≤ (4 * Real.pi * t)⁻¹ ∧
    diagonalIntegral D t ≤ (4 * Real.pi * t)⁻¹ * (volume D).toReal := by
  intro D E
  have he : (∫ y in D, kernel D (t/2) 0 y ^ 2) = kernel D t 0 0 := by
    have h := kernel_compose (U := D) isOpen_ball (half_pos ht) (half_pos ht) 0 0
    rw [add_halves] at h
    rw [h]
    exact setIntegral_congr_fun isOpen_ball.measurableSet (fun y _ => by
      rw [sq, kernel_symm D (t/2) y 0])
  rw [he]
  have hp : (4 * Real.pi * t) ^ (-((2 : ℕ) : ℝ) / 2) = (4 * Real.pi * t)⁻¹ := by
    rw [show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  refine ⟨kernel_diag_pos (by decide) isOpen_ball (mem_ball_self one_pos) ht,
    kernel_mono isOpen_ball (ball_subset_ball (by norm_num)) t _ _, ?_, ?_⟩
  · rw [← hp]
    exact kernel_le_peak E ht 0 0
  rw [← hp]
  exact diagonalIntegral_le isOpen_ball isBounded_ball.measure_lt_top.ne ht

end HeatDomain
