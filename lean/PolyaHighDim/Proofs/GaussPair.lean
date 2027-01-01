-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public noncomputable section

open MeasureTheory

namespace PolyaHighDim

private theorem gaussDensity_pos {d : ℕ} (x : Euc d) : 0 < gaussDensity x := by
  unfold gaussDensity
  positivity

theorem gaussRayleigh_nonneg {d : ℕ} (g : Euc d → ℝ) : 0 ≤ gaussRayleigh g := by
  apply div_nonneg
  · exact integral_nonneg fun x =>
      mul_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (pd i g x)) (gaussDensity_pos x).le
  · exact integral_nonneg fun x => mul_nonneg (sq_nonneg (g x)) (gaussDensity_pos x).le

private theorem gaussMass_bump_pos {d : ℕ} {c : Euc d} (b : ContDiffBump c) :
    0 < gaussMass b := by
  unfold gaussMass
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := c)
  · exact (b.continuous.pow 2).mul (by unfold gaussDensity; fun_prop)
  · exact (b.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)).mul_right
      (f' := gaussDensity)
  · exact fun x => mul_nonneg (sq_nonneg (b x)) (gaussDensity_pos x).le
  · rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), one_pow, one_mul]
    exact (gaussDensity_pos c).ne'

/-- Two disjoint smooth Gaussian tests in the negative first-coordinate half-space. -/
theorem gauss_pair (d : ℕ) (hd : 2 ≤ d) :
    ∃ (g1 g2 : Euc d → ℝ), IsSmoothGaussTest g1 ∧ IsSmoothGaussTest g2 ∧
      (∀ x, g1 x * g2 x = 0) ∧
      (∀ x : Euc d, 0 ≤ x ⟨0, Nat.le_of_succ_le hd⟩ → g1 x = 0 ∧ g2 x = 0) ∧
      0 < gaussMass g1 ∧ 0 < gaussMass g2 := by
  let i : Fin d := ⟨0, Nat.le_of_succ_le hd⟩
  let b (a : ℝ) : ContDiffBump (EuclideanSpace.single i a) :=
    ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have htest (a : ℝ) : IsSmoothGaussTest (b a) :=
    ⟨(b a).contDiff, (b a).hasCompactSupport, (b a).nonneg'⟩
  have hzero (a : ℝ) (x : Euc d) (hx : 1 ≤ |x i - a|) : b a x = 0 := by
    apply (b a).zero_of_le_dist
    refine le_trans ?_ (PiLp.dist_apply_le x (EuclideanSpace.single i a) i)
    simpa only [Real.dist_eq, EuclideanSpace.single, PiLp.single_eq_same] using hx
  refine ⟨b (-2), b (-5), htest _, htest _, ?_, ?_, gaussMass_bump_pos _, gaussMass_bump_pos _⟩
  · intro x
    rcases le_total (x i) (-3) with hx | hx
    · exact mul_eq_zero_of_left (hzero _ x ((neg_le_abs _).trans' (by linarith))) _
    · exact mul_eq_zero_of_right _ (hzero _ x ((le_abs_self _).trans' (by linarith)))
  · intro x hx
    change 0 ≤ x i at hx
    constructor <;> apply hzero <;> exact (le_abs_self _).trans' (by linarith)

end PolyaHighDim
