-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HeatDomain.Truncated
public import HeatDomain.Convex

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

open Set

theorem exitCost_large (hd : 1 ≤ d) (ht : 0 < t) :
    Tendsto (fun r : ℝ => exitCost d r t) atTop (𝓝 0) := by
  have hp : 0 < (d : ℝ) / 2 := by
    have : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
    positivity
  have hi : Tendsto (fun r : ℝ => Real.pi * r ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop Real.pi_pos
  have hq : Tendsto (fun r : ℝ => (d : ℝ) / (Real.pi * r ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hi
  have hb := hq.rpow_const (Or.inr hp.le)
  rw [Real.zero_rpow hp.ne'] at hb
  refine squeeze_zero (exitCost_nonneg d · t) (fun r => ?_) hb
  unfold exitCost
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

theorem free_eq (hd : 1 ≤ d) (ht : 0 < t) (x y : Space d) :
    kernel univ t x y = heatKernel t (x-y) := by
  refine le_antisymm (kernel_le_free _ ht x y) (sub_nonpos.mp ?_)
  refine ge_of_tendsto (exitCost_large hd ht) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  have h : RegularData (Metric.ball y (2*r)) :=
    ⟨hd, Metric.isOpen_ball, Metric.isBounded_ball, y, Metric.mem_ball_self (by positivity)⟩
  have he := (free_sub_cost_le_bounded h ht hr (Set.Subset.refl _) x).trans
    (kernel_mono isOpen_univ (subset_univ _) t x y)
  linarith

/-- Reflection at the plane whose normal is n, at inward distance δ from the observation point.
The lower estimate uses the truncated comparison at every positive radius. -/
theorem halfSpace_diagonal (hd : 1 ≤ d) (ht : 0 < t) (x n : Space d)
    (hn : ‖n‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    kernel {w | -δ < ⟪w-x,n⟫_ℝ} t x x =
      (4 * Real.pi * t) ^ (-((d : ℝ) / 2)) * (1 - Real.exp (-(δ^2)/t)) := by
  let H := {w | -δ < ⟪w-x,n⟫_ℝ}
  have ho : IsOpen H := isOpen_lt continuous_const (by fun_prop)
  have hx : x ∈ H := by simpa [H] using hδ
  apply le_antisymm
  · let y := x - (2*δ) • n
    have hy : y ∉ H := by
      simp only [H, y, mem_ofPred_eq, sub_right_comm x ((2*δ) • n) x, sub_self, zero_sub,
        inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
      linarith
    have hside (w) (hw : w ∈ H) : ‖w - x‖ ≤ ‖w - y‖ := by
      change -δ < ⟪w-x,n⟫_ℝ at hw
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        show w-y = (w-x) + (2*δ) • n by unfold y; abel, norm_add_sq_real,
        real_inner_smul_right, norm_smul, hn, Real.norm_of_nonneg (by positivity : 0 ≤ 2*δ)]
      nlinarith [mul_lt_mul_of_pos_left hw hδ]
    have he := kernel_le_image hd ho hx hx ht hy hside
    have hdist : ‖x-y‖ = 2*δ := by
      rw [show x-y = (2*δ) • n by unfold y; abel, norm_smul, hn,
        Real.norm_of_nonneg (by positivity : 0 ≤ 2*δ), mul_one]
    rw [heatKernel_apply, heatKernel_apply, hdist, sub_self, norm_zero,
      show -(2*δ)^2 / (4*t) = -(δ^2) / t by ring,
      show Module.finrank ℝ (Space d) = d from finrank_euclideanSpace_fin,
      show -(d:ℝ) / 2 = -((d:ℝ)/2) by ring, ← mul_sub] at he
    simpa using he
  · refine sub_nonpos.mp (ge_of_tendsto (exitCost_large hd ht) ?_)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact sub_le_comm.mp (truncated_halfSpace hd ho ht hδ hr n hn Set.inter_subset_right)

end HeatDomain
