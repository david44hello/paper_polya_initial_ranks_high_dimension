-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.MixedVolume
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public noncomputable section
open MeasureTheory Set

namespace PolyaHighDim.ConvexBody

variable {d : ℕ} {U : Set (Euc d)} {μ : Measure (Euc d)}

/-- The distance to the frontier allows a step of length `h` in any unit direction. -/
private theorem step_mem {x ν : Euc d} {h : ℝ} (hx : x ∈ U)
    (hfront : h < Metric.infDist x (frontier U)) (hh : 0 ≤ h) (hν : ‖ν‖ = 1) :
    x + h • ν ∈ U := by
  by_contra hout
  have hne : U ≠ univ := nonempty_compl.mp ⟨_, hout⟩
  obtain ⟨y, hy, hdist⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hne
  exact hfront.not_ge <| calc
    Metric.infDist x (frontier U) ≤ dist x y := Metric.infDist_le_dist_of_mem hy
    _ = Metric.infDist x Uᶜ := hdist.symm
    _ ≤ dist x (x + h • ν) := Metric.infDist_le_dist_of_mem hout
    _ = h := by rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hh, hν, mul_one]

/-- The tangent bound for the volume root of the inner parallel set. -/
theorem parallel (hd : 2 ≤ d) (hU : IsBoundedPosOpen U) (hc : Convex ℝ U)
    (hm : FirstVariation U μ) {h : ℝ} (hh : 0 ≤ h) :
    (vol {x ∈ U | h < Metric.infDist x (frontier U)}) ^ ((1 : ℝ) / d) ≤
      (vol U) ^ ((1 : ℝ) / d) * max (1 - h * (surfaceArea U / vol U) / (d : ℝ)) 0 := by
  let A := {x ∈ U | h < Metric.infDist x (frontier U)}
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hv := hU.isFiniteVolOpen.vol_pos
  have hr := Real.rpow_nonneg hv.le ((1 : ℝ) / d)
  change vol A ^ ((1 : ℝ) / d) ≤ _
  rcases A.eq_empty_or_nonempty with hempty | hne
  · have hz : vol A = 0 := by simp [hempty, vol]
    rw [hz, Real.zero_rpow (by positivity)]
    exact mul_nonneg hr (le_max_right _ _)
  let _ := hm.finite
  have hi := hm.support_integrable hU hc
  have hb : ∀ᵐ ν ∂μ, ∀ x ∈ A, inner ℝ ν x ≤ supportAt (closure U) ν - h := by
    filter_upwards [hm.unit] with ν hν
    intro x hx
    have hs := le_support hU.2.1.isCompact_closure ν
      (subset_closure (step_mem hx.1 hx.2 hh hν))
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν,
      one_pow, mul_one] at hs
    exact le_sub_iff_add_le.mpr hs
  have cmp := hm.compare (f := fun ν => supportAt (closure U) ν - h)
    (hU.2.1.subset (show A ⊆ U from fun _ hx => hx.1)) hne (hi.sub (integrable_const h)) hb
  rw [integral_sub hi (integrable_const h), hm.mass, integral_const, smul_eq_mul,
    hm.total] at cmp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) hr)
  apply (mul_le_mul_iff_left₀ (mul_pos hd' hv)).mp
  exact cmp.trans_eq (by field_simp)

/-- Comparing with the open unit ball yields the isoperimetric inequality. -/
theorem iso (_hd : 2 ≤ d) (hU : IsBoundedPosOpen U) (_hc : Convex ℝ U)
    (hm : FirstVariation U μ) :
    (d : ℝ) / volRadius U ≤ surfaceArea U / vol U := by
  let _ := hm.finite
  have hB : IsBoundedPosOpen (Metric.ball (0 : Euc d) 1) :=
    ⟨Metric.isOpen_ball, Metric.isBounded_ball, Metric.measure_ball_pos _ _ zero_lt_one⟩
  have hb : ∀ᵐ ν ∂μ, ∀ x ∈ Metric.ball (0 : Euc d) 1, inner ℝ ν x ≤ 1 := by
    filter_upwards [hm.unit] with ν hν
    intro x hx
    refine (real_inner_le_norm ν x).trans ?_
    simpa only [hν, one_mul, dist_zero_right] using (Metric.mem_ball.mp hx).le
  have cmp := hm.compare hB.2.1 (Metric.nonempty_ball.mpr zero_lt_one)
    (integrable_const (1 : ℝ)) hb
  rw [integral_const, smul_eq_mul, mul_one, hm.total] at cmp
  have hv := hU.isFiniteVolOpen.vol_pos
  have hω : 0 < unitBallVol d := hB.isFiniteVolOpen.vol_pos
  rw [volRadius, Real.div_rpow hv.le hω.le, div_div_eq_mul_div,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hv _) hv]
  simpa only [unitBallVol, vol, mul_assoc, mul_comm, mul_left_comm] using cmp

end PolyaHighDim.ConvexBody
