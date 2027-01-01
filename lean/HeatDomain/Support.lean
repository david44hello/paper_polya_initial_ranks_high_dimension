-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeatDomain.Flat
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

public section

open Bornology InnerProductSpace Metric Set
open scoped InnerProductSpace RealInnerProductSpace

namespace HeatDomain

/-- Reflection through a nearest boundary point of a bounded open convex set. -/
theorem exists_reflected_point
    {d : ℕ} {U : Set (Space d)} {x : Space d}
    (hd : 1 ≤ d) (hb : IsBounded U) (ho : IsOpen U)
    (hc : Convex ℝ U) (hx : x ∈ U) :
    ∃ y ∉ U, (∀ z ∈ U, ‖z - x‖ ≤ ‖z - y‖) ∧
      ‖x - y‖ ≤ 2 * Metric.infDist x (frontier U) := by
  -- Positive dimension and boundedness give an exterior point.
  have hcompl : (Uᶜ).Nonempty := by
    obtain ⟨R, hR⟩ := hb.subset_ball (0 : Space d)
    have hRpos : 0 < R :=
      lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp (hR hx))
    let i : Fin d := ⟨0, hd⟩
    let w : Space d := R • EuclideanSpace.single i (1 : ℝ)
    have hw : ‖w‖ = R := by
      dsimp only [w]
      rw [norm_smul, Real.norm_of_nonneg hRpos.le]
      simp
    refine ⟨w, fun hwU => ?_⟩
    have hlt : ‖w‖ < R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hR hwU
    exact (ne_of_lt hlt) hw

  -- Attain the distance to the closed complement.
  have hnear : ∃ p ∈ closure (Uᶜ),
      Metric.infDist x (Uᶜ) = dist x p := by
    apply Metric.exists_mem_closure_infDist_eq_dist
    exact hcompl
  rw [ho.isClosed_compl.closure_eq] at hnear
  obtain ⟨p, hp, hdist⟩ := hnear
  change p ∉ U at hp
  have hmin (w : Space d) (hw : w ∉ U) :
      dist x p ≤ dist x w := by
    rw [← hdist]
    exact Metric.infDist_le_dist_of_mem (show w ∈ Uᶜ from hw)

  -- The nearest exterior point lies on the frontier.
  have hxp : x ≠ p := fun he => hp (he ▸ hx)
  have hball : Metric.ball x (dist x p) ⊆ U := by
    intro w hw
    by_contra hwU
    rw [Metric.mem_ball, dist_comm w x] at hw
    exact (not_lt_of_ge (hmin w hwU)) hw
  have hpfr : p ∈ frontier U := by
    refine ⟨?_, fun h => hp (interior_subset h)⟩
    apply closure_mono hball
    rw [closure_ball x (dist_pos.mpr hxp).ne']
    exact Metric.mem_closedBall.mpr (dist_comm p x).le

  have hfront : Metric.infDist x (frontier U) = dist x p := by
    refine le_antisymm (Metric.infDist_le_dist_of_mem hpfr) ?_
    have hne : (frontier U).Nonempty := ⟨p, hpfr⟩
    refine (Metric.le_infDist hne).2 fun w hw => hmin w ?_
    intro hwU
    exact hw.2 (by rwa [ho.interior_eq])

  -- Extrapolating from z through p stays outside U.
  have hray (z : Space d) (hz : z ∈ U) (t : ℝ) (ht : 0 ≤ t) :
      p - t • (z - p) ∉ U := by
    intro hw
    have h1 : 0 < 1 + t := by linarith
    have hinv : (1 + t)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨inv_nonneg.mpr h1.le,
        inv_le_one_of_one_le₀ (le_add_of_nonneg_right ht)⟩
    have hh : z + (1 + t)⁻¹ • (p - t • (z - p) - z) ∈ U :=
      hc.add_smul_sub_mem hz hw hinv
    have he : p - t • (z - p) - z = (1 + t) • (p - z) := by
      rw [add_smul, one_smul, ← neg_sub z p, smul_neg]
      abel
    rw [he, smul_smul, inv_mul_cancel₀ h1.ne', one_smul,
      add_sub_cancel] at hh
    exact hp hh

  -- Minimality gives the supporting hyperplane inequality.
  have hsupport (z : Space d) (hz : z ∈ U) :
      0 ≤ ⟪x - p, z - p⟫_ℝ := by
    by_contra! hneg
    have hzp : z ≠ p := fun he => hp (he ▸ hz)
    have hpos : 0 < ‖z - p‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzp))
    let t : ℝ := -⟪x - p, z - p⟫_ℝ / ‖z - p‖ ^ 2
    have ht : 0 < t := div_pos (neg_pos.mpr hneg) hpos
    have heq : t * ‖z - p‖ ^ 2 = -⟪x - p, z - p⟫_ℝ :=
      div_mul_cancel₀ _ hpos.ne'
    have hm := hmin _ (hray z hz t ht.le)
    rw [dist_eq_norm, dist_eq_norm,
      show x - (p - t • (z - p)) = (x - p) + t • (z - p)
        by abel] at hm
    have hs := pow_le_pow_left₀ (norm_nonneg _) hm 2
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht.le, mul_pow, sq t, mul_assoc t t,
      heq, mul_neg] at hs
    linarith only [hs, mul_neg_of_pos_of_neg ht hneg]

  -- Reflect x through p.
  refine ⟨p - (x - p), ?_, ?_, ?_⟩
  · simpa only [one_smul] using hray x hx 1 zero_le_one
  · intro z hz
    rw [norm_sub_rev z x,
      show x - z = (x - p) - (z - p) by abel,
      show z - (p - (x - p)) = (x - p) + (z - p) by abel,
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sub_sq_real, norm_add_sq_real]
    linarith only [hsupport z hz]
  · apply le_of_eq
    have he : x - (p - (x - p)) = (2 : ℝ) • (x - p) := by
      rw [two_smul ℝ]
      abel
    rw [hfront, dist_eq_norm, he, norm_smul,
      Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]

end HeatDomain
