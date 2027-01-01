-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
import HeatDomain.Smoothing
import Mathlib.MeasureTheory.Function.EssSup

/-!
# Highest dense ball

The heat flow on a low eigenfunction forces some row of the heat kernel to
retain nearly all its mass at small times. A missing fraction of a ball
costs a fixed amount of mass at time equal to the squared radius.
-/

@[expose] public noncomputable section

open Filter MeasureTheory HeatDomain TauCeti
open scoped Topology

namespace PolyaHighDim

variable {d : ℕ} {U : Set (Euc d)}

/-- A uniform row integral bound controls every heat multiplier. -/
private theorem heat_multiplier_le (hU : RegularData U) (hvol : 0 < volume U)
    {t b : ℝ} (ht : 0 < t) (hrow : ∀ x : Euc d, (∫ y in U, kernel U t x y) ≤ b)
    (k : ℕ) : Real.exp (-eigenvalue U k * t) ≤ b := by
  let F := spectralFlow hU
  let f := F.basis k
  let a := Real.exp (-eigenvalue U k * t)
  have ha : 0 < a := Real.exp_pos _
  have heig : ∀ᵐ x ∂volume.restrict U, a * |f x| = |F.heat t f x| := by
    rw [F.heat_modes t ht.le k]
    filter_upwards [Lp.coeFn_smul a f] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ha]
  have hbdd : IsBoundedUnder (· ≤ ·) (ae (volume.restrict U)) (fun x => |f x|) := by
    refine ⟨(Real.sqrt ((4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2)) * ‖f‖) / a, ?_⟩
    rw [eventually_map]
    filter_upwards [heig, F.toFlow.smoothing hU ht f] with x hx hfx
    rw [le_div_iff₀ ha, mul_comm, hx]
    exact hfx
  let M := essSup (fun x => |f x|) (volume.restrict U)
  have hle : ∀ᵐ x ∂volume.restrict U, |f x| ≤ M := ae_le_essSup hbdd
  have hM : 0 < M := by
    by_contra! hn
    apply F.basis.orthonormal.ne_zero k
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [hle] with x hx
    exact abs_nonpos_iff.mp (hx.trans hn)
  have hbound : ∀ᵐ x ∂volume.restrict U, |f x| ≤ b * M / a := by
    filter_upwards [heig, F.represents ht f] with x hx hfx
    rw [le_div_iff₀ ha, mul_comm, hx, hfx, ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ y in U, kernel U t x y * M := by
        apply norm_integral_le_of_norm_le ((kernel_integrable hU.isOpen ht x).integrableOn.mul_const M)
        filter_upwards [hle] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kernel_nonneg _ _ _ _)]
        exact mul_le_mul_of_nonneg_left hy (kernel_nonneg _ _ _ _)
      _ ≤ b * M := by
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right (hrow x) hM.le
  have : (ae (volume.restrict U)).NeBot :=
    ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hvol.ne')
  have hfinal : M ≤ b * M / a := essSup_le_of_ae_le _ hbound
    (isCoboundedUnder_le_of_le _ (fun x => abs_nonneg (f x)))
  have hmul := (le_div_iff₀ ha).mp hfinal
  rw [mul_comm M] at hmul
  exact le_of_mul_le_mul_right hmul hM

/-- At time `h²`, the lower bound on the unit ball scales by `h⁻ᵈ`,
exactly cancelling the volume factor in the missing part of the ball. -/
private theorem heat_row_le_of_sparse (ho : IsOpen U)
    {κ δ h : ℝ} (hκ : 0 < κ) (hlower : ∀ z : Euc d, ‖z‖ ≤ 1 → κ ≤ heatKernel 1 z)
    (hδ : δ < (1 / 2) * unitBallVol d) (hh : 0 < h) (x : Euc d)
    (hsparse : vol (U ∩ Metric.ball x h) ≤ δ * h ^ d) :
    (∫ y in U, kernel U (h ^ 2) x y) ≤ 1 - κ * δ := by
  have ht : 0 < h ^ 2 := sq_pos_of_pos hh
  have hpow : 0 < h ^ d := pow_pos hh d
  have hball : volume.real (Metric.ball x h) = h ^ d * unitBallVol d := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume x hh, ENNReal.toReal_mul]
    simp only [Euc, finrank_euclideanSpace_fin, ENNReal.toReal_ofReal hpow.le, unitBallVol]
  have hmiss : δ * h ^ d ≤ volume.real (Metric.ball x h \ U) := by
    have hsum := measureReal_inter_add_sdiff ho.measurableSet
      (μ := volume) (s := Metric.ball x h) measure_ball_ne_top
    rw [Set.inter_comm, hball] at hsum
    change volume.real (U ∩ Metric.ball x h) ≤ δ * h ^ d at hsparse
    linarith [mul_lt_mul_of_pos_right hδ hpow]
  have hlo (y : Euc d) (hy : y ∈ Metric.ball x h \ U) :
      (h ^ d)⁻¹ * κ ≤ heatKernel (h ^ 2) (x - y) := by
    rw [heatKernel_eq_mul_heatKernel_one_smul ht.le, Real.sqrt_sq hh.le,
      inv_pow, show Module.finrank ℝ (Euc d) = d from finrank_euclideanSpace_fin]
    refine mul_le_mul_of_nonneg_left (hlower _ ?_) (inv_nonneg.mpr hpow.le)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh), inv_mul_le_iff₀ hh,
      mul_one, ← dist_eq_norm, dist_comm]
    exact (Metric.mem_ball.mp hy.1).le
  have hint := free_integrable ht x
  have hcost : κ * δ ≤ ∫ y in Uᶜ, heatKernel (h ^ 2) (x - y) := by
    calc
      κ * δ = (h ^ d)⁻¹ * κ * (δ * h ^ d) := by field_simp
      _ ≤ (h ^ d)⁻¹ * κ * volume.real (Metric.ball x h \ U) :=
        mul_le_mul_of_nonneg_left hmiss (by positivity)
      _ ≤ ∫ y in Metric.ball x h \ U, heatKernel (h ^ 2) (x - y) :=
        setIntegral_ge_of_const_le_real (measurableSet_ball.diff ho.measurableSet)
          (measure_ne_top_of_subset Set.sdiff_subset measure_ball_ne_top) hlo hint.integrableOn
      _ ≤ _ := setIntegral_mono_set hint.integrableOn
        (Eventually.of_forall fun y => (heatKernel_pos ht (x - y)).le)
        (Eventually.of_forall fun _ hy => hy.2)
  have htotal := integral_add_compl ho.measurableSet hint
  have hwhole : (∫ y, heatKernel (h ^ 2) (x - y)) = 1 := by
    rw [integral_sub_left_eq_self, integral_heatKernel ht]
  rw [hwhole] at htotal
  refine (setIntegral_mono (kernel_integrable ho ht x).integrableOn hint.integrableOn
    (kernel_le_free U ht x)).trans ?_
  linarith

/-- For almost every point of the domain, membership in the moving ball
is locally constant at the given center. -/
private theorem continuous_ball_overlap (hb : Bornology.IsBounded U) {h : ℝ} (hh : 0 < h) :
    Continuous (fun x : Euc d => vol (U ∩ Metric.ball x h)) := by
  let F (x : Euc d) := (Metric.ball x h).indicator (1 : Euc d → ℝ)
  have heq : (fun x => vol (U ∩ Metric.ball x h)) = fun x => ∫ y in U, F x y := by
    funext x
    rw [show F x = (Metric.ball x h).indicator (1 : Euc d → ℝ) from rfl,
      integral_indicator_one measurableSet_ball, measureReal_restrict_apply measurableSet_ball,
      Set.inter_comm]
    rfl
  rw [heq, continuous_iff_continuousAt]
  intro x
  refine continuousAt_of_dominated (F := F) (bound := fun _ => 1) ?_ ?_
    (integrableOn_const hb.measure_lt_top.ne) ?_
  · exact Eventually.of_forall fun _ => (measurable_one.indicator measurableSet_ball).aestronglyMeasurable
  · refine Eventually.of_forall fun p => Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ Metric.ball p h <;> simp [F, hy]
  · have hnull := volume.addHaar_sphere_of_ne_zero x hh.ne'
    filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hnull)] with y hy
    have hc : ContinuousAt (fun p => dist y p) x := continuousAt_const.dist continuousAt_id
    rcases lt_or_gt_of_ne (mt Metric.mem_sphere.mpr hy) with hlt | hgt
    · apply (continuousAt_const (y := (1 : ℝ))).congr
      filter_upwards [hc.eventually_lt continuousAt_const hlt] with p hp
      simp [F, Metric.mem_ball.mpr hp]
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [continuousAt_const.eventually_lt hc hgt] with p hp
      simp [F, Metric.mem_ball, not_lt.mpr hp.le]

private theorem compact_dense_centers (hb : Bornology.IsBounded U) {h c : ℝ}
    (hh : 0 < h) (hc : 0 < c) :
    IsCompact {x : Euc d | c ≤ vol (U ∩ Metric.ball x h)} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le continuous_const (continuous_ball_overlap hb hh)) ?_
  obtain ⟨R, hR⟩ := hb.subset_ball 0
  refine (Metric.isBounded_ball (x := (0 : Euc d)) (r := h + R)).subset ?_
  intro x hx
  have hpos : 0 < volume.real (U ∩ Metric.ball x h) := hc.trans_le hx
  obtain ⟨y, hy, hyx⟩ := nonempty_of_measureReal_ne_zero hpos.ne'
  rw [Metric.mem_ball]
  exact (dist_triangle x y 0).trans_lt (add_lt_add
    (by rw [dist_comm]; exact Metric.mem_ball.mp hyx) (Metric.mem_ball.mp (hR hy)))

/-- Among the centers whose radius-`h` ball meets the volume threshold,
one attains the greatest first coordinate. -/
theorem highest_dense_ball : ∀ (d : ℕ) (hd : 2 ≤ d),
    ∀ (δ : ℝ), 0 < δ → δ < (1 / 2) * unitBallVol d →
    ∃ h0 : ℝ, 0 < h0 ∧
      ∀ (U : Set (Euc d)), IsBoundedPosOpen U → 1 ≤ dirichletCount U 1 →
        ∀ {h : ℝ}, 0 < h → h ≤ h0 →
          ∃ p : Euc d,
            δ * h ^ d ≤ vol (U ∩ Metric.ball p h) ∧
            ∀ q : Euc d, p ⟨0, Nat.le_of_succ_le hd⟩ < q ⟨0, Nat.le_of_succ_le hd⟩ →
              vol (U ∩ Metric.ball q h) ≤ δ * h ^ d := by
  intro d hd δ hδ hsmall
  obtain ⟨κ, hκ, hmin⟩ := (isCompact_closedBall (0 : Euc d) 1).exists_forall_le'
    (contDiff_heatKernel (k := 1) 1).continuous.continuousOn
    (fun z _ => heatKernel_pos one_pos z)
  have hlower (z : Euc d) (hz : ‖z‖ ≤ 1) : κ ≤ heatKernel 1 z :=
    hmin z (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz)
  refine ⟨Real.sqrt (κ * δ / 2), by positivity, ?_⟩
  intro U hU hN h hh hle
  have hreg : RegularData U :=
    ⟨by omega, hU.1, hU.2.1, nonempty_of_measure_ne_zero hU.2.2.ne'⟩
  rw [dirichletCount, ite_eq_right hreg.nonempty.ne_empty] at hN
  obtain ⟨k, hk⟩ := (Set.ncard_pos (Set.finite_of_ncard_pos hN)).mp hN
  change eigenvalue U k ≤ 1 at hk
  have hne : {x : Euc d | δ * h ^ d ≤ vol (U ∩ Metric.ball x h)}.Nonempty := by
    by_contra hn
    have hrow (x : Euc d) : (∫ y in U, kernel U (h ^ 2) x y) ≤ 1 - κ * δ :=
      heat_row_le_of_sparse hU.1 hκ hlower hsmall hh x
        (le_of_not_ge fun hx => hn ⟨x, hx⟩)
    have hupper := heat_multiplier_le hreg hU.2.2 (sq_pos_of_pos hh) hrow k
    have hsq : h ^ 2 ≤ κ * δ / 2 := by
      exact (pow_le_pow_left₀ hh.le hle 2).trans_eq (Real.sq_sqrt (by positivity))
    linarith [mul_le_mul_of_nonneg_right hk (sq_nonneg h),
      Real.add_one_le_exp (-eigenvalue U k * h ^ 2), mul_pos hκ hδ]
  let i : Fin d := ⟨0, Nat.le_of_succ_le hd⟩
  have hcoord : Continuous (fun x : Euc d => x i) := by fun_prop
  obtain ⟨p, hp, hmax⟩ := (compact_dense_centers hU.2.1 hh
    (mul_pos hδ (pow_pos hh d))).exists_isMaxOn hne hcoord.continuousOn
  exact ⟨p, hp, fun q hq => le_of_not_ge fun hq' => hq.not_ge (hmax hq')⟩

end PolyaHighDim
