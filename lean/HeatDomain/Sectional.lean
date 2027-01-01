-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HeatDomain.BridgeSlice
public import HeatDomain.SliceMeasure
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public noncomputable section
open MeasureTheory Set ProbabilityTheory Bornology
open scoped Matrix ENNReal
open Classical
namespace HeatDomain
variable {d p k r : ℕ} {U : Set (Space d)} {t : ℝ}

theorem sectional_bridge (hpk : p+k=d) (hp : 1 ≤ p) (O : OrthGroup d)
    (ho : IsOpen U) (hb : IsBounded U) (ht : 0 < t)
    (s : Fin r → ℝ) (hs : ∀ i, 0 < s i ∧ s i < 1) (hm : StrictMono s) :
    Integrable (fun y => heatTrace (affineSlice hpk O U y) t) ∧
    (4 * Real.pi * t) ^ ((p:ℝ)/2) * (∫ y, heatTrace (affineSlice hpk O U y) t) ≤
      ∫ x in U, stay hpk O U (psdSqrt ((2*t) • bridgeCovMatrix s)) x := by
  let A := psdSqrt ((2*t) • bridgeCovMatrix s)
  let P := stay hpk O U A
  let M := fun w : Space p × Space k => actOrth O (pairCoord hpk w.1 w.2)
  let F := fun w => U.indicator P (M w)
  have hpM := measurePreserving_actOrth_pairCoord hpk O
  have hcm : Measurable P := stay_measurable hpk O ho A
  have hcp : Measurable (U.indicator P) := hcm.indicator ho.measurableSet
  have hi : Integrable (U.indicator P) := by
    apply (integrable_indicator_iff ho.measurableSet).mpr
    have : IsFiniteMeasure (volume.restrict U) :=
      ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
    refine Integrable.of_bound hcm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
    obtain ⟨h,h'⟩ := stay_bounds hpk O U A x
    rw [Real.norm_eq_abs, abs_of_nonneg h]
    exact h'
  have hF : Integrable F (volume.prod volume) := hpM.integrable_comp_of_integrable hi
  have he : (∫ x in U, P x) = ∫ y, ∫ x, F (x,y) := by
    rw [← integral_indicator ho.measurableSet, ← integral_prod_symm F hF]
    exact hpM.map_eq ▸ (integral_map hpM.measurable.aemeasurable hcp.aestronglyMeasurable)
  let C := (4 * Real.pi * t) ^ ((p:ℝ)/2)
  have hc : 0 < C := by unfold C; positivity
  let T := fun y => heatTrace (affineSlice hpk O U y) t
  have hT : Measurable T := measurable_heatTrace_preimage_slice hp ho
    (continuous_actOrth_pairCoord hpk O) t
  have hbound (y) : C * T y ≤ ∫ x, F (x,y) := by
    have hs' := isOpen_affineSlice hpk O ho y
    have h := trace_slice_le hpk hp O ho hb ht s hs hm y
    rw [← integral_indicator hs'.measurableSet] at h
    refine h.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    by_cases hx : M (x,y) ∈ U
    · rw [indicator_of_mem (show x ∈ affineSlice hpk O U y from hx)]
      exact (Set.indicator_of_mem hx P).symm
    rw [indicator_of_notMem (show x ∉ affineSlice hpk O U y from hx)]
    exact (Set.indicator_of_notMem hx P).symm
  have hiT : Integrable (fun y => C * T y) := by
    refine hF.integral_prod_right.mono' (measurable_const.mul hT).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    have hnn : 0 ≤ T y := by
      unfold T
      rw [heatTrace_eq_integral hp (isOpen_affineSlice hpk O ho y)
        (isBounded_affineSlice hpk O hb y).measure_lt_top.ne ht]
      exact diagonalIntegral_nonneg _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc.le hnn)]
    exact hbound y
  constructor
  · simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using hiT.const_mul C⁻¹
  · rw [← integral_const_mul]
    exact (integral_mono hiT hF.integral_prod_right hbound).trans_eq he.symm

end HeatDomain
