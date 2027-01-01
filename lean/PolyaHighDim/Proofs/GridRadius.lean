-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Squared projection radius and its lower tail on a Euclidean ball -/

@[expose] public noncomputable section

open MeasureTheory Set Metric

namespace PolyaHighDim

variable {d p : ℕ} {R η : ℝ}

private theorem grid_norm_sq_integral (hd : 1 ≤ d) (hR : 0 < R) :
    (∫ x in ball (0 : Euc d) R, ‖x‖ ^ 2) =
      d * (vol (ball (0 : Euc d) R) * R ^ 2 / ((d : ℝ) + 2)) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hpow : ∀ r : ℝ, r ^ (d - 1) • (Iio R).indicator (fun t => t ^ 2) r =
      (Iio R).indicator (fun t => t ^ (d + 1)) r := by
    intro r
    rw [smul_eq_mul, ← indicator_mul_right (Iio R) (fun t => t ^ (d - 1))]
    simp only [← pow_add, show d - 1 + 2 = d + 1 by omega]
  calc
    _ = ∫ x : Euc d, (Iio R).indicator (fun t => t ^ 2) ‖x‖ := by
      rw [← integral_indicator measurableSet_ball]
      simp only [indicator, mem_ball, dist_zero_right, mem_Iio]
    _ = _ := by
      rw [integral_fun_norm_addHaar volume ((Iio R).indicator (fun t => t ^ 2)),
        finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
      simp_rw [hpow]
      rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
        integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, vol,
        Measure.addHaar_ball_of_pos volume _ hR, finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _), measureReal_def]
      push_cast
      ring

private theorem grid_coord_sq_integral_eq (i j : Fin d) (R : ℝ) :
    (∫ x in ball (0 : Euc d) R, x i ^ 2) = ∫ x in ball (0 : Euc d) R, x j ^ 2 := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have he (x : Euc d) : e x j = x i := by
    change x (Equiv.swap i j j) = x i
    rw [Equiv.swap_apply_right]
  have h := e.measurePreserving.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun x : Euc d => x j ^ 2) (ball (0 : Euc d) R)
  simpa only [e.preimage_ball, map_zero, he] using h

private theorem grid_integrableOn_ball {f : Euc d → ℝ} (hf : Continuous f) :
    IntegrableOn f (ball 0 R) volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
    ball_subset_closedBall

private theorem grid_coord_sum_integral (e : Fin p → Fin d) (j : Fin d) (R : ℝ) :
    (∫ x in ball (0 : Euc d) R, ∑ i : Fin p, x (e i) ^ 2) =
      p * ∫ x in ball (0 : Euc d) R, x j ^ 2 := by
  rw [integral_finsetSum _ (f := fun i (x : Euc d) => x (e i) ^ 2)
    (fun _ _ => grid_integrableOn_ball (by fun_prop))]
  simp_rw [fun i => grid_coord_sq_integral_eq (e i) j R]
  simp

/-- Second moment of the first `p` coordinates, integrated over the full ball. -/
theorem grid_radius_sq_integral (hd : 1 ≤ d) (hp : p ≤ d) (hR : 0 < R) :
    (∫ x in ball (0 : Euc d) R, ∑ i : Fin p, x (Fin.castLE hp i) ^ 2) =
      vol (ball (0 : Euc d) R) * ((p : ℝ) * R ^ 2 / ((d : ℝ) + 2)) := by
  let j : Fin d := ⟨0, hd⟩
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h := grid_norm_sq_integral hd hR
  simp_rw [EuclideanSpace.real_norm_sq_eq] at h
  rw [grid_coord_sum_integral (fun i => i) j R] at h
  rw [grid_coord_sum_integral (Fin.castLE hp) j R, mul_left_cancel₀ hd'.ne' h]
  ring

/-- Mean squared radius of the projection of a uniform point in the ball. -/
theorem grid_radius_sq_average (hd : 1 ≤ d) (hp : p ≤ d) (hR : 0 < R) :
    (⨍ x in ball (0 : Euc d) R, ∑ i : Fin p, x (Fin.castLE hp i) ^ 2) =
      (p : ℝ) * R ^ 2 / ((d : ℝ) + 2) := by
  have hv : vol (ball (0 : Euc d) R) ≠ 0 :=
    (ENNReal.toReal_pos (measure_ball_pos volume _ hR).ne' measure_ball_lt_top.ne).ne'
  rw [setAverage_eq, smul_eq_mul, grid_radius_sq_integral hd hp hR]
  exact inv_mul_cancel_left₀ hv _

private theorem grid_projection_sq_le (hp : p ≤ d) {x : Euc d} (hx : x ∈ ball 0 R) :
    (∑ i : Fin p, x (Fin.castLE hp i) ^ 2) ≤ R ^ 2 := by
  have h : ‖x‖ < R := by simpa only [mem_ball, dist_zero_right] using hx
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg x) h.le 2)
  rw [EuclideanSpace.real_norm_sq_eq]
  have hs := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.image (Fin.castLE hp))
    (fun i => sq_nonneg (x i))
  rwa [Finset.sum_image (Fin.castLE_injective hp).injOn] at hs

/-- The volume where the projection radius drops below `(1 - η) R` is controlled by
the mean deficit in squared radius. -/
theorem grid_radius_tail (hd : 1 ≤ d) (hp : p ≤ d) (hR : 0 < R) (hη : 0 < η) :
    volume.real (ball (0 : Euc d) R ∩
      {x : Euc d | Real.sqrt (∑ i : Fin p, x (Fin.castLE hp i) ^ 2) < (1 - η) * R}) ≤
      vol (ball (0 : Euc d) R) * (((d : ℝ) + 2 - p) / (((d : ℝ) + 2) * η)) := by
  let S (x : Euc d) := ∑ i : Fin p, x (Fin.castLE hp i) ^ 2
  let bad := {x : Euc d | Real.sqrt (S x) < (1 - η) * R}
  have hS : Continuous S := by
    unfold S
    fun_prop
  have hb : MeasurableSet bad := measurableSet_lt hS.sqrt.measurable measurable_const
  have hint : IntegrableOn S (ball 0 R) volume := grid_integrableOn_ball hS
  have hc : IntegrableOn (fun _ : Euc d => R ^ 2) (ball 0 R) volume :=
    integrableOn_const measure_ball_lt_top.ne
  apply (mul_le_mul_iff_left₀ (show 0 < η * R ^ 2 by positivity)).mp
  calc
    _ = ∫ x in ball (0 : Euc d) R, bad.indicator (fun _ => η * R ^ 2) x := by
      rw [setIntegral_indicator hb, setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in ball (0 : Euc d) R, R ^ 2 - S x := by
      refine setIntegral_mono_on ((integrableOn_const measure_ball_lt_top.ne).indicator hb)
        (hc.sub hint) measurableSet_ball ?_
      intro x hx
      have hle : S x ≤ R ^ 2 := grid_projection_sq_le hp hx
      by_cases h : x ∈ bad
      · rw [indicator_of_mem h]
        have h₀ : 0 ≤ S x := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h₁ : Real.sqrt (S x) < (1 - η) * R := h
        have h₂ : Real.sqrt (S x) ≤ R := Real.sqrt_le_iff.mpr ⟨hR.le, hle⟩
        have hm := mul_le_mul h₂ h₁.le (Real.sqrt_nonneg _) hR.le
        rw [Real.mul_self_sqrt h₀] at hm
        linarith
      · rw [indicator_of_notMem h]
        exact sub_nonneg.mpr hle
    _ = _ := by
      rw [integral_sub hc hint, setIntegral_const, smul_eq_mul]
      unfold S
      rw [grid_radius_sq_integral hd hp hR, measureReal_def, vol]
      field_simp

end PolyaHighDim
