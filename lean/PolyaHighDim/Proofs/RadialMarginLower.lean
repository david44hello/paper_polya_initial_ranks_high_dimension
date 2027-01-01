-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.RadialDefs
public import PolyaHighDim.Proofs.RadialMargin
public import PolyaHighDim.Proofs.RadialSparse
import PolyaHighDim.Proofs.PlaneAngular
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Tactic.FieldSimp

/-! A lower bound for the integrated margin. In the plane, the sparse
half-space estimate controls the error in the angular inequality. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff Gradient InnerProductSpace
namespace PolyaHighDim.Radial

variable {d : ℕ} {R h : ℝ} {p : Euc d} {v : Euc d → ℝ} {U : Set (Euc d)}

private theorem integrable_mul_sq {a : Euc d → ℝ} (ha : Continuous a)
    (hc : Continuous v) (hk : HasCompactSupport v) :
    Integrable (fun x => a x * v x ^ 2) := by
  apply (ha.mul (hc.pow 2)).integrable_of_hasCompactSupport
  refine HasCompactSupport.intro hk fun x hx => ?_
  simp [image_eq_zero_of_notMem_tsupport hx]

private theorem integrable_tangent_sq (hR : 0 < R)
    (hw : Continuous (fun x => w R ‖x - p‖)) (hc : ContDiff ℝ ∞ v)
    (hk : HasCompactSupport v) :
    Integrable (fun x => w R ‖x - p‖ * ‖tangent p x (∇ v x)‖ ^ 2) := by
  have hg := hc.continuous_gradient (by simp)
  have hu : Measurable (unit p) := by
    unfold unit
    fun_prop
  have ht : Measurable (fun x => tangent p x (∇ v x)) :=
    hg.measurable.sub ((hu.inner (𝕜 := ℝ) hg.measurable).smul hu)
  refine (integrable_mul_sq hw hg.norm hk.gradient.norm).mono'
    (hw.measurable.mul (ht.norm.pow_const 2)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hwx := w_pos hR (norm_nonneg (x - p))
  rw [Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ hwx.le
  by_cases hx : x = p
  · simp [hx, tangent, unit]
  exact tangent_bound hx _

private theorem weight_le_fourth (hR : 1 ≤ R) {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    1 / (10 * R ^ 3) * (a ^ 2 / (1 + r) ^ 4) ≤
      1 / 10 * (R * w R r ^ 4 * a ^ 2) := by
  have hR0 := zero_lt_one.trans_le hR
  have hw : (R * (1 + r))⁻¹ ≤ w R r :=
    inv_anti₀ (by positivity : 0 < R + r) (by nlinarith)
  calc
    _ = 1 / 10 * (R * ((R * (1 + r))⁻¹) ^ 4 * a ^ 2) := by field_simp
    _ ≤ _ := by gcongr

private theorem fourth_le_third (hR : 0 < R) {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    R * w R r ^ 4 * a ^ 2 ≤ w R r ^ 3 * a ^ 2 := by
  have hw := w_pos hR hr
  have h : R * w R r ≤ 1 := mul_inv_le_one_of_le₀ (le_add_of_nonneg_right hr) (by positivity)
  rw [show R * w R r ^ 4 = R * w R r * w R r ^ 3 by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) h) (sq_nonneg _)

/-- The integrated radial margin controls the cutting weight in all dimensions at least two. -/
theorem margin_lower (hd : 2 ≤ d) (hh : 0 < h) (hh' : h ≤ 1 / 4)
    (hR : 1000000 ≤ R) (hc : ContDiff ℝ ∞ v) (hk : HasCompactSupport v)
    (hp : p ∉ tsupport v) (hu : tsupport v ⊆ U) (hs : Cutting.Sparse hd U p h) :
    Integrable (margin p R v) ∧
      (1 / (10 * R ^ 3)) * Cutting.weight p v ≤ ∫ x, margin p R v x := by
  have hR1 : 1 ≤ R := by linarith
  have hR0 := zero_lt_one.trans_le hR1
  have hn : Continuous (fun x => ‖x - p‖) := (continuous_id.sub continuous_const).norm
  have hw : Continuous (fun x => w R ‖x - p‖) :=
    (continuous_const.add hn).inv₀ (fun x => (show R + ‖x - p‖ ≠ 0 by positivity))
  have h4 : Integrable (fun x => R * w R ‖x - p‖ ^ 4 * v x ^ 2) :=
    integrable_mul_sq (continuous_const.mul (hw.pow 4)) hc.continuous hk
  have hbase : (1 / (10 * R ^ 3)) * Cutting.weight p v ≤
      1 / 10 * ∫ x, R * w R ‖x - p‖ ^ 4 * v x ^ 2 := by
    have hi : Integrable (fun x => v x ^ 2 / (1 + ‖x - p‖) ^ 4) := by
      simp_rw [div_eq_inv_mul]
      exact integrable_mul_sq (((continuous_const.add hn).pow 4).inv₀
        (fun x => (show (1 + ‖x - p‖) ^ 4 ≠ 0 by positivity))) hc.continuous hk
    rw [Cutting.weight, ← integral_const_mul, ← integral_const_mul]
    exact integral_mono (hi.const_mul _) (h4.const_mul _)
      (fun x => weight_le_fourth hR1 (norm_nonneg _) _)
  unfold margin
  by_cases hd2 : d = 2
  · simp only [ite_eq_left hd2, loss]
    have hm : Integrable (fun x => w R ‖x - p‖ ^ 3 * v x ^ 2) :=
      integrable_mul_sq (hw.pow 3) hc.continuous hk
    have ht := integrable_tangent_sq hR0 hw hc hk
    have hg : Integrable (fun x => R * w R ‖x - p‖ ^ 2 * ‖∇ v x‖ ^ 2) :=
      integrable_mul_sq (continuous_const.mul (hw.pow 2))
        (hc.continuous_gradient (by simp)).norm hk.gradient.norm
    have ht' := ht.const_mul (8 / 5 : ℝ)
    have hg' := hg.const_mul (1 / 10 : ℝ)
    have hm' := hm.const_mul (4 / 5 : ℝ)
    refine ⟨(ht'.add hg').sub hm', hbase.trans ?_⟩
    rw [integral_sub (ht'.fun_add hg') hm', integral_add ht' hg']
    simp only [integral_const_mul]
    have h43 := integral_mono h4 hm (fun x => fourth_le_third hR0 (norm_nonneg _) _)
    have hm0 : 0 ≤ ∫ x, w R ‖x - p‖ ^ 3 * v x ^ 2 :=
      integral_nonneg fun x => mul_nonneg (pow_nonneg (w_pos hR0 (norm_nonneg _)).le _) (sq_nonneg _)
    have hg0 : 0 ≤ ∫ x, R * w R ‖x - p‖ ^ 2 * ‖∇ v x‖ ^ 2 :=
      integral_nonneg fun _ => by positivity
    linarith only [h43, hm0, hg0, plane_angular hd2 hR0 hc hk hp,
      radial_sparse hd hh hh' hR hc hk hp hu hs]
  · simp only [ite_eq_right hd2]
    refine ⟨h4.const_mul _, hbase.trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) (integral_nonneg fun _ => by positivity)

end PolyaHighDim.Radial
