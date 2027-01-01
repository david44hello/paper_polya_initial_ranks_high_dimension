-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import HeatDomain.Smoothing
import Mathlib.MeasureTheory.Function.LpOrder

/-! # The centered Gaussian one-condition estimate (§9.2) -/

@[expose] public noncomputable section

open MeasureTheory TauCeti

namespace PolyaHighDim

variable {d : ℕ}

-- Rescale the peak at time a * t to the peak at time t.
private theorem phase_rescale {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (z : Euc d) :
    a ^ ((d : ℝ) / 2) * heatKernel (a * t) z =
      (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (4 * (a * t))) := by
  rw [heatKernel_apply, finrank_euclideanSpace_fin,
    show 4 * Real.pi * (a * t) = a * (4 * Real.pi * t) by ring,
    Real.mul_rpow ha.le (by positivity), ← mul_assoc, ← mul_assoc, ← Real.rpow_add ha,
    show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]

private theorem phase_shift {h : ℝ} (hh : 0 < h) {x p : Euc d} (hx : ‖x - p‖ ≤ 2 * h)
    (y : Euc d) :
    heatKernel (h ^ 2) (x - y) ≤ Real.exp 2 *
      (((3 : ℝ) / 2) ^ ((d : ℝ) / 2) * heatKernel (3 * h ^ 2 / 2) (y - p)) := by
  have ht : ‖y - p‖ ≤ ‖x - y‖ + 2 * h := by
    calc
      ‖y - p‖ ≤ ‖y - x‖ + ‖x - p‖ := by
        simpa only [dist_eq_norm] using dist_triangle y x p
      _ ≤ ‖x - y‖ + 2 * h := by rw [norm_sub_rev y x]; gcongr
  have hs : 2 * ‖y - p‖ ^ 2 ≤ 3 * ‖x - y‖ ^ 2 + 24 * h ^ 2 := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2, sq_nonneg (‖x - y‖ - 4 * h)]
  rw [show 3 * h ^ 2 / 2 = (3 / 2) * h ^ 2 by ring,
    phase_rescale (by norm_num) (sq_pos_of_pos hh), heatKernel_apply,
    finrank_euclideanSpace_fin, mul_left_comm (Real.exp 2), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  field_simp
  linarith only [hs]

-- The exponents at times t and 3t sum to twice the exponent at 3t/2.
private theorem phase_gaussian_sq {t : ℝ} (ht : 0 < t) (z : Euc d) :
    (((3 : ℝ) / 2) ^ ((d : ℝ) / 2) * heatKernel (3 * t / 2) z) ^ 2 =
      (3 : ℝ) ^ ((d : ℝ) / 2) * heatKernel t z * heatKernel (3 * t) z := by
  rw [show 3 * t / 2 = (3 / 2) * t by ring, phase_rescale (by norm_num) ht,
    mul_right_comm ((3 : ℝ) ^ ((d : ℝ) / 2)), phase_rescale (by norm_num) ht,
    heatKernel_apply, finrank_euclideanSpace_fin, mul_pow, sq (Real.exp _),
    ← Real.exp_add, mul_mul_mul_comm, ← Real.exp_add, sq]
  congr 2
  field_simp
  ring

-- Cauchy–Schwarz for u² = v w, with w of mass at most one.
private theorem phase_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v w : α → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) (hw : Integrable w μ)
    (hwpos : ∀ y, 0 < w y) (hmass : (∫ y, w y ∂μ) ≤ 1)
    (heq : ∀ y, u y ^ 2 = v y * w y) :
    (∫ y, u y ∂μ) ^ 2 ≤ ∫ y, v y ∂μ := by
  let I := ∫ y, u y ∂μ
  have hpt (y : α) : 2 * I * u y ≤ v y + I ^ 2 * w y := by
    apply le_of_mul_le_mul_right _ (hwpos y)
    nlinarith only [sq_nonneg (u y - I * w y), heq y]
  have hi := integral_mono (hu.const_mul (2 * I)) (hv.add (hw.const_mul (I ^ 2))) hpt
  rw [integral_add' hv (hw.const_mul (I ^ 2)), integral_const_mul, integral_const_mul] at hi
  change 2 * I * I ≤ (∫ y, v y ∂μ) + I ^ 2 * (∫ y, w y ∂μ) at hi
  change I ^ 2 ≤ _
  linarith only [hi, mul_le_of_le_one_right (sq_nonneg I) hmass]

-- Centering lets either signed positive part account for half the absolute mass.
private theorem phase_centered {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f k w : α → ℝ} {c σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hk : ∀ y, 0 ≤ k y) (hw : ∀ y, 0 ≤ w y) (hle : ∀ y, k y ≤ c * w y)
    (hf : Integrable (fun y => w y * f y) μ)
    (hg : Integrable (fun y => w y * max (σ * f y) 0) μ)
    (hzero : (∫ y, w y * f y ∂μ) = 0) :
    |∫ y, k y * f y ∂μ| ≤ (2 * c) * ∫ y, w y * max (σ * f y) 0 ∂μ := by
  have habs (t : ℝ) : |t| = 2 * max (σ * t) 0 - σ * t := by
    have ha : |σ * t| = |t| := by rcases hσ with rfl | rfl <;> simp
    rw [← ha]
    rcases le_total 0 (σ * t) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  calc
    |∫ y, k y * f y ∂μ| ≤ ∫ y, c * |w y * f y| ∂μ := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (hf.abs.const_mul c) (Filter.Eventually.of_forall ?_)
      intro y
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hk y), abs_of_nonneg (hw y),
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hle y) (abs_nonneg _)
    _ = ∫ y, c * (2 * (w y * max (σ * f y) 0) - σ * (w y * f y)) ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      rw [abs_mul, abs_of_nonneg (hw y), habs]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_sub (hg.const_mul 2) (hf.const_mul σ),
        integral_const_mul, integral_const_mul, hzero]
      ring

private theorem phase_heat_integrable {t : ℝ} (ht : 0 < t) (p : Euc d) :
    Integrable (fun y => heatKernel t (y - p)) :=
  (integrable_heatKernel ht).comp_sub_right p

private theorem phase_heat_mul {U : Set (Euc d)} {t : ℝ} (ht : 0 < t) (p : Euc d)
    {g : Euc d → ℝ} (hg : Integrable g (volume.restrict U)) :
    Integrable (fun y => heatKernel t (y - p) * g y) (volume.restrict U) := by
  refine hg.bdd_mul (c := (4 * Real.pi * t) ^ (-(Module.finrank ℝ (Euc d) : ℝ) / 2))
    (phase_heat_integrable ht p).integrableOn.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (heatKernel_pos ht _)]
  exact heatKernel_le ht _

/-- One centered Gaussian condition bounds the local Dirichlet heat flow by the
Gaussian-weighted squared mass of either phase. -/
theorem phase_kernel_bound :
    ∀ d : ℕ, 2 ≤ d → ∃ K : ℝ, 0 < K ∧
      ∀ {U : Set (Euc d)}, HeatDomain.RegularData U →
      ∀ p : Euc d, ∀ {h : ℝ}, 0 < h → ∀ f : HeatDomain.L2On volume U,
      (∫ y in U, heatKernel (3 * h ^ 2 / 2) (y - p) * f y) = 0 →
      ∀ x ∈ U, ‖x - p‖ ≤ 2 * h → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
        |∫ y in U, HeatDomain.kernel U (h ^ 2) x y * f y| ^ 2 ≤
          K * ∫ y in U, heatKernel (h ^ 2) (y - p) * (max (σ * f y) 0) ^ 2 := by
  intro d _
  let b := (3 : ℝ) ^ ((d : ℝ) / 2)
  refine ⟨(2 * Real.exp 2) ^ 2 * b, by unfold b; positivity, ?_⟩
  intro U hU p h hh f hzero x _ hx σ hσ
  let : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hU.bounded.measure_lt_top.ne
  have ht := sq_pos_of_pos hh
  have hm : 0 < 3 * h ^ 2 / 2 := by positivity
  have hr : 0 < 3 * h ^ 2 := by positivity
  let a := ((3 : ℝ) / 2) ^ ((d : ℝ) / 2)
  let w (y : Euc d) := a * heatKernel (3 * h ^ 2 / 2) (y - p)
  let g (y : Euc d) := max (σ * f y) 0
  have hg : MemLp g 2 (volume.restrict U) := ((Lp.memLp f).const_mul σ).sup MemLp.zero
  have hw (u : Euc d → ℝ) (hu : Integrable u (volume.restrict U)) :
      Integrable (fun y => w y * u y) (volume.restrict U) := by
    simp only [w, mul_assoc]
    exact (phase_heat_mul hm p hu).const_mul a
  have hwf : (∫ y in U, w y * f y) = 0 := by
    simp only [w, mul_assoc, integral_const_mul, hzero, mul_zero]
  have hwg := hw g (hg.integrable (by norm_num))
  have hcenter := phase_centered (f := f) (k := HeatDomain.kernel U (h ^ 2) x)
    (w := w) (c := Real.exp 2) hσ (HeatDomain.kernel_nonneg _ _ _)
    (fun y => mul_nonneg (by unfold a; positivity) (heatKernel_pos hm _).le)
    (fun y => (HeatDomain.kernel_le_free U ht x y).trans (phase_shift hh hx y))
    (hw f ((Lp.memLp f).integrable (by norm_num))) hwg hwf
  have hmass : (∫ y in U, heatKernel (3 * h ^ 2) (y - p)) ≤ 1 := by
    refine (setIntegral_le_integral (phase_heat_integrable hr p)
      (Filter.Eventually.of_forall fun y => (heatKernel_pos hr _).le)).trans_eq ?_
    rw [integral_sub_right_eq_self, integral_heatKernel hr]
  have hsq : (∫ y in U, w y * g y) ^ 2 ≤
      b * ∫ y in U, heatKernel (h ^ 2) (y - p) * (g y) ^ 2 := by
    rw [← integral_const_mul]
    refine phase_integral_sq hwg ((phase_heat_mul ht p hg.integrable_sq).const_mul b)
      (phase_heat_integrable hr p).integrableOn (fun y => heatKernel_pos hr _) hmass ?_
    intro y
    dsimp only [w, a, b]
    rw [mul_pow, phase_gaussian_sq ht]
    ring
  calc
    _ ≤ ((2 * Real.exp 2) * ∫ y in U, w y * g y) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hcenter 2
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)

end PolyaHighDim
