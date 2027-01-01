-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff

namespace PolyaHighDim

variable {d : ℕ}

/-- Translate a Gaussian test function towards the negative first coordinate,
weighted by the square root of the ratio of the translated and original densities. -/
def shift (hd : 2 ≤ d) (b : ℝ) (f : Euc d → ℝ) (x : Euc d) : ℝ :=
  f (x + b • EuclideanSpace.single ⟨0, Nat.le_of_succ_le hd⟩ 1) *
    Real.exp ((-b / 2) * x ⟨0, Nat.le_of_succ_le hd⟩ - b ^ 2 / 4)

theorem shift_zero (hd : 2 ≤ d) (b : ℝ) (f : Euc d → ℝ) (x : Euc d)
    (hx : f (x + b • EuclideanSpace.single ⟨0, Nat.le_of_succ_le hd⟩ 1) = 0) :
    shift hd b f x = 0 := by
  rw [shift, hx, zero_mul]

private theorem shift_density (i : Fin d) (b : ℝ) (x : Euc d) :
    Real.exp ((-b / 2) * x i - b ^ 2 / 4) ^ 2 * gaussDensity x =
      gaussDensity (x + b • EuclideanSpace.single i 1) := by
  have hn : ‖x + b • EuclideanSpace.single i 1‖ ^ 2 = ‖x‖ ^ 2 + 2 * (b * x i) + b ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, EuclideanSpace.inner_single_right, norm_smul]
    simp [EuclideanSpace.single, Real.norm_eq_abs]
  unfold gaussDensity
  rw [hn, sq (Real.exp _), ← Real.exp_add, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

private theorem smooth_shift (hd : 2 ≤ d) (b : ℝ) {f : Euc d → ℝ}
    (hf : IsSmoothGaussTest f) : IsSmoothGaussTest (shift hd b f) := by
  let i : Fin d := ⟨0, Nat.le_of_succ_le hd⟩
  let v : Euc d := b • EuclideanSpace.single i 1
  have hw : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun x : Euc d => Real.exp ((-b / 2) * x i - b ^ 2 / 4)) :=
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).sub contDiff_const).exp
  refine ⟨(hf.1.comp (contDiff_id.add (contDiff_const (c := v)))).mul hw, ?_, ?_⟩
  · exact (hf.2.1.comp_homeomorph (Homeomorph.addRight v)).mul_right
  · intro x
    exact mul_nonneg (hf.2.2 _) (Real.exp_pos _).le

private theorem shift_pd (i j : Fin d) (b : ℝ) {f : Euc d → ℝ} (hf : IsSmoothGaussTest f)
    (x : Euc d) :
    let v := b • EuclideanSpace.single i (1 : ℝ)
    let w := fun z : Euc d => Real.exp ((-b / 2) * z i - b ^ 2 / 4)
    pd j (fun z => f (z + v) * w z) x =
      (pd j f (x + v) - b / 2 * (if i = j then f (x + v) else 0)) * w x := by
  intro v w
  have h₁ : HasFDerivAt (fun z => f (z + v)) (fderiv ℝ f (x + v)) x :=
    (hasFDerivAt_comp_add_right v).2 ((hf.1.differentiable (by simp)) _).hasFDerivAt
  have h₂ : HasFDerivAt w (w x • (-b / 2) • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := x)).const_mul
      (-b / 2)).sub_const (b ^ 2 / 4)).exp
  change fderiv ℝ ((fun z => f (z + v)) * w) x (EuclideanSpace.single j 1) = _
  rw [(h₁.mul h₂).fderiv]
  by_cases hij : i = j <;> simp [pd, EuclideanSpace.single, hij] <;> ring

private theorem shift_sq_le {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (a c : ℝ) :
    (a - b / 2 * c) ^ 2 ≤ (1 + b) * a ^ 2 + b * c ^ 2 := by
  have h : 0 ≤ b * (3 - b) * c ^ 2 :=
    mul_nonneg (mul_nonneg hb.le (by linarith)) (sq_nonneg _)
  nlinarith only [h, mul_nonneg hb.le (sq_nonneg (a + c / 2))]

private theorem shift_gradSq (hd : 2 ≤ d) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1)
    {f : Euc d → ℝ} (hf : IsSmoothGaussTest f) (x : Euc d) :
    let y := x + b • EuclideanSpace.single ⟨0, Nat.le_of_succ_le hd⟩ 1
    gradSq (shift hd b f) x * gaussDensity x ≤
      (1 + b) * (gradSq f y * gaussDensity y) + b * (f y ^ 2 * gaussDensity y) := by
  intro y
  let i : Fin d := ⟨0, Nat.le_of_succ_le hd⟩
  have hρ : 0 ≤ gaussDensity y := by unfold gaussDensity; positivity
  calc
    _ ≤ ∑ j : Fin d, ((1 + b) * pd j f y ^ 2 +
        b * (if i = j then f y else 0) ^ 2) * gaussDensity y := by
      rw [gradSq, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      unfold shift
      rw [shift_pd i j b hf x, mul_pow, mul_assoc, shift_density]
      exact mul_le_mul_of_nonneg_right (shift_sq_le hb hb' _ _) hρ
    _ = _ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      simp [ite_pow, gradSq]
      ring

private theorem integrable_sq_density {f : Euc d → ℝ} (hc : Continuous f)
    (hs : HasCompactSupport f) : Integrable (fun x => f x ^ 2 * gaussDensity x) := by
  have hρ : Continuous (gaussDensity (n := d)) := by unfold gaussDensity; fun_prop
  refine ((hc.pow 2).mul hρ).integrable_of_hasCompactSupport ?_
  have hsq : HasCompactSupport (fun x => f x ^ 2) := by
    simp only [sq]
    exact hs.mul_right
  exact hsq.mul_right

private theorem integrable_gradSq_density {f : Euc d → ℝ} (hf : IsSmoothGaussTest f) :
    Integrable (fun x => gradSq f x * gaussDensity x) := by
  simp only [gradSq, Finset.sum_mul]
  refine integrable_finsetSum _ fun j _ => integrable_sq_density ?_ ?_
  · exact (hf.1.continuous_fderiv (by simp)).clm_apply continuous_const
  · exact hf.2.1.fderiv_apply ℝ (EuclideanSpace.single j 1)

/-- Weighted translation preserves Gaussian mass and increases the energy by at
most the shift length times the sum of the original energy and mass. -/
theorem gauss_shift (hd : 2 ≤ d) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1)
    (f : Euc d → ℝ) (hf : IsSmoothGaussTest f) :
    IsSmoothGaussTest (shift hd b f) ∧ gaussMass (shift hd b f) = gaussMass f ∧
      gaussEnergy (shift hd b f) ≤ (1 + b) * gaussEnergy f + b * gaussMass f := by
  let i : Fin d := ⟨0, Nat.le_of_succ_le hd⟩
  let v : Euc d := b • EuclideanSpace.single i 1
  have hs := smooth_shift hd b hf
  refine ⟨hs, ?_, ?_⟩
  · unfold gaussMass shift
    simp_rw [mul_pow, mul_assoc, shift_density]
    exact integral_add_right_eq_self (fun x => f x ^ 2 * gaussDensity x) v
  · let g : Euc d → ℝ := fun y =>
      (1 + b) * (gradSq f y * gaussDensity y) + b * (f y ^ 2 * gaussDensity y)
    have hE := (integrable_gradSq_density hf).const_mul (1 + b)
    have hM := (integrable_sq_density hf.1.continuous hf.2.1).const_mul b
    calc
      _ ≤ ∫ x, g (x + v) := by
        refine integral_mono (integrable_gradSq_density hs) ?_ (shift_gradSq hd hb hb' hf)
        exact (measurePreserving_add_right volume v).integrable_comp_of_integrable (hE.add hM)
      _ = ∫ y, g y := integral_add_right_eq_self g v
      _ = _ := by
        unfold g gaussEnergy gaussMass
        rw [integral_add hE hM, integral_const_mul, integral_const_mul]

end PolyaHighDim
