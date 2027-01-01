-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Dirichlet energy under Gaussian conjugation -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff

namespace PolyaHighDim

variable {d : ℕ}

theorem gaussDensity_pos (x : Euc d) : 0 < gaussDensity x := by
  unfold gaussDensity
  positivity

theorem contDiff_gaussDensity :
    ContDiff ℝ (∞ : WithTop ℕ∞) (gaussDensity (n := d)) := by
  exact contDiff_const.mul (((contDiff_norm_sq ℝ).neg.div_const 2).exp)

theorem contDiff_sqrt_gaussDensity :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun x : Euc d => Real.sqrt (gaussDensity x)) :=
  contDiff_gaussDensity.sqrt fun x => (gaussDensity_pos x).ne'

private theorem pd_gaussDensity (i : Fin d) (x : Euc d) :
    pd i gaussDensity x = -x i * gaussDensity x := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.fun_neg.const_mul (2 : ℝ)⁻¹).exp
  unfold pd gaussDensity
  simp only [div_eq_inv_mul]
  rw [(h.const_mul _).fderiv]
  simp [EuclideanSpace.inner_single_right]
  ring

private theorem pd_sqrt_gaussDensity (i : Fin d) (x : Euc d) :
    pd i (fun y => Real.sqrt (gaussDensity y)) x = -x i / 2 * Real.sqrt (gaussDensity x) := by
  have h := contDiff_gaussDensity.differentiable (by simp) x
  have hp := gaussDensity_pos x
  unfold pd
  rw [(h.hasFDerivAt.sqrt hp.ne').fderiv]
  change 1 / (2 * Real.sqrt (gaussDensity x)) * pd i gaussDensity x = _
  rw [pd_gaussDensity]
  have hs := Real.sqrt_pos.mpr hp
  field_simp
  rw [Real.sq_sqrt hp.le]
  ring

private theorem conjugate_pd_sq_le (i : Fin d) (g : Euc d → ℝ) (hg : IsSmoothGaussTest g)
    (x : Euc d) :
    let f := fun y => g y * Real.sqrt (gaussDensity y)
    (pd i f x) ^ 2 + x i * pd i (fun y => f y ^ 2) x / 2 ≤
      (pd i g x) ^ 2 * gaussDensity x := by
  intro f
  have hg' := hg.1.differentiable (by simp) x
  have hs := contDiff_sqrt_gaussDensity.differentiable (by simp) x
  have hf : DifferentiableAt ℝ f x := hg'.mul hs
  have hprod : pd i f x + x i * f x / 2 = pd i g x * Real.sqrt (gaussDensity x) := by
    unfold f pd
    rw [fderiv_fun_mul hg' hs]
    change g x * pd i (fun y => Real.sqrt (gaussDensity y)) x +
        Real.sqrt (gaussDensity x) * pd i g x + _ = pd i g x * Real.sqrt (gaussDensity x)
    rw [pd_sqrt_gaussDensity]
    ring
  have hsq : pd i (fun y => f y ^ 2) x = 2 * f x * pd i f x := by
    unfold pd
    rw [fderiv_fun_pow 2 hf]
    change (2 • f x ^ (2 - 1)) * _ = _
    simp [two_smul, two_mul]
  calc
    _ ≤ (pd i f x + x i * f x / 2) ^ 2 := by
      rw [hsq]
      linarith only [sq_nonneg (x i * f x / 2)]
    _ = _ := by rw [hprod, mul_pow, Real.sq_sqrt (gaussDensity_pos x).le]

private theorem conjugate_pd_regular (i : Fin d) {u : Euc d → ℝ}
    (hu : ContDiff ℝ (∞ : WithTop ℕ∞) u) (huc : HasCompactSupport u) :
    Continuous (pd i u) ∧ HasCompactSupport (pd i u) :=
  ⟨(hu.continuous_fderiv (by simp)).clm_apply continuous_const,
    huc.fderiv_apply ℝ (EuclideanSpace.single i 1)⟩

/-- Integration by parts against the coordinate function, to be applied with
`u = f² = g² * gaussDensity`. -/
private theorem conjugate_ibp (i : Fin d) {u : Euc d → ℝ}
    (hu : ContDiff ℝ (∞ : WithTop ℕ∞) u) (huc : HasCompactSupport u) :
    Integrable (fun x : Euc d => x i * pd i u x) ∧
      (∫ x : Euc d, x i * pd i u x) = -(∫ x, u x) := by
  let p : Euc d →L[ℝ] ℝ := EuclideanSpace.proj i
  have hp (x : Euc d) : pd i p x = 1 := by
    unfold pd
    rw [p.hasFDerivAt.fderiv]
    change (EuclideanSpace.single i (1 : ℝ)) i = 1
    simp
  obtain ⟨hdu, hduc⟩ := conjugate_pd_regular i hu huc
  have h₁ : Integrable (fun x => pd i p x * u x) := by
    simp only [hp, one_mul]
    exact hu.continuous.integrable_of_hasCompactSupport huc
  have h₂ : Integrable (fun x => p x * pd i u x) :=
    (p.continuous.mul hdu).integrable_of_hasCompactSupport hduc.mul_left
  have h₃ : Integrable (fun x => p x * u x) :=
    (p.continuous.mul hu.continuous).integrable_of_hasCompactSupport huc.mul_left
  refine ⟨h₂, ?_⟩
  calc
    _ = -(∫ x, pd i p x * u x) :=
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (f := p) (g := u) (v := EuclideanSpace.single i 1) h₁ h₂ h₃
        (fun _ _ => p.differentiableAt) (fun x _ => hu.differentiable (by simp) x)
    _ = _ := by simp only [hp, one_mul]

private theorem conjugate_sq_support {u : Euc d → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (fun x => u x ^ 2) :=
  hu.comp_left (g := fun a : ℝ => a ^ 2) (by simp)

/-- Multiplication by the square root of the Gaussian density converts a Gaussian
test into a smooth compactly supported function, at an energy cost of at most
`d / 2` times its Gaussian mass. -/
theorem conjugate_energy (g : Euc d → ℝ) (hg : IsSmoothGaussTest g) :
    let f := fun x => g x * Real.sqrt (gaussDensity x)
    ContDiff ℝ (∞ : WithTop ℕ∞) f ∧ HasCompactSupport f ∧
      energy f ≤ gaussEnergy g + ((d : ℝ) / 2) * gaussMass g := by
  intro f
  have hf : ContDiff ℝ (∞ : WithTop ℕ∞) f := hg.1.mul contDiff_sqrt_gaussDensity
  have hfc : HasCompactSupport f :=
    hg.2.1.mul_right (f' := fun x => Real.sqrt (gaussDensity x))
  refine ⟨hf, hfc, ?_⟩
  have hmass : (∫ x, f x ^ 2) = gaussMass g := by
    unfold gaussMass
    congr 1
    funext x
    exact (mul_pow _ _ 2).trans (by rw [Real.sq_sqrt (gaussDensity_pos x).le])
  have h₁ (i : Fin d) : Integrable (fun x => (pd i f x) ^ 2) := by
    obtain ⟨h, hc⟩ := conjugate_pd_regular i hf hfc
    exact (h.fun_pow 2).integrable_of_hasCompactSupport (conjugate_sq_support hc)
  have h₂ (i : Fin d) : Integrable (fun x => (pd i g x) ^ 2 * gaussDensity x) := by
    obtain ⟨h, hc⟩ := conjugate_pd_regular i hg.1 hg.2.1
    exact ((h.fun_pow 2).mul contDiff_gaussDensity.continuous).integrable_of_hasCompactSupport
      (conjugate_sq_support hc).mul_right
  have hle (i : Fin d) : (∫ x, (pd i f x) ^ 2) ≤
      (∫ x, (pd i g x) ^ 2 * gaussDensity x) + gaussMass g / 2 := by
    obtain ⟨hi, hibp⟩ := conjugate_ibp i (hf.pow 2) (conjugate_sq_support hfc)
    rw [← sub_le_iff_le_add]
    calc
      _ = ∫ x : Euc d, (pd i f x) ^ 2 + x i * pd i (fun y => f y ^ 2) x / 2 := by
        rw [integral_add (h₁ i) (hi.div_const 2), integral_div, hibp, hmass, neg_div,
          sub_eq_add_neg]
      _ ≤ _ := integral_mono ((h₁ i).fun_add (hi.div_const 2)) (h₂ i) (conjugate_pd_sq_le i g hg)
  unfold energy gaussEnergy gradSq
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => h₁ i), integral_finsetSum _ (fun i _ => h₂ i)]
  refine (Finset.sum_le_sum (fun i _ => hle i)).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end PolyaHighDim
