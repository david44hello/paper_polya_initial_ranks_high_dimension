-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff

namespace PolyaHighDim
namespace GaussCutoff

variable {d : ℕ}

/- A fixed profile. At either endpoint the derivative vanishes by extremality. -/
private theorem profile :
    ∃ (φ : ℝ → ℝ) (M : ℝ), 0 < M ∧ ContDiff ℝ ∞ φ ∧
      (∀ t, φ t ∈ Icc (0 : ℝ) 1) ∧ (∀ t ≤ 0, φ t = 1) ∧
      (∀ t ≥ 1, φ t = 0) ∧ (∀ t ≤ 0, deriv φ t = 0) ∧
      ∀ t, |deriv φ t| ≤ M := by
  let φ : ℝ → ℝ := fun t => 1 - Real.smoothTransition t
  have hs : ContDiff ℝ ∞ φ := contDiff_const.sub Real.smoothTransition.contDiff
  have hr (t : ℝ) : φ t ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Real.smoothTransition.le_one t),
      sub_le_self _ (Real.smoothTransition.nonneg t)⟩
  have hl (t : ℝ) (ht : t ≤ 0) : φ t = 1 := by
    simp [φ, Real.smoothTransition.zero_of_nonpos ht]
  have hu (t : ℝ) (ht : 1 ≤ t) : φ t = 0 := by
    simp [φ, Real.smoothTransition.one_of_one_le ht]
  have hdl (t : ℝ) (ht : t ≤ 0) : deriv φ t = 0 := by
    have hmax : IsLocalMax φ t :=
      Eventually.of_forall fun y => (hr y).2.trans_eq (hl t ht).symm
    exact hmax.deriv_eq_zero
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hs.continuous_deriv (by simp)).continuousOn
  have hp : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨φ, max M 1, hp, hs, hr, hl, hu, hdl, fun t => ?_⟩
  rcases le_total t 0 with ht | ht
  · rw [hdl t ht, abs_zero]
    exact hp.le
  rcases le_total t 1 with ht' | ht'
  · rw [← Real.norm_eq_abs]
    exact (hM t ⟨ht, ht'⟩).trans (le_max_left _ _)
  · have hmin : IsLocalMin φ t :=
      Eventually.of_forall fun y => (hu t ht').trans_le (hr y).1
    rw [hmin.deriv_eq_zero, abs_zero]
    exact hp.le

private theorem profile_gradSq (i : Fin d) (b : ℝ) {φ : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ φ) (x : Euc d) :
    gradSq (fun y : Euc d => φ (b⁻¹ * y i)) x = (deriv φ (b⁻¹ * x i) * b⁻¹) ^ 2 := by
  let L : Euc d →L[ℝ] ℝ := b⁻¹ • EuclideanSpace.proj i
  have hD : fderiv ℝ (φ ∘ L) x = deriv φ (L x) • L :=
    (((hs.differentiable (by simp)) (L x)).hasDerivAt.comp_hasFDerivAt x
      L.hasFDerivAt).fderiv
  change (∑ j : Fin d, (fderiv ℝ (φ ∘ L) x (EuclideanSpace.single j 1)) ^ 2) = _
  rw [hD, Finset.sum_eq_single i]
  · simp [L, EuclideanSpace.single]
  · intro j _ hj
    simp [L, EuclideanSpace.single, hj]
  · simp

private theorem young {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (s t : ℝ) :
    (s + t) ^ 2 ≤ (1 + b) * s ^ 2 + 2 / b * t ^ 2 := by
  field_simp
  nlinarith only [sq_nonneg (b * s - t), mul_nonneg (sub_nonneg.mpr hb1) (sq_nonneg t)]

private theorem gradSq_mul_le {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    {χ g : Euc d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hg : ContDiff ℝ ∞ g)
    (x : Euc d) (hr : χ x ∈ Icc (0 : ℝ) 1) :
    gradSq (χ * g) x ≤ (1 + b) * gradSq g x + 2 / b * g x ^ 2 * gradSq χ x := by
  have hsq : χ x ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hr.1 hr.2 2
  unfold gradSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hp : pd i (χ * g) x = χ x * pd i g x + g x * pd i χ x := by
    unfold pd
    rw [fderiv_mul (hχ.differentiable (by simp) x) (hg.differentiable (by simp) x)]
    rfl
  rw [hp]
  refine (young hb hb1 _ _).trans (add_le_add ?_ ?_)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hsq
  · rw [mul_pow, mul_assoc (2 / b)]

private theorem density_cont : Continuous (gaussDensity (n := d)) := by
  unfold gaussDensity
  fun_prop

private theorem density_nonneg (x : Euc d) : 0 ≤ gaussDensity x := by
  unfold gaussDensity
  positivity

private theorem mass_integrable {g : Euc d → ℝ} (hg : IsSmoothGaussTest g) :
    Integrable (fun x => g x ^ 2 * gaussDensity x) := by
  apply ((hg.1.continuous.pow 2).mul density_cont).integrable_of_hasCompactSupport
  refine hg.2.1.mono fun x hx he => hx ?_
  simp [he]

private theorem energy_integrable {g : Euc d → ℝ} (hg : IsSmoothGaussTest g) :
    Integrable (fun x => gradSq g x * gaussDensity x) := by
  have hc : Continuous (gradSq g) := by
    unfold gradSq
    refine continuous_finsetSum _ fun i _ => Continuous.pow ?_ 2
    exact (hg.1.continuous_fderiv (by simp)).clm_apply continuous_const
  apply (hc.mul density_cont).integrable_of_hasCompactSupport
  refine hg.2.1.mono' fun x hx => by_contra fun he => hx ?_
  simp [gradSq, pd, fderiv_of_notMem_tsupport ℝ he]

private theorem mass_bounds {s : Set (Euc d)} (hs : MeasurableSet s)
    {χ g : Euc d → ℝ} (hg : IsSmoothGaussTest g) (hprod : IsSmoothGaussTest (χ * g))
    (hr : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hl : ∀ x ∉ s, χ x = 1) :
    gaussMass g - (∫ x in s, g x ^ 2 * gaussDensity x) ≤ gaussMass (χ * g) ∧
      gaussMass (χ * g) ≤ gaussMass g := by
  have hi := mass_integrable hg
  have hp := mass_integrable hprod
  unfold gaussMass
  rw [← integral_indicator hs, ← integral_sub hi (hi.indicator hs)]
  constructor
  · refine integral_mono (hi.sub (hi.indicator hs)) hp fun x => ?_
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, sub_self]
      exact mul_nonneg (sq_nonneg _) (density_nonneg x)
    · rw [indicator_of_notMem hx, sub_zero, Pi.mul_apply, hl x hx, one_mul]
  · refine integral_mono hp hi fun x => ?_
    rw [Pi.mul_apply, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (density_nonneg x)
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      simpa using pow_le_pow_left₀ (hr x).1 (hr x).2 2)

private theorem energy_bound {s : Set (Euc d)} (hs : MeasurableSet s)
    {b M : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {χ g : Euc d → ℝ}
    (hg : IsSmoothGaussTest g) (hprod : IsSmoothGaussTest (χ * g))
    (hχ : ContDiff ℝ ∞ χ) (hr : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hD : ∀ x, gradSq χ x ≤ (M / b) ^ 2) (hflat : ∀ x ∉ s, gradSq χ x = 0) :
    gaussEnergy (χ * g) ≤ (1 + b) * gaussEnergy g +
      2 * M ^ 2 / b ^ 3 * (∫ x in s, g x ^ 2 * gaussDensity x) := by
  have he := (energy_integrable hg).const_mul (1 + b)
  have ht := ((mass_integrable hg).indicator hs).const_mul (2 * M ^ 2 / b ^ 3)
  unfold gaussEnergy
  rw [← integral_indicator hs, ← integral_const_mul, ← integral_const_mul, ← integral_add he ht]
  refine integral_mono (energy_integrable hprod) (he.add ht) fun x => ?_
  have hρ := density_nonneg x
  calc
    _ ≤ ((1 + b) * gradSq g x + 2 / b * g x ^ 2 * gradSq χ x) * gaussDensity x :=
      mul_le_mul_of_nonneg_right (gradSq_mul_le hb hb1 hχ hg.1 x (hr x)) hρ
    _ = (1 + b) * (gradSq g x * gaussDensity x) +
        2 / b * g x ^ 2 * gradSq χ x * gaussDensity x := by rw [add_mul, mul_assoc (1 + b)]
    _ ≤ _ := by
      apply add_le_add_right
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx]
        calc
          _ ≤ 2 / b * g x ^ 2 * (M / b) ^ 2 * gaussDensity x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hD x) (by positivity)) hρ
          _ = _ := by ring
      · rw [indicator_of_notMem hx, hflat x hx, mul_zero, zero_mul, mul_zero]

end GaussCutoff

open GaussCutoff in
/-- A smooth first-coordinate cutoff. Only the Gaussian mass in the positive
half-space enters the error in the Dirichlet energy. -/
theorem gauss_cutoff (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 0 < b → b ≤ 1 → ∃ χ : Euc d → ℝ,
      (∀ x, b ≤ x ⟨0, Nat.le_of_succ_le hd⟩ → χ x = 0) ∧
      ∀ g : Euc d → ℝ, IsSmoothGaussTest g →
        let tail := ∫ x in {x : Euc d | 0 < x ⟨0, Nat.le_of_succ_le hd⟩},
          g x ^ 2 * gaussDensity x
        IsSmoothGaussTest (χ * g) ∧ gaussMass g - tail ≤ gaussMass (χ * g) ∧
          gaussMass (χ * g) ≤ gaussMass g ∧
          gaussEnergy (χ * g) ≤ (1 + b) * gaussEnergy g + C / b ^ 3 * tail := by
  let i : Fin d := ⟨0, Nat.le_of_succ_le hd⟩
  let s := {x : Euc d | 0 < x i}
  have hs : MeasurableSet s :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).measurableSet
  obtain ⟨φ, M, hM, hφ, hr, hl, hu, hdl, hdφ⟩ := profile
  refine ⟨2 * M ^ 2, by positivity, fun b hb hb1 => ?_⟩
  let χ : Euc d → ℝ := fun x => φ (b⁻¹ * x i)
  have hχ : ContDiff ℝ ∞ χ :=
    hφ.comp (b⁻¹ • (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ)).contDiff
  have hrχ (x : Euc d) : χ x ∈ Icc (0 : ℝ) 1 := hr _
  have hleft (x : Euc d) (hx : x ∉ s) : b⁻¹ * x i ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hx)
  have hD (x : Euc d) : gradSq χ x ≤ (M / b) ^ 2 := by
    unfold χ
    rw [profile_gradSq i b hφ, div_eq_mul_inv, mul_pow, mul_pow]
    have h := abs_le.mp (hdφ (b⁻¹ * x i))
    exact mul_le_mul_of_nonneg_right (sq_le_sq' h.1 h.2) (sq_nonneg _)
  have hflat (x : Euc d) (hx : x ∉ s) : gradSq χ x = 0 := by
    unfold χ
    rw [profile_gradSq i b hφ, hdl _ (hleft x hx), zero_mul, zero_pow (by decide)]
  refine ⟨χ, fun x hx => hu _ ((one_le_inv_mul₀ hb).mpr hx), fun g hg => ?_⟩
  have hprod : IsSmoothGaussTest (χ * g) :=
    ⟨hχ.mul hg.1, hg.2.1.mul_left, fun x => mul_nonneg (hrχ x).1 (hg.2.2 x)⟩
  have hm := mass_bounds hs hg hprod hrχ (fun x hx => hl _ (hleft x hx))
  exact ⟨hprod, hm.1, hm.2, energy_bound hs hb hb1 hg hprod hχ hrχ hD hflat⟩

end PolyaHighDim
