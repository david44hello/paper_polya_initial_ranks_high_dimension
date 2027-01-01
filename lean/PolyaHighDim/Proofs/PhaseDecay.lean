-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public noncomputable section

namespace PolyaHighDim

open Set

/-- The scalar decay estimate of §9.2 for the product of two nondecreasing masses. -/
theorem phase_decay (M N m n : ℝ → ℝ) (h C : ℝ)
    (hh : 0 < h) (hh4 : h ≤ 1 / 4) (hC : 0 < C)
    (hM : ∀ s ∈ Ioc (0 : ℝ) 1, HasDerivAt M (m s) s)
    (hN : ∀ s ∈ Ioc (0 : ℝ) 1, HasDerivAt N (n s) s)
    (hm : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ m s)
    (hn : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ n s)
    (hM0 : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ M s)
    (hN0 : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ N s)
    (hODE : ∀ s ∈ Icc (h ^ 2) 1, 0 < M s → 0 < N s →
      4 - C * Real.sqrt (h / Real.sqrt (2 * s)) ≤ s * (m s / M s + n s / N s)) :
    M (h ^ 2) * N (h ^ 2) ≤ Real.exp (4 * C) * h ^ 8 * (M 1 * N 1) := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
  have hh1 : h ^ 2 ≤ 1 := by nlinarith
  have hsub : Icc (h ^ 2) 1 ⊆ Ioc (0 : ℝ) 1 :=
    fun _ hs ↦ ⟨hh2.trans_le hs.1, hs.2⟩
  have hlo : h ^ 2 ∈ Icc (h ^ 2) 1 := left_mem_Icc.mpr hh1
  have hhi : (1 : ℝ) ∈ Icc (h ^ 2) 1 := right_mem_Icc.mpr hh1
  have hR : 0 ≤ Real.exp (4 * C) * h ^ 8 * (M 1 * N 1) :=
    mul_nonneg (by positivity) (mul_nonneg (hM0 _ (hsub hhi)) (hN0 _ (hsub hhi)))
  obtain hMz | hMp := (hM0 _ (hsub hlo)).eq_or_lt
  · rw [← hMz, zero_mul]
    exact hR
  obtain hNz | hNp := (hN0 _ (hsub hlo)).eq_or_lt
  · rw [← hNz, mul_zero]
    exact hR

  -- Nondecreasing masses stay positive throughout the comparison interval.
  have mono (f f' : ℝ → ℝ) (hd : ∀ s ∈ Icc (h ^ 2) 1, HasDerivAt f (f' s) s)
      (hp : ∀ s ∈ Icc (h ^ 2) 1, 0 ≤ f' s) : MonotoneOn f (Icc (h ^ 2) 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc _ _)
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ hp s (interior_subset hs))
  have hMmono := mono M m (fun s hs ↦ hM s (hsub hs)) (fun s hs ↦ hm s (hsub hs))
  have hNmono := mono N n (fun s hs ↦ hN s (hsub hs)) (fun s hs ↦ hn s (hsub hs))
  have hMpos : ∀ s ∈ Icc (h ^ 2) 1, 0 < M s :=
    fun _ hs ↦ hMp.trans_le (hMmono hlo hs hs.1)
  have hNpos : ∀ s ∈ Icc (h ^ 2) 1, 0 < N s :=
    fun _ hs ↦ hNp.trans_le (hNmono hlo hs hs.1)

  -- This upper bound for the error factor equals one at the lower endpoint.
  let w (s : ℝ) := Real.sqrt (h / Real.sqrt s)
  have hw (s : ℝ) (hs : 0 < s) : HasDerivAt w (-w s / (4 * s)) s := by
    have hr := Real.sqrt_pos.mpr hs
    have hq := div_pos hh hr
    have hd : HasDerivAt (fun t ↦ h / Real.sqrt t) (-(h / Real.sqrt s) / (2 * s)) s := by
      convert (hasDerivAt_const s h).fun_div ((hasDerivAt_id' s).sqrt hs.ne') hr.ne' using 1
      rw [Real.sq_sqrt hs.le]
      ring
    convert hd.sqrt hq.ne' using 1
    dsimp [w]
    have hp := Real.sqrt_pos.mpr hq
    field_simp
    rw [Real.sq_sqrt hq.le]
    field_simp
    norm_num

  let F (s : ℝ) := Real.log (M s) + Real.log (N s) - 4 * Real.log s - 4 * C * w s
  let F' (s : ℝ) := m s / M s + n s / N s - 4 * s⁻¹ - 4 * C * (-w s / (4 * s))
  have hF : MonotoneOn F (Icc (h ^ 2) 1) := by
    apply mono F F'
    · intro s hs
      have hs0 := (hsub hs).1
      have dM := (hM s (hsub hs)).log (hMpos s hs).ne'
      have dN := (hN s (hsub hs)).log (hNpos s hs).ne'
      exact ((dM.add dN).sub ((Real.hasDerivAt_log hs0.ne').const_mul 4)).sub
        ((hw s hs0).const_mul (4 * C))
    · intro s hs
      have hs0 := (hsub hs).1
      have hwle : Real.sqrt (h / Real.sqrt (2 * s)) ≤ w s :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hh.le (Real.sqrt_pos.mpr hs0)
          (Real.sqrt_le_sqrt (by linarith)))
      have hbound : 4 - C * w s ≤ s * (m s / M s + n s / N s) :=
        (sub_le_sub_left (mul_le_mul_of_nonneg_left hwle hC.le) 4).trans
          (hODE s hs (hMpos s hs) (hNpos s hs))
      apply (mul_nonneg_iff_of_pos_left hs0).mp
      calc
        0 ≤ s * (m s / M s + n s / N s) - (4 - C * w s) := sub_nonneg.mpr hbound
        _ = s * F' s := by
          dsimp [F']
          field_simp
          ring

  have hcomp := hF hlo hhi hh1
  have hwlo : w (h ^ 2) = 1 := by
    simp only [w, Real.sqrt_sq hh.le, div_self hh.ne', Real.sqrt_one]
  dsimp only [F] at hcomp
  rw [hwlo, Real.log_one, Real.log_pow] at hcomp
  have hM1 := hMpos 1 hhi
  have hN1 := hNpos 1 hhi
  apply (Real.log_le_log_iff (mul_pos hMp hNp) (by positivity)).mp
  rw [Real.log_mul hMp.ne' hNp.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow,
    Real.log_mul hM1.ne' hN1.ne']
  push_cast at hcomp ⊢
  have hw1 : 0 ≤ w 1 := Real.sqrt_nonneg _
  linarith only [hcomp, mul_nonneg hC.le hw1]

end PolyaHighDim
