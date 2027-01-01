-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.LTSlicing
public import PolyaHighDim.Proofs.LTVariational
public import PolyaHighDim.Proofs.LTWeighted
public import PolyaHighDim.Proofs.LTIterate

/-! Obtain the two sectional estimates needed for the rank bounds.
The order-3/2 estimate is applied to each domain in a second slicing.
This avoids forming an operator-valued negative part on the entire line. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Classical
namespace PolyaHighDim

namespace LT

variable {d p k : ℕ} {q L T : ℝ}

theorem slice_order_one (hBLY : BerezinLiYau) (hLT : FiniteLT k 1 q L)
    (hL : 0 < L) (hq : 1 ≤ q) (hT : 0 < T) (hpk : p + k = d)
    (hp : 1 ≤ p) (O : OrthGroup d) {U : Set (Euc d)} (hU : IsBoundedPosOpen U) :
    rieszMean 1 U T ≤ L * ∫ y, rieszMean q (affineSlice hpk O U y) T := by
  apply lt_variational (by omega) hU
  intro n u hu ho
  have hw : ∀ (_i : Fin n) (t : ℝ), 1 * t - 0 ≤ max t 0 ^ (1:ℝ) := by
    intro i t
    simp
  simpa only [one_mul, sub_zero] using
    sliced_trials hBLY hLT hL hq hT hpk hp O hU u hu ho
      (fun _ => 1) (fun _ => 0) (fun _ => zero_le_one) hw

private theorem dual_three_halves {w : ℝ} (hw : 0 ≤ w) (t : ℝ) :
    w * t - 4/27 * w^3 ≤ (max t 0) ^ (3/2:ℝ) := by
  let x := max t 0
  have hx : 0 ≤ x := le_max_right _ _
  calc
    _ ≤ w * x - 4/27 * w^3 := by gcongr; exact le_max_left _ _
    _ ≤ Real.sqrt x * x := by
      have h : 0 ≤ (2*w - 3*Real.sqrt x)^2 * (w + 3*Real.sqrt x) := by positivity
      have h' := Real.sq_sqrt hx
      nlinarith only [h, congrArg (fun y => y * w) h', congrArg (fun y => y * Real.sqrt x) h']
    _ = x ^ (3/2:ℝ) := by
      rw [show (3/2:ℝ) = 1/2+1 by norm_num,
        Real.rpow_add_one' hx (by norm_num), Real.sqrt_eq_rpow]

theorem slice_three_halves (hBLY : BerezinLiYau) (hLT : FiniteLT k (3/2) q L)
    (hL : 0 < L) (hq : 1 ≤ q) (hT : 0 < T) (hpk : p + k = d)
    (hp : 1 ≤ p) (O : OrthGroup d) {U : Set (Euc d)} (hU : IsBoundedPosOpen U) :
    rieszMean (3/2) U T ≤ L * ∫ y, rieszMean q (affineSlice hpk O U y) T := by
  apply lt_weighted_variational (by omega) hU
  intro n u hu ho w hw
  exact sliced_trials hBLY hLT hL hq hT hpk hp O hU u hu ho w (fun i => 4/27 * w i ^ 3)
    hw (fun i => dual_three_halves (hw i))

private theorem const_pos {γ : ℝ} (hγ : 0 ≤ γ) (m : ℕ) : 0 < weylConst γ m := by
  unfold weylConst
  exact div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity)))

theorem peteranderl_sections (hBLY : BerezinLiYau) (hPet : Peteranderl) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → SectionalEstimate k 1 := by
  obtain ⟨k₀,hk⟩ := hPet
  refine ⟨k₀,fun k h d p hpk hp O U hU T hT => ?_⟩
  rw [one_mul]
  exact slice_order_one hBLY (hk k h) (const_pos zero_le_one _)
    (le_add_of_nonneg_right (by positivity)) hT hpk hp O hU

theorem line_sections (hBLY : BerezinLiYau) (hRS : ReadSchulz) (hLW : LaptevWeidl) :
    SectionalEstimate 2 (2 / Real.sqrt 3) := by
  intro d p hpk hp O U hU T hT
  have hC : 0 < 4 / (3 * Real.sqrt 3 * Real.pi) := by positivity
  have hD := const_pos (by norm_num : (0:ℝ) ≤ 3/2) 1
  have he : 4 / (3 * Real.sqrt 3 * Real.pi) * weylConst (3/2) 1 =
      (2 / Real.sqrt 3) * weylConst 1 2 := by
    have he' : 4 / (3 * Real.sqrt 3 * Real.pi) = (2 / Real.sqrt 3) * weylConst 1 1 := by
      rw [weylConst_one_one]
      field_simp; ring
    rw [he', mul_assoc, weylConst_lift_one]
  have hh := lt_iterate hC hD hT hBLY integrable_affineSlice_rieszMean
    (fun h hp O _ hU => slice_order_one hBLY hRS hC (by norm_num) hT h hp O hU)
    (fun h hp O _ hU => slice_three_halves hBLY hLW hD (by norm_num) hT h hp O hU)
    hpk hp O hU
  rw [he] at hh
  rw [show (1:ℝ) + ((2:ℕ):ℝ)/2 = 2 by norm_num]
  exact hh

end LT
end PolyaHighDim
