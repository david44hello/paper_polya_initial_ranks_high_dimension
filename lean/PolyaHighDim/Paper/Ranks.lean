-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Paper.BridgeResults
public import PolyaHighDim.Proofs.LTConsequences

/-! Version 3. Each numerical conclusion uses the drift-free bridge law of
Darling and the corresponding outside inequalities. The three conclusions
in Section 1 have no assumptions about domains other than the printed ones. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Classical
namespace PolyaHighDim

namespace V3
/-- **Theorem 1.1 (`th:ranks`, main `1.825` bound):** -/
theorem theorem_1_1
    (hPet : LT.Peteranderl)
    (hBLY : BerezinLiYau) (hHH : HarrellHermiThm21) (hBLL : BrascampLiebLuttingerThm34)
    (hNemes : NemesThm12) (hD : Darling1983) :
    ∃ d0 : ℕ, 2 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ (U : Set (Euc d)), IsFiniteVolOpen U →
        ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (1.825 * Real.sqrt (d : ℝ)) ^ d →
          polyaWeylEnergy d (vol U) n < dirichletEig U n := by
  obtain ⟨hBB⟩ := bridge_of_darling hD
  obtain ⟨_hHle, hCHlt, hblt⟩ := airy_bound_1825 hNemes
  obtain ⟨k0, hk0⟩ := LT.peteranderl_sections hBLY hPet
  have h1825 : (1.825 : ℝ) = 1825 / 1000 := by norm_num
  rw [h1825]
  refine theorem_1_1_sliced_engine hBLY hHH hBLL sharedSectionalHeat hBB one_pos (by norm_num) (by norm_num)
    (by simpa using hCHlt) hblt (fun d => Nat.sqrt d) ?_ ?_
  · refine ⟨max 5 ((max k0 2) ^ 2 + 1), fun d hd => ?_⟩
    have hge : max k0 2 ≤ Nat.sqrt d := (Nat.le_sqrt).mpr (by
      have hsq : (max k0 2) ^ 2 ≤ d := by omega
      simpa [sq] using hsq)
    exact ⟨le_trans (le_max_right _ _) hge, Nat.sqrt_lt_self (by omega), hk0 _ (le_trans (le_max_left _ _) hge)⟩
  · refine squeeze_zero_norm' (a := fun d : ℕ => (Real.sqrt (d : ℝ))⁻¹) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with d hd
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq : (Nat.sqrt d : ℝ) ≤ Real.sqrt (d : ℝ) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
        have hle : (Nat.sqrt d) ^ 2 ≤ d := by simpa [sq] using Nat.sqrt_le d
        exact Real.sqrt_le_sqrt (by exact_mod_cast hle)
      have hd_eq : (d : ℝ) = Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) := (Real.mul_self_sqrt (by positivity)).symm
      calc (Nat.sqrt d : ℝ) / (d : ℝ)
          ≤ Real.sqrt (d : ℝ) / (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) := by
            rw [← hd_eq]; exact div_le_div_of_nonneg_right hsq (by positivity)
        _ = (Real.sqrt (d : ℝ))⁻¹ := by field_simp
    · exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- **Theorem 1.1 variant (`1.610` bound, §1):** via Read–Schulz (2.1) + Laptev–Weidl Thm 3.1. -/
theorem theorem_1_1_rs_lw
    (hRS : LT.ReadSchulz) (hLW : LT.LaptevWeidl)
    (hBLY : BerezinLiYau) (hHH : HarrellHermiThm21) (hBLL : BrascampLiebLuttingerThm34)
    (hNemes : NemesThm12) (hD : Darling1983) :
    ∃ d0 : ℕ, 2 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ (U : Set (Euc d)), IsFiniteVolOpen U →
        ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (1.610 * Real.sqrt (d : ℝ)) ^ d →
          polyaWeylEnergy d (vol U) n < dirichletEig U n := by
  obtain ⟨hBB⟩ := bridge_of_darling hD
  obtain ⟨_hHle, hCHlt, hblt⟩ := airy_bound_1610 hNemes
  have hLT : SectionalEstimate 2 (2 / Real.sqrt 3) := LT.line_sections hBLY hRS hLW
  have h1610 : (1.610 : ℝ) = 1610 / 1000 := by norm_num
  rw [h1610]
  have hCH' : (2 / Real.sqrt 3) * Real.exp 1 * airyBridgeSum (16882 / 10000 : ℝ) < 1 := by
    have : (2 / Real.sqrt 3) * Real.exp 1 = 2 * Real.exp 1 / Real.sqrt 3 := by ring
    rwa [this]
  refine theorem_1_1_sliced_engine hBLY hHH hBLL sharedSectionalHeat hBB (by positivity) (by norm_num) (by norm_num)
    hCH' hblt (fun _ => 2) ⟨3, fun d hd => ⟨le_refl 2, by omega, hLT⟩⟩ ?_
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (2 : ℝ))).mul
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)


end V3
end PolyaHighDim
