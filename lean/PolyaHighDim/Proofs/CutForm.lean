-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import HeatDomain.Operators
public import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open MeasureTheory Set TauCeti
open scoped ContDiff Gradient InnerProductSpace

namespace PolyaHighDim

variable {d : ℕ} {U : Set (Euc d)} (H : HeatDomain.RegularData U)

local notation "H₀" => W1p0 volume H.opens 2

/-- Smooth multiplication on the Dirichlet form domain and the weighted IMS identity
obtained by testing the weak equation for `v` against `χ²v`. -/
theorem cut_form (χ : Euc d → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    ∃ L : H₀ →L[ℝ] H₀,
      (∀ v : H₀, W1p.value (L v).val =ᵐ[volume.restrict U]
        fun x => χ x * W1p.value v.val x) ∧
      ∀ (v : H₀) (f : HeatDomain.L2On volume U),
        (∀ z : H₀, ⟪W1p.gradient v.val, W1p.gradient z.val⟫_ℝ =
          ⟪f, W1p.value z.val⟫_ℝ) →
        ‖W1p.gradient (L v).val‖ ^ 2 =
          (∫ x in U, f x * (χ x) ^ 2 * W1p.value v.val x) +
          (∫ x in U, ‖∇ χ x‖ ^ 2 * (W1p.value v.val x) ^ 2) := by
  obtain ⟨A, hA⟩ := H.compact.exists_bound_of_continuousOn hχ.continuous.continuousOn
  obtain ⟨B, hB⟩ := H.compact.exists_bound_of_continuousOn
    (hχ.continuous_gradient (by simp)).continuousOn
  let M := max 0 (max A B)
  have hM : 0 ≤ M := le_max_left _ _
  have hχM : ∀ x ∈ H.opens, |χ x| ≤ M := by
    intro x hx
    rw [← Real.norm_eq_abs]
    exact (hA x (subset_closure hx)).trans ((le_max_left A B).trans (le_max_right _ _))
  have hGM : ∀ x ∈ H.opens, ‖∇ χ x‖ ≤ M := by
    intro x hx
    exact (hB x (subset_closure hx)).trans ((le_max_right A B).trans (le_max_right _ _))
  let L : H₀ →L[ℝ] H₀ :=
    (W1p.contDiffSMulL (mu := volume) (p := 2) χ hχ hM hχM hGM).restrict
      (fun _ hu => by
        rw [W1p.contDiffSMulL_apply]
        exact W1p.contDiffSMul_mem_w1p0Submodule hχ hM hχM hGM hu)
  have hL (v : H₀) : (L v).val = W1p.contDiffSMul χ hχ hM hχM hGM v.val :=
    W1p.contDiffSMulL_apply hχ hM hχM hGM v.val
  have hval (v : H₀) : W1p.value (L v).val =ᵐ[volume.restrict U]
      fun x => χ x * W1p.value v.val x := by
    rw [hL]
    exact W1p.value_contDiffSMul_ae hχ hM hχM hGM v.val
  have hgrad (v : H₀) : ∀ᵐ x ∂volume.restrict U,
      W1p.gradient (L v).val x =
        χ x • W1p.gradient v.val x + W1p.value v.val x • ∇ χ x := by
    rw [hL]
    exact W1p.gradient_contDiffSMul_ae hχ hM hχM hGM v.val
  refine ⟨L, hval, ?_⟩
  intro v f hv
  have htest : ⟪W1p.gradient v.val, W1p.gradient (L (L v)).val⟫_ℝ =
      ∫ x in U, f x * (χ x) ^ 2 * W1p.value v.val x := by
    rw [hv]
    refine (W1p.setIntegral_mul_eq_inner_value_of_ae_eq (hval (L v)) f).symm.trans ?_
    refine integral_congr_ae ?_
    filter_upwards [hval v] with x h₁
    rw [h₁, sq, mul_assoc, mul_assoc]
    rfl
  -- Subtract the two L² pairings before expanding the weak gradients.
  rw [← htest, ← sub_eq_iff_eq_add', ← real_inner_self_eq_norm_sq,
    L2.inner_def, L2.inner_def, ← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [hgrad (L v), hgrad v, hval v] with x h₂ h₁ h₀
  rw [h₂, h₁, h₀]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (∇ χ x) (W1p.gradient v.val x), real_inner_self_eq_norm_sq (∇ χ x)]
  ring

end PolyaHighDim
