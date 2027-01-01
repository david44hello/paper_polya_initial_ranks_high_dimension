-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeatDomain.SobolevTests
public import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Calculus.Gradient

@[expose] public noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal Gradient InnerProductSpace

namespace HeatDomain

variable {d : ℕ} {Ω : Opens (Space d)}

local notation "H" => W1p volume Ω 2
local notation "H₀" => W1p0 volume Ω 2
local notation "μΩ" => volume.restrict (Ω : Set (Space d))

/-- Test the weak equation with the smooth multiple of the positive part. -/
theorem weak_posPart_weighted_energy
    (hΩ : Bornology.IsBounded (Ω : Set (Space d)))
    (w : H₀) (lamW : Lp ℝ 2 μΩ)
    (hw : ∀ u : H₀,
      ⟪W1p.gradient (w : H), W1p.gradient (u : H)⟫_ℝ =
        ⟪lamW, W1p.value (u : H)⟫_ℝ)
    (ψ : Space d → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    let v := W1p0.posPart (p := 2) ENNReal.ofNat_ne_top w
    let V := W1p.value (v : H)
    let G := W1p.gradient (v : H)
    Integrable (fun x => ψ x * ‖G x‖ ^ 2) μΩ ∧
    Integrable (fun x => V x * ⟪∇ ψ x, G x⟫_ℝ) μΩ ∧
    (∫ x in Ω, lamW x * (ψ x * V x)) =
      (∫ x in Ω, ψ x * ‖G x‖ ^ 2) +
        ∫ x in Ω, V x * ⟪∇ ψ x, G x⟫_ℝ := by
  intro v V G

  -- A common bound for the multiplier and its gradient.
  obtain ⟨A, hA⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    hψ.continuous.continuousOn
  obtain ⟨B, hB⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    (ContDiff.continuous_gradient hψ (by simp)).continuousOn
  let M := max 0 (max A B)
  have hM : 0 ≤ M := le_max_left _ _
  have hψM : ∀ x ∈ Ω, |ψ x| ≤ M := by
    intro x hx
    rw [← Real.norm_eq_abs]
    exact (hA x (subset_closure hx)).trans
      ((le_max_left A B).trans (le_max_right _ _))
  have hGM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M := by
    intro x hx
    exact (hB x (subset_closure hx)).trans
      ((le_max_right A B).trans (le_max_right _ _))

  -- The admissible test function u = ψ v.
  let u : H₀ :=
    ⟨W1p.contDiffSMul ψ hψ hM hψM hGM (v : H),
      W1p.contDiffSMul_mem_w1p0Submodule hψ hM hψM hGM v.property⟩

  have hu : W1p.value (u : H) =ᵐ[μΩ] fun x => ψ x * V x := by
    filter_upwards [W1p.value_contDiffSMul_ae hψ hM hψM hGM (v : H)]
      with x hx
    rw [smul_eq_mul] at hx
    exact hx

  have hdu : ∀ᵐ x ∂μΩ,
      W1p.gradient (u : H) x = ψ x • G x + V x • ∇ ψ x :=
    W1p.gradient_contDiffSMul_ae hψ hM hψM hGM (v : H)

  -- On the positive part the gradients agree.
  -- In the other case both the value and gradient of v vanish.
  have hcases : ∀ᵐ x ∂μΩ,
      (W1p.value (w : H) x = V x ∧
        G x = W1p.gradient (w : H) x) ∨
      (V x = 0 ∧ G x = 0) := by
    simpa only [V, G, v, W1p0.coe_posPart,
      W1p.posPartAbove_zero, add_zero] using
      W1p.ae_posPartAbove_cases (p := 2) ENNReal.ofNat_ne_top
        (le_refl (0 : ℝ)) (w : H)

  -- Expand the pointwise gradient pairing.
  have hsplit :
      (fun x => ⟪W1p.gradient (w : H) x,
        W1p.gradient (u : H) x⟫_ℝ) =ᵐ[μΩ]
      fun x => ψ x * ‖G x‖ ^ 2 + V x * ⟪∇ ψ x, G x⟫_ℝ := by
    filter_upwards [hdu, hcases] with x hdx hx
    rw [real_inner_comm, hdx, inner_add_left,
      real_inner_smul_left, real_inner_smul_left]
    rcases hx with ⟨-, hg⟩ | ⟨hv, hg⟩
    · rw [← hg, real_inner_self_eq_norm_sq]
    · simp [hv, hg]

  -- Integrability of the weighted energy.
  have hE : Integrable (fun x => ψ x * ‖G x‖ ^ 2) μΩ := by
    refine (Lp.memLp G).norm.integrable_sq.bdd_mul
      hψ.continuous.aestronglyMeasurable (c := M) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs]
    exact hψM x hx

  -- Integrability of the mixed term by subtraction.
  have hC : Integrable (fun x => V x * ⟪∇ ψ x, G x⟫_ℝ) μΩ := by
    have hi := L2.integrable_inner (𝕜 := ℝ)
      (W1p.gradient (w : H)) (W1p.gradient (u : H))
    refine (hi.sub hE).congr ?_
    filter_upwards [hsplit] with x hx
    exact sub_eq_iff_eq_add'.2 hx

  -- Apply the weak equation and integrate the pointwise expansion.
  refine ⟨hE, hC, ?_⟩
  rw [W1p.setIntegral_mul_eq_inner_value_of_ae_eq hu lamW,
    ← hw u, L2.inner_def, ← integral_add hE hC]
  exact integral_congr_ae hsplit

end HeatDomain
