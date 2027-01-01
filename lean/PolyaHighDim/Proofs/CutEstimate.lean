-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.PhaseSmall

/-! Section 11. Estimate the cost of suppressing a mode near the cutting
point. The spectral residual pays for the mixed term, leaving a strictly
negative shifted quadratic form. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE HeatDomain
open scoped ContDiff Gradient InnerProductSpace
namespace PolyaHighDim
namespace Cutting
variable {d : ℕ} {U : Set (Euc d)}

open HeatDomain.LowModes

theorem mass_integrable (p : Euc d) (f : L2On volume U) :
    Integrable (fun x => f x ^ 2 / (1 + ‖x - p‖) ^ 4) (volume.restrict U) := by
  refine (Lp.memLp f).integrable_sq.mono_nonneg ?_ ?_ ?_
  · have hc : Continuous (fun x : Euc d => (1 + ‖x - p‖) ^ 4) := by fun_prop
    exact (((Lp.memLp f).integrable_sq.aemeasurable).div hc.aemeasurable).aestronglyMeasurable
  · exact ae_of_all _ fun _ => by positivity
  · exact ae_of_all _ fun _ =>
      div_le_self (sq_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))

theorem localMass_pos (p : Euc d) {f : L2On volume U} (hf : f ≠ 0) :
    0 < localMass U p f := by
  have hz : 0 ≤ᵐ[volume.restrict U] fun x => f x ^ 2 / (1 + ‖x - p‖) ^ 4 :=
    ae_of_all _ fun _ => by simp only [Pi.zero_apply]; positivity
  refine lt_of_le_of_ne (integral_nonneg_of_ae hz) ?_
  intro he
  have h := (integral_eq_zero_iff_of_nonneg_ae hz (mass_integrable p f)).mp he.symm
  apply hf
  apply Lp.ext
  filter_upwards [h,Lp.coeFn_zero (E := ℝ) 2 (volume.restrict U)] with x hx hx'
  have he' : f x ^ 2 / (1 + ‖x - p‖) ^ 4 = 0 := hx
  rw [div_eq_zero_iff] at he'
  have hh := he'.resolve_right (by positivity)
  rw [hx']
  exact sq_eq_zero_iff.mp hh

theorem cut_scalar {f g c r θ t : ℝ}
    (hc : 0 ≤ c) (hc' : c ≤ 1) (ht : 1 ≤ t)
    (hθ : 0 < θ) (hθ' : θ ≤ 1/8) :
    g * c^2 * f + r * f^2 - (c*f)^2 - 4*θ * ((c*f)^2/t) ≤
      g*f - f^2 + (f-g)^2 / 2 - 4*θ * (f^2/t) +
        ((1-c^2) + r) * f^2 := by
  have h0 : 0 ≤ 1-c^2 := by nlinarith
  have h1 : (1-c^2) ≤ 1 := by nlinarith [sq_nonneg c]
  have h2 : 4 * θ * ((1-c^2) * f^2 / t) ≤ (1-c^2) * f^2 / 2 := by
    calc
      _ ≤ 4 * θ * ((1-c^2) * f^2) := mul_le_mul_of_nonneg_left
        (div_le_self (by positivity) ht) (by positivity)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hθ' (mul_nonneg h0 (sq_nonneg f))]
  have h3 : (1-c^2) * ((f-g) * f) ≤ ((f-g)^2 + (1-c^2) * f^2) / 2 := by
    linarith [mul_le_mul_of_nonneg_left (sq_nonneg (f-g-f)) h0,
      mul_le_mul_of_nonneg_right h1 (sq_nonneg (f-g))]
  rw [mul_pow, show c^2 * f^2 / t = f^2 / t - (1-c^2)*f^2/t by ring]
  linarith only [h2,h3]

def cutCost (K M : ℝ) (d : ℕ) := (1+K) * M * 2^d * unitBallVol d

theorem cut_error (p : Euc d) {h K M : ℝ}
    (hh : 0 < h) (hh' : h ≤ 1/4) (hK : 0 < K) (hM : 0 ≤ M)
    (f : L2On volume U) (χ : Euc d → ℝ)
    (hc : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hgrad : ∀ x, ‖∇ χ x‖^2 ≤ K/h^2)
    (hout : ∀ x, 2*h < ‖x-p‖ → χ x = 1 ∧ ∇ χ x = 0)
    (hsmall : ∀ᵐ x ∂volume.restrict U, ‖x-p‖ ≤ 2*h → (f x)^2 ≤ M * h^4) :
    (∫ x in U, ((1-χ x^2) + ‖∇ χ x‖^2) * (f x)^2) ≤ cutCost K M d * h^(d+2) := by
  let D := Metric.closedBall p (2*h)
  let c := (1+K)*M*h^2
  have h0 : 0 ≤ c := by unfold c; positivity
  have hD : MeasurableSet D := measurableSet_closedBall
  have hfin : (volume.restrict U) D ≠ ⊤ :=
    (lt_of_le_of_lt (Measure.restrict_le_self _) measure_closedBall_lt_top).ne
  have hi : Integrable (D.indicator (fun _ => c)) (volume.restrict U) :=
    (integrable_indicator_iff hD).2 (integrableOn_const hfin)
  have hnn (x) : 0 ≤ 1 - χ x ^ 2 := by nlinarith [(hc x).1,(hc x).2]
  have haux : (∫ x in U, ((1-χ x^2) + ‖∇ χ x‖^2) * (f x)^2) ≤
      ∫ x in U, D.indicator (fun _ => c) x := by
    refine integral_mono_of_nonneg
      (ae_of_all _ fun x => mul_nonneg (add_nonneg (hnn x) (sq_nonneg _)) (sq_nonneg _)) hi ?_
    filter_upwards [hsmall] with x hx
    by_cases hxD : x ∈ D
    · rw [indicator_of_mem hxD]
      have hbase : (1-χ x^2) + ‖∇ χ x‖ ^ 2 ≤ (1+K)/h^2 := by
        rw [add_div]
        have hh1 : h^2 ≤ 1 := by nlinarith
        have hh2 : 1 ≤ 1/h^2 := (one_le_div (by positivity)).2 hh1
        linarith [hgrad x,sq_nonneg (χ x)]
      refine (mul_le_mul hbase (hx (by simpa only [D, Metric.mem_closedBall, dist_eq_norm] using hxD))
        (sq_nonneg _) (by positivity)).trans_eq ?_
      unfold c
      field_simp
    · rw [indicator_of_notMem hxD]
      obtain ⟨he,hg⟩ := hout x (by simpa only [D, Metric.mem_closedBall, dist_eq_norm, not_le] using hxD)
      simp [he,hg]
  refine haux.trans ?_
  rw [integral_indicator hD, setIntegral_const, smul_eq_mul]
  calc
    _ ≤ volume.real D * c := mul_le_mul_of_nonneg_right
      (ENNReal.toReal_mono measure_closedBall_lt_top.ne (Measure.restrict_le_self _)) h0
    _ = _ := by
      unfold D c cutCost unitBallVol
      rw [measureReal_def, Measure.addHaar_closedBall volume _ (by positivity),
        finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        mul_pow, pow_add]
      ring

end Cutting
end PolyaHighDim
