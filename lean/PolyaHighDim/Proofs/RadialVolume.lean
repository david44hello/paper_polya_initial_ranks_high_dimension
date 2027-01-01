-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.RadialDefs
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! Integrated upper bound for the Jacobian of the radial stretch. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
namespace PolyaHighDim.Radial

variable {d : ℕ} {R ε r ρ : ℝ}

/-- Bound the excess Jacobian by a multiple of the radial weight. -/
theorem J_le_one_add_mul_w (hd : 2 ≤ d) (hR : 1 ≤ R) (he : 0 < ε)
    (he' : ε ≤ 1 / 20) (hr : 0 ≤ r) :
    J d R ε r ≤ 1 + 2 ^ d * ε * w R r := by
  have hR' : 0 < R := by linarith
  have hw := w_pos hR' hr
  have hw1 : w R r ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hRw : R * w R r ≤ 1 := by
    rw [w, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact le_add_of_nonneg_right hr
  have hlt : lam R ε r ≤ tau R ε r := by
    calc
      _ = 1 + ε * w R r * (R * w R r) := by unfold lam; ring
      _ ≤ 1 + ε * w R r := add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hRw)
  have ht := tau_pos hR' he hr
  have ht2 : tau R ε r ≤ 2 := by
    unfold tau
    linarith [mul_le_of_le_one_right he.le hw1]
  have hpow (n : ℕ) : tau R ε r ^ n ≤ 1 + (2 ^ n - 1) * (ε * w R r) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = tau R ε r ^ n + tau R ε r ^ n * (ε * w R r) := by
          rw [pow_succ]; unfold tau; ring
        _ ≤ 1 + (2 ^ n - 1) * (ε * w R r) + 2 ^ n * (ε * w R r) :=
          add_le_add ih (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le ht2 n) (by positivity))
        _ = _ := by ring
  calc
    J d R ε r ≤ tau R ε r * tau R ε r ^ (d - 1) :=
      mul_le_mul_of_nonneg_right hlt (by positivity)
    _ = tau R ε r ^ d := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
    _ ≤ 1 + (2 ^ d - 1) * (ε * w R r) := hpow d
    _ ≤ _ := by linarith [mul_pos he hw]

/-- The polar density times the weight is at most `ρ^(d-2)` up to radius `ρ`. -/
theorem integral_w_ball_le (hd : 2 ≤ d) (hR : 0 < R) (p : Euc d) (hρ : 0 < ρ) :
    (∫ x in ball p ρ, w R ‖x - p‖) ≤ (d : ℝ) * unitBallVol d * ρ ^ (d - 1) := by
  have : NeZero d := ⟨by omega⟩
  let f := (Iio ρ).indicator (w R)
  have hcut : (∫ x in ball p ρ, w R ‖x - p‖) = ∫ x, f ‖x - p‖ := by
    rw [← integral_indicator measurableSet_ball]
    simp [f, indicator, mem_ball, dist_eq_norm]
  have hpolar : (∫ t in Ioi (0 : ℝ), t ^ (d - 1) * f t) =
      ∫ t in Ioo (0 : ℝ) ρ, t ^ (d - 1) * w R t := by
    rw [← Ioi_inter_Iio, ← setIntegral_indicator measurableSet_Iio]
    simp only [indicator_mul_right, f]
  have hbound : (∫ t in Ioo (0 : ℝ) ρ, t ^ (d - 1) * w R t) ≤ ρ ^ (d - 1) := by
    calc
      _ ≤ ‖∫ t in Ioo (0 : ℝ) ρ, t ^ (d - 1) * w R t‖ := le_abs_self _
      _ ≤ ρ ^ (d - 2) * volume.real (Ioo (0 : ℝ) ρ) := by
        apply norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top
        intro t ht
        obtain ⟨ht, htρ⟩ := ht
        have hw := w_pos hR ht.le
        have htw : t * w R t ≤ 1 := by
          rw [w, ← div_eq_mul_inv, div_le_one (by positivity)]
          exact le_add_of_nonneg_left hR.le
        rw [Real.norm_of_nonneg (by positivity), show d - 1 = d - 2 + 1 by omega,
          pow_succ, mul_assoc]
        exact (mul_le_of_le_one_right (by positivity) htw).trans
          (pow_le_pow_left₀ ht.le htρ.le _)
      _ = _ := by
        rw [Real.volume_real_Ioo_of_le hρ.le, sub_zero, ← pow_succ,
          show d - 2 + 1 = d - 1 by omega]
  rw [hcut, integral_sub_right_eq_self (fun x : Euc d => f ‖x‖),
    integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin]
  simp only [nsmul_eq_mul, smul_eq_mul, hpolar, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)

theorem integrableOn_w_norm_sub (hR : 0 < R) (p : Euc d) {s : Set (Euc d)}
    (hs : volume s ≠ ⊤) : IntegrableOn (fun x => w R ‖x - p‖) s := by
  refine Measure.integrableOn_of_bounded hs (by unfold w; fun_prop) (M := R⁻¹) ?_
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_of_nonneg (w_pos hR (norm_nonneg _)).le]
  exact inv_anti₀ hR (le_add_of_nonneg_right (norm_nonneg _))

/-- Split at the length scale `ρ = (vol U)^(1/d)`. Outside this ball the
weight costs at most `vol U / ρ`, the same scale as the inner estimate. -/
theorem integral_w_le (hd : 2 ≤ d) (hR : 0 < R) (p : Euc d) {U : Set (Euc d)}
    (hU : IsBoundedPosOpen U) :
    (∫ x in U, w R ‖x - p‖) ≤
      ((d : ℝ) * unitBallVol d + 1) * vol U ^ (1 - 1 / (d : ℝ)) := by
  have hfin : volume U ≠ ⊤ := hU.2.1.measure_lt_top.ne
  have hV : 0 < vol U := ENNReal.toReal_pos hU.2.2.ne' hfin
  let ρ := vol U ^ (1 / (d : ℝ))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hscale : vol U * ρ⁻¹ = vol U ^ (1 - 1 / (d : ℝ)) := by
    rw [Real.rpow_sub hV, Real.rpow_one, div_eq_mul_inv]
  have hpow : ρ ^ (d - 1) = vol U ^ (1 - 1 / (d : ℝ)) := by
    rw [← hscale, ← div_eq_mul_inv, eq_div_iff hρ.ne', ← pow_succ,
      Nat.sub_add_cancel (by omega : 1 ≤ d)]
    unfold ρ
    rw [one_div, Real.rpow_inv_natCast_pow hV.le (by omega)]
  let f : Euc d → ℝ := fun x => w R ‖x - p‖
  have hf (x : Euc d) : 0 ≤ f x := (w_pos hR (norm_nonneg _)).le
  have hi : Integrable ((ball p ρ).indicator f) :=
    (integrable_indicator_iff measurableSet_ball).2
      (integrableOn_w_norm_sub hR p measure_ball_lt_top.ne)
  have hc : Integrable (fun _ : Euc d => ρ⁻¹) (volume.restrict U) := integrableOn_const hfin
  calc
    (∫ x in U, f x) ≤ ∫ x in U, (ball p ρ).indicator f x + ρ⁻¹ := by
      refine integral_mono_of_nonneg (ae_of_all _ hf) (hi.integrableOn.add hc) ?_
      refine ae_of_all _ fun x => ?_
      change f x ≤ (ball p ρ).indicator f x + ρ⁻¹
      by_cases hx : x ∈ ball p ρ
      · rw [indicator_of_mem hx]
        exact le_add_of_nonneg_right (by positivity)
      · rw [indicator_of_notMem hx, zero_add]
        rw [mem_ball, dist_eq_norm, not_lt] at hx
        exact inv_anti₀ hρ (hx.trans (le_add_of_nonneg_left hR.le))
    _ = (∫ x in U, (ball p ρ).indicator f x) + vol U * ρ⁻¹ := by
      rw [integral_add hi.integrableOn hc, setIntegral_const, smul_eq_mul]
      rfl
    _ ≤ (∫ x in ball p ρ, f x) + vol U * ρ⁻¹ := by
      rw [← integral_indicator measurableSet_ball]
      exact add_le_add (setIntegral_le_integral hi
        (ae_of_all _ (indicator_nonneg fun x _ => hf x))) le_rfl
    _ ≤ (d : ℝ) * unitBallVol d * ρ ^ (d - 1) + vol U * ρ⁻¹ :=
      add_le_add (integral_w_ball_le hd hR p hρ) le_rfl
    _ = _ := by rw [hscale, hpow, add_mul, one_mul]

/-- Integrated Jacobian bound, uniform in the center, the scale, and the domain. -/
theorem radial_volume (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R ε : ℝ) (p : Euc d) (G U : Set (Euc d)),
      1 ≤ R → 0 < ε → ε ≤ 1 / 20 → G ⊆ U → IsOpen G → IsBoundedPosOpen U →
      (∫ x in G, J d R ε ‖x - p‖) ≤
        vol G + C * ε * vol U ^ (1 - 1 / (d : ℝ)) := by
  refine ⟨2 ^ d * ((d : ℝ) * unitBallVol d + 1), ?_, ?_⟩
  · unfold unitBallVol
    positivity
  intro R ε p G U hR he he' hGU _hG hU
  have hR' : 0 < R := by linarith
  have hfin : volume U ≠ ⊤ := hU.2.1.measure_lt_top.ne
  have hGfin : volume G ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono hGU)
  have hw := integrableOn_w_norm_sub hR' p hfin
  have hwG : Integrable (fun x => w R ‖x - p‖) (volume.restrict G) := hw.mono_set hGU
  have hc : Integrable (fun _ : Euc d => (1 : ℝ)) (volume.restrict G) :=
    integrableOn_const hGfin
  have hbound : (∫ x in G, w R ‖x - p‖) ≤
      ((d : ℝ) * unitBallVol d + 1) * vol U ^ (1 - 1 / (d : ℝ)) :=
    (setIntegral_mono_set hw (ae_of_all _ fun _ => (w_pos hR' (norm_nonneg _)).le)
      (Filter.Eventually.of_forall hGU)).trans (integral_w_le hd hR' p hU)
  calc
    _ ≤ ∫ x in G, 1 + 2 ^ d * ε * w R ‖x - p‖ := by
      exact integral_mono_of_nonneg (ae_of_all _ fun _ => (J_pos d hR' he (norm_nonneg _)).le)
        (hc.add (hwG.const_mul _)) (ae_of_all _ fun _ => J_le_one_add_mul_w hd hR he he'
          (norm_nonneg _))
    _ = vol G + 2 ^ d * ε * (∫ x in G, w R ‖x - p‖) := by
      rw [integral_add hc (hwG.const_mul _), integral_const_mul, setIntegral_const,
        smul_eq_mul, mul_one]
      rfl
    _ ≤ vol G + 2 ^ d * ε * (((d : ℝ) * unitBallVol d + 1) * vol U ^ (1 - 1 / (d : ℝ))) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hbound (by positivity))
    _ = _ := by ring

end PolyaHighDim.Radial
