-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Inputs.Published
public import PolyaHighDim.Inputs.Standard
public import PolyaHighDim.Proofs.CoreSpectral

/-!
# Section 2: Lieb–Thirring Lifting, Yang Monotonicity, and Laplace Gamma Trace Bounds

Proves Section 2 (Yang/Harrell-Hermi Gamma trace bounds and Lieb-Thirring lifting):
- Exact Gamma-function identities `L_{1,1} = 2/(3π)`, `L_{1,1} L_{3/2, k-1} = L_{1,k}`,
  `L_{1,k} L_{1+k/2, p} = L_{1,d}`, `L_{0,4} L_{2, d-4} = L_{0,d}`.
- Read–Schulz (2.1) + Laptev–Weidl Thm 3.1 lifting: `AdmissibleLTConst M k (2 / √3)` for all `k ≥ 1`.
- Sectional Riesz inequality (2.2): `R_1(U, T) ≤ A_k^{LT} L_{1,k} ∫ R_{1+k/2}(S_y, T) dy`.
- Yang's order-2 inequality from `commutator_parseval`, monotonicity of `M_2(S, z)`.
- Exact Laplace transform identity for `Z_S(t)` and the gamma-tail bound (2.3).
- Chebyshev tail convergence, exponential lower-tail Chernoff bound, and all count-to-heat-trace
  bounds (2.4) with prefactors `C_d → A · e` and `e² / 2`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Classical
open scoped ENNReal Real Matrix ContDiff

noncomputable section

namespace PolyaHighDim

/-- Gamma tail probability `P(G_b ≥ x) = (1 / Γ(b)) ∫_x^∞ u^{b-1} e^{-u} du` for `b > 0`. -/
def gammaUpperTail (b x : ℝ) : ℝ :=
  (Real.Gamma b)⁻¹ * ∫ u in Set.Ioi x, u ^ (b - 1) * Real.exp (-u)

/-! ## 1. Exact Weyl / Gamma constant identities -/

/-- `L_{1,1} = 2 / (3π)`. -/
theorem weylConst_one_one : weylConst 1 1 = 2 / (3 * Real.pi) := by
  unfold weylConst
  have hG2 : Real.Gamma (1 + 1 : ℝ) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hG52 : Real.Gamma (1 + 1 + (1 : ℝ) / 2) = 3 / 4 * √Real.pi := by
    have h1 : (1 + 1 + (1 : ℝ) / 2 : ℝ) = 3 / 2 + 1 := by ring
    have h2 : (3 / 2 : ℝ) = 1 / 2 + 1 := by ring
    rw [h1, Real.Gamma_add_one (by norm_num), h2, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have h4pi : (4 * Real.pi) ^ ((1 : ℝ) / 2) = 2 * √Real.pi := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt (le_of_lt hpi)
  simp only [Nat.cast_one]
  rw [hG2, hG52, h4pi]
  have hne : Real.pi ≠ 0 := ne_of_gt hpi
  have hsqne : √Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpi)
  field_simp [hne, hsqne]
  nlinarith [hsq]

/-- Lifting constant identity `L_{1,1} * L_{3/2, m} = L_{1, m + 1}`. -/
theorem weylConst_lift_one (m : ℕ) :
    weylConst 1 1 * weylConst (3 / 2) m = weylConst 1 (m + 1) := by
  unfold weylConst
  have h4pi : (0 : ℝ) < 4 * Real.pi := by positivity
  have hG52 : Real.Gamma (1 + (3 / 2 : ℝ)) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have hpow : (4 * Real.pi) ^ ((1 : ℝ) / 2) * (4 * Real.pi) ^ ((m : ℝ) / 2) =
      (4 * Real.pi) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_add h4pi]
    congr 1; push_cast; ring
  have harg1 : (1 + 1 + (1 : ℝ) / 2 : ℝ) = 1 + (3 / 2 : ℝ) := by ring
  have harg2 : (1 + (3 / 2 : ℝ) + (m : ℝ) / 2 : ℝ) = 1 + 1 + ((m + 1 : ℕ) : ℝ) / 2 := by
    push_cast; ring
  simp only [Nat.cast_one]
  rw [harg1, harg2]
  have hGne : Real.Gamma (1 + 1 + ((m + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
  have hp1 : (4 * Real.pi) ^ ((1 : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h4pi _)
  have hpm : (4 * Real.pi) ^ ((m : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h4pi _)
  have hpm1 : (4 * Real.pi) ^ (((m + 1 : ℕ) : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h4pi _)
  rw [div_mul_div_comm]
  rw [show (4 * Real.pi) ^ ((1 : ℝ) / 2) * Real.Gamma (1 + 3 / 2) *
      ((4 * Real.pi) ^ ((m : ℝ) / 2) * Real.Gamma (1 + 1 + ((m + 1 : ℕ) : ℝ) / 2)) =
      Real.Gamma (1 + 3 / 2) * (((4 * Real.pi) ^ ((1 : ℝ) / 2) * (4 * Real.pi) ^ ((m : ℝ) / 2)) *
        Real.Gamma (1 + 1 + ((m + 1 : ℕ) : ℝ) / 2)) by ring]
  rw [hpow]
  rw [mul_comm (Real.Gamma (1 + 1)) (Real.Gamma (1 + 3 / 2))]
  exact mul_div_mul_left _ _ hG52

/-- Slicing constant identity `L_{1, k} * L_{1 + k/2, p} = L_{1, p + k}`. -/
theorem weylConst_slice_one (p k : ℕ) :
    weylConst 1 k * weylConst (1 + (k : ℝ) / 2) p = weylConst 1 (p + k) := by
  unfold weylConst
  have h4pi : (0 : ℝ) < 4 * Real.pi := by positivity
  have hGk : Real.Gamma (1 + (1 + (k : ℝ) / 2)) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
  have hpow : (4 * Real.pi) ^ ((k : ℝ) / 2) * (4 * Real.pi) ^ ((p : ℝ) / 2) =
      (4 * Real.pi) ^ (((p + k : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_add h4pi]
    congr 1; push_cast; ring
  have harg1 : (1 + 1 + (k : ℝ) / 2 : ℝ) = 1 + (1 + (k : ℝ) / 2) := by ring
  have harg2 : (1 + (1 + (k : ℝ) / 2) + (p : ℝ) / 2 : ℝ) =
      1 + 1 + ((p + k : ℕ) : ℝ) / 2 := by push_cast; ring
  rw [harg1, harg2, div_mul_div_comm]
  rw [show (4 * Real.pi) ^ ((k : ℝ) / 2) * Real.Gamma (1 + (1 + (k : ℝ) / 2)) *
      ((4 * Real.pi) ^ ((p : ℝ) / 2) * Real.Gamma (1 + 1 + ((p + k : ℕ) : ℝ) / 2)) =
      Real.Gamma (1 + (1 + (k : ℝ) / 2)) *
        (((4 * Real.pi) ^ ((k : ℝ) / 2) * (4 * Real.pi) ^ ((p : ℝ) / 2)) *
          Real.Gamma (1 + 1 + ((p + k : ℕ) : ℝ) / 2)) by ring]
  rw [hpow, mul_comm (Real.Gamma (1 + 1)) (Real.Gamma (1 + (1 + (k : ℝ) / 2)))]
  exact mul_div_mul_left _ _ hGk

/-- Order-0/order-2 identity `L_{0, i} * L_{i/2, p} = L_{0, i + p}` for `i : ℕ`. -/
theorem weylConst_zero_half (i p : ℕ) :
    weylConst 0 i * weylConst ((i : ℝ) / 2) p = weylConst 0 (i + p) := by
  unfold weylConst
  have h4pi : (0 : ℝ) < 4 * Real.pi := by positivity
  have hGi : Real.Gamma (1 + (i : ℝ) / 2) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
  have hpow : (4 * Real.pi) ^ ((i : ℝ) / 2) * (4 * Real.pi) ^ ((p : ℝ) / 2) =
      (4 * Real.pi) ^ (((i + p : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_add h4pi]
    congr 1; push_cast; ring
  have harg1 : (1 + 0 + (i : ℝ) / 2 : ℝ) = 1 + (i : ℝ) / 2 := by ring
  have harg2 : (1 + (i : ℝ) / 2 + (p : ℝ) / 2 : ℝ) =
      1 + 0 + ((i + p : ℕ) : ℝ) / 2 := by push_cast; ring
  rw [harg1, harg2, div_mul_div_comm]
  rw [show (4 * Real.pi) ^ ((i : ℝ) / 2) * Real.Gamma (1 + (i : ℝ) / 2) *
      ((4 * Real.pi) ^ ((p : ℝ) / 2) * Real.Gamma (1 + 0 + ((i + p : ℕ) : ℝ) / 2)) =
      Real.Gamma (1 + (i : ℝ) / 2) *
        (((4 * Real.pi) ^ ((i : ℝ) / 2) * (4 * Real.pi) ^ ((p : ℝ) / 2)) *
          Real.Gamma (1 + 0 + ((i + p : ℕ) : ℝ) / 2)) by ring]
  rw [hpow, mul_comm (Real.Gamma (1 + 0)) (Real.Gamma (1 + (i : ℝ) / 2))]
  exact mul_div_mul_left _ _ hGi

private lemma weylConst_pos {γ : ℝ} (hγ : 0 ≤ γ) (m : ℕ) : 0 < weylConst γ m := by
  unfold weylConst
  apply div_pos
  · exact Real.Gamma_pos_of_pos (by linarith)
  · exact mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.Gamma_pos_of_pos (by positivity))

private lemma weylConst_one_eq_div (d : ℕ) :
    weylConst 1 d = weylConst 0 d / ((d : ℝ) / 2 + 1) := by
  unfold weylConst
  have hG1 : Real.Gamma (1 + 0 : ℝ) = 1 := by simp [Real.Gamma_one]
  have hG2 : Real.Gamma (1 + 1 : ℝ) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hGstep : Real.Gamma (1 + 1 + (d : ℝ) / 2) =
      ((d : ℝ) / 2 + 1) * Real.Gamma (1 + 0 + (d : ℝ) / 2) := by
    have heq : (1 + 1 + (d : ℝ) / 2 : ℝ) = (1 + 0 + (d : ℝ) / 2) + 1 := by ring
    rw [heq, Real.Gamma_add_one (by positivity)]
    ring
  rw [hG1, hG2, hGstep]
  have h1 : (4 * Real.pi) ^ ((d : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)
  have h2 : Real.Gamma (1 + 0 + (d : ℝ) / 2) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
  have h3 : ((d : ℝ) / 2 + 1) ≠ 0 := by positivity
  field_simp [h1, h2, h3]

private lemma weylConst_two_eq_div (d : ℕ) :
    weylConst 2 d = 2 * weylConst 0 d / (((d : ℝ) / 2 + 1) * ((d : ℝ) / 2 + 2)) := by
  unfold weylConst
  have hG1 : Real.Gamma (1 + 0 : ℝ) = 1 := by simp [Real.Gamma_one]
  have hG3 : Real.Gamma (1 + 2 : ℝ) = 2 := by
    have h1 : (1 + 2 : ℝ) = 2 + 1 := by ring
    have h2 : (2 : ℝ) = 1 + 1 := by ring
    rw [h1, Real.Gamma_add_one (by norm_num), h2, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
    ring
  have hGstep : Real.Gamma (1 + 2 + (d : ℝ) / 2) =
      ((d : ℝ) / 2 + 2) * ((d : ℝ) / 2 + 1) * Real.Gamma (1 + 0 + (d : ℝ) / 2) := by
    have h1 : (1 + 2 + (d : ℝ) / 2 : ℝ) = ((d : ℝ) / 2 + 2) + 1 := by ring
    have h2 : ((d : ℝ) / 2 + 2 : ℝ) = (1 + 0 + (d : ℝ) / 2) + 1 := by ring
    rw [h1, Real.Gamma_add_one (by positivity), h2, Real.Gamma_add_one (by positivity)]
    ring
  rw [hG1, hG3, hGstep]
  have h1 : (4 * Real.pi) ^ ((d : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)
  have h2 : Real.Gamma (1 + 0 + (d : ℝ) / 2) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
  have h3 : ((d : ℝ) / 2 + 1) ≠ 0 := by positivity
  have h4 : ((d : ℝ) / 2 + 2) ≠ 0 := by positivity
  field_simp [h1, h2, h3, h4]

/-! ## 2. Operator-valued Lieb–Thirring lifting and sectional Riesz inequality -/

/-- Read–Schulz (2.1) + Laptev–Weidl Thm 3.1 lifting (§2.1):
for every `k ≥ 1`, `A_k^{LT} = 2 / √3` is admissible. -/
theorem admissibleLT_two_div_sqrt_three (M : OpValuedLTModel)
    (hRS : ReadSchulz21 M) (hLW : LaptevWeidlThm31 M) :
    ∀ k : ℕ, 1 ≤ k → AdmissibleLTConst M k (2 / Real.sqrt 3) := by
  intro k hk V
  have hRS_eq : 4 / (3 * Real.sqrt 3 * Real.pi) = (2 / Real.sqrt 3) * weylConst 1 1 := by
    rw [weylConst_one_one]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have h3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hpi, h3]
    ring
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [← hRS_eq]
    exact hRS V
  · have hge2 : 2 ≤ k := hk2
    have hsplit := M.split_variational_le hge2 V
    have h1 := hRS (M.splitFirstCoord hge2 V)
    rw [hRS_eq] at h1
    rcases M.split_moment_eq_slice_trace hge2 V with ⟨slicePot, hmom, hslice_int, hint_mom, hint_tr⟩
    have hmono : (∫ s : ℝ, M.negRieszTrace (3 / 2) (slicePot s)) ≤
        ∫ s : ℝ, weylConst (3 / 2) (k - 1) * M.momentIntegral (3 / 2) (slicePot s) := by
      refine integral_mono hint_tr (hint_mom.const_mul _) fun s => ?_
      exact hLW (k - 1) (by omega) (slicePot s)
    rw [integral_const_mul, hslice_int] at hmono
    have hcoeff_nn : 0 ≤ (2 / Real.sqrt 3) * weylConst 1 1 :=
      mul_nonneg (by positivity) (le_of_lt (weylConst_pos (by norm_num) 1))
    calc M.negRieszTrace 1 V
        ≤ M.negRieszTrace 1 (M.splitFirstCoord hge2 V) := hsplit
      _ ≤ (2 / Real.sqrt 3) * weylConst 1 1 * M.momentIntegral 1 (M.splitFirstCoord hge2 V) := h1
      _ = (2 / Real.sqrt 3) * weylConst 1 1 * ∫ s : ℝ, M.negRieszTrace (3 / 2) (slicePot s) := by
          rw [hmom]
      _ ≤ (2 / Real.sqrt 3) * weylConst 1 1 *
            (weylConst (3 / 2) (k - 1) * M.momentIntegral 1 V) :=
          mul_le_mul_of_nonneg_left hmono hcoeff_nn
      _ = (2 / Real.sqrt 3) * (weylConst 1 1 * weylConst (3 / 2) (k - 1)) * M.momentIntegral 1 V := by
          ring
      _ = (2 / Real.sqrt 3) * weylConst 1 k * M.momentIntegral 1 V := by
          rw [weylConst_lift_one (k - 1), Nat.sub_add_cancel hk]

/-- Sectional Riesz inequality (2.2): for bounded open `U ⊂ ℝ^d`, `p + k = d` (`p, k ≥ 1`),
`T > 0`, and admissible `A_k^{LT}`,
`R_1(U, T) ≤ A_k^{LT} L_{1, k} ∫_{ℝ^k} R_{1 + k/2}(S_y, T) dy`. -/
theorem sectional_riesz_le (M : OpValuedLTModel) {d p k : ℕ} (hpk : p + k = d)
    (hp : 1 ≤ p) (hk : 1 ≤ k) {A : ℝ} (hLT : AdmissibleLTConst M k A)
    (O : OrthGroup d) {U : Set (Euc d)} (hU : IsBoundedPosOpen U) {T : ℝ} (hT : 0 < T) :
    rieszMean 1 U T ≤
      A * weylConst 1 k * ∫ y : Euc k, rieszMean (1 + (k : ℝ) / 2) (affineSlice hpk O U y) T := by
  calc rieszMean 1 U T
      ≤ M.negRieszTrace 1 (M.sectionPotential hpk hp hk O U T) :=
        M.section_variational_le hpk hp hk O U hU T hT
    _ ≤ A * weylConst 1 k * M.momentIntegral 1 (M.sectionPotential hpk hp hk O U T) :=
        hLT _
    _ = A * weylConst 1 k * ∫ y : Euc k, rieszMean (1 + (k : ℝ) / 2) (affineSlice hpk O U y) T := by
        rw [M.section_moment_eq hpk hp hk O U hU T hT]

/-! ## 3. Yang's order-2 inequality and monotonicity of `M_2` -/

private lemma hasDerivAt_max_sub_sq (a z : ℝ) :
    HasDerivAt (fun x : ℝ => (max (x - a) 0) ^ 2) (2 * max (z - a) 0) z := by
  rcases lt_trichotomy a z with hlt | rfl | hgt
  · have hev : (fun x : ℝ => (max (x - a) 0) ^ 2) =ᶠ[𝓝 z] (fun x : ℝ => (x - a) ^ 2) := by
      filter_upwards [Ioi_mem_nhds hlt] with x hx
      rw [max_eq_left (sub_nonneg.mpr (le_of_lt hx))]
    have hd : HasDerivAt (fun x : ℝ => (x - a) ^ 2) (2 * (z - a)) z := by
      have h1 := ((hasDerivAt_id' z).sub_const a).pow 2
      have h2 : (2 : ℕ) * (z - a) ^ (2 - 1) * 1 = 2 * (z - a) := by norm_num
      rw [h2] at h1
      exact h1
    rw [max_eq_left (sub_nonneg.mpr (le_of_lt hlt))]
    exact hd.congr_of_eventuallyEq hev
  · rw [sub_self, max_self, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun t : ℝ => |t|) (fun t => ?_) ?_
    · rw [sub_self, max_self, zero_pow two_ne_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_inv, abs_of_nonneg (sq_nonneg (max (a + t - a) 0))]
      by_cases ht : t = 0
      · simp [ht]
      · have hle : max (a + t - a) 0 ≤ |t| := by
          rw [add_sub_cancel_left]
          exact max_le (le_abs_self t) (abs_nonneg t)
        have hsq : (max (a + t - a) 0) ^ 2 ≤ |t| ^ 2 := by
          nlinarith [le_max_right (a + t - a) (0 : ℝ), abs_nonneg t]
        calc |t|⁻¹ * (max (a + t - a) 0) ^ 2
            ≤ |t|⁻¹ * |t| ^ 2 := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (abs_nonneg t))
          _ = |t| := by rw [sq, inv_mul_cancel_left₀ (abs_ne_zero.mpr ht)]
    · simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · have hev : (fun x : ℝ => (max (x - a) 0) ^ 2) =ᶠ[𝓝 z] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hgt] with x hx
      rw [max_eq_right (sub_nonpos.mpr (le_of_lt hx))]; norm_num
    rw [max_eq_right (sub_nonpos.mpr (le_of_lt hgt)), mul_zero]
    exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hev

/-- Yang's order-2 inequality (§2.2): given symmetric nonnegative commutator Parseval weights
`w_{ij}` satisfying `∑_j (λ_j - λ_i) w_{ij} = p` and `∑_j (λ_j - λ_i)² w_{ij} = 4 λ_i`,
proves `p R_2(S, z) ≤ 4 ∑_i λ_i (z - λ_i)_+` and monotonicity of `z ↦ M_2(S, z)` on `(0, ∞)`. -/
theorem normRieszMean_two_mono_of_commutator (hBLY : BerezinLiYau)
    {p : ℕ} (hp : 1 ≤ p) {S : Set (Euc p)} (hS : IsBoundedPosOpen S)
    (w : ℕ → ℕ → ℝ) (hw_nn : ∀ i j, 0 ≤ w i j) (hw_symm : ∀ i j, w i j = w j i)
    (hw1 : ∀ i, HasSum (fun j => (dirichletEig0 S j - dirichletEig0 S i) * w i j) (p : ℝ))
    (hw2 : ∀ i, HasSum (fun j => (dirichletEig0 S j - dirichletEig0 S i) ^ 2 * w i j)
      (4 * dirichletEig0 S i)) :
    MonotoneOn (normRieszMean 2 S) (Set.Ioi 0) := by
  have hSfin : IsFiniteVolOpen S := hS.isFiniteVolOpen
  have hSne : S ≠ ∅ := by
    intro hempty
    have h0 := hS.2.2
    rw [hempty, measure_empty] at h0
    exact lt_irrefl _ h0
  have htend : Tendsto (dirichletEig0 S) atTop atTop :=
    dirichletEig0_tendsto_atTop hBLY hp hSfin
  have hvol_pos : 0 < vol S := hSfin.vol_pos
  have hL_pos : 0 < weylConst 2 p := weylConst_pos (by norm_num) p
  -- Pointwise Yang inequality `(p + 4) R_2(S, z) ≤ 4 z R_1(S, z)` for every `z > 0`.
  have hyang : ∀ z : ℝ, 0 < z →
      ((p : ℝ) + 4) * rieszMean 2 S z ≤ 4 * z * rieszMean 1 S z := by
    intro z _hz
    rcases (tendsto_atTop.mp htend z).exists_forall_of_atTop with ⟨N, hN⟩
    let F : Finset ℕ := Finset.range N
    let lam := dirichletEig0 S
    let r : ℕ → ℝ := fun i => max (z - lam i) 0
    have hr_zero : ∀ i, i ∉ F → r i = 0 := by
      intro i hi
      have hge : N ≤ i := by simpa [F, Finset.mem_range] using hi
      exact max_eq_right (sub_nonpos.mpr (hN i hge))
    have hR2 : rieszMean 2 S z = ∑ i ∈ F, r i ^ 2 := by
      unfold rieszMean
      rw [if_neg hSne]
      have hts : (∑' k : ℕ, (max (z - lam k) 0) ^ (2 : ℝ)) =
          ∑ k ∈ F, (max (z - lam k) 0) ^ (2 : ℝ) :=
        tsum_eq_sum fun k hk => by
          change (r k) ^ (2 : ℝ) = 0
          rw [hr_zero k hk, Real.zero_rpow two_ne_zero]
      rw [hts]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (r i) ^ (2 : ℝ) = r i ^ 2
      exact Real.rpow_two (r i)
    have hR1 : rieszMean 1 S z = ∑ i ∈ F, r i := by
      unfold rieszMean
      rw [if_neg hSne]
      have hts : (∑' k : ℕ, (max (z - lam k) 0) ^ (1 : ℝ)) =
          ∑ k ∈ F, (max (z - lam k) 0) ^ (1 : ℝ) :=
        tsum_eq_sum fun k hk => by
          change (r k) ^ (1 : ℝ) = 0
          rw [hr_zero k hk, Real.zero_rpow one_ne_zero]
      rw [hts]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (r i) ^ (1 : ℝ) = r i
      exact Real.rpow_one (r i)
    -- Step 1: for each `i ∈ F` with `r i > 0`, split `hw1 i` and `hw2 i` into `F` and `Fᶜ`.
    have hbound_tail : ∀ i ∈ F,
        r i ^ 2 * (p : ℝ) - r i ^ 2 * (∑ j ∈ F, (lam j - lam i) * w i j) ≤
          r i * (4 * lam i) - r i * (∑ j ∈ F, (lam j - lam i) ^ 2 * w i j) := by
      intro i _hi
      by_cases hri : r i = 0
      · simp [hri]
      · have hri_pos : 0 < r i := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hri)
        have hlam_lt : lam i < z := by
          by_contra hge
          push Not at hge
          have : r i = 0 := max_eq_right (sub_nonpos.mpr hge)
          exact hri this
        have hri_eq : r i = z - lam i := max_eq_left (sub_nonneg.mpr (le_of_lt hlam_lt))
        have hs1 : HasSum (fun j : {j // j ∉ F} => (lam j.1 - lam i) * w i j.1)
            ((p : ℝ) - ∑ j ∈ F, (lam j - lam i) * w i j) := by
          have hsub := (hw1 i).summable
          have heq := hsub.sum_add_tsum_subtype_compl F
          rw [(hw1 i).tsum_eq] at heq
          have hts : (∑' j : {j // j ∉ F}, (lam j.1 - lam i) * w i j.1) =
              (p : ℝ) - ∑ j ∈ F, (lam j - lam i) * w i j := by linarith
          rw [← hts]
          exact (hsub.subtype _).hasSum
        have hs2 : HasSum (fun j : {j // j ∉ F} => (lam j.1 - lam i) ^ 2 * w i j.1)
            (4 * lam i - ∑ j ∈ F, (lam j - lam i) ^ 2 * w i j) := by
          have hsub := (hw2 i).summable
          have heq := hsub.sum_add_tsum_subtype_compl F
          rw [(hw2 i).tsum_eq] at heq
          have hts : (∑' j : {j // j ∉ F}, (lam j.1 - lam i) ^ 2 * w i j.1) =
              4 * lam i - ∑ j ∈ F, (lam j - lam i) ^ 2 * w i j := by linarith
          rw [← hts]
          exact (hsub.subtype _).hasSum
        have hm1 := hs1.mul_left (r i ^ 2)
        have hm2 := hs2.mul_left (r i)
        have hle := hasSum_le (fun j : {j // j ∉ F} => ?_) hm1 hm2
        · linarith
        · have hjge : N ≤ j.1 := by simpa [F, Finset.mem_range] using j.2
          have hlamj : z ≤ lam j.1 := hN j.1 hjge
          have hdiff : r i ≤ lam j.1 - lam i := by linarith
          have hw0 : 0 ≤ w i j.1 := hw_nn i j.1
          have h1 : r i * (lam j.1 - lam i) ≤ (lam j.1 - lam i) ^ 2 := by nlinarith
          have h2 : r i * (r i * (lam j.1 - lam i)) ≤ r i * (lam j.1 - lam i) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hri_pos)
          have h3 : r i ^ 2 * ((lam j.1 - lam i) * w i j.1) =
              (r i * (r i * (lam j.1 - lam i))) * w i j.1 := by ring
          have h4 : r i * ((lam j.1 - lam i) ^ 2 * w i j.1) =
              (r i * (lam j.1 - lam i) ^ 2) * w i j.1 := by ring
          rw [h3, h4]
          exact mul_le_mul_of_nonneg_right h2 hw0
    -- Step 2: sum `hbound_tail` over `i ∈ F` and symmetrize the double sum over `F × F`.
    have hsum_tail := Finset.sum_le_sum hbound_tail
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum_tail
    have hsymm_eq :
        (∑ i ∈ F, r i ^ 2 * ∑ j ∈ F, (lam j - lam i) * w i j) ≤
          ∑ i ∈ F, r i * ∑ j ∈ F, (lam j - lam i) ^ 2 * w i j := by
      have h1 : (∑ i ∈ F, r i ^ 2 * ∑ j ∈ F, (lam j - lam i) * w i j) =
          ∑ i ∈ F, ∑ j ∈ F, r i ^ 2 * (lam j - lam i) * w i j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have h2 : (∑ i ∈ F, r i * ∑ j ∈ F, (lam j - lam i) ^ 2 * w i j) =
          ∑ i ∈ F, ∑ j ∈ F, r i * (lam j - lam i) ^ 2 * w i j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2]
      have hswap1 : (∑ i ∈ F, ∑ j ∈ F, r i ^ 2 * (lam j - lam i) * w i j) =
          ∑ i ∈ F, ∑ j ∈ F, -(r j ^ 2 * (lam j - lam i) * w i j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hw_symm j i]; ring
      have hswap2 : (∑ i ∈ F, ∑ j ∈ F, r i * (lam j - lam i) ^ 2 * w i j) =
          ∑ i ∈ F, ∑ j ∈ F, r j * (lam j - lam i) ^ 2 * w i j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hw_symm j i]; ring
      have havg1 : 2 * (∑ i ∈ F, ∑ j ∈ F, r i ^ 2 * (lam j - lam i) * w i j) =
          ∑ i ∈ F, ∑ j ∈ F, (r i ^ 2 - r j ^ 2) * (lam j - lam i) * w i j := by
        calc 2 * (∑ i ∈ F, ∑ j ∈ F, r i ^ 2 * (lam j - lam i) * w i j)
            = (∑ i ∈ F, ∑ j ∈ F, r i ^ 2 * (lam j - lam i) * w i j) +
              (∑ i ∈ F, ∑ j ∈ F, -(r j ^ 2 * (lam j - lam i) * w i j)) := by
              rw [← hswap1]; ring
          _ = ∑ i ∈ F, ∑ j ∈ F, (r i ^ 2 - r j ^ 2) * (lam j - lam i) * w i j := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
      have havg2 : 2 * (∑ i ∈ F, ∑ j ∈ F, r i * (lam j - lam i) ^ 2 * w i j) =
          ∑ i ∈ F, ∑ j ∈ F, (r i + r j) * (lam j - lam i) ^ 2 * w i j := by
        calc 2 * (∑ i ∈ F, ∑ j ∈ F, r i * (lam j - lam i) ^ 2 * w i j)
            = (∑ i ∈ F, ∑ j ∈ F, r i * (lam j - lam i) ^ 2 * w i j) +
              (∑ i ∈ F, ∑ j ∈ F, r j * (lam j - lam i) ^ 2 * w i j) := by
              rw [← hswap2]; ring
          _ = ∑ i ∈ F, ∑ j ∈ F, (r i + r j) * (lam j - lam i) ^ 2 * w i j := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
      have hpt : ∀ i ∈ F, ∀ j ∈ F,
          (r i ^ 2 - r j ^ 2) * (lam j - lam i) * w i j ≤
            (r i + r j) * (lam j - lam i) ^ 2 * w i j := by
        intro i _ j _
        have hfac : (r i ^ 2 - r j ^ 2) * (lam j - lam i) * w i j =
            (r i + r j) * ((r i - r j) * (lam j - lam i)) * w i j := by ring
        rw [hfac]
        have hlip : (r i - r j) * (lam j - lam i) ≤ (lam j - lam i) ^ 2 := by
          -- `r i - r j = max (z - lam i) 0 - max (z - lam j) 0` is 1-Lipschitz and monotone in `z - lam`
          have h1 : |r i - r j| ≤ |(z - lam i) - (z - lam j)| := abs_max_sub_max_le_abs _ _ 0
          have h2 : (z - lam i) - (z - lam j) = lam j - lam i := by ring
          rw [h2] at h1
          have h3 : (r i - r j) * (lam j - lam i) ≤ |r i - r j| * |lam j - lam i| := by
            rw [← abs_mul]; exact le_abs_self _
          calc (r i - r j) * (lam j - lam i)
              ≤ |r i - r j| * |lam j - lam i| := h3
            _ ≤ |lam j - lam i| * |lam j - lam i| :=
                mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
            _ = (lam j - lam i) ^ 2 := by rw [← sq, sq_abs]
        have hrnn : 0 ≤ r i + r j := add_nonneg (le_max_right _ _) (le_max_right _ _)
        nlinarith [hw_nn i j, mul_nonneg hrnn (hw_nn i j)]
      have hsum_le : (∑ i ∈ F, ∑ j ∈ F, (r i ^ 2 - r j ^ 2) * (lam j - lam i) * w i j) ≤
          ∑ i ∈ F, ∑ j ∈ F, (r i + r j) * (lam j - lam i) ^ 2 * w i j :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpt i hi j hj
      linarith
    have hcore : (p : ℝ) * ∑ i ∈ F, r i ^ 2 ≤ 4 * ∑ i ∈ F, lam i * r i := by
      have h1 : (∑ i ∈ F, r i ^ 2) * (p : ℝ) ≤ ∑ i ∈ F, r i * (4 * lam i) := by linarith
      have h2 : (∑ i ∈ F, r i * (4 * lam i)) = 4 * ∑ i ∈ F, lam i * r i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hid : ∑ i ∈ F, lam i * r i = z * (∑ i ∈ F, r i) - ∑ i ∈ F, r i ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hle : z ≤ lam i
      · have : r i = 0 := max_eq_right (sub_nonpos.mpr hle)
        simp [this]
      · push Not at hle
        have : r i = z - lam i := max_eq_left (sub_nonneg.mpr (le_of_lt hle))
        rw [this]; ring
    rw [hR2, hR1]
    linarith
  -- Step 3: conclude monotonicity of `normRieszMean 2 S` on `(0, ∞)` by derivative sign on `[z1, z2]`.
  intro z1 hz1 z2 hz2 hz12
  rcases eq_or_lt_of_le hz12 with rfl | hlt
  · exact le_rfl
  · rcases (tendsto_atTop.mp htend z2).exists_forall_of_atTop with ⟨N, hN⟩
    let F : Finset ℕ := Finset.range N
    let q : ℝ := 2 + (p : ℝ) / 2
    let g : ℝ → ℝ := fun z => (∑ i ∈ F, (max (z - dirichletEig0 S i) 0) ^ 2) / z ^ q
    have hEq : ∀ z ∈ Set.Icc z1 z2, rieszMean 2 S z = ∑ i ∈ F, (max (z - dirichletEig0 S i) 0) ^ 2 := by
      intro z hz
      unfold rieszMean
      rw [if_neg hSne]
      have hts : (∑' k : ℕ, (max (z - dirichletEig0 S k) 0) ^ (2 : ℝ)) =
          ∑ k ∈ F, (max (z - dirichletEig0 S k) 0) ^ (2 : ℝ) :=
        tsum_eq_sum fun k hk => by
          have hge : N ≤ k := by simpa [F, Finset.mem_range] using hk
          have hle : z ≤ dirichletEig0 S k := le_trans hz.2 (hN k hge)
          rw [max_eq_right (sub_nonpos.mpr hle), Real.zero_rpow two_ne_zero]
      rw [hts]
      exact Finset.sum_congr rfl fun i _ => Real.rpow_two _
    have hEq1 : ∀ z ∈ Set.Icc z1 z2, rieszMean 1 S z = ∑ i ∈ F, max (z - dirichletEig0 S i) 0 := by
      intro z hz
      unfold rieszMean
      rw [if_neg hSne]
      have hts : (∑' k : ℕ, (max (z - dirichletEig0 S k) 0) ^ (1 : ℝ)) =
          ∑ k ∈ F, (max (z - dirichletEig0 S k) 0) ^ (1 : ℝ) :=
        tsum_eq_sum fun k hk => by
          have hge : N ≤ k := by simpa [F, Finset.mem_range] using hk
          have hle : z ≤ dirichletEig0 S k := le_trans hz.2 (hN k hge)
          rw [max_eq_right (sub_nonpos.mpr hle), Real.zero_rpow one_ne_zero]
      rw [hts]
      exact Finset.sum_congr rfl fun i _ => Real.rpow_one _
    have hg_deriv : ∀ z ∈ Set.Icc z1 z2,
        HasDerivAt g
          (((2 * ∑ i ∈ F, max (z - dirichletEig0 S i) 0) * z ^ q -
            (∑ i ∈ F, (max (z - dirichletEig0 S i) 0) ^ 2) * (q * z ^ (q - 1))) /
            (z ^ q) ^ 2) z := by
      intro z hz
      have hz_pos : 0 < z := lt_of_lt_of_le hz1 hz.1
      have hnum : HasDerivAt (fun x => ∑ i ∈ F, (max (x - dirichletEig0 S i) 0) ^ 2)
          (2 * ∑ i ∈ F, max (z - dirichletEig0 S i) 0) z := by
        have hsum := HasDerivAt.fun_sum (u := F) fun i _ => hasDerivAt_max_sub_sq (dirichletEig0 S i) z
        rwa [← Finset.mul_sum] at hsum
      have hden : HasDerivAt (fun x => x ^ q) (q * z ^ (q - 1)) z := by
        simpa [mul_one] using (hasDerivAt_id z).rpow_const (Or.inl (ne_of_gt hz_pos))
      exact hnum.div hden (ne_of_gt (Real.rpow_pos_of_pos hz_pos q))
    have hg_mono : MonotoneOn g (Set.Icc z1 z2) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc z1 z2)
      · exact fun z hz => (hg_deriv z hz).continuousAt.continuousWithinAt
      · exact fun z hz => (hg_deriv z (interior_subset hz)).differentiableAt.differentiableWithinAt
      · intro z hz
        have hz_mem : z ∈ Set.Icc z1 z2 := interior_subset hz
        have hz_pos : 0 < z := lt_of_lt_of_le hz1 hz_mem.1
        rw [(hg_deriv z hz_mem).deriv]
        apply div_nonneg _ (sq_nonneg _)
        have hy := hyang z hz_pos
        rw [hEq z hz_mem, hEq1 z hz_mem] at hy
        have hzpow : z ^ q = z * z ^ (q - 1) := by
          have h1 : z ^ ((1 : ℝ) + (q - 1)) = z ^ (1 : ℝ) * z ^ (q - 1) :=
            Real.rpow_add hz_pos 1 (q - 1)
          rw [Real.rpow_one, add_sub_cancel] at h1
          exact h1
        rw [hzpow]
        have hzp_pos : 0 ≤ z ^ (q - 1) := Real.rpow_nonneg (le_of_lt hz_pos) _
        have hnum_nn : 0 ≤ (2 * (∑ i ∈ F, max (z - dirichletEig0 S i) 0) * z -
            (∑ i ∈ F, (max (z - dirichletEig0 S i) 0) ^ 2) * q) * z ^ (q - 1) := by
          apply mul_nonneg _ hzp_pos
          dsimp only [q]
          linarith
        linarith
    have hgle : g z1 ≤ g z2 := hg_mono ⟨le_rfl, hz12⟩ ⟨hz12, le_rfl⟩ hz12
    unfold normRieszMean
    rw [hEq z1 ⟨le_rfl, hz12⟩, hEq z2 ⟨hz12, le_rfl⟩]
    have hden_pos : 0 < weylConst 2 p * vol S := mul_pos hL_pos hvol_pos
    have hrw1 : (∑ i ∈ F, (max (z1 - dirichletEig0 S i) 0) ^ 2) /
        (weylConst 2 p * vol S * z1 ^ q) = (weylConst 2 p * vol S)⁻¹ * g z1 := by
      dsimp only [g]
      have h1 : weylConst 2 p * vol S ≠ 0 := ne_of_gt hden_pos
      have h2 : z1 ^ q ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hz1 q)
      field_simp [h1, h2]
    have hrw2 : (∑ i ∈ F, (max (z2 - dirichletEig0 S i) 0) ^ 2) /
        (weylConst 2 p * vol S * z2 ^ q) = (weylConst 2 p * vol S)⁻¹ * g z2 := by
      dsimp only [g]
      have h1 : weylConst 2 p * vol S ≠ 0 := ne_of_gt hden_pos
      have h2 : z2 ^ q ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hz2 q)
      field_simp [h1, h2]
    change (∑ i ∈ F, (max (z1 - dirichletEig0 S i) 0) ^ 2) / (weylConst 2 p * vol S * z1 ^ q) ≤
      (∑ i ∈ F, (max (z2 - dirichletEig0 S i) 0) ^ 2) / (weylConst 2 p * vol S * z2 ^ q)
    rw [hrw1, hrw2]
    exact mul_le_mul_of_nonneg_left hgle (inv_nonneg.mpr (le_of_lt hden_pos))

/-! ## 4. Gamma integrals, Laplace transform bound (2.3), Chebyshev and Chernoff tails -/

private lemma dirichletEig0_nonneg_aux {p : ℕ} (S : Set (Euc p)) (k : ℕ) :
    0 ≤ dirichletEig0 S k := by
  unfold dirichletEig0
  apply Real.sInf_nonneg
  rintro m ⟨V, hVle, hVdim, hVbd⟩
  have hne : ∃ u : V, u ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : Subsingleton V := ⟨fun a b => by rw [hall a, hall b]⟩
    have h0 : Module.finrank ℝ V = 0 := Module.finrank_zero_of_subsingleton
    omega
  rcases hne with ⟨⟨u, huV⟩, hu_ne⟩
  have hu_ne0 : u ≠ 0 := fun h => hu_ne (Subtype.ext h)
  have hu_test := hVle huV
  rcases hu_test with ⟨hu_smooth, hu_supp, _⟩
  have hcont : Continuous fun x : Euc p => (u x) ^ 2 := hu_smooth.continuous.pow 2
  have hsupp : HasCompactSupport fun x : Euc p => (u x) ^ 2 :=
    hu_supp.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hint : Integrable fun x : Euc p => (u x) ^ 2 := hcont.integrable_of_hasCompactSupport hsupp
  have hex : ∃ x : Euc p, (u x) ^ 2 ≠ 0 := by
    rcases Function.ne_iff.mp hu_ne0 with ⟨x, hx⟩
    exact ⟨x, pow_ne_zero 2 hx⟩
  rcases hex with ⟨x0, hx0⟩
  have hmass_pos : 0 < mass u := by
    unfold mass
    exact hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hsupp (fun x => sq_nonneg _) hx0
  have henergy_nn : 0 ≤ energy u := by
    unfold energy
    exact integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hbd := hVbd u huV
  nlinarith

private lemma integral_Ioi_rpow_exp_mul {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    (∫ u in Set.Ioi (0 : ℝ), u ^ (α - 1) * Real.exp (-t * u)) = t ^ (-α) * Real.Gamma α := by
  let g : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator (fun v => v ^ (α - 1) * Real.exp (-v))
  have hcomp := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume) g t (hR := le_of_lt ht)
  rw [Module.finrank_self, pow_one, smul_eq_mul] at hcomp
  have hlhs : ∫ u, g (t * u) = t ^ (α - 1) * ∫ u in Set.Ioi (0 : ℝ), u ^ (α - 1) * Real.exp (-t * u) := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_indicator measurableSet_Ioi]
    congr 1; ext u
    dsimp only [g]
    have hmem : t * u ∈ Set.Ioi (0 : ℝ) ↔ u ∈ Set.Ioi (0 : ℝ) := by
      simp only [Set.mem_Ioi]; exact mul_pos_iff_of_pos_left ht
    by_cases hu : u ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem (hmem.mpr hu), Set.indicator_of_mem hu]
      rw [Real.mul_rpow (le_of_lt ht) (le_of_lt hu)]
      ring_nf
    · rw [Set.indicator_of_notMem (mt hmem.mp hu), Set.indicator_of_notMem hu]
  have hrhs : ∫ v, g v = Real.Gamma α := by
    dsimp only [g]
    rw [MeasureTheory.integral_indicator measurableSet_Ioi, Real.Gamma_eq_integral hα]
    congr 1; ext v; ring
  have hsmul : (fun u => g (t • u)) = (fun u => g (t * u)) := by ext u; rfl
  rw [hsmul, hlhs, hrhs] at hcomp
  have htp : 0 < t ^ (α - 1) := Real.rpow_pos_of_pos ht _
  have heq : ∫ u in Set.Ioi (0 : ℝ), u ^ (α - 1) * Real.exp (-t * u) =
      (t ^ (α - 1))⁻¹ * (t⁻¹ * Real.Gamma α) := by
    have := congrArg (fun z => (t ^ (α - 1))⁻¹ * z) hcomp
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt htp), one_mul] at this
    exact this
  rw [heq, ← mul_assoc]
  congr 1
  rw [← Real.rpow_neg (le_of_lt ht), ← Real.rpow_neg_one t, ← Real.rpow_add ht]
  congr 1; ring

private lemma integrableOn_rpow_exp_mul {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    IntegrableOn (fun u : ℝ => u ^ (α - 1) * Real.exp (-t * u)) (Set.Ioi (0 : ℝ)) volume := by
  have hG : IntegrableOn (fun v : ℝ => Real.exp (-v) * v ^ (α - 1)) (Set.Ioi (0 : ℝ)) volume :=
    Real.GammaIntegral_convergent hα
  have hG' : IntegrableOn (fun v : ℝ => v ^ (α - 1) * Real.exp (-v)) (Set.Ioi (0 : ℝ)) volume :=
    hG.congr_fun (fun v _ => mul_comm _ _) measurableSet_Ioi
  have hind : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun v => v ^ (α - 1) * Real.exp (-v))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hG'
  have hcomp : Integrable (fun u : ℝ =>
      (Set.Ioi (0 : ℝ)).indicator (fun v => v ^ (α - 1) * Real.exp (-v)) (t * u)) volume :=
    hind.comp_mul_left' (ne_of_gt ht)
  have hscale : Integrable (fun u : ℝ =>
      (t ^ (α - 1))⁻¹ * (Set.Ioi (0 : ℝ)).indicator (fun v => v ^ (α - 1) * Real.exp (-v)) (t * u)) volume :=
    hcomp.const_mul _
  refine (integrable_indicator_iff measurableSet_Ioi).mp ?_
  refine hscale.congr (Eventually.of_forall fun u => ?_)
  have hmem : t * u ∈ Set.Ioi (0 : ℝ) ↔ u ∈ Set.Ioi (0 : ℝ) := by
    simp only [Set.mem_Ioi]; exact mul_pos_iff_of_pos_left ht
  by_cases hu : u ∈ Set.Ioi (0 : ℝ)
  · dsimp only
    rw [Set.indicator_of_mem (hmem.mpr hu), Set.indicator_of_mem hu]
    rw [Real.mul_rpow (le_of_lt ht) (le_of_lt hu)]
    have htp : t ^ (α - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ht _)
    have hmul : -(t * u) = -t * u := by ring
    rw [hmul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ htp, one_mul]
  · dsimp only
    rw [Set.indicator_of_notMem (mt hmem.mp hu), Set.indicator_of_notMem hu, mul_zero]

private lemma integral_Ioi_rpow_exp_mul_tail {b t T : ℝ} (hb : 0 < b) (ht : 0 < t) (hT : 0 ≤ T) :
    (∫ z in Set.Ioi T, z ^ (b - 1) * Real.exp (-t * z)) =
      t ^ (-b) * Real.Gamma b * gammaUpperTail b (t * T) := by
  unfold gammaUpperTail
  have hGne : Real.Gamma b ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hb)
  rw [mul_assoc, mul_inv_cancel_left₀ hGne]
  let g : ℝ → ℝ := (Set.Ioi (t * T)).indicator (fun v => v ^ (b - 1) * Real.exp (-v))
  have hcomp := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume) g t (hR := le_of_lt ht)
  rw [Module.finrank_self, pow_one, smul_eq_mul] at hcomp
  have hlhs : ∫ z, g (t * z) = t ^ (b - 1) * ∫ z in Set.Ioi T, z ^ (b - 1) * Real.exp (-t * z) := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_indicator measurableSet_Ioi]
    congr 1; ext z
    dsimp only [g]
    have hmem : t * z ∈ Set.Ioi (t * T) ↔ z ∈ Set.Ioi T := by
      simp only [Set.mem_Ioi]; exact mul_lt_mul_iff_right₀ ht
    by_cases hz : z ∈ Set.Ioi T
    · rw [Set.indicator_of_mem (hmem.mpr hz), Set.indicator_of_mem hz]
      have hz0 : 0 ≤ z := le_trans hT (le_of_lt hz)
      rw [Real.mul_rpow (le_of_lt ht) hz0]
      ring_nf
    · rw [Set.indicator_of_notMem (mt hmem.mp hz), Set.indicator_of_notMem hz]
  have hrhs : ∫ v, g v = ∫ v in Set.Ioi (t * T), v ^ (b - 1) * Real.exp (-v) :=
    MeasureTheory.integral_indicator measurableSet_Ioi
  have hsmul : (fun z => g (t • z)) = (fun z => g (t * z)) := by ext z; rfl
  rw [hsmul, hlhs, hrhs] at hcomp
  have htp : 0 < t ^ (b - 1) := Real.rpow_pos_of_pos ht _
  have heq : ∫ z in Set.Ioi T, z ^ (b - 1) * Real.exp (-t * z) =
      (t ^ (b - 1))⁻¹ * (t⁻¹ * ∫ v in Set.Ioi (t * T), v ^ (b - 1) * Real.exp (-v)) := by
    have := congrArg (fun z => (t ^ (b - 1))⁻¹ * z) hcomp
    rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt htp), one_mul] at this
    exact this
  rw [heq, ← mul_assoc]
  congr 1
  rw [← Real.rpow_neg (le_of_lt ht), ← Real.rpow_neg_one t, ← Real.rpow_add ht]
  congr 1; ring

private lemma integral_Ioi_max_sub_rpow_exp {q lam t : ℝ} (hq : 0 < q) (hlam : 0 ≤ lam) (ht : 0 < t) :
    (∫ z in Set.Ioi (0 : ℝ), (max (z - lam) 0) ^ q * Real.exp (-t * z)) =
      Real.Gamma (q + 1) * t ^ (-(q + 1)) * Real.exp (-t * lam) := by
  have hzero : (∫ z in Set.Ioi (0 : ℝ), (max (z - lam) 0) ^ q * Real.exp (-t * z)) =
      ∫ z in Set.Ioi lam, (z - lam) ^ q * Real.exp (-t * z) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    congr 1; ext z
    by_cases hz : lam < z
    · have hz0 : 0 < z := lt_of_le_of_lt hlam hz
      rw [Set.indicator_of_mem (show z ∈ Set.Ioi (0 : ℝ) from hz0),
        Set.indicator_of_mem (show z ∈ Set.Ioi lam from hz),
        max_eq_left (sub_nonneg.mpr (le_of_lt hz))]
    · rw [Set.indicator_of_notMem (show z ∉ Set.Ioi lam from hz)]
      by_cases hz0 : 0 < z
      · rw [Set.indicator_of_mem (show z ∈ Set.Ioi (0 : ℝ) from hz0)]
        have hle : z ≤ lam := le_of_not_gt hz
        rw [max_eq_right (sub_nonpos.mpr hle), Real.zero_rpow (ne_of_gt hq), zero_mul]
      · rw [Set.indicator_of_notMem (show z ∉ Set.Ioi (0 : ℝ) from hz0)]
  rw [hzero]
  let g : ℝ → ℝ := (Set.Ioi (0 : ℝ)).indicator (fun u => u ^ q * Real.exp (-t * (u + lam)))
  have htrans := MeasureTheory.integral_add_right_eq_self (μ := volume) g (-lam)
  have hlhs : ∫ z, g (z + -lam) = ∫ z in Set.Ioi lam, (z - lam) ^ q * Real.exp (-t * z) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    congr 1; ext z
    dsimp only [g]
    have hmem : z + -lam ∈ Set.Ioi (0 : ℝ) ↔ z ∈ Set.Ioi lam := by
      simp only [Set.mem_Ioi]; constructor <;> intro h <;> linarith
    by_cases hz : z ∈ Set.Ioi lam
    · rw [Set.indicator_of_mem (hmem.mpr hz), Set.indicator_of_mem hz]
      congr 1 <;> ring_nf
    · rw [Set.indicator_of_notMem (mt hmem.mp hz), Set.indicator_of_notMem hz]
  have hrhs : ∫ u, g u = Real.exp (-t * lam) *
      ∫ u in Set.Ioi (0 : ℝ), u ^ ((q + 1) - 1) * Real.exp (-t * u) := by
    dsimp only [g]
    rw [MeasureTheory.integral_indicator measurableSet_Ioi, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [add_sub_cancel_right]
    have hexp : Real.exp (-t * (u + lam)) = Real.exp (-t * lam) * Real.exp (-t * u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [← hlhs, htrans, hrhs, integral_Ioi_rpow_exp_mul (by linarith) ht]
  ring

/-- Gamma-density Laplace transform bound (2.3): for every `q ≥ 2`, `S` bounded open in `ℝ^p`,
`T > 0`, `t > 0`,
`M_q(S, T) * P(G_{q + p/2 + 1} ≥ t T) ≤ Z_S(t)`. -/
theorem normRieszMean_mul_gammaTail_le_normHeatTrace (hBLY : BerezinLiYau) (hHH : HarrellHermiThm21)
    {p : ℕ} (hp : 1 ≤ p) {q : ℝ} (hq : 2 ≤ q) {S : Set (Euc p)} (hS : IsBoundedPosOpen S)
    {T t : ℝ} (hT : 0 < T) (ht : 0 < t) :
    normRieszMean q S T * gammaUpperTail (q + (p : ℝ) / 2 + 1) (t * T) ≤ normHeatTrace S t := by
  have hSfin : IsFiniteVolOpen S := hS.isFiniteVolOpen
  have hvol_pos : 0 < vol S := hSfin.vol_pos
  have hSne : S ≠ ∅ := by
    intro hempty
    have h0 := hS.2.2; rw [hempty, measure_empty] at h0; exact lt_irrefl _ h0
  have hq_pos : 0 < q := by linarith
  have hb_pos : 0 < q + (p : ℝ) / 2 + 1 := by positivity
  have hL_pos : 0 < weylConst q p := weylConst_pos (by linarith) p
  have htend : Tendsto (dirichletEig0 S) atTop atTop :=
    dirichletEig0_tendsto_atTop hBLY hp hSfin
  -- Step 1: exact Laplace identity `∫_{0}^∞ R_q(S, z) e^{-tz} dz = Γ(q+1) t^{-(q+1)} Tr e^{-t A_S}`
  -- via Tonelli in `ENNReal` (`lintegral_tsum`).
  have hmeas_term : ∀ k : ℕ, Measurable fun z : ℝ =>
      ENNReal.ofReal ((max (z - dirichletEig0 S k) 0) ^ q * Real.exp (-t * z)) := fun k =>
    (((((measurable_id.sub measurable_const).max measurable_const).pow_const q).mul
      ((measurable_const.mul measurable_id).exp)).ennreal_ofReal)
  have hfin_sum : ∀ z : ℝ,
      ENNReal.ofReal (rieszMean q S z * Real.exp (-t * z)) =
        ∑' k : ℕ, ENNReal.ofReal ((max (z - dirichletEig0 S k) 0) ^ q * Real.exp (-t * z)) := by
    intro z
    unfold rieszMean
    rw [if_neg hSne]
    rcases (tendsto_atTop.mp htend z).exists_forall_of_atTop with ⟨N, hN⟩
    have hzero : ∀ k, k ∉ Finset.range N → (max (z - dirichletEig0 S k) 0) ^ q = 0 := by
      intro k hk
      have hge : N ≤ k := by simpa [Finset.mem_range] using hk
      rw [max_eq_right (sub_nonpos.mpr (hN k hge)), Real.zero_rpow (ne_of_gt hq_pos)]
    rw [tsum_eq_sum (s := Finset.range N) hzero, Finset.sum_mul]
    rw [tsum_eq_sum (s := Finset.range N) (fun k hk => by rw [hzero k hk, zero_mul, ENNReal.ofReal_zero])]
    exact ENNReal.ofReal_sum_of_nonneg fun k _ =>
      mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (le_of_lt (Real.exp_pos _))
  have hlint_eq :
      (∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (rieszMean q S z * Real.exp (-t * z))) =
        ∑' k : ℕ, ENNReal.ofReal
          (Real.Gamma (q + 1) * t ^ (-(q + 1)) * Real.exp (-t * dirichletEig0 S k)) := by
    simp_rw [hfin_sum]
    rw [lintegral_tsum fun k => (hmeas_term k).aemeasurable]
    congr 1; ext k
    have hlam_nn : 0 ≤ dirichletEig0 S k := dirichletEig0_nonneg_aux S k
    have hint_k : IntegrableOn (fun z : ℝ => (max (z - dirichletEig0 S k) 0) ^ q * Real.exp (-t * z))
        (Set.Ioi (0 : ℝ)) volume := by
      have hdom := integrableOn_rpow_exp_mul (α := q + 1) (by linarith) ht
      refine hdom.mono' (((((measurable_id.sub measurable_const).max measurable_const).pow_const q).mul
        ((measurable_const.mul measurable_id).exp)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (le_of_lt (Real.exp_pos _))),
        add_sub_cancel_right]
      apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
      exact Real.rpow_le_rpow (le_max_right _ _) (max_le (by linarith) (le_of_lt hz)) (le_of_lt hq_pos)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k
      (Eventually.of_forall fun z => mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (le_of_lt (Real.exp_pos _)))]
    rw [integral_Ioi_max_sub_rpow_exp hq_pos hlam_nn ht]
  -- Step 2: BLY gives finiteness of the LHS integral, hence `Summable` of the RHS and exact `toReal` equality.
  have hmeas_R : Measurable (fun z : ℝ => rieszMean q S z * Real.exp (-t * z)) := by
    have hR : Measurable (fun z : ℝ => rieszMean q S z) := by
      have heq : (fun z : ℝ => rieszMean q S z) =
          fun z : ℝ => (⨆ N : ℕ, ∑ k ∈ Finset.range N,
            ENNReal.ofReal ((max (z - dirichletEig0 S k) 0) ^ q)).toReal := by
        ext z
        unfold rieszMean; rw [if_neg hSne]
        rw [← ENNReal.tsum_eq_iSup_nat]
        rcases (tendsto_atTop.mp htend z).exists_forall_of_atTop with ⟨N, hN⟩
        have hzero : ∀ k, k ∉ Finset.range N → (max (z - dirichletEig0 S k) 0) ^ q = 0 := by
          intro k hk
          rw [max_eq_right (sub_nonpos.mpr (hN k (by simpa [Finset.mem_range] using hk))),
            Real.zero_rpow (ne_of_gt hq_pos)]
        rw [tsum_eq_sum (s := Finset.range N) hzero,
          tsum_eq_sum (s := Finset.range N) (fun k hk => by rw [hzero k hk, ENNReal.ofReal_zero]),
          ← ENNReal.ofReal_sum_of_nonneg (fun k _ => Real.rpow_nonneg (le_max_right _ _) _),
          ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (le_max_right _ _) _)]
      rw [heq]
      exact (Measurable.iSup fun N => Finset.measurable_sum _ fun k _ =>
        (((measurable_id.sub measurable_const).max measurable_const).pow_const q).ennreal_ofReal).ennreal_toReal
    exact hR.mul (measurable_const.mul measurable_id).exp
  have hint_R : IntegrableOn (fun z : ℝ => rieszMean q S z * Real.exp (-t * z)) (Set.Ioi (0 : ℝ)) volume := by
    have hdom := (integrableOn_rpow_exp_mul hb_pos ht).const_mul (weylConst q p * vol S)
    refine hdom.mono' hmeas_R.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hRnn : 0 ≤ rieszMean q S z := by
      unfold rieszMean; rw [if_neg hSne]; exact tsum_nonneg fun k => Real.rpow_nonneg (le_max_right _ _) _
    rw [Real.norm_of_nonneg (mul_nonneg hRnn (le_of_lt (Real.exp_pos _))), add_sub_cancel_right]
    have hbly := hBLY hp (by linarith : (1 : ℝ) ≤ q) hSfin hz
    calc rieszMean q S z * Real.exp (-t * z)
        ≤ (weylConst q p * vol S * z ^ (q + (p : ℝ) / 2)) * Real.exp (-t * z) :=
          mul_le_mul_of_nonneg_right hbly (le_of_lt (Real.exp_pos _))
      _ = weylConst q p * vol S * (z ^ (q + (p : ℝ) / 2) * Real.exp (-t * z)) := by ring
  have hRnn : ∀ z : ℝ, 0 ≤ rieszMean q S z * Real.exp (-t * z) := fun z =>
    mul_nonneg (by unfold rieszMean; rw [if_neg hSne]; exact tsum_nonneg fun k => Real.rpow_nonneg (le_max_right _ _) _)
      (le_of_lt (Real.exp_pos _))
  have hlint_lt : (∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (rieszMean q S z * Real.exp (-t * z))) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_R (Eventually.of_forall hRnn)]
    exact ENNReal.ofReal_lt_top
  have htsum_ne_top : (∑' k : ℕ, ENNReal.ofReal
      (Real.Gamma (q + 1) * t ^ (-(q + 1)) * Real.exp (-t * dirichletEig0 S k))) ≠ ⊤ := by
    rw [← hlint_eq]; exact ne_of_lt hlint_lt
  have hsumm_scaled : Summable fun k : ℕ =>
      Real.Gamma (q + 1) * t ^ (-(q + 1)) * Real.exp (-t * dirichletEig0 S k) := by
    have hnn : ∀ k, 0 ≤ Real.Gamma (q + 1) * t ^ (-(q + 1)) * Real.exp (-t * dirichletEig0 S k) := fun k =>
      mul_nonneg (mul_nonneg (le_of_lt (Real.Gamma_pos_of_pos (by linarith)))
        (le_of_lt (Real.rpow_pos_of_pos ht _))) (le_of_lt (Real.exp_pos _))
    exact ENNReal.summable_toReal htsum_ne_top |>.congr fun k => ENNReal.toReal_ofReal (hnn k)
  have hlaplace : (∫ z in Set.Ioi (0 : ℝ), rieszMean q S z * Real.exp (-t * z)) =
      Real.Gamma (q + 1) * t ^ (-(q + 1)) * heatTrace S t := by
    have hnn_k : ∀ k : ℕ, 0 ≤ Real.Gamma (q + 1) * t ^ (-(q + 1)) * Real.exp (-t * dirichletEig0 S k) := fun k =>
      mul_nonneg (mul_nonneg (le_of_lt (Real.Gamma_pos_of_pos (by linarith)))
        (le_of_lt (Real.rpow_pos_of_pos ht _))) (le_of_lt (Real.exp_pos _))
    have h1 := congrArg ENNReal.toReal hlint_eq
    rw [← ofReal_integral_eq_lintegral_ofReal hint_R (Eventually.of_forall hRnn),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun z _ => hRnn z),
      ← ENNReal.ofReal_tsum_of_nonneg hnn_k hsumm_scaled,
      ENNReal.toReal_ofReal (tsum_nonneg hnn_k)] at h1
    rw [tsum_mul_left] at h1
    unfold heatTrace
    rw [if_neg hSne]
    exact h1
  -- Step 3: restrict `(0, ∞)` to `(T, ∞)` and use Harrell–Hermi monotonicity `M_q(S, T) ≤ M_q(S, z)`.
  have hint_tail : IntegrableOn (fun z : ℝ => z ^ (q + (p : ℝ) / 2) * Real.exp (-t * z))
      (Set.Ioi T) volume := by
    have h1 := (integrableOn_rpow_exp_mul hb_pos ht).mono_set (Set.Ioi_subset_Ioi (le_of_lt hT))
    exact h1.congr_fun (fun z _ => by rw [add_sub_cancel_right]) measurableSet_Ioi
  have hmono_int :
      normRieszMean q S T * (weylConst q p * vol S) *
        (∫ z in Set.Ioi T, z ^ (q + (p : ℝ) / 2) * Real.exp (-t * z)) ≤
      ∫ z in Set.Ioi (0 : ℝ), rieszMean q S z * Real.exp (-t * z) := by
    calc normRieszMean q S T * (weylConst q p * vol S) *
            (∫ z in Set.Ioi T, z ^ (q + (p : ℝ) / 2) * Real.exp (-t * z))
        = ∫ z in Set.Ioi T, normRieszMean q S T * (weylConst q p * vol S) *
            (z ^ (q + (p : ℝ) / 2) * Real.exp (-t * z)) := by
          rw [MeasureTheory.integral_const_mul]
      _ ≤ ∫ z in Set.Ioi T, rieszMean q S z * Real.exp (-t * z) := by
          refine setIntegral_mono_on (hint_tail.const_mul _)
            (hint_R.mono_set (Set.Ioi_subset_Ioi (le_of_lt hT))) measurableSet_Ioi fun z hz => ?_
          have hz_pos : 0 < z := lt_trans hT hz
          have hMle : normRieszMean q S T ≤ normRieszMean q S z :=
            hHH hp hq hS hT hz_pos (le_of_lt hz)
          have hden_pos : 0 < weylConst q p * vol S * z ^ (q + (p : ℝ) / 2) :=
            mul_pos (mul_pos hL_pos hvol_pos) (Real.rpow_pos_of_pos hz_pos _)
          have hR_eq : normRieszMean q S z * (weylConst q p * vol S * z ^ (q + (p : ℝ) / 2)) =
              rieszMean q S z := by
            unfold normRieszMean
            exact div_mul_cancel₀ _ (ne_of_gt hden_pos)
          have h1 : normRieszMean q S T * (weylConst q p * vol S * z ^ (q + (p : ℝ) / 2)) ≤
              rieszMean q S z := by
            rw [← hR_eq]
            exact mul_le_mul_of_nonneg_right hMle (le_of_lt hden_pos)
          have h2 : normRieszMean q S T * (weylConst q p * vol S) *
              (z ^ (q + (p : ℝ) / 2) * Real.exp (-t * z)) =
              (normRieszMean q S T * (weylConst q p * vol S * z ^ (q + (p : ℝ) / 2))) *
                Real.exp (-t * z) := by ring
          rw [h2]
          exact mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
      _ ≤ ∫ z in Set.Ioi (0 : ℝ), rieszMean q S z * Real.exp (-t * z) :=
          setIntegral_mono_set hint_R (Eventually.of_forall hRnn)
            (Eventually.of_forall fun _ hz => lt_trans hT hz)
  -- Step 4: substitute `integral_Ioi_rpow_exp_mul_tail` and `hlaplace` and simplify!
  have htail_eq : (∫ z in Set.Ioi T, z ^ (q + (p : ℝ) / 2) * Real.exp (-t * z)) =
      t ^ (-(q + (p : ℝ) / 2 + 1)) * Real.Gamma (q + (p : ℝ) / 2 + 1) *
        gammaUpperTail (q + (p : ℝ) / 2 + 1) (t * T) := by
    have h := integral_Ioi_rpow_exp_mul_tail hb_pos ht (le_of_lt hT)
    simpa [add_sub_cancel_right] using h
  rw [htail_eq, hlaplace] at hmono_int
  unfold normHeatTrace
  unfold weylConst at hmono_int
  have hG1 : 0 < Real.Gamma (1 + q) := Real.Gamma_pos_of_pos (by linarith)
  have hG1' : Real.Gamma (q + 1) = Real.Gamma (1 + q) := by rw [add_comm]
  have hGb : 0 < Real.Gamma (q + (p : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos hb_pos
  have hGb' : Real.Gamma (1 + q + (p : ℝ) / 2) = Real.Gamma (q + (p : ℝ) / 2 + 1) := by
    congr 1; ring
  have h4pi : 0 < (4 * Real.pi) ^ ((p : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have h4pit : (4 * Real.pi * t) ^ ((p : ℝ) / 2) =
      (4 * Real.pi) ^ ((p : ℝ) / 2) * t ^ ((p : ℝ) / 2) :=
    Real.mul_rpow (by positivity) (le_of_lt ht)
  have htpow : t ^ (-(q + (p : ℝ) / 2 + 1)) * t ^ ((p : ℝ) / 2) = t ^ (-(q + 1)) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have htp : 0 < t ^ (-(q + 1)) := Real.rpow_pos_of_pos ht _
  have htpd : 0 < t ^ ((p : ℝ) / 2) := Real.rpow_pos_of_pos ht _
  rw [hGb', hG1'] at hmono_int
  -- Cancel `Γ(1 + q)`, `Γ(q + p/2 + 1)`, and `t^{-(q+1)}`!
  have hcoeff_pos : 0 < Real.Gamma (1 + q) * t ^ (-(q + 1)) * vol S /
      ((4 * Real.pi) ^ ((p : ℝ) / 2) * t ^ ((p : ℝ) / 2)) := by positivity
  have hlhs_simp : normRieszMean q S T *
      (Real.Gamma (1 + q) / ((4 * Real.pi) ^ ((p : ℝ) / 2) * Real.Gamma (q + (p : ℝ) / 2 + 1)) *
        vol S) *
      (t ^ (-(q + (p : ℝ) / 2 + 1)) * Real.Gamma (q + (p : ℝ) / 2 + 1) *
        gammaUpperTail (q + (p : ℝ) / 2 + 1) (t * T)) =
      (Real.Gamma (1 + q) * t ^ (-(q + 1)) * vol S /
        ((4 * Real.pi) ^ ((p : ℝ) / 2) * t ^ ((p : ℝ) / 2))) *
      (normRieszMean q S T * gammaUpperTail (q + (p : ℝ) / 2 + 1) (t * T)) := by
    have hGbne : Real.Gamma (q + (p : ℝ) / 2 + 1) ≠ 0 := ne_of_gt hGb
    have h4ne : (4 * Real.pi) ^ ((p : ℝ) / 2) ≠ 0 := ne_of_gt h4pi
    have htne : t ^ ((p : ℝ) / 2) ≠ 0 := ne_of_gt htpd
    have htinv : t ^ (-(q + (p : ℝ) / 2 + 1)) = t ^ (-(q + 1)) / t ^ ((p : ℝ) / 2) := by
      rw [eq_div_iff htne]; exact htpow
    rw [htinv]
    field_simp [hGbne, h4ne, htne]
  have hrhs_simp : Real.Gamma (1 + q) * t ^ (-(q + 1)) * heatTrace S t =
      (Real.Gamma (1 + q) * t ^ (-(q + 1)) * vol S /
        ((4 * Real.pi) ^ ((p : ℝ) / 2) * t ^ ((p : ℝ) / 2))) *
      ((4 * Real.pi * t) ^ ((p : ℝ) / 2) * heatTrace S t / vol S) := by
    rw [h4pit]
    have h4ne : (4 * Real.pi) ^ ((p : ℝ) / 2) ≠ 0 := ne_of_gt h4pi
    have htne : t ^ ((p : ℝ) / 2) ≠ 0 := ne_of_gt htpd
    have hvne : vol S ≠ 0 := ne_of_gt hvol_pos
    field_simp [h4ne, htne, hvne]
  rw [hlhs_simp, hrhs_simp] at hmono_int
  exact le_of_mul_le_mul_left hmono_int hcoeff_pos

private lemma one_sub_gammaUpperTail_eq {b x : ℝ} (hb : 0 < b) (hx0 : 0 ≤ x) :
    1 - gammaUpperTail b x =
      (Real.Gamma b)⁻¹ * ∫ u in Set.Ioc (0 : ℝ) x, u ^ (b - 1) * Real.exp (-u) := by
  unfold gammaUpperTail
  have hGpos : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
  have hint_full : IntegrableOn (fun u : ℝ => u ^ (b - 1) * Real.exp (-u)) (Set.Ioi (0 : ℝ)) volume := by
    simpa [one_mul] using integrableOn_rpow_exp_mul hb zero_lt_one
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) x ∪ Set.Ioi x := by
    ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hu; by_cases h : u ≤ x; exact Or.inl ⟨hu, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hu, _⟩ | hu); exact hu; exact lt_of_le_of_lt hx0 hu
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) x) (Set.Ioi x) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
  have hfull_eq : (∫ u in Set.Ioi (0 : ℝ), u ^ (b - 1) * Real.exp (-u)) = Real.Gamma b := by
    rw [Real.Gamma_eq_integral hb]; congr 1; ext u; ring
  have hadd : (∫ u in Set.Ioc (0 : ℝ) x, u ^ (b - 1) * Real.exp (-u)) +
      (∫ u in Set.Ioi x, u ^ (b - 1) * Real.exp (-u)) = Real.Gamma b := by
    rw [← hfull_eq, hsplit]
    exact (setIntegral_union hdisj measurableSet_Ioi
      (hint_full.mono_set (by rw [hsplit]; exact Set.subset_union_left))
      (hint_full.mono_set (by rw [hsplit]; exact Set.subset_union_right))).symm
  have hGne : Real.Gamma b ≠ 0 := ne_of_gt hGpos
  have h1 : 1 = (Real.Gamma b)⁻¹ * Real.Gamma b := (inv_mul_cancel₀ hGne).symm
  have h2 : (Real.Gamma b)⁻¹ * Real.Gamma b =
      (Real.Gamma b)⁻¹ * (∫ u in Set.Ioc (0 : ℝ) x, u ^ (b - 1) * Real.exp (-u)) +
      (Real.Gamma b)⁻¹ * (∫ u in Set.Ioi x, u ^ (b - 1) * Real.exp (-u)) := by
    rw [← hadd, mul_add]
  linarith

private lemma gammaUpperTail_le_one {b x : ℝ} (hb : 0 < b) (hx0 : 0 ≤ x) :
    gammaUpperTail b x ≤ 1 := by
  have h := one_sub_gammaUpperTail_eq hb hx0
  have hnn : 0 ≤ (Real.Gamma b)⁻¹ * ∫ u in Set.Ioc (0 : ℝ) x, u ^ (b - 1) * Real.exp (-u) := by
    apply mul_nonneg (inv_nonneg.mpr (le_of_lt (Real.Gamma_pos_of_pos hb)))
    exact setIntegral_nonneg measurableSet_Ioc fun u hu =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt hu.1) _) (le_of_lt (Real.exp_pos _))
  linarith

private lemma gammaUpperTail_pos_of_nonneg {b x : ℝ} (hb : 0 < b) (hx0 : 0 ≤ x) :
    0 < gammaUpperTail b x := by
  unfold gammaUpperTail
  apply mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos hb))
  have hint_full : IntegrableOn (fun u : ℝ => u ^ (b - 1) * Real.exp (-u)) (Set.Ioi x) volume := by
    have h := (integrableOn_rpow_exp_mul hb zero_lt_one).mono_set (Set.Ioi_subset_Ioi hx0)
    exact h.congr_fun (fun u _ => by ring_nf) measurableSet_Ioi
  let a : ℝ := x + 1
  have ha_pos : 0 < a := by linarith
  have hsub : Set.Icc a (a + 1) ⊆ Set.Ioi x := fun u hu => by
    simp only [Set.mem_Icc] at hu; simp only [Set.mem_Ioi]; linarith
  have hc_pos : 0 < min (a ^ (b - 1)) ((a + 1) ^ (b - 1)) * Real.exp (-(a + 1)) :=
    mul_pos (lt_min (Real.rpow_pos_of_pos ha_pos _) (Real.rpow_pos_of_pos (by linarith) _))
      (Real.exp_pos _)
  have hlow : min (a ^ (b - 1)) ((a + 1) ^ (b - 1)) * Real.exp (-(a + 1)) ≤
      ∫ u in Set.Icc a (a + 1), u ^ (b - 1) * Real.exp (-u) := by
    have hconst : (∫ _u in Set.Icc a (a + 1),
        min (a ^ (b - 1)) ((a + 1) ^ (b - 1)) * Real.exp (-(a + 1))) =
        min (a ^ (b - 1)) ((a + 1) ^ (b - 1)) * Real.exp (-(a + 1)) := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      simp [a]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := by simp [Real.volume_Icc]))
      (hint_full.mono_set hsub) measurableSet_Icc fun u hu => ?_
    have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
    apply mul_le_mul _ (Real.exp_le_exp.mpr (by linarith [hu.2]))
      (le_of_lt (Real.exp_pos _)) (Real.rpow_nonneg (le_of_lt hu_pos) _)
    by_cases hb1 : 0 ≤ b - 1
    · exact le_trans (min_le_left _ _) (Real.rpow_le_rpow (le_of_lt ha_pos) hu.1 hb1)
    · push Not at hb1
      exact le_trans (min_le_right _ _) (Real.rpow_le_rpow_of_nonpos hu_pos hu.2 (le_of_lt hb1))
  have hmono : (∫ u in Set.Icc a (a + 1), u ^ (b - 1) * Real.exp (-u)) ≤
      ∫ u in Set.Ioi x, u ^ (b - 1) * Real.exp (-u) := by
    refine setIntegral_mono_set hint_full ?_ (Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (Real.rpow_nonneg (le_trans hx0 (le_of_lt hu)) _) (le_of_lt (Real.exp_pos _))
  exact lt_of_lt_of_le hc_pos (le_trans hlow hmono)

/-- Chebyshev lower bound for the gamma upper tail: for `b > 0` and `0 ≤ x < b`,
`1 - b / (b - x)^2 ≤ P(G_b ≥ x)`. -/
theorem gammaUpperTail_ge_chebyshev {b x : ℝ} (hb : 0 < b) (hx0 : 0 ≤ x) (hxb : x < b) :
    1 - b / (b - x) ^ 2 ≤ gammaUpperTail b x := by
  have h1 := one_sub_gammaUpperTail_eq hb hx0
  have hGpos : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
  have hbx_pos : 0 < b - x := sub_pos.mpr hxb
  -- Compute `∫_0^∞ (u - b)^2 u^{b-1} e^{-u} du = b Γ(b)`.
  have hint0 : IntegrableOn (fun u : ℝ => u ^ (b - 1) * Real.exp (-u)) (Set.Ioi (0 : ℝ)) volume := by
    simpa [one_mul] using integrableOn_rpow_exp_mul hb zero_lt_one
  have hint1 : IntegrableOn (fun u : ℝ => u ^ b * Real.exp (-u)) (Set.Ioi (0 : ℝ)) volume := by
    simpa [one_mul, add_sub_cancel_right] using integrableOn_rpow_exp_mul (by linarith : 0 < b + 1) zero_lt_one
  have hint2 : IntegrableOn (fun u : ℝ => u ^ (b + 1) * Real.exp (-u)) (Set.Ioi (0 : ℝ)) volume := by
    have h := integrableOn_rpow_exp_mul (by linarith : 0 < b + 2) zero_lt_one
    refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
    have : b + 2 - 1 = b + 1 := by ring
    rw [this]; ring_nf
  have hvar_eq : (fun u : ℝ => (u - b) ^ 2 * (u ^ (b - 1) * Real.exp (-u))) =ᶠ[ae (volume.restrict (Set.Ioi (0 : ℝ)))]
      (fun u : ℝ => u ^ (b + 1) * Real.exp (-u) - 2 * b * (u ^ b * Real.exp (-u)) +
        b ^ 2 * (u ^ (b - 1) * Real.exp (-u))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : u * u ^ (b - 1) = u ^ b := by
      have := Real.rpow_add hu 1 (b - 1)
      rw [Real.rpow_one, add_sub_cancel] at this; exact this.symm
    have hu2 : u ^ 2 * u ^ (b - 1) = u ^ (b + 1) := by
      have := Real.rpow_add hu 2 (b - 1)
      rw [Real.rpow_two, show (2 : ℝ) + (b - 1) = b + 1 by ring] at this; exact this.symm
    calc (u - b) ^ 2 * (u ^ (b - 1) * Real.exp (-u))
        = (u ^ 2 * u ^ (b - 1) - 2 * b * (u * u ^ (b - 1)) + b ^ 2 * u ^ (b - 1)) * Real.exp (-u) := by ring
      _ = (u ^ (b + 1) - 2 * b * u ^ b + b ^ 2 * u ^ (b - 1)) * Real.exp (-u) := by rw [hu1, hu2]
      _ = u ^ (b + 1) * Real.exp (-u) - 2 * b * (u ^ b * Real.exp (-u)) +
            b ^ 2 * (u ^ (b - 1) * Real.exp (-u)) := by ring
  have hint_var : IntegrableOn (fun u : ℝ => (u - b) ^ 2 * (u ^ (b - 1) * Real.exp (-u)))
      (Set.Ioi (0 : ℝ)) volume :=
    ((hint2.sub (hint1.const_mul (2 * b))).add (hint0.const_mul (b ^ 2))).congr hvar_eq.symm
  have hvar_val : (∫ u in Set.Ioi (0 : ℝ), (u - b) ^ 2 * (u ^ (b - 1) * Real.exp (-u))) =
      b * Real.Gamma b := by
    rw [MeasureTheory.integral_congr_ae hvar_eq]
    have hadd1 := integral_add
      (f := fun u : ℝ => u ^ (b + 1) * Real.exp (-u) - 2 * b * (u ^ b * Real.exp (-u)))
      (g := fun u : ℝ => b ^ 2 * (u ^ (b - 1) * Real.exp (-u)))
      (hint2.sub (hint1.const_mul (2 * b))) (hint0.const_mul (b ^ 2))
    have hsub1 := integral_sub
      (f := fun u : ℝ => u ^ (b + 1) * Real.exp (-u))
      (g := fun u : ℝ => 2 * b * (u ^ b * Real.exp (-u)))
      hint2 (hint1.const_mul (2 * b))
    change ∫ u in Set.Ioi (0 : ℝ),
        ((fun u : ℝ => u ^ (b + 1) * Real.exp (-u) - 2 * b * (u ^ b * Real.exp (-u))) u +
          (fun u : ℝ => b ^ 2 * (u ^ (b - 1) * Real.exp (-u))) u) = b * Real.Gamma b
    rw [hadd1, hsub1, integral_const_mul, integral_const_mul]
    have hI0 : (∫ u in Set.Ioi (0 : ℝ), u ^ (b - 1) * Real.exp (-u)) = Real.Gamma b := by
      simpa [one_mul] using integral_Ioi_rpow_exp_mul hb zero_lt_one
    have hI1 : (∫ u in Set.Ioi (0 : ℝ), u ^ b * Real.exp (-u)) = b * Real.Gamma b := by
      have h := integral_Ioi_rpow_exp_mul (by linarith : 0 < b + 1) zero_lt_one
      rw [Real.Gamma_add_one (ne_of_gt hb)] at h
      simpa [one_mul, add_sub_cancel_right] using h
    have hI2 : (∫ u in Set.Ioi (0 : ℝ), u ^ (b + 1) * Real.exp (-u)) = (b + 1) * (b * Real.Gamma b) := by
      have h := integral_Ioi_rpow_exp_mul (by linarith : 0 < b + 2) zero_lt_one
      have hG : Real.Gamma (b + 2) = (b + 1) * (b * Real.Gamma b) := by
        rw [show b + 2 = (b + 1) + 1 by ring, Real.Gamma_add_one (by positivity),
          Real.Gamma_add_one (ne_of_gt hb)]
      rw [hG] at h
      simpa [one_mul, show b + 2 - 1 = b + 1 by ring] using h
    rw [hI0, hI1, hI2]; ring
  have hcheb : (b - x) ^ 2 * (∫ u in Set.Ioc (0 : ℝ) x, u ^ (b - 1) * Real.exp (-u)) ≤
      b * Real.Gamma b := by
    rw [← hvar_val, ← integral_const_mul]
    calc (∫ u in Set.Ioc (0 : ℝ) x, (b - x) ^ 2 * (u ^ (b - 1) * Real.exp (-u)))
        ≤ ∫ u in Set.Ioc (0 : ℝ) x, (u - b) ^ 2 * (u ^ (b - 1) * Real.exp (-u)) := by
          refine setIntegral_mono_on
            ((hint0.mono_set Set.Ioc_subset_Ioi_self).const_mul _)
            (hint_var.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun u hu => ?_
          apply mul_le_mul_of_nonneg_right _
            (mul_nonneg (Real.rpow_nonneg (le_of_lt hu.1) _) (le_of_lt (Real.exp_pos _)))
          have h1 : b - x ≤ b - u := by linarith [hu.2]
          nlinarith
      _ ≤ ∫ u in Set.Ioi (0 : ℝ), (u - b) ^ 2 * (u ^ (b - 1) * Real.exp (-u)) := by
          refine setIntegral_mono_set hint_var ?_ (Eventually.of_forall Set.Ioc_subset_Ioi_self)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact mul_nonneg (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg (le_of_lt hu) _) (le_of_lt (Real.exp_pos _)))
  have hle : 1 - gammaUpperTail b x ≤ b / (b - x) ^ 2 := by
    rw [h1]
    have hGne : Real.Gamma b ≠ 0 := ne_of_gt hGpos
    have hbx2 : 0 < (b - x) ^ 2 := sq_pos_of_pos hbx_pos
    rw [le_div_iff₀ hbx2]
    calc (Real.Gamma b)⁻¹ * (∫ u in Set.Ioc (0 : ℝ) x, u ^ (b - 1) * Real.exp (-u)) * (b - x) ^ 2
        = (Real.Gamma b)⁻¹ * ((b - x) ^ 2 * ∫ u in Set.Ioc (0 : ℝ) x, u ^ (b - 1) * Real.exp (-u)) := by ring
      _ ≤ (Real.Gamma b)⁻¹ * (b * Real.Gamma b) :=
          mul_le_mul_of_nonneg_left hcheb (inv_nonneg.mpr (le_of_lt hGpos))
      _ = b := by field_simp [hGne]
  linarith

/-- Exponential upper bound for the gamma lower tail at `t = d/4` (used in §6):
there is `c0 > 0` such that for all `d ≥ d0`, `p ∈ {d, d - 4}`, `T ∈ {1, 1 + 4/d}`,
`1 - exp(-c0 * d) ≤ gammaUpperTail (3 + p/2) ((d/4) * T)`. -/
theorem gammaLowerTail_exp_small_convex :
    ∃ (c0 : ℝ) (d0 : ℕ), 0 < c0 ∧ 5 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ p : ℕ, (p = d ∨ p = d - 4) →
        ∀ T : ℝ, (T = 1 ∨ T = 1 + 4 / (d : ℝ)) →
          1 - Real.exp (-c0 * (d : ℝ)) ≤ gammaUpperTail (3 + (p : ℝ) / 2) (((d : ℝ) / 4) * T) := by
  refine ⟨1 / 20, 20, by norm_num, by norm_num, ?_⟩
  intro d hd p hp T hT
  set b : ℝ := 3 + (p : ℝ) / 2
  set x : ℝ := ((d : ℝ) / 4) * T
  have hdR : (20 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hb_pos : 0 < b := by positivity
  have hx0 : 0 ≤ x := by
    rcases hT with rfl | rfl <;> positivity
  have hb_ge : (d : ℝ) / 2 + 1 ≤ b := by
    dsimp only [b]
    rcases hp with rfl | rfl
    · linarith
    · have hpR : ((d - 4 : ℕ) : ℝ) = (d : ℝ) - 4 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hpR]; linarith
  have hx_le : x ≤ (d : ℝ) / 4 + 1 := by
    dsimp only [x]
    rcases hT with rfl | rfl
    · linarith
    · have hdne : (d : ℝ) ≠ 0 := by linarith
      have : (d : ℝ) / 4 * (1 + 4 / (d : ℝ)) = (d : ℝ) / 4 + 1 := by field_simp [hdne]
      linarith
  -- Chernoff bound with `θ = 1`: `1 - gammaUpperTail b x ≤ exp(x) * 2^{-b} = exp(x - b log 2)`.
  have hchern : 1 - gammaUpperTail b x ≤ Real.exp (x - b * Real.log 2) := by
    rw [one_sub_gammaUpperTail_eq hb_pos hx0]
    have hint0 : IntegrableOn (fun u : ℝ => u ^ (b - 1) * Real.exp (-u)) (Set.Ioi (0 : ℝ)) volume := by
      simpa [one_mul] using integrableOn_rpow_exp_mul hb_pos zero_lt_one
    have hint2 : IntegrableOn (fun u : ℝ => u ^ (b - 1) * Real.exp (-2 * u)) (Set.Ioi (0 : ℝ)) volume :=
      integrableOn_rpow_exp_mul hb_pos (by norm_num : (0 : ℝ) < 2)
    have hI2 : (∫ u in Set.Ioi (0 : ℝ), u ^ (b - 1) * Real.exp (-2 * u)) =
        (2 : ℝ) ^ (-b) * Real.Gamma b :=
      integral_Ioi_rpow_exp_mul hb_pos (by norm_num : (0 : ℝ) < 2)
    have hstep : (∫ u in Set.Ioc (0 : ℝ) x, u ^ (b - 1) * Real.exp (-u)) ≤
        Real.exp x * ((2 : ℝ) ^ (-b) * Real.Gamma b) := by
      rw [← hI2, ← integral_const_mul]
      calc (∫ u in Set.Ioc (0 : ℝ) x, u ^ (b - 1) * Real.exp (-u))
          ≤ ∫ u in Set.Ioc (0 : ℝ) x, Real.exp x * (u ^ (b - 1) * Real.exp (-2 * u)) := by
            refine setIntegral_mono_on (hint0.mono_set Set.Ioc_subset_Ioi_self)
              ((hint2.mono_set Set.Ioc_subset_Ioi_self).const_mul _) measurableSet_Ioc fun u hu => ?_
            have h1 : Real.exp (-u) ≤ Real.exp x * Real.exp (-2 * u) := by
              rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hu.2])
            calc u ^ (b - 1) * Real.exp (-u)
                ≤ u ^ (b - 1) * (Real.exp x * Real.exp (-2 * u)) :=
                  mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (le_of_lt hu.1) _)
              _ = Real.exp x * (u ^ (b - 1) * Real.exp (-2 * u)) := by ring
        _ ≤ ∫ u in Set.Ioi (0 : ℝ), Real.exp x * (u ^ (b - 1) * Real.exp (-2 * u)) := by
            refine setIntegral_mono_set (hint2.const_mul _) ?_
              (Eventually.of_forall Set.Ioc_subset_Ioi_self)
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            exact mul_nonneg (le_of_lt (Real.exp_pos _))
              (mul_nonneg (Real.rpow_nonneg (le_of_lt hu) _) (le_of_lt (Real.exp_pos _)))
    have hGpos : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb_pos
    have hGne : Real.Gamma b ≠ 0 := ne_of_gt hGpos
    have hpow : (2 : ℝ) ^ (-b) = Real.exp (-(b * Real.log 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    calc (Real.Gamma b)⁻¹ * ∫ u in Set.Ioc (0 : ℝ) x, u ^ (b - 1) * Real.exp (-u)
        ≤ (Real.Gamma b)⁻¹ * (Real.exp x * ((2 : ℝ) ^ (-b) * Real.Gamma b)) :=
          mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr (le_of_lt hGpos))
      _ = Real.exp x * (2 : ℝ) ^ (-b) := by field_simp [hGne]
      _ = Real.exp (x - b * Real.log 2) := by
          rw [hpow, ← Real.exp_add]; congr 1
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hexp_le : x - b * Real.log 2 ≤ -(1 / 20 : ℝ) * (d : ℝ) := by
    nlinarith
  have hle := le_trans hchern (Real.exp_le_exp.mpr hexp_le)
  linarith

/-! ## 5. Measurability and integrability of affine slice Riesz means and heat traces -/

private lemma cont_finset_sum {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons i s hi ih =>
    have h1 := hf i (Finset.mem_cons_self i s)
    have h2 := ih (fun j hj => hf j (Finset.mem_cons_of_mem hj))
    simp_rw [Finset.sum_cons]
    exact h1.add h2

private lemma continuous_actOrth {d : ℕ} (O : OrthGroup d) : Continuous (actOrth O) := by
  apply (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
  apply continuous_pi; intro i
  change Continuous fun v : Euc d => (O.1.mulVec v.ofLp) i
  simp only [Matrix.mulVec, dotProduct]
  exact cont_finset_sum _ fun j _ =>
    continuous_const.mul ((continuous_apply j).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous)

private lemma isOpen_affineSlice {d p k : ℕ} (hpk : p + k = d) (O : OrthGroup d)
    {U : Set (Euc d)} (hU : IsOpen U) (y : Euc k) :
    IsOpen (affineSlice hpk O U y) := by
  have hcont_pair : Continuous (fun x : Euc p => pairCoord hpk x y) := by
    apply (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
    apply continuous_pi; intro i
    dsimp only [pairCoord, WithLp.ofLp_toLp]
    split_ifs with h
    · exact ((continuous_apply ⟨i.1, h⟩).comp (EuclideanSpace.equiv (Fin p) ℝ).continuous)
    · exact continuous_const
  exact hU.preimage ((continuous_actOrth O).comp hcont_pair)

private lemma norm_pairCoord_sq {d p k : ℕ} (hpk : p + k = d) (x : Euc p) (y : Euc k) :
    ‖pairCoord hpk x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, pairCoord, WithLp.ofLp_toLp]
  have heq : (∑ i : Fin d, (if h : i.1 < p then x ⟨i.1, h⟩ else y ⟨i.1 - p, by omega⟩) ^ 2) =
      (∑ i : Fin p, x i ^ 2) + ∑ j : Fin k, y j ^ 2 := by
    subst hpk
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.castAdd]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hnot : ¬ (p + j.1 < p) := by omega
      simp [Fin.natAdd, hnot]
  exact heq

private lemma norm_actOrth {d : ℕ} (O : OrthGroup d) (v : Euc d) :
    ‖actOrth O v‖ = ‖v‖ := by
  have hsq : ‖actOrth O v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, actOrth, WithLp.ofLp_toLp]
    have hOtO : O.1ᵀ * O.1 = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp O.2
    have hmul : (O.1.mulVec v.ofLp) ⬝ᵥ (O.1.mulVec v.ofLp) = v.ofLp ⬝ᵥ v.ofLp := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hOtO,
        Matrix.one_mulVec]
    simpa [dotProduct, sq] using hmul
  nlinarith [norm_nonneg (actOrth O v), norm_nonneg v]

private lemma affineSlice_subset_ball {d p k : ℕ} (hpk : p + k = d) (O : OrthGroup d)
    {U : Set (Euc d)} {R : ℝ} (hUR : U ⊆ Metric.ball (0 : Euc d) R) (y : Euc k) :
    affineSlice hpk O U y ⊆ Metric.ball (0 : Euc p) R := by
  intro x hx
  have hmem := hUR hx
  simp only [Metric.mem_ball, dist_zero_right] at hmem ⊢
  rw [norm_actOrth] at hmem
  have hsq := norm_pairCoord_sq hpk x y
  nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (pairCoord hpk x y)]

private lemma affineSlice_empty_of_norm_ge {d p k : ℕ} (hpk : p + k = d) (O : OrthGroup d)
    {U : Set (Euc d)} {R : ℝ} (hUR : U ⊆ Metric.ball (0 : Euc d) R) {y : Euc k}
    (hy : R ≤ ‖y‖) :
    affineSlice hpk O U y = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hmem := hUR hx
  simp only [Metric.mem_ball, dist_zero_right] at hmem
  rw [norm_actOrth] at hmem
  have hsq := norm_pairCoord_sq hpk x y
  nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (pairCoord hpk x y)]

private lemma isOpen_affineSlice_nonempty {d p k : ℕ} (hpk : p + k = d) (O : OrthGroup d)
    {U : Set (Euc d)} (hU : IsOpen U) :
    IsOpen {y : Euc k | (affineSlice hpk O U y).Nonempty} := by
  rw [isOpen_iff_mem_nhds]
  intro y0 ⟨x0, hx0⟩
  have hcont : Continuous (fun y : Euc k => actOrth O (pairCoord hpk x0 y)) := by
    have hpair : Continuous (fun y : Euc k => pairCoord hpk x0 y) := by
      apply (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
      apply continuous_pi; intro i
      dsimp only [pairCoord, WithLp.ofLp_toLp]
      split_ifs with h
      · exact continuous_const
      · exact (continuous_apply ⟨i.1 - p, by omega⟩).comp (EuclideanSpace.equiv (Fin k) ℝ).continuous
    exact (continuous_actOrth O).comp hpair
  have hopen : IsOpen ((fun y : Euc k => actOrth O (pairCoord hpk x0 y)) ⁻¹' U) :=
    hU.preimage hcont
  exact Filter.mem_of_superset (hopen.mem_nhds hx0) fun y hy => ⟨x0, hy⟩

private lemma exists_testSubspace_of_open {p : ℕ} (hp : 1 ≤ p) {S : Set (Euc p)}
    (hS : IsOpen S) (hne : S.Nonempty) (n : ℕ) :
    ∃ (m : ℝ) (V : Submodule ℝ (Euc p → ℝ)),
      V ≤ testFunctions S ∧ Module.finrank ℝ V = n + 1 ∧ ∀ u ∈ V, energy u ≤ m * mass u := by
  rcases hne with ⟨x0, hx0⟩
  rcases Metric.isOpen_iff.mp hS x0 hx0 with ⟨r, hr, hball⟩
  let e0 : Euc p := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  let δ : ℝ := r / (8 * ((n + 1 : ℕ) : ℝ))
  have hδ : 0 < δ := by positivity
  let c : Fin (n + 1) → Euc p := fun i =>
    x0 + (((i.1 : ℝ) * r) / (2 * ((n + 1 : ℕ) : ℝ))) • e0
  let bump : ∀ i : Fin (n + 1), ContDiffBump (c i) := fun i =>
    ⟨δ / 2, δ, by linarith, by linarith⟩
  let b : Fin (n + 1) → (Euc p → ℝ) := fun i => (bump i)
  have hsupp_sub : ∀ i : Fin (n + 1), tsupport (b i) ⊆ S := by
    intro i x hx
    rw [(bump i).tsupport_eq] at hx
    apply hball
    simp only [Metric.mem_closedBall, Metric.mem_ball] at hx ⊢
    have hci : dist (c i) x0 < r / 2 := by
      dsimp only [c]
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he0_norm, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      have hi : (i.1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast i.2
      have hpos : (0 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ) := by positivity
      rw [div_lt_div_iff₀ hpos two_pos]
      nlinarith
    have hdx : dist x x0 ≤ dist x (c i) + dist (c i) x0 := dist_triangle x (c i) x0
    have hδr : δ < r / 2 := by
      dsimp only [δ]
      have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
      have h2 : (0 : ℝ) < 8 * ((n + 1 : ℕ) : ℝ) := by positivity
      rw [div_lt_div_iff₀ h2 two_pos]
      nlinarith
    linarith
  have hmem_test : ∀ i : Fin (n + 1), b i ∈ testFunctions S := fun i =>
    ⟨(bump i).contDiff, (bump i).hasCompactSupport, hsupp_sub i⟩
  have hdisj_balls : ∀ i j : Fin (n + 1), i ≠ j →
      Disjoint (Metric.closedBall (c i) δ) (Metric.closedBall (c j) δ) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    simp only [Metric.mem_closedBall] at hxi hxj
    have hcdist : r / (2 * ((n + 1 : ℕ) : ℝ)) ≤ dist (c i) (c j) := by
      dsimp only [c]
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, he0_norm, mul_one,
        Real.norm_eq_abs, ← sub_div, ← sub_mul, abs_div, abs_mul, abs_of_pos hr,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ))]
      have h1 : (1 : ℝ) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| := by
        have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((i.1 + 1 : ℕ) : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hlt
          push_cast at this
          rw [abs_of_neg (by linarith)]; linarith
        · have : ((j.1 + 1 : ℕ) : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hgt
          push_cast at this
          rw [abs_of_pos (by linarith)]; linarith
      have hmul : r ≤ |(i.1 : ℝ) - (j.1 : ℝ)| * r := by nlinarith
      exact div_le_div_of_nonneg_right hmul (by positivity)
    have htri : dist (c i) (c j) ≤ dist (c i) x + dist x (c j) := dist_triangle _ _ _
    rw [dist_comm (c i) x] at htri
    have h2δ : 2 * δ < r / (2 * ((n + 1 : ℕ) : ℝ)) := by
      dsimp only [δ]
      have h1 : (0 : ℝ) < 8 * ((n + 1 : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ) := by positivity
      rw [mul_div_assoc', div_lt_div_iff₀ h1 h2]
      nlinarith
    linarith
  have hb_diag : ∀ i j : Fin (n + 1), b i (c j) = if i = j then 1 else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      exact (bump i).one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    · by_contra hne0
      have hmem : c j ∈ tsupport (b i) := subset_tsupport _ (Function.mem_support.mpr hne0)
      rw [(bump i).tsupport_eq] at hmem
      exact Set.disjoint_left.mp (hdisj_balls i j hij) hmem (Metric.mem_closedBall_self (le_of_lt hδ))
  have hlin : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hval := congrFun hg (c i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hb_diag] at hval
    simpa using hval
  let V : Submodule ℝ (Euc p → ℝ) := Submodule.span ℝ (Set.range b)
  have hVle : V ≤ testFunctions S := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hmem_test i)
  have hVdim : Module.finrank ℝ V = n + 1 := by
    rw [finrank_span_eq_card hlin, Fintype.card_fin]
  -- Pairwise disjoint supports give orthogonality of `b i` for both `mass` and `energy`!
  have hmass_pos : ∀ i : Fin (n + 1), 0 < mass (b i) := by
    intro i
    unfold mass
    have hcont : Continuous fun x => (b i x) ^ 2 := (bump i).continuous.pow 2
    have hsupp : HasCompactSupport fun x => (b i x) ^ 2 :=
      (bump i).hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
    exact hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hsupp (fun _ => sq_nonneg _)
      (by rw [hb_diag i i, if_pos rfl]; norm_num)
  let m : ℝ := ∑ i : Fin (n + 1), energy (b i) / mass (b i)
  have hdiv_nn : ∀ j : Fin (n + 1), 0 ≤ energy (b j) / mass (b j) := fun j =>
    div_nonneg (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (le_of_lt (hmass_pos j))
  have hm_ge : ∀ i : Fin (n + 1), energy (b i) ≤ m * mass (b i) := by
    intro i
    have hle : energy (b i) / mass (b i) ≤ m :=
      Finset.single_le_sum (f := fun j => energy (b j) / mass (b j))
        (fun j _ => hdiv_nn j) (Finset.mem_univ i)
    exact (div_le_iff₀ (hmass_pos i)).mp hle
  refine ⟨m, V, hVle, hVdim, ?_⟩
  intro u hu
  rw [Submodule.mem_span_range_iff_exists_fun] at hu
  rcases hu with ⟨a, rfl⟩
  -- For every `x`, at most one `i` has `x ∈ closedBall (c i) δ` (where `b i` or `∇ b i` can be nonzero).
  have hdisj_val : ∀ x : Euc p, ∀ i j : Fin (n + 1), i ≠ j → b i x * b j x = 0 := by
    intro x i j hij
    by_contra hne0
    have hi : x ∈ Metric.closedBall (c i) δ := by
      rw [← (bump i).tsupport_eq]; exact subset_tsupport _ (Function.mem_support.mpr (left_ne_zero_of_mul hne0))
    have hj : x ∈ Metric.closedBall (c j) δ := by
      rw [← (bump j).tsupport_eq]; exact subset_tsupport _ (Function.mem_support.mpr (right_ne_zero_of_mul hne0))
    exact Set.disjoint_left.mp (hdisj_balls i j hij) hi hj
  have hpd_zero : ∀ (k : Fin p) (i : Fin (n + 1)) (x : Euc p),
      x ∉ Metric.closedBall (c i) δ → pd k (b i) x = 0 := by
    intro k i x hx
    have hopen : IsOpen (Metric.closedBall (c i) δ)ᶜ := Metric.isClosed_closedBall.isOpen_compl
    have hev : b i =ᶠ[𝓝 x] (fun _ : Euc p => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      by_contra hne0
      have hmem : y ∈ tsupport (b i) := subset_tsupport _ (Function.mem_support.mpr hne0)
      rw [(bump i).tsupport_eq] at hmem
      exact hy hmem
    unfold pd
    rw [hev.fderiv_eq, fderiv_const_apply]
    simp
  have hdisj_pd : ∀ (k : Fin p) (x : Euc p) (i j : Fin (n + 1)), i ≠ j →
      pd k (b i) x * pd k (b j) x = 0 := by
    intro k x i j hij
    by_cases hxi : x ∈ Metric.closedBall (c i) δ
    · have hxj : x ∉ Metric.closedBall (c j) δ := fun h => Set.disjoint_left.mp (hdisj_balls i j hij) hxi h
      rw [hpd_zero k j x hxj, mul_zero]
    · rw [hpd_zero k i x hxi, zero_mul]
  have hsq_val : ∀ x : Euc p, (∑ i : Fin (n + 1), a i * b i x) ^ 2 =
      ∑ i : Fin (n + 1), a i ^ 2 * (b i x) ^ 2 := by
    intro x
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_eq_single i
      (fun j _ hji => by
        have h1 : a i * b i x * (a j * b j x) = a i * a j * (b i x * b j x) := by ring
        rw [h1, hdisj_val x i j hji.symm, mul_zero])
      (fun hi => (hi (Finset.mem_univ i)).elim)).trans ?_
    ring
  have hpd_lin : ∀ (k : Fin p) (x : Euc p),
      pd k (∑ i : Fin (n + 1), a i • b i) x = ∑ i : Fin (n + 1), a i * pd k (b i) x := by
    intro k x
    unfold pd
    have hdiff_b : ∀ i : Fin (n + 1), DifferentiableAt ℝ (b i) x := fun i =>
      ((bump i).contDiff (n := 1) |>.differentiable (by norm_num)).differentiableAt
    have hdiff : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), DifferentiableAt ℝ (fun y => a i • b i y) x :=
      fun i _ => (hdiff_b i).const_smul (a i)
    have hsum_fn : (∑ i : Fin (n + 1), a i • b i) = fun y => ∑ i : Fin (n + 1), a i • b i y := by
      ext y; simp
    have hclm_sum : ∀ (s : Finset (Fin (n + 1))) (f : Fin (n + 1) → Euc p →L[ℝ] ℝ) (v : Euc p),
        (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := fun s f v => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons i s hi ih => simp [Finset.sum_cons, ih]
    rw [hsum_fn, fderiv_fun_sum hdiff, hclm_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (fun y => a i • b i y) = a i • b i from rfl, fderiv_const_smul (hdiff_b i)]
    rfl
  have hgrad_sum : ∀ x : Euc p,
      gradSq (∑ i : Fin (n + 1), a i • b i) x = ∑ i : Fin (n + 1), a i ^ 2 * gradSq (b i) x := by
    intro x
    unfold gradSq
    simp_rw [hpd_lin]
    have hinner : ∀ k : Fin p, (∑ i : Fin (n + 1), a i * pd k (b i) x) ^ 2 =
        ∑ i : Fin (n + 1), a i ^ 2 * (pd k (b i) x) ^ 2 := by
      intro k
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine (Finset.sum_eq_single i
        (fun j _ hji => by
          have h1 : a i * pd k (b i) x * (a j * pd k (b j) x) =
              a i * a j * (pd k (b i) x * pd k (b j) x) := by ring
          rw [h1, hdisj_pd k x i j hji.symm, mul_zero])
        (fun hi => (hi (Finset.mem_univ i)).elim)).trans ?_
      ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
  have hint_m : ∀ i : Fin (n + 1), Integrable fun x => a i ^ 2 * (b i x) ^ 2 := fun i => by
    have hsupp : HasCompactSupport (fun x => (b i x) ^ 2) :=
      (bump i).hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
    exact (((bump i).continuous.pow 2).integrable_of_hasCompactSupport hsupp).const_mul _
  have hint_e : ∀ i : Fin (n + 1), Integrable fun x => a i ^ 2 * gradSq (b i) x := by
    intro i
    apply Integrable.const_mul
    apply integrable_finsetSum; intro k _
    have hcont_pd : Continuous (pd k (b i)) := by
      unfold pd
      have hfderiv : Continuous (fderiv ℝ (b i)) :=
        ((bump i).contDiff (n := 1)).continuous_fderiv (by simp)
      exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).continuous.comp hfderiv
    have hsupp_pd : HasCompactSupport (fun x => (pd k (b i) x) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (c i) δ) fun x hx => by
        by_contra hnot
        exact hx (by change (pd k (b i) x) ^ 2 = 0; rw [hpd_zero k i x hnot]; norm_num)
    exact (hcont_pd.pow 2).integrable_of_hasCompactSupport hsupp_pd
  have hmass_eq : mass (∑ i : Fin (n + 1), a i • b i) = ∑ i : Fin (n + 1), a i ^ 2 * mass (b i) := by
    unfold mass
    have hfun : (fun x => ((∑ i : Fin (n + 1), a i • b i) x) ^ 2) =
        fun x => ∑ i : Fin (n + 1), a i ^ 2 * (b i x) ^ 2 := by
      ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; exact hsq_val x
    rw [hfun, integral_finsetSum _ (fun i _ => hint_m i)]
    refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have henergy_eq : energy (∑ i : Fin (n + 1), a i • b i) = ∑ i : Fin (n + 1), a i ^ 2 * energy (b i) := by
    unfold energy
    simp_rw [hgrad_sum]
    rw [integral_finsetSum _ (fun i _ => hint_e i)]
    refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  rw [henergy_eq, hmass_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc a i ^ 2 * energy (b i)
      ≤ a i ^ 2 * (m * mass (b i)) := mul_le_mul_of_nonneg_left (hm_ge i) (sq_nonneg _)
    _ = m * (a i ^ 2 * mass (b i)) := by ring

private lemma isOpen_affineSlice_eig_lt {d p k : ℕ} (hpk : p + k = d) (hp : 1 ≤ p) (O : OrthGroup d)
    {U : Set (Euc d)} (hU : IsOpen U) (n : ℕ) (c : ℝ) :
    IsOpen {y : Euc k | (affineSlice hpk O U y).Nonempty ∧
      dirichletEig0 (affineSlice hpk O U y) n < c} := by
  rw [isOpen_iff_mem_nhds]
  intro y0 ⟨hne0, hlt⟩
  have hS0_open : IsOpen (affineSlice hpk O U y0) := isOpen_affineSlice hpk O hU y0
  have hS_ne : {m : ℝ | ∃ V : Submodule ℝ (Euc p → ℝ),
      V ≤ testFunctions (affineSlice hpk O U y0) ∧ Module.finrank ℝ V = n + 1 ∧
      ∀ u ∈ V, energy u ≤ m * mass u}.Nonempty := by
    rcases exists_testSubspace_of_open hp hS0_open hne0 n with ⟨m, V, h1, h2, h3⟩
    exact ⟨m, V, h1, h2, h3⟩
  have hbdd : BddBelow {m : ℝ | ∃ V : Submodule ℝ (Euc p → ℝ),
      V ≤ testFunctions (affineSlice hpk O U y0) ∧ Module.finrank ℝ V = n + 1 ∧
      ∀ u ∈ V, energy u ≤ m * mass u} := by
    refine ⟨0, ?_⟩
    rintro m ⟨V, hVle, hVdim, hVbd⟩
    have hne : ∃ u : V, u ≠ 0 := by
      by_contra hall; push Not at hall
      have : Subsingleton V := ⟨fun a b => by rw [hall a, hall b]⟩
      have := Module.finrank_zero_of_subsingleton (R := ℝ) (M := V); omega
    rcases hne with ⟨⟨u, huV⟩, hu_ne⟩
    have hu_ne0 : u ≠ 0 := fun h => hu_ne (Subtype.ext h)
    rcases hVle huV with ⟨hu_sm, hu_supp, _⟩
    rcases Function.ne_iff.mp hu_ne0 with ⟨x0, hx0⟩
    have hsupp2 : HasCompactSupport (fun x => (u x) ^ 2) :=
      hu_supp.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
    have hmpos : 0 < mass u := (hu_sm.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      hsupp2 (fun _ => sq_nonneg _) (pow_ne_zero 2 hx0)
    have henn : 0 ≤ energy u := integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [hVbd u huV]
  rcases (csInf_lt_iff hbdd hS_ne).mp hlt with ⟨m, ⟨V, hVle, hVdim, hVbd⟩, hmc⟩
  haveI : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ V)
  let B := Module.finBasisOfFinrankEq ℝ V hVdim
  let K : Set (Euc p) := ⋃ i : Fin (n + 1), tsupport (B i).1
  have hK_comp : IsCompact K := isCompact_iUnion fun i => (hVle (B i).2).2.1
  have hK_sub : K ⊆ affineSlice hpk O U y0 := Set.iUnion_subset fun i => (hVle (B i).2).2.2
  -- Joint continuity of `(x, y) ↦ actOrth O (pairCoord hpk x y)` gives an open neighborhood `W` of `y0`
  -- with `K × W ⊆ f⁻¹(U)` via generalized tube lemma.
  let f : Euc p × Euc k → Euc d := fun q => actOrth O (pairCoord hpk q.1 q.2)
  have hf_cont : Continuous f := by
    have hpair : Continuous (fun q : Euc p × Euc k => pairCoord hpk q.1 q.2) := by
      apply (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
      apply continuous_pi; intro i
      dsimp only [pairCoord, WithLp.ofLp_toLp]
      split_ifs with h
      · exact ((continuous_apply ⟨i.1, h⟩).comp (EuclideanSpace.equiv (Fin p) ℝ).continuous).comp
          (continuous_fst : Continuous fun q : Euc p × Euc k => q.1)
      · exact ((continuous_apply ⟨i.1 - p, by omega⟩).comp (EuclideanSpace.equiv (Fin k) ℝ).continuous).comp
          (continuous_snd : Continuous fun q : Euc p × Euc k => q.2)
    exact (continuous_actOrth O).comp hpair
  have hopen_pre : IsOpen (f ⁻¹' U) := hU.preimage hf_cont
  have hprod_sub : K ×ˢ ({y0} : Set (Euc k)) ⊆ f ⁻¹' U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [Set.mem_singleton_iff] at hy; subst hy
    exact hK_sub hx
  rcases generalized_tube_lemma hK_comp isCompact_singleton hopen_pre hprod_sub with
    ⟨W1, W2, _hW1_open, hW2_open, hKW1, hy0W2, hprodW⟩
  have hy0_mem : y0 ∈ W2 := hy0W2 (Set.mem_singleton y0)
  have hne_open := isOpen_affineSlice_nonempty hpk O hU
  filter_upwards [hW2_open.mem_nhds hy0_mem, hne_open.mem_nhds hne0] with y hyW2 hney
  refine ⟨hney, ?_⟩
  have hVle_y : V ≤ testFunctions (affineSlice hpk O U y) := by
    intro u huV
    rcases hVle huV with ⟨hu1, hu2, _⟩
    refine ⟨hu1, hu2, ?_⟩
    have hrepr : u = ∑ i : Fin (n + 1), (B.repr ⟨u, huV⟩ i) • (B i).1 := by
      have h := congrArg Subtype.val (B.sum_repr ⟨u, huV⟩)
      rw [Submodule.coe_sum] at h
      exact h.symm
    have hts_sum : ∀ (s : Finset (Fin (n + 1))),
        tsupport (∑ i ∈ s, (B.repr ⟨u, huV⟩ i) • (B i).1) ⊆ K := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [tsupport_zero]
      | cons i s hi ih =>
        rw [Finset.sum_cons]
        refine (tsupport_add _ _).trans (Set.union_subset ?_ ih)
        exact (tsupport_smul_subset_right (fun _ => B.repr ⟨u, huV⟩ i) (B i).1).trans
          (Set.subset_iUnion (fun j => tsupport (B j).1) i)
    have hts_sub : tsupport u ⊆ K := by
      rw [hrepr]; exact hts_sum Finset.univ
    intro x hx
    exact hprodW (Set.mk_mem_prod (hKW1 (hts_sub hx)) hyW2)
  have hbdd_y : BddBelow {m' : ℝ | ∃ V' : Submodule ℝ (Euc p → ℝ),
      V' ≤ testFunctions (affineSlice hpk O U y) ∧ Module.finrank ℝ V' = n + 1 ∧
      ∀ u ∈ V', energy u ≤ m' * mass u} := by
    refine ⟨0, ?_⟩
    rintro m' ⟨V', hV'le, hV'dim, hV'bd⟩
    have hne : ∃ u : V', u ≠ 0 := by
      by_contra hall; push Not at hall
      have : Subsingleton V' := ⟨fun a b => by rw [hall a, hall b]⟩
      have := Module.finrank_zero_of_subsingleton (R := ℝ) (M := V'); omega
    rcases hne with ⟨⟨u, huV⟩, hu_ne⟩
    have hu_ne0 : u ≠ 0 := fun h => hu_ne (Subtype.ext h)
    rcases hV'le huV with ⟨hu_sm, hu_supp, _⟩
    rcases Function.ne_iff.mp hu_ne0 with ⟨x0, hx0⟩
    have hsupp2 : HasCompactSupport (fun x => (u x) ^ 2) :=
      hu_supp.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
    have hmpos : 0 < mass u := (hu_sm.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      hsupp2 (fun _ => sq_nonneg _) (pow_ne_zero 2 hx0)
    have henn : 0 ≤ energy u := integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [hV'bd u huV]
  have hle_m : dirichletEig0 (affineSlice hpk O U y) n ≤ m :=
    csInf_le hbdd_y ⟨V, hVle_y, hVdim, hVbd⟩
  exact lt_of_le_of_lt hle_m hmc

private lemma measurable_affineSlice_eig {d p k : ℕ} (hpk : p + k = d) (hp : 1 ≤ p)
    (O : OrthGroup d) {U : Set (Euc d)} (hU : IsOpen U) (n : ℕ) :
    Measurable fun y : Euc k =>
      if (affineSlice hpk O U y).Nonempty then dirichletEig0 (affineSlice hpk O U y) n else 0 := by
  have hmeas_ne : MeasurableSet {y : Euc k | (affineSlice hpk O U y).Nonempty} :=
    (isOpen_affineSlice_nonempty hpk O hU).measurableSet
  refine measurable_of_Iio fun c => ?_
  by_cases hc : 0 < c
  · have heq : (fun y : Euc k => if (affineSlice hpk O U y).Nonempty then
        dirichletEig0 (affineSlice hpk O U y) n else 0) ⁻¹' Set.Iio c =
        {y : Euc k | (affineSlice hpk O U y).Nonempty ∧ dirichletEig0 (affineSlice hpk O U y) n < c} ∪
        {y : Euc k | (affineSlice hpk O U y).Nonempty}ᶜ := by
      ext y; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_union, Set.mem_setOf_eq, Set.mem_compl_iff]
      by_cases h : (affineSlice hpk O U y).Nonempty <;> simp [h, hc]
    rw [heq]
    exact (isOpen_affineSlice_eig_lt hpk hp O hU n c).measurableSet.union hmeas_ne.compl
  · have heq : (fun y : Euc k => if (affineSlice hpk O U y).Nonempty then
        dirichletEig0 (affineSlice hpk O U y) n else 0) ⁻¹' Set.Iio c =
        {y : Euc k | (affineSlice hpk O U y).Nonempty ∧ dirichletEig0 (affineSlice hpk O U y) n < c} := by
      ext y; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_setOf_eq]
      by_cases h : (affineSlice hpk O U y).Nonempty <;> simp [h, hc]
    rw [heq]
    exact (isOpen_affineSlice_eig_lt hpk hp O hU n c).measurableSet

lemma integrable_affineSlice_rieszMean (hBLY : BerezinLiYau) {d p k : ℕ} (hpk : p + k = d)
    (hp : 1 ≤ p) (O : OrthGroup d) {U : Set (Euc d)} (hU : IsBoundedPosOpen U)
    {q T : ℝ} (hq : 1 ≤ q) (hT : 0 < T) :
    Integrable fun y : Euc k => rieszMean q (affineSlice hpk O U y) T := by
  have hq_pos : 0 < q := by linarith
  rcases hU.2.1.subset_ball (0 : Euc d) with ⟨R0, hUR0⟩
  let R : ℝ := max R0 1
  have hR_pos : 0 < R := by positivity
  have hUR : U ⊆ Metric.ball (0 : Euc d) R :=
    hUR0.trans (Metric.ball_subset_ball (le_max_left R0 1))
  have hB_open : IsBoundedPosOpen (Metric.ball (0 : Euc p) R) := by
    refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, ?_⟩
    exact Metric.measure_ball_pos volume 0 hR_pos
  have hmeas_ne : MeasurableSet {y : Euc k | (affineSlice hpk O U y).Nonempty} :=
    (isOpen_affineSlice_nonempty hpk O hU.1).measurableSet
  have hmeas_term : ∀ n : ℕ, Measurable fun y : Euc k =>
      ENNReal.ofReal (if (affineSlice hpk O U y).Nonempty then
        (max (T - dirichletEig0 (affineSlice hpk O U y) n) 0) ^ q else 0) := by
    intro n
    apply Measurable.ennreal_ofReal
    have heq : (fun y : Euc k => if (affineSlice hpk O U y).Nonempty then
          (max (T - dirichletEig0 (affineSlice hpk O U y) n) 0) ^ q else 0) =
        fun y : Euc k => if (affineSlice hpk O U y).Nonempty then
          (max (T - (if (affineSlice hpk O U y).Nonempty then
            dirichletEig0 (affineSlice hpk O U y) n else 0)) 0) ^ q else 0 := by
      ext y; by_cases h : (affineSlice hpk O U y).Nonempty <;> simp [h]
    rw [heq]
    exact Measurable.ite hmeas_ne
      (((measurable_const.sub (measurable_affineSlice_eig hpk hp O hU.1 n)).max measurable_const).pow_const q)
      measurable_const
  have hmeas : Measurable fun y : Euc k => rieszMean q (affineSlice hpk O U y) T := by
    have heq : (fun y : Euc k => rieszMean q (affineSlice hpk O U y) T) =
        fun y : Euc k => (⨆ N : ℕ, ∑ n ∈ Finset.range N,
          ENNReal.ofReal (if (affineSlice hpk O U y).Nonempty then
            (max (T - dirichletEig0 (affineSlice hpk O U y) n) 0) ^ q else 0)).toReal := by
      ext y
      rw [← ENNReal.tsum_eq_iSup_nat]
      by_cases hne : (affineSlice hpk O U y).Nonempty
      · have hne' : affineSlice hpk O U y ≠ ∅ := Set.ne_empty_iff_nonempty.mpr hne
        have hSy_bpo : IsBoundedPosOpen (affineSlice hpk O U y) := by
          refine ⟨isOpen_affineSlice hpk O hU.1 y,
            Metric.isBounded_ball.subset (affineSlice_subset_ball hpk O hUR y), ?_⟩
          exact (isOpen_affineSlice hpk O hU.1 y).measure_pos volume hne
        have htend := dirichletEig0_tendsto_atTop hBLY hp hSy_bpo.isFiniteVolOpen
        rcases (tendsto_atTop.mp htend T).exists_forall_of_atTop with ⟨N, hN⟩
        have hzero : ∀ n, n ∉ Finset.range N →
            (max (T - dirichletEig0 (affineSlice hpk O U y) n) 0) ^ q = 0 := fun n hn => by
          rw [max_eq_right (sub_nonpos.mpr (hN n (by simpa [Finset.mem_range] using hn))),
            Real.zero_rpow (ne_of_gt hq_pos)]
        unfold rieszMean
        rw [if_neg hne']
        simp only [hne, ↓reduceIte]
        rw [tsum_eq_sum (s := Finset.range N) hzero,
          tsum_eq_sum (s := Finset.range N) (fun n hn => by rw [hzero n hn, ENNReal.ofReal_zero]),
          ← ENNReal.ofReal_sum_of_nonneg (fun n _ => Real.rpow_nonneg (le_max_right _ _) _),
          ENNReal.toReal_ofReal (Finset.sum_nonneg fun n _ => Real.rpow_nonneg (le_max_right _ _) _)]
      · have hemp : affineSlice hpk O U y = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        unfold rieszMean
        simp [hemp, hne]
    rw [heq]
    exact (Measurable.iSup fun N => Finset.measurable_sum _ fun n _ => hmeas_term n).ennreal_toReal
  -- Dominated by `C * 1_{ball 0 R}` using `hBLY`!
  let C : ℝ := weylConst q p * vol (Metric.ball (0 : Euc p) R) * T ^ (q + (p : ℝ) / 2)
  have hdom : Integrable ((Metric.ball (0 : Euc k) R).indicator (fun _ => C)) volume :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
      (integrableOn_const (hs := ne_of_lt measure_ball_lt_top))
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Metric.ball (0 : Euc k) R
  · rw [Set.indicator_of_mem hy]
    by_cases hne : (affineSlice hpk O U y).Nonempty
    · have hSy_bpo : IsBoundedPosOpen (affineSlice hpk O U y) :=
        ⟨isOpen_affineSlice hpk O hU.1 y,
         Metric.isBounded_ball.subset (affineSlice_subset_ball hpk O hUR y),
         (isOpen_affineSlice hpk O hU.1 y).measure_pos volume hne⟩
      have hnn : 0 ≤ rieszMean q (affineSlice hpk O U y) T := by
        unfold rieszMean; rw [if_neg (Set.ne_empty_iff_nonempty.mpr hne)]
        exact tsum_nonneg fun n => Real.rpow_nonneg (le_max_right _ _) _
      rw [Real.norm_of_nonneg hnn]
      have hbly := hBLY hp hq hSy_bpo.isFiniteVolOpen hT
      have hvol_le : vol (affineSlice hpk O U y) ≤ vol (Metric.ball (0 : Euc p) R) := by
        unfold vol
        exact ENNReal.toReal_mono (ne_of_lt measure_ball_lt_top)
          (measure_mono (affineSlice_subset_ball hpk O hUR y))
      calc rieszMean q (affineSlice hpk O U y) T
          ≤ weylConst q p * vol (affineSlice hpk O U y) * T ^ (q + (p : ℝ) / 2) := hbly
        _ ≤ C := by
            dsimp only [C]
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (le_of_lt hT) _)
            exact mul_le_mul_of_nonneg_left hvol_le (le_of_lt (weylConst_pos (by linarith) p))
    · have hemp : affineSlice hpk O U y = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      unfold rieszMean; rw [if_pos hemp, norm_zero]
      dsimp only [C]
      exact mul_nonneg (mul_nonneg (le_of_lt (weylConst_pos (by linarith) p))
        ENNReal.toReal_nonneg) (Real.rpow_nonneg (le_of_lt hT) _)
  · rw [Set.indicator_of_notMem hy]
    have hge : R ≤ ‖y‖ := by
      simp only [Metric.mem_ball, dist_zero_right, not_lt] at hy; exact hy
    have hemp := affineSlice_empty_of_norm_ge hpk O hUR hge
    unfold rieszMean; rw [if_pos hemp, norm_zero]

private lemma integrable_affineSlice_heatTrace (hBLY : BerezinLiYau) {d p k : ℕ} (hpk : p + k = d)
    (hp : 1 ≤ p) (O : OrthGroup d) {U : Set (Euc d)} (hU : IsBoundedPosOpen U)
    {t : ℝ} (ht : 0 < t) :
    Integrable fun y : Euc k => heatTrace (affineSlice hpk O U y) t := by
  rcases hU.2.1.subset_ball (0 : Euc d) with ⟨R0, hUR0⟩
  let R : ℝ := max R0 1
  have hR_pos : 0 < R := by positivity
  have hUR : U ⊆ Metric.ball (0 : Euc d) R :=
    hUR0.trans (Metric.ball_subset_ball (le_max_left R0 1))
  have hB_bpo : IsBoundedPosOpen (Metric.ball (0 : Euc p) R) :=
    ⟨Metric.isOpen_ball, Metric.isBounded_ball, Metric.measure_ball_pos volume 0 hR_pos⟩
  have hB_ne : Metric.ball (0 : Euc p) R ≠ ∅ :=
    Set.ne_empty_iff_nonempty.mpr ⟨0, Metric.mem_ball_self hR_pos⟩
  -- Summability of `heatTrace (ball 0 R) t` via the Laplace integral with `q = 2`!
  have hB_summ : Summable fun n : ℕ => Real.exp (-t * dirichletEig0 (Metric.ball (0 : Euc p) R) n) := by
    have htendB := dirichletEig0_tendsto_atTop hBLY hp hB_bpo.isFiniteVolOpen
    have hmeas_term : ∀ n : ℕ, Measurable fun z : ℝ =>
        ENNReal.ofReal ((max (z - dirichletEig0 (Metric.ball (0 : Euc p) R) n) 0) ^ (2 : ℝ) *
          Real.exp (-t * z)) := fun n =>
      (((((measurable_id.sub measurable_const).max measurable_const).pow_const (2 : ℝ)).mul
        ((measurable_const.mul measurable_id).exp)).ennreal_ofReal)
    have hfin_sum : ∀ z : ℝ,
        ENNReal.ofReal (rieszMean 2 (Metric.ball (0 : Euc p) R) z * Real.exp (-t * z)) =
          ∑' n : ℕ, ENNReal.ofReal
            ((max (z - dirichletEig0 (Metric.ball (0 : Euc p) R) n) 0) ^ (2 : ℝ) * Real.exp (-t * z)) := by
      intro z
      unfold rieszMean; rw [if_neg hB_ne]
      rcases (tendsto_atTop.mp htendB z).exists_forall_of_atTop with ⟨N, hN⟩
      have hzero : ∀ n, n ∉ Finset.range N →
          (max (z - dirichletEig0 (Metric.ball (0 : Euc p) R) n) 0) ^ (2 : ℝ) = 0 := fun n hn => by
        rw [max_eq_right (sub_nonpos.mpr (hN n (by simpa [Finset.mem_range] using hn))),
          Real.zero_rpow two_ne_zero]
      rw [tsum_eq_sum (s := Finset.range N) hzero, Finset.sum_mul,
        tsum_eq_sum (s := Finset.range N) (fun n hn => by rw [hzero n hn, zero_mul, ENNReal.ofReal_zero])]
      exact ENNReal.ofReal_sum_of_nonneg fun n _ =>
        mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (le_of_lt (Real.exp_pos _))
    have hlint_eq :
        (∫⁻ z in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (rieszMean 2 (Metric.ball (0 : Euc p) R) z * Real.exp (-t * z))) =
          ∑' n : ℕ, ENNReal.ofReal
            (Real.Gamma (2 + 1) * t ^ (-(2 + 1 : ℝ)) *
              Real.exp (-t * dirichletEig0 (Metric.ball (0 : Euc p) R) n)) := by
      simp_rw [hfin_sum]
      rw [lintegral_tsum fun n => (hmeas_term n).aemeasurable]
      congr 1; ext n
      have hlam_nn := dirichletEig0_nonneg_aux (Metric.ball (0 : Euc p) R) n
      have hint_n : IntegrableOn
          (fun z : ℝ => (max (z - dirichletEig0 (Metric.ball (0 : Euc p) R) n) 0) ^ (2 : ℝ) *
            Real.exp (-t * z)) (Set.Ioi (0 : ℝ)) volume := by
        have hdom := integrableOn_rpow_exp_mul (α := 3) (by norm_num) ht
        refine hdom.mono' (((((measurable_id.sub measurable_const).max measurable_const).pow_const (2 : ℝ)).mul
          ((measurable_const.mul measurable_id).exp)).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (le_of_lt (Real.exp_pos _)))]
        have h31 : (3 : ℝ) - 1 = 2 := by norm_num
        rw [h31]
        apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
        exact Real.rpow_le_rpow (le_max_right _ _) (max_le (by linarith) (le_of_lt hz)) (by norm_num)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n
        (Eventually.of_forall fun z => mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) (le_of_lt (Real.exp_pos _)))]
      rw [integral_Ioi_max_sub_rpow_exp (by norm_num) hlam_nn ht]
    have hlint_lt : (∫⁻ z in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (rieszMean 2 (Metric.ball (0 : Euc p) R) z * Real.exp (-t * z))) < ⊤ := by
      have hdom := (integrableOn_rpow_exp_mul (α := 2 + (p : ℝ) / 2 + 1) (by positivity) ht).const_mul
        (weylConst 2 p * vol (Metric.ball (0 : Euc p) R))
      calc (∫⁻ z in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (rieszMean 2 (Metric.ball (0 : Euc p) R) z * Real.exp (-t * z)))
          ≤ ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal
              (weylConst 2 p * vol (Metric.ball (0 : Euc p) R) *
                (z ^ (2 + (p : ℝ) / 2 + 1 - 1) * Real.exp (-t * z))) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
            apply ENNReal.ofReal_le_ofReal
            rw [add_sub_cancel_right]
            have hbly := hBLY hp (by norm_num : (1 : ℝ) ≤ 2) hB_bpo.isFiniteVolOpen hz
            calc rieszMean 2 (Metric.ball (0 : Euc p) R) z * Real.exp (-t * z)
                ≤ (weylConst 2 p * vol (Metric.ball (0 : Euc p) R) * z ^ (2 + (p : ℝ) / 2)) *
                    Real.exp (-t * z) := mul_le_mul_of_nonneg_right hbly (le_of_lt (Real.exp_pos _))
              _ = weylConst 2 p * vol (Metric.ball (0 : Euc p) R) *
                    (z ^ (2 + (p : ℝ) / 2) * Real.exp (-t * z)) := by ring
        _ < ⊤ := by
            rw [← ofReal_integral_eq_lintegral_ofReal hdom ?_]
            · exact ENNReal.ofReal_lt_top
            · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
              exact mul_nonneg (mul_nonneg (le_of_lt (weylConst_pos (by norm_num) p))
                ENNReal.toReal_nonneg)
                (mul_nonneg (Real.rpow_nonneg (le_of_lt hz) _) (le_of_lt (Real.exp_pos _)))
    have hts_ne : (∑' n : ℕ, ENNReal.ofReal
        (Real.Gamma (2 + 1) * t ^ (-(2 + 1 : ℝ)) *
          Real.exp (-t * dirichletEig0 (Metric.ball (0 : Euc p) R) n))) ≠ ⊤ := by
      rw [← hlint_eq]; exact ne_of_lt hlint_lt
    have hsumm_c : Summable fun n : ℕ =>
        Real.Gamma (2 + 1) * t ^ (-(2 + 1 : ℝ)) *
          Real.exp (-t * dirichletEig0 (Metric.ball (0 : Euc p) R) n) :=
      (ENNReal.summable_toReal hts_ne).congr fun n =>
        ENNReal.toReal_ofReal (mul_nonneg
          (mul_nonneg (le_of_lt (Real.Gamma_pos_of_pos (by norm_num)))
            (le_of_lt (Real.rpow_pos_of_pos ht _)))
          (le_of_lt (Real.exp_pos _)))
    have hc_ne : Real.Gamma (2 + 1) * t ^ (-(2 + 1 : ℝ)) ≠ 0 :=
      ne_of_gt (mul_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.rpow_pos_of_pos ht _))
    exact (summable_mul_left_iff hc_ne).mp hsumm_c
  -- Now measurability + domination by `heatTrace (ball 0 R) t * 1_{ball 0 R}`!
  have hmeas_ne : MeasurableSet {y : Euc k | (affineSlice hpk O U y).Nonempty} :=
    (isOpen_affineSlice_nonempty hpk O hU.1).measurableSet
  have hmeas_term : ∀ n : ℕ, Measurable fun y : Euc k =>
      ENNReal.ofReal (if (affineSlice hpk O U y).Nonempty then
        Real.exp (-t * dirichletEig0 (affineSlice hpk O U y) n) else 0) := by
    intro n
    apply Measurable.ennreal_ofReal
    have heq : (fun y : Euc k => if (affineSlice hpk O U y).Nonempty then
          Real.exp (-t * dirichletEig0 (affineSlice hpk O U y) n) else 0) =
        fun y : Euc k => if (affineSlice hpk O U y).Nonempty then
          Real.exp (-t * (if (affineSlice hpk O U y).Nonempty then
            dirichletEig0 (affineSlice hpk O U y) n else 0)) else 0 := by
      ext y; by_cases h : (affineSlice hpk O U y).Nonempty <;> simp [h]
    rw [heq]
    exact Measurable.ite hmeas_ne
      ((measurable_const.mul (measurable_affineSlice_eig hpk hp O hU.1 n)).exp) measurable_const
  have hmeas : Measurable fun y : Euc k => heatTrace (affineSlice hpk O U y) t := by
    have heq : (fun y : Euc k => heatTrace (affineSlice hpk O U y) t) =
        fun y : Euc k => (⨆ N : ℕ, ∑ n ∈ Finset.range N,
          ENNReal.ofReal (if (affineSlice hpk O U y).Nonempty then
            Real.exp (-t * dirichletEig0 (affineSlice hpk O U y) n) else 0)).toReal := by
      ext y
      rw [← ENNReal.tsum_eq_iSup_nat]
      by_cases hne : (affineSlice hpk O U y).Nonempty
      · have hne' : affineSlice hpk O U y ≠ ∅ := Set.ne_empty_iff_nonempty.mpr hne
        have hle_pt : ∀ n : ℕ,
            Real.exp (-t * dirichletEig0 (affineSlice hpk O U y) n) ≤
              Real.exp (-t * dirichletEig0 (Metric.ball (0 : Euc p) R) n) := fun n => by
          apply Real.exp_le_exp.mpr
          have hanti := dirichletEig0_anti_domain hp (isOpen_affineSlice hpk O hU.1 y) hne
            (affineSlice_subset_ball hpk O hUR y) n
          nlinarith
        have hsumm_y : Summable fun n : ℕ =>
            Real.exp (-t * dirichletEig0 (affineSlice hpk O U y) n) :=
          Summable.of_nonneg_of_le (fun _ => le_of_lt (Real.exp_pos _)) hle_pt hB_summ
        unfold heatTrace
        rw [if_neg hne']
        simp only [hne, ↓reduceIte]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => le_of_lt (Real.exp_pos _)) hsumm_y,
          ENNReal.toReal_ofReal (tsum_nonneg fun _ => le_of_lt (Real.exp_pos _))]
      · have hemp : affineSlice hpk O U y = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        unfold heatTrace; simp [hemp, hne]
    rw [heq]
    exact (Measurable.iSup fun N => Finset.measurable_sum _ fun n _ => hmeas_term n).ennreal_toReal
  let C : ℝ := heatTrace (Metric.ball (0 : Euc p) R) t
  have hdom : Integrable ((Metric.ball (0 : Euc k) R).indicator (fun _ => C)) volume :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
      (integrableOn_const (hs := ne_of_lt measure_ball_lt_top))
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Metric.ball (0 : Euc k) R
  · rw [Set.indicator_of_mem hy]
    by_cases hne : (affineSlice hpk O U y).Nonempty
    · have hne' : affineSlice hpk O U y ≠ ∅ := Set.ne_empty_iff_nonempty.mpr hne
      have hle_pt : ∀ n : ℕ,
          Real.exp (-t * dirichletEig0 (affineSlice hpk O U y) n) ≤
            Real.exp (-t * dirichletEig0 (Metric.ball (0 : Euc p) R) n) := fun n => by
        apply Real.exp_le_exp.mpr
        have hanti := dirichletEig0_anti_domain hp (isOpen_affineSlice hpk O hU.1 y) hne
          (affineSlice_subset_ball hpk O hUR y) n
        nlinarith
      have hsumm_y : Summable fun n : ℕ =>
          Real.exp (-t * dirichletEig0 (affineSlice hpk O U y) n) :=
        Summable.of_nonneg_of_le (fun _ => le_of_lt (Real.exp_pos _)) hle_pt hB_summ
      have hnn : 0 ≤ heatTrace (affineSlice hpk O U y) t := by
        unfold heatTrace; rw [if_neg hne']; exact tsum_nonneg fun _ => le_of_lt (Real.exp_pos _)
      rw [Real.norm_of_nonneg hnn]
      dsimp only [C]
      unfold heatTrace
      rw [if_neg hne', if_neg hB_ne]
      exact hsumm_y.tsum_le_tsum hle_pt hB_summ
    · have hemp : affineSlice hpk O U y = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      dsimp only [C]
      unfold heatTrace; rw [if_pos hemp, if_neg hB_ne, norm_zero]
      exact tsum_nonneg fun _ => le_of_lt (Real.exp_pos _)
  · rw [Set.indicator_of_notMem hy]
    have hge : R ≤ ‖y‖ := by simp only [Metric.mem_ball, dist_zero_right, not_lt] at hy; exact hy
    have hemp := affineSlice_empty_of_norm_ge hpk O hUR hge
    unfold heatTrace; rw [if_pos hemp, norm_zero]

/-! ## 6. Count-to-heat-trace bounds (2.4) and prefactor limits -/

/-- The only slicing property used in the rank calculation. -/
def SectionalEstimate (k : ℕ) (A : ℝ) : Prop :=
  ∀ {d p : ℕ} (hpk : p + k = d), 1 ≤ p → ∀ (O : OrthGroup d)
    {U : Set (Euc d)}, IsBoundedPosOpen U → ∀ {T : ℝ}, 0 < T →
    rieszMean 1 U T ≤ A * weylConst 1 k *
      ∫ y : Euc k, rieszMean (1 + (k : ℝ) / 2) (affineSlice hpk O U y) T

theorem sectional_of_model {M : OpValuedLTModel} {k : ℕ} {A : ℝ}
    (hk : 1 ≤ k) (h : AdmissibleLTConst M k A) : SectionalEstimate k A :=
  fun hpk hp O _ hU _ hT => sectional_riesz_le M hpk hp hk h O hU hT

/-- Sliced shifted-Riesz-mean to heat-trace bound (§2.3, pre-count form used for unbounded
exhaustion keeping the closed endpoint): -/
theorem rieszMean_one_le_sectional_heat_trace (hBLY : BerezinLiYau)
    (hHH : HarrellHermiThm21)
    {d p k : ℕ} (hpk : p + k = d) (hp : 1 ≤ p) (hk : 2 ≤ k) {A : ℝ} (hA : 0 < A)
    (hLT : SectionalEstimate k A) (O : OrthGroup d)
    {U : Set (Euc d)} (hU : IsBoundedPosOpen U) {E : ℝ} (hE : 0 < E)
    (hd : 2 ≤ d) :
    let D : ℝ := (d : ℝ) / 2
    let t : ℝ := (1 - (d : ℝ) ^ (-(1 : ℝ) / 4)) * D / E
    let T : ℝ := E * (1 + 1 / D)
    let C_d : ℝ := A * (1 + 1 / D) ^ D / gammaUpperTail (D + 2) (t * T)
    (D / E) * rieszMean 1 U T / (weylConst 0 d * E ^ D) ≤
      C_d * ((4 * Real.pi * t) ^ ((p : ℝ) / 2) *
        ∫ y : Euc k, heatTrace (affineSlice hpk O U y) t) := by
  intro D t T C_d
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have h1sub : 0 < 1 - (d : ℝ) ^ (-(1 : ℝ) / 4) := by
    have hlt : (d : ℝ) ^ (-(1 : ℝ) / 4) < 1 := by
      rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg (le_of_lt hd_pos)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by norm_num))
    linarith
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  have hq_ge2 : (2 : ℝ) ≤ 1 + (k : ℝ) / 2 := by
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hgam_pos : 0 < gammaUpperTail (D + 2) (t * T) :=
    gammaUpperTail_pos_of_nonneg (by positivity) (le_of_lt (mul_pos ht_pos hT_pos))
  have hL0_pos : 0 < weylConst 0 d := weylConst_pos (le_refl 0) d
  have hL1k_pos : 0 < weylConst 1 k := weylConst_pos (by norm_num) k
  have hLq_pos : 0 < weylConst (1 + (k : ℝ) / 2) p := weylConst_pos (by positivity) p
  -- Step 1: sectional Riesz inequality (2.2)
  have hsec := hLT hpk hp O hU hT_pos
  -- Step 2: pointwise slice Laplace-gamma bound
  have hpkR : (p : ℝ) + (k : ℝ) = (d : ℝ) := by exact_mod_cast hpk
  have hq_exp : (1 + (k : ℝ) / 2) + (p : ℝ) / 2 = D + 1 := by dsimp only [D]; linarith
  have hgam_arg : (1 + (k : ℝ) / 2) + (p : ℝ) / 2 + 1 = D + 2 := by linarith
  have hpt : ∀ y : Euc k,
      rieszMean (1 + (k : ℝ) / 2) (affineSlice hpk O U y) T * gammaUpperTail (D + 2) (t * T) ≤
        weylConst (1 + (k : ℝ) / 2) p * T ^ (D + 1) * (4 * Real.pi * t) ^ ((p : ℝ) / 2) *
          heatTrace (affineSlice hpk O U y) t := by
    intro y
    by_cases hne : (affineSlice hpk O U y).Nonempty
    · rcases hU.2.1.subset_ball (0 : Euc d) with ⟨R0, hUR0⟩
      let R : ℝ := max R0 1
      have hUR : U ⊆ Metric.ball (0 : Euc d) R :=
        hUR0.trans (Metric.ball_subset_ball (le_max_left R0 1))
      have hSy : IsBoundedPosOpen (affineSlice hpk O U y) :=
        ⟨isOpen_affineSlice hpk O hU.1 y,
         Metric.isBounded_ball.subset (affineSlice_subset_ball hpk O hUR y),
         (isOpen_affineSlice hpk O hU.1 y).measure_pos volume hne⟩
      have hvol_y : 0 < vol (affineSlice hpk O U y) := hSy.isFiniteVolOpen.vol_pos
      have hlap := normRieszMean_mul_gammaTail_le_normHeatTrace hBLY hHH hp hq_ge2 hSy hT_pos ht_pos
      rw [hgam_arg] at hlap
      unfold normRieszMean normHeatTrace at hlap
      rw [hq_exp] at hlap
      have hden_pos : 0 < weylConst (1 + (k : ℝ) / 2) p * vol (affineSlice hpk O U y) * T ^ (D + 1) :=
        mul_pos (mul_pos hLq_pos hvol_y) (Real.rpow_pos_of_pos hT_pos _)
      have h1 := mul_le_mul_of_nonneg_right hlap (le_of_lt hden_pos)
      have hv_ne : vol (affineSlice hpk O U y) ≠ 0 := ne_of_gt hvol_y
      have hLq_ne : weylConst (1 + (k : ℝ) / 2) p ≠ 0 := ne_of_gt hLq_pos
      have hTp_ne : T ^ (D + 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hT_pos _)
      have hlhs : rieszMean (1 + (k : ℝ) / 2) (affineSlice hpk O U y) T /
          (weylConst (1 + (k : ℝ) / 2) p * vol (affineSlice hpk O U y) * T ^ (D + 1)) *
          gammaUpperTail (D + 2) (t * T) *
          (weylConst (1 + (k : ℝ) / 2) p * vol (affineSlice hpk O U y) * T ^ (D + 1)) =
          rieszMean (1 + (k : ℝ) / 2) (affineSlice hpk O U y) T * gammaUpperTail (D + 2) (t * T) := by
        rw [mul_right_comm, div_mul_cancel₀ _ (ne_of_gt hden_pos)]
      have hrhs : (4 * Real.pi * t) ^ ((p : ℝ) / 2) * heatTrace (affineSlice hpk O U y) t /
          vol (affineSlice hpk O U y) *
          (weylConst (1 + (k : ℝ) / 2) p * vol (affineSlice hpk O U y) * T ^ (D + 1)) =
          weylConst (1 + (k : ℝ) / 2) p * T ^ (D + 1) * (4 * Real.pi * t) ^ ((p : ℝ) / 2) *
            heatTrace (affineSlice hpk O U y) t := by
        field_simp [hv_ne]
      rw [hlhs, hrhs] at h1
      exact h1
    · have hemp : affineSlice hpk O U y = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      unfold rieszMean heatTrace
      simp [hemp]
  -- Step 3: integrate `hpt` over `y : Euc k`.
  have hint_R := integrable_affineSlice_rieszMean hBLY hpk hp O hU (by linarith : (1 : ℝ) ≤ 1 + (k : ℝ) / 2) hT_pos
  have hint_H := integrable_affineSlice_heatTrace hBLY hpk hp O hU ht_pos
  have hint_le : (∫ y : Euc k, rieszMean (1 + (k : ℝ) / 2) (affineSlice hpk O U y) T) *
      gammaUpperTail (D + 2) (t * T) ≤
      weylConst (1 + (k : ℝ) / 2) p * T ^ (D + 1) * (4 * Real.pi * t) ^ ((p : ℝ) / 2) *
        ∫ y : Euc k, heatTrace (affineSlice hpk O U y) t := by
    rw [← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_const_mul]
    exact integral_mono (hint_R.mul_const _) (hint_H.const_mul _) hpt
  -- Step 4: combine with `hsec` and simplify constants using `weylConst_slice_one` and `weylConst_one_eq_div`.
  have hR1_le : rieszMean 1 U T * gammaUpperTail (D + 2) (t * T) ≤
      A * weylConst 1 d * T ^ (D + 1) *
        ((4 * Real.pi * t) ^ ((p : ℝ) / 2) * ∫ y : Euc k, heatTrace (affineSlice hpk O U y) t) := by
    calc rieszMean 1 U T * gammaUpperTail (D + 2) (t * T)
        ≤ (A * weylConst 1 k * ∫ y : Euc k, rieszMean (1 + (k : ℝ) / 2) (affineSlice hpk O U y) T) *
            gammaUpperTail (D + 2) (t * T) :=
          mul_le_mul_of_nonneg_right hsec (le_of_lt hgam_pos)
      _ = A * weylConst 1 k *
            ((∫ y : Euc k, rieszMean (1 + (k : ℝ) / 2) (affineSlice hpk O U y) T) *
              gammaUpperTail (D + 2) (t * T)) := by ring
      _ ≤ A * weylConst 1 k *
            (weylConst (1 + (k : ℝ) / 2) p * T ^ (D + 1) * (4 * Real.pi * t) ^ ((p : ℝ) / 2) *
              ∫ y : Euc k, heatTrace (affineSlice hpk O U y) t) :=
          mul_le_mul_of_nonneg_left hint_le (mul_nonneg (le_of_lt hA) (le_of_lt hL1k_pos))
      _ = A * (weylConst 1 k * weylConst (1 + (k : ℝ) / 2) p) * T ^ (D + 1) *
            ((4 * Real.pi * t) ^ ((p : ℝ) / 2) * ∫ y : Euc k, heatTrace (affineSlice hpk O U y) t) := by ring
      _ = A * weylConst 1 d * T ^ (D + 1) *
            ((4 * Real.pi * t) ^ ((p : ℝ) / 2) * ∫ y : Euc k, heatTrace (affineSlice hpk O U y) t) := by
          rw [weylConst_slice_one p k, hpk]
  have hT_rpow : T ^ (D + 1) = E ^ D * E * (1 + 1 / D) ^ D * (1 + 1 / D) := by
    dsimp only [T]
    rw [Real.mul_rpow (le_of_lt hE) (by positivity), Real.rpow_add hE, Real.rpow_one,
      Real.rpow_add (by positivity : 0 < 1 + 1 / D), Real.rpow_one]
    ring
  have hcoeff_eq : (D / E) * (A * weylConst 1 d * T ^ (D + 1)) /
      (weylConst 0 d * E ^ D * gammaUpperTail (D + 2) (t * T)) = C_d := by
    rw [hT_rpow, weylConst_one_eq_div d]
    dsimp only [C_d, D]
    have hL0_ne : weylConst 0 d ≠ 0 := ne_of_gt hL0_pos
    have hE_ne : E ≠ 0 := ne_of_gt hE
    have hED_ne : E ^ ((d : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hE _)
    have hgam_ne : gammaUpperTail ((d : ℝ) / 2 + 2) (t * T) ≠ 0 := ne_of_gt hgam_pos
    have hD_ne : (d : ℝ) / 2 ≠ 0 := ne_of_gt hD_pos
    have hD1_ne : (d : ℝ) / 2 + 1 ≠ 0 := by positivity
    field_simp [hL0_ne, hE_ne, hED_ne, hgam_ne, hD_ne, hD1_ne]
  have hscale_pos : 0 < (D / E) / (weylConst 0 d * E ^ D * gammaUpperTail (D + 2) (t * T)) :=
    div_pos (div_pos hD_pos hE)
      (mul_pos (mul_pos hL0_pos (Real.rpow_pos_of_pos hE _)) hgam_pos)
  have hfinal := mul_le_mul_of_nonneg_left hR1_le (le_of_lt hscale_pos)
  have hlhs_f : (D / E) / (weylConst 0 d * E ^ D * gammaUpperTail (D + 2) (t * T)) *
      (rieszMean 1 U T * gammaUpperTail (D + 2) (t * T)) =
      (D / E) * rieszMean 1 U T / (weylConst 0 d * E ^ D) := by
    have hgam_ne : gammaUpperTail (D + 2) (t * T) ≠ 0 := ne_of_gt hgam_pos
    have hL0_ne : weylConst 0 d ≠ 0 := ne_of_gt hL0_pos
    have hED_ne : E ^ D ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hE _)
    field_simp [hgam_ne, hL0_ne, hED_ne]
  have hrhs_f : (D / E) / (weylConst 0 d * E ^ D * gammaUpperTail (D + 2) (t * T)) *
      (A * weylConst 1 d * T ^ (D + 1) *
        ((4 * Real.pi * t) ^ ((p : ℝ) / 2) * ∫ y : Euc k, heatTrace (affineSlice hpk O U y) t)) =
      C_d * ((4 * Real.pi * t) ^ ((p : ℝ) / 2) * ∫ y : Euc k, heatTrace (affineSlice hpk O U y) t) := by
    rw [← hcoeff_eq]; ring
  rw [hlhs_f, hrhs_f] at hfinal
  exact hfinal

/-- The original model-based interface is retained for the version 2 proof. -/
theorem rieszMean_one_le_sliced_heat_trace (M : OpValuedLTModel) (hBLY : BerezinLiYau)
    (hHH : HarrellHermiThm21)
    {d p k : ℕ} (hpk : p + k = d) (hp : 1 ≤ p) (hk : 2 ≤ k) {A : ℝ} (hA : 0 < A)
    (hLT : AdmissibleLTConst M k A) (O : OrthGroup d)
    {U : Set (Euc d)} (hU : IsBoundedPosOpen U) {E : ℝ} (hE : 0 < E)
    (hd : 2 ≤ d) :
    let D : ℝ := (d : ℝ) / 2
    let t : ℝ := (1 - (d : ℝ) ^ (-(1 : ℝ) / 4)) * D / E
    let T : ℝ := E * (1 + 1 / D)
    let C_d : ℝ := A * (1 + 1 / D) ^ D / gammaUpperTail (D + 2) (t * T)
    (D / E) * rieszMean 1 U T / (weylConst 0 d * E ^ D) ≤
      C_d * ((4 * Real.pi * t) ^ ((p : ℝ) / 2) *
        ∫ y : Euc k, heatTrace (affineSlice hpk O U y) t) :=
  rieszMean_one_le_sectional_heat_trace hBLY hHH hpk hp hk hA
    (sectional_of_model (by omega) hLT) O hU hE hd

/-- Unsliced shifted-Riesz-mean to heat-trace bound (§2.3, third estimate, pre-count form): -/
theorem rieszMean_two_le_unsliced_heat_trace (hBLY : BerezinLiYau) (hHH : HarrellHermiThm21)
    {d : ℕ} (hd : 2 ≤ d) {U : Set (Euc d)} (hU : IsBoundedPosOpen U) {E : ℝ} (hE : 0 < E) :
    let D : ℝ := (d : ℝ) / 2
    let t : ℝ := (1 - (d : ℝ) ^ (-(1 : ℝ) / 4)) * D / E
    let T : ℝ := E * (1 + 2 / D)
    let C_d : ℝ :=
      D ^ 2 * (1 + 2 / D) ^ (D + 2) / (2 * (D + 1) * (D + 2) * gammaUpperTail (D + 3) (t * T))
    (D / (2 * E)) ^ 2 * rieszMean 2 U T / (weylConst 0 d * E ^ D) ≤
      C_d * ((4 * Real.pi * t) ^ ((d : ℝ) / 2) * heatTrace U t) := by
  intro D t T C_d
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have h1sub : 0 < 1 - (d : ℝ) ^ (-(1 : ℝ) / 4) := by
    have hlt : (d : ℝ) ^ (-(1 : ℝ) / 4) < 1 := by
      rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg (le_of_lt hd_pos)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by norm_num))
    linarith
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  have hvol_pos : 0 < vol U := hU.isFiniteVolOpen.vol_pos
  have hgam_pos : 0 < gammaUpperTail (D + 3) (t * T) :=
    gammaUpperTail_pos_of_nonneg (by positivity) (le_of_lt (mul_pos ht_pos hT_pos))
  have hmain := normRieszMean_mul_gammaTail_le_normHeatTrace hBLY hHH (by omega : 1 ≤ d)
    (le_refl (2 : ℝ)) hU hT_pos ht_pos
  have hexp : (2 : ℝ) + (d : ℝ) / 2 + 1 = D + 3 := by dsimp only [D]; ring
  rw [hexp] at hmain
  unfold normRieszMean normHeatTrace at hmain
  have hL2_pos : 0 < weylConst 2 d := weylConst_pos (by norm_num) d
  have hL0_pos : 0 < weylConst 0 d := weylConst_pos (le_refl 0) d
  have hTpow_pos : 0 < T ^ (2 + (d : ℝ) / 2) := Real.rpow_pos_of_pos hT_pos _
  -- Extract `rieszMean 2 U T * gammaUpperTail (D + 3) (t * T) ≤ weylConst 2 d * T^(D+2) * (4πt)^D * heatTrace U t`.
  have hR2_le : rieszMean 2 U T * gammaUpperTail (D + 3) (t * T) ≤
      weylConst 2 d * T ^ (D + 2) * ((4 * Real.pi * t) ^ ((d : ℝ) / 2) * heatTrace U t) := by
    have hden_pos : 0 < weylConst 2 d * vol U * T ^ (2 + (d : ℝ) / 2) :=
      mul_pos (mul_pos hL2_pos hvol_pos) hTpow_pos
    have h1 := mul_le_mul_of_nonneg_right hmain (le_of_lt hden_pos)
    have hvol_ne : vol U ≠ 0 := ne_of_gt hvol_pos
    have hL2_ne : weylConst 2 d ≠ 0 := ne_of_gt hL2_pos
    have hTp_ne : T ^ (2 + (d : ℝ) / 2) ≠ 0 := ne_of_gt hTpow_pos
    have h2 : 2 + (d : ℝ) / 2 = D + 2 := by dsimp only [D]; ring
    have hlhs : rieszMean 2 U T / (weylConst 2 d * vol U * T ^ (2 + (d : ℝ) / 2)) *
        gammaUpperTail (D + 3) (t * T) * (weylConst 2 d * vol U * T ^ (2 + (d : ℝ) / 2)) =
        rieszMean 2 U T * gammaUpperTail (D + 3) (t * T) := by
      field_simp [hL2_ne, hvol_ne, hTp_ne]
    have hrhs : (4 * Real.pi * t) ^ ((d : ℝ) / 2) * heatTrace U t / vol U *
        (weylConst 2 d * vol U * T ^ (2 + (d : ℝ) / 2)) =
        weylConst 2 d * T ^ (D + 2) * ((4 * Real.pi * t) ^ ((d : ℝ) / 2) * heatTrace U t) := by
      rw [h2]; field_simp [hvol_ne]
    rw [hlhs, hrhs] at h1
    exact h1
  have hT_rpow : T ^ (D + 2) = E ^ D * E ^ 2 * (1 + 2 / D) ^ (D + 2) := by
    dsimp only [T]
    rw [Real.mul_rpow (le_of_lt hE) (by positivity), Real.rpow_add hE, Real.rpow_two]
  have hcoeff_eq : (D / (2 * E)) ^ 2 * (weylConst 2 d * T ^ (D + 2)) /
      (weylConst 0 d * E ^ D * gammaUpperTail (D + 3) (t * T)) = C_d := by
    rw [hT_rpow, weylConst_two_eq_div d]
    dsimp only [C_d, D]
    have hL0_ne : weylConst 0 d ≠ 0 := ne_of_gt hL0_pos
    have hE_ne : E ≠ 0 := ne_of_gt hE
    have hED_ne : E ^ ((d : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hE _)
    have hgam_ne : gammaUpperTail ((d : ℝ) / 2 + 3) (t * T) ≠ 0 := ne_of_gt hgam_pos
    have hD1_ne : (d : ℝ) / 2 + 1 ≠ 0 := by positivity
    have hD2_ne : (d : ℝ) / 2 + 2 ≠ 0 := by positivity
    field_simp [hL0_ne, hE_ne, hED_ne, hgam_ne, hD1_ne, hD2_ne]
  have hscale_pos : 0 < (D / (2 * E)) ^ 2 / (weylConst 0 d * E ^ D * gammaUpperTail (D + 3) (t * T)) :=
    div_pos (sq_pos_of_pos (by positivity))
      (mul_pos (mul_pos hL0_pos (Real.rpow_pos_of_pos hE _)) hgam_pos)
  have hfinal := mul_le_mul_of_nonneg_left hR2_le (le_of_lt hscale_pos)
  have hlhs_f : (D / (2 * E)) ^ 2 / (weylConst 0 d * E ^ D * gammaUpperTail (D + 3) (t * T)) *
      (rieszMean 2 U T * gammaUpperTail (D + 3) (t * T)) =
      (D / (2 * E)) ^ 2 * rieszMean 2 U T / (weylConst 0 d * E ^ D) := by
    have hgam_ne : gammaUpperTail (D + 3) (t * T) ≠ 0 := ne_of_gt hgam_pos
    have hL0_ne : weylConst 0 d ≠ 0 := ne_of_gt hL0_pos
    have hED_ne : E ^ D ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hE _)
    field_simp [hgam_ne, hL0_ne, hED_ne]
  have hrhs_f : (D / (2 * E)) ^ 2 / (weylConst 0 d * E ^ D * gammaUpperTail (D + 3) (t * T)) *
      (weylConst 2 d * T ^ (D + 2) * ((4 * Real.pi * t) ^ ((d : ℝ) / 2) * heatTrace U t)) =
      C_d * ((4 * Real.pi * t) ^ ((d : ℝ) / 2) * heatTrace U t) := by
    rw [← hcoeff_eq]; ring
  rw [hlhs_f, hrhs_f] at hfinal
  exact hfinal

/-- Sliced count-to-heat-trace bound (2.4) with prefactor `C_d`: -/
theorem count_le_sliced_heat_trace (M : OpValuedLTModel) (hBLY : BerezinLiYau)
    (hHH : HarrellHermiThm21)
    {d p k : ℕ} (hpk : p + k = d) (hp : 1 ≤ p) (hk : 2 ≤ k) {A : ℝ} (hA : 0 < A)
    (hLT : AdmissibleLTConst M k A) (O : OrthGroup d)
    {U : Set (Euc d)} (hU : IsBoundedPosOpen U) {E : ℝ} (hE : 0 < E)
    (hd : 2 ≤ d) :
    let D : ℝ := (d : ℝ) / 2
    let t : ℝ := (1 - (d : ℝ) ^ (-(1 : ℝ) / 4)) * D / E
    let T : ℝ := E * (1 + 1 / D)
    let C_d : ℝ := A * (1 + 1 / D) ^ D / gammaUpperTail (D + 2) (t * T)
    (dirichletCount U E : ℝ) / (weylConst 0 d * vol U * E ^ D) ≤
      C_d * (((4 * Real.pi * t) ^ ((p : ℝ) / 2) / vol U) *
        ∫ y : Euc k, heatTrace (affineSlice hpk O U y) t) := by
  intro D t T C_d
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hET : E < T := by
    dsimp only [T]
    have : 0 < E / D := div_pos hE hD_pos
    nlinarith [div_mul_cancel₀ (1 : ℝ) (ne_of_gt hD_pos)]
  have hsub : T - E = E / D := by
    dsimp only [T]; field_simp [ne_of_gt hD_pos]; ring
  have hcnt := dirichletCount_le_rieszMean_one hBLY (by omega : 1 ≤ d) hU.isFiniteVolOpen hET
  rw [hsub, inv_div] at hcnt
  have hrm := rieszMean_one_le_sliced_heat_trace M hBLY hHH hpk hp hk hA hLT O hU hE hd
  have hvol_pos : 0 < vol U := hU.isFiniteVolOpen.vol_pos
  have hL0_pos : 0 < weylConst 0 d := weylConst_pos (le_refl 0) d
  have hED_pos : 0 < E ^ D := Real.rpow_pos_of_pos hE _
  calc (dirichletCount U E : ℝ) / (weylConst 0 d * vol U * E ^ D)
      ≤ ((D / E) * rieszMean 1 U T) / (weylConst 0 d * vol U * E ^ D) :=
        div_le_div_of_nonneg_right hcnt (by positivity)
    _ = ((D / E) * rieszMean 1 U T / (weylConst 0 d * E ^ D)) / vol U := by ring
    _ ≤ (C_d * ((4 * Real.pi * t) ^ ((p : ℝ) / 2) *
          ∫ y : Euc k, heatTrace (affineSlice hpk O U y) t)) / vol U :=
        div_le_div_of_nonneg_right hrm (le_of_lt hvol_pos)
    _ = C_d * (((4 * Real.pi * t) ^ ((p : ℝ) / 2) / vol U) *
          ∫ y : Euc k, heatTrace (affineSlice hpk O U y) t) := by ring

/-- Unsliced count-to-heat-trace bound (§2.3, third estimate, no operator-valued LT): -/
theorem count_le_unsliced_heat_trace (hBLY : BerezinLiYau) (hHH : HarrellHermiThm21)
    {d : ℕ} (hd : 2 ≤ d) {U : Set (Euc d)} (hU : IsBoundedPosOpen U) {E : ℝ} (hE : 0 < E) :
    let D : ℝ := (d : ℝ) / 2
    let t : ℝ := (1 - (d : ℝ) ^ (-(1 : ℝ) / 4)) * D / E
    let T : ℝ := E * (1 + 2 / D)
    let C_d : ℝ :=
      D ^ 2 * (1 + 2 / D) ^ (D + 2) / (2 * (D + 1) * (D + 2) * gammaUpperTail (D + 3) (t * T))
    (dirichletCount U E : ℝ) / (weylConst 0 d * vol U * E ^ D) ≤
      C_d * normHeatTrace U t := by
  intro D t T C_d
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hET : E < T := by
    dsimp only [T]
    have : 0 < 2 * E / D := by positivity
    have h1 : E * (1 + 2 / D) = E + 2 * E / D := by ring
    linarith
  have hsub : T - E = 2 * E / D := by dsimp only [T]; ring
  have hcnt := dirichletCount_le_rieszMean_two hBLY (by omega : 1 ≤ d) hU.isFiniteVolOpen hET
  rw [hsub, ← inv_pow, inv_div] at hcnt
  have hrm := rieszMean_two_le_unsliced_heat_trace hBLY hHH hd hU hE
  have hvol_pos : 0 < vol U := hU.isFiniteVolOpen.vol_pos
  have hL0_pos : 0 < weylConst 0 d := weylConst_pos (le_refl 0) d
  have hED_pos : 0 < E ^ D := Real.rpow_pos_of_pos hE _
  unfold normHeatTrace
  calc (dirichletCount U E : ℝ) / (weylConst 0 d * vol U * E ^ D)
      ≤ ((D / (2 * E)) ^ 2 * rieszMean 2 U T) / (weylConst 0 d * vol U * E ^ D) :=
        div_le_div_of_nonneg_right hcnt (by positivity)
    _ = ((D / (2 * E)) ^ 2 * rieszMean 2 U T / (weylConst 0 d * E ^ D)) / vol U := by ring
    _ ≤ (C_d * ((4 * Real.pi * t) ^ ((d : ℝ) / 2) * heatTrace U t)) / vol U :=
        div_le_div_of_nonneg_right hrm (le_of_lt hvol_pos)
    _ = C_d * ((4 * Real.pi * t) ^ ((d : ℝ) / 2) * heatTrace U t / vol U) := by ring

/-! ## 7. Prefactor limits `C_d → A e` and `C_d → e² / 2` -/

private lemma tendsto_one_add_div_rpow (c : ℝ) (hc : 0 < c) :
    Tendsto (fun d : ℕ => (1 + c / ((d : ℝ) / 2)) ^ ((d : ℝ) / 2)) atTop (nhds (Real.exp c)) := by
  have hlog : Tendsto (fun d : ℕ => ((d : ℝ) / 2) * Real.log (1 + c / ((d : ℝ) / 2)))
      atTop (nhds c) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun d : ℕ => c / (1 + 2 * c / (d : ℝ))) ?_ tendsto_const_nhds ?_ ?_
    · -- Lower bound `c * (d/2) / (d/2 + c) → c`.
      have h1 : Tendsto (fun d : ℕ => c / (1 + 2 * c / (d : ℝ))) atTop (nhds (c / (1 + 0))) := by
        refine tendsto_const_nhds.div (tendsto_const_nhds.add ?_) (by norm_num)
        exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using h1
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hD_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
      set x : ℝ := c / ((d : ℝ) / 2)
      have hx_pos : 0 < x := div_pos hc hD_pos
      have hinv : Real.log (1 + x)⁻¹ ≤ (1 + x)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith))
      rw [Real.log_inv] at hinv
      have hlow : x / (1 + x) ≤ Real.log (1 + x) := by
        have h1 : 1 - (1 + x)⁻¹ = x / (1 + x) := by
          field_simp [ne_of_gt (by linarith : 0 < 1 + x)]
          ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlow (le_of_lt hD_pos)
      have hsimp : (d : ℝ) / 2 * (x / (1 + x)) = c / (1 + 2 * c / (d : ℝ)) := by
        dsimp only [x]
        have h1 : (d : ℝ) / 2 ≠ 0 := ne_of_gt hD_pos
        have h2 : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
        have h3 : 1 + c / ((d : ℝ) / 2) ≠ 0 := by positivity
        have h4 : 1 + 2 * c / (d : ℝ) ≠ 0 := by positivity
        field_simp [h1, h2, h3, h4]
      linarith
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
      have hD_pos : (0 : ℝ) < (d : ℝ) / 2 := by
        have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        positivity
      have hup : Real.log (1 + c / ((d : ℝ) / 2)) ≤ c / ((d : ℝ) / 2) := by
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + c / ((d : ℝ) / 2))
        linarith
      calc (d : ℝ) / 2 * Real.log (1 + c / ((d : ℝ) / 2))
          ≤ (d : ℝ) / 2 * (c / ((d : ℝ) / 2)) := mul_le_mul_of_nonneg_left hup (le_of_lt hD_pos)
        _ = c := mul_div_cancel₀ c (ne_of_gt hD_pos)
  refine (Real.continuous_exp.tendsto c |>.comp hlog).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
  have hpos : 0 < 1 + c / ((d : ℝ) / 2) := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    positivity
  dsimp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos hpos, mul_comm]

private lemma tendsto_gammaTail_prefactor (k : ℝ) (hk : 1 ≤ k) :
    Tendsto (fun d : ℕ =>
      let D : ℝ := (d : ℝ) / 2
      let r : ℝ := (1 - (d : ℝ) ^ (-(1 : ℝ) / 4)) * D * (1 + k / D)
      gammaUpperTail (D + k + 1) r) atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun d : ℕ => 1 - (2 * (d : ℝ) + 4 * (k + 1)) / (d : ℝ) ^ ((3 : ℝ) / 2))
    ?_ tendsto_const_nhds ?_ ?_
  · -- Lower bound `1 - (2 d + 4 k + 4) / d^{3/2} → 1`
    have hzero : Tendsto (fun d : ℕ => (2 * (d : ℝ) + 4 * (k + 1)) / (d : ℝ) ^ ((3 : ℝ) / 2))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun d : ℕ => 2 / Real.sqrt (d : ℝ) + 4 * (k + 1) / (d : ℝ) ^ ((3 : ℝ) / 2))
          atTop (nhds (0 + 0)) := by
        apply Tendsto.add
        · exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        · exact tendsto_const_nhds.div_atTop
            ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp tendsto_natCast_atTop_atTop)
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have h32 : (d : ℝ) ^ ((3 : ℝ) / 2) = (d : ℝ) * Real.sqrt (d : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (le_of_lt hd_pos) (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]
        congr 1; norm_num
      rw [h32]
      have hdne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
      have hsqne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
      field_simp [hdne, hsqne]
    simpa using tendsto_const_nhds.sub hzero
  · filter_upwards [eventually_ge_atTop (16 : ℕ)] with d hd
    have hdR : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    set D : ℝ := (d : ℝ) / 2
    set r : ℝ := (1 - (d : ℝ) ^ (-(1 : ℝ) / 4)) * D * (1 + k / D)
    have hD_pos : 0 < D := by positivity
    have h1sub : 0 < 1 - (d : ℝ) ^ (-(1 : ℝ) / 4) := by
      have hlt : (d : ℝ) ^ (-(1 : ℝ) / 4) < 1 := by
        rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg (le_of_lt hd_pos)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by norm_num))
      linarith
    have hr0 : 0 ≤ r := by dsimp only [r]; positivity
    have hD_mul : D * (1 + k / D) = D + k := by
      have hDne : D ≠ 0 := ne_of_gt hD_pos
      field_simp [hDne]
    have hgap : (D + k + 1) - r = 1 + (d : ℝ) ^ (-(1 : ℝ) / 4) * (D + k) := by
      dsimp only [r]; rw [mul_assoc, hD_mul]; ring
    have hgap_ge : (1 / 2 : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 4) ≤ (D + k + 1) - r := by
      rw [hgap]
      have hpow : (d : ℝ) ^ (-(1 : ℝ) / 4) * (d : ℝ) = (d : ℝ) ^ ((3 : ℝ) / 4) := by
        have h1 := Real.rpow_add hd_pos (-(1 : ℝ) / 4) 1
        rw [Real.rpow_one] at h1
        rw [← h1]; congr 1; norm_num
      have h1 : (1 / 2 : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 4) = (d : ℝ) ^ (-(1 : ℝ) / 4) * D := by
        dsimp only [D]; linarith [hpow]
      have h2 : 0 ≤ (d : ℝ) ^ (-(1 : ℝ) / 4) * k := mul_nonneg (Real.rpow_nonneg (le_of_lt hd_pos) _) (by linarith)
      linarith
    have hgap_pos : 0 < (D + k + 1) - r :=
      lt_of_lt_of_le (by positivity) hgap_ge
    have hcheb := gammaUpperTail_ge_chebyshev (b := D + k + 1) (x := r) (by positivity) hr0 (by linarith)
    have hsq_ge : (1 / 4 : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) ≤ ((D + k + 1) - r) ^ 2 := by
      have hsq : ((1 / 2 : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 = (1 / 4 : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ _) 2, ← Real.rpow_mul (le_of_lt hd_pos)]
        norm_num
      rw [← hsq]
      nlinarith [show 0 ≤ (1 / 2 : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 4) by positivity]
    have hdiv_le : (D + k + 1) / ((D + k + 1) - r) ^ 2 ≤
        (2 * (d : ℝ) + 4 * (k + 1)) / (d : ℝ) ^ ((3 : ℝ) / 2) := by
      calc (D + k + 1) / ((D + k + 1) - r) ^ 2
          ≤ (D + k + 1) / ((1 / 4 : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_ge
        _ = (2 * (d : ℝ) + 4 * (k + 1)) / (d : ℝ) ^ ((3 : ℝ) / 2) := by
            dsimp only [D]; ring
    change 1 - (2 * (d : ℝ) + 4 * (k + 1)) / (d : ℝ) ^ ((3 : ℝ) / 2) ≤ gammaUpperTail (D + k + 1) r
    linarith
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with d hd
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    have h1sub : 0 ≤ 1 - (d : ℝ) ^ (-(1 : ℝ) / 4) := by
      have hlt : (d : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 := by
        rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) by ring, Real.rpow_neg (le_of_lt hd_pos)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by norm_num))
      linarith
    exact gammaUpperTail_le_one (by positivity) (by positivity)

/-- Limit of the sliced prefactor `C_d → A · e` as `d → ∞` (for any fixed `A > 0`). -/
theorem sliced_prefactor_tendsto (A : ℝ) (hA : 0 < A) :
    Tendsto (fun d : ℕ =>
      let D : ℝ := (d : ℝ) / 2
      let r : ℝ := (1 - (d : ℝ) ^ (-(1 : ℝ) / 4)) * D * (1 + 1 / D)
      A * (1 + 1 / D) ^ D / gammaUpperTail (D + 2) r)
      atTop (nhds (A * Real.exp 1)) := by
  have h1 := tendsto_one_add_div_rpow 1 zero_lt_one
  have h2 := tendsto_gammaTail_prefactor 1 le_rfl
  have h3 : Tendsto (fun d : ℕ =>
      let D : ℝ := (d : ℝ) / 2
      let r : ℝ := (1 - (d : ℝ) ^ (-(1 : ℝ) / 4)) * D * (1 + 1 / D)
      A * (1 + 1 / D) ^ D / gammaUpperTail (D + 1 + 1) r)
      atTop (nhds (A * Real.exp 1 / 1)) :=
    (tendsto_const_nhds.mul h1).div h2 one_ne_zero
  rw [div_one] at h3
  refine h3.congr fun d => ?_
  dsimp only
  rw [show (d : ℝ) / 2 + 1 + 1 = (d : ℝ) / 2 + 2 by ring]

/-- Limit of the unsliced prefactor `C_d → e² / 2` as `d → ∞`. -/
theorem unsliced_prefactor_tendsto :
    Tendsto (fun d : ℕ =>
      let D : ℝ := (d : ℝ) / 2
      let r : ℝ := (1 - (d : ℝ) ^ (-(1 : ℝ) / 4)) * D * (1 + 2 / D)
      D ^ 2 * (1 + 2 / D) ^ (D + 2) / (2 * (D + 1) * (D + 2) * gammaUpperTail (D + 3) r))
      atTop (nhds (Real.exp 1 ^ 2 / 2)) := by
  have h1 := tendsto_one_add_div_rpow 2 (by norm_num)
  have h2 := tendsto_gammaTail_prefactor 2 (by norm_num)
  have hinvD : Tendsto (fun d : ℕ => ((d : ℝ) / 2)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have hsq : Tendsto (fun d : ℕ => (1 + 2 / ((d : ℝ) / 2)) ^ (2 : ℝ)) atTop (nhds 1) := by
    have hbase : Tendsto (fun d : ℕ => 1 + 2 * ((d : ℝ) / 2)⁻¹) atTop (nhds (1 + 2 * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hinvD)
    have hbase' : Tendsto (fun d : ℕ => 1 + 2 / ((d : ℝ) / 2)) atTop (nhds 1) := by
      simpa [div_eq_mul_inv] using hbase
    have hpow := hbase'.rpow_const (p := (2 : ℝ)) (Or.inl one_ne_zero)
    simpa using hpow
  have hrat : Tendsto (fun d : ℕ =>
      (1 : ℝ) / (2 * (1 + ((d : ℝ) / 2)⁻¹) * (1 + 2 * ((d : ℝ) / 2)⁻¹)))
      atTop (nhds (1 / 2)) := by
    have hd1 : Tendsto (fun d : ℕ => 1 + ((d : ℝ) / 2)⁻¹) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hinvD
    have hd2 : Tendsto (fun d : ℕ => 1 + 2 * ((d : ℝ) / 2)⁻¹) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinvD)
    have hden : Tendsto (fun d : ℕ => 2 * (1 + ((d : ℝ) / 2)⁻¹) * (1 + 2 * ((d : ℝ) / 2)⁻¹))
        atTop (nhds 2) := by
      simpa using (tendsto_const_nhds.mul hd1).mul hd2
    exact tendsto_const_nhds.div hden two_ne_zero
  have hcomb : Tendsto (fun d : ℕ =>
      let D : ℝ := (d : ℝ) / 2
      let r : ℝ := (1 - (d : ℝ) ^ (-(1 : ℝ) / 4)) * D * (1 + 2 / D)
      ((1 : ℝ) / (2 * (1 + D⁻¹) * (1 + 2 * D⁻¹))) *
        ((1 + 2 / D) ^ D * (1 + 2 / D) ^ (2 : ℝ)) / gammaUpperTail (D + 2 + 1) r)
      atTop (nhds ((1 / 2) * (Real.exp 2 * 1) / 1)) :=
    (hrat.mul (h1.mul hsq)).div h2 one_ne_zero
  have hlim : (1 / 2 : ℝ) * (Real.exp 2 * 1) / 1 = Real.exp 1 ^ 2 / 2 := by
    rw [← Real.exp_natCast_mul 2 1]; norm_num; ring
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  dsimp only
  set D : ℝ := (d : ℝ) / 2
  have hD_pos : 0 < D := by positivity
  have hDne : D ≠ 0 := ne_of_gt hD_pos
  have hbase_pos : 0 < 1 + 2 / D := by positivity
  have hrpow : (1 + 2 / D) ^ (D + 2) = (1 + 2 / D) ^ D * (1 + 2 / D) ^ (2 : ℝ) :=
    Real.rpow_add hbase_pos D 2
  have h3 : D + 2 + 1 = D + 3 := by ring
  rw [hrpow, h3]
  have hD1 : D + 1 ≠ 0 := by positivity
  have hD2 : D + 2 ≠ 0 := by positivity
  have h1D : 1 + D⁻¹ ≠ 0 := by positivity
  have h2D : 1 + 2 * D⁻¹ ≠ 0 := by positivity
  have h1eq : 1 + D⁻¹ = (D + 1) / D := by field_simp [hDne]
  have h2eq : 1 + 2 * D⁻¹ = (D + 2) / D := by field_simp [hDne]
  rw [h1eq, h2eq]
  field_simp [hDne, hD1, hD2]

end PolyaHighDim
