-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.RadialDefs
public import PolyaHighDim.Proofs.RadialIntegrate

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient InnerProductSpace

namespace PolyaHighDim.Radial

/-! The two branches of the multiplier agree to first order at the equator. -/

private def sigma (t : ℝ) : ℝ := if t ≤ 0 then 3 / (1 - 4 * t) else 3 + 12 * t

private def sigmaD (t : ℝ) : ℝ := 12 / (1 - 4 * min t 0) ^ 2

private theorem sigma_right {t : ℝ} (ht : 0 ≤ t) : sigma t = 3 + 12 * t := by
  rcases ht.eq_or_lt with rfl | h
  · norm_num [sigma]
  · exact ite_eq_right h.not_ge

private theorem hasDerivAt_sigma (t : ℝ) : HasDerivAt sigma (sigmaD t) t := by
  have hl (s : ℝ) (hs : s ≤ 0) :
      HasDerivAt (fun y : ℝ => 3 / (1 - 4 * y)) (sigmaD s) s := by
    refine ((hasDerivAt_const s (3 : ℝ)).fun_div
      (((hasDerivAt_id' s).const_mul 4).const_sub 1) (by dsimp; linarith)).congr_deriv ?_
    norm_num [sigmaD, min_eq_left hs]
  have hr (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt (fun y : ℝ => 3 + 12 * y) (sigmaD s) s := by
    refine (((hasDerivAt_id' s).const_mul 12).const_add 3).congr_deriv ?_
    norm_num [sigmaD, min_eq_right hs]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact (hl t ht.le).congr_of_eventuallyEq
      ((gt_mem_nhds ht).mono fun _ hy => ite_eq_left (le_of_lt hy))
  · rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    apply HasDerivWithinAt.union
    · exact (hl 0 le_rfl).hasDerivWithinAt.congr (fun _ hy => ite_eq_left hy) (ite_eq_left le_rfl)
    · exact (hr 0 le_rfl).hasDerivWithinAt.congr (fun _ hy => sigma_right hy)
        (sigma_right le_rfl)
  · exact (hr t ht.le).congr_of_eventuallyEq
      ((lt_mem_nhds ht).mono fun _ hy => sigma_right (le_of_lt hy))

private theorem contDiff_sigma : ContDiff ℝ 1 sigma := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (hasDerivAt_sigma t).differentiableAt, ?_⟩
  rw [show deriv sigma = sigmaD from funext fun t => (hasDerivAt_sigma t).deriv]
  exact continuous_const.div (by fun_prop)
    (fun t => pow_ne_zero 2 (by have := min_le_right t (0 : ℝ); dsimp; linarith))

private theorem sigma_lower {t : ℝ} (ht : -1 ≤ t) (ht' : t ≤ 0) :
    3 / 5 ≤ (1 - t ^ 2) * (sigmaD t - sigma t ^ 2) - t * sigma t := by
  have hd : 0 < 1 - 4 * t := by linarith
  simp only [sigmaD, min_eq_left ht', sigma, ite_eq_left ht']
  field_simp
  rw [le_div_iff₀ (pow_pos (by linarith : 0 < 1 - t * 4) 2)]
  nlinarith [mul_nonneg (show 0 ≤ 4 - t by linarith) (show 0 ≤ t + 1 by linarith)]

private theorem sigma_loss {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    3 / 5 - 500 ≤ (1 - t ^ 2) * (sigmaD t - sigma t ^ 2) - t * sigma t := by
  rw [sigma_right ht]
  have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith
  have h2 : (3 + 12 * t) ^ 2 ≤ 225 := by nlinarith
  have h3 : 0 ≤ sigmaD t := by unfold sigmaD; positivity
  nlinarith [mul_nonneg h1 h3, mul_nonneg (sq_nonneg t) (sq_nonneg (3 + 12 * t))]

variable {d : ℕ} {p e x : Euc d} {R : ℝ} {v : Euc d → ℝ}

private def cosine (p e x : Euc d) : ℝ := inner ℝ (unit p x) e

private theorem smul_unit_eq (p x : Euc d) : ‖x - p‖ • unit p x = x - p := by
  by_cases h : x = p
  · simp [h]
  rw [unit, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)), one_smul]

private theorem mul_cosine (p e x : Euc d) :
    ‖x - p‖ * cosine p e x = inner ℝ e (x - p) := by
  rw [cosine, ← real_inner_smul_left, smul_unit_eq, real_inner_comm]

private theorem cosine_bounds (he : ‖e‖ = 1) (hx : x ≠ p) :
    -1 ≤ cosine p e x ∧ cosine p e x ≤ 1 := by
  apply abs_le.mp
  simpa only [cosine, unit_norm hx, he, one_mul] using abs_real_inner_le_norm (unit p x) e

private theorem unit_tangent (e : Euc d) (hx : x ≠ p) :
    inner ℝ (unit p x) (tangent p x e) = 0 := by
  rw [tangent, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, unit_norm hx]
  ring

private theorem tangent_sq (he : ‖e‖ = 1) (hx : x ≠ p) :
    ‖tangent p x e‖ ^ 2 = 1 - cosine p e x ^ 2 := by
  rw [tangent, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, unit_norm hx, he, real_inner_comm (unit p x) e, cosine]
  ring

private theorem tangent_gradient (v : Euc d → ℝ) (e : Euc d) (hx : x ≠ p) :
    inner ℝ (tangent p x (∇ v x)) (tangent p x e) = fderiv ℝ v x (tangent p x e) := by
  rw [tangent, inner_sub_left, real_inner_smul_left, unit_tangent e hx,
    inner_gradient_left, mul_zero, sub_zero]

private theorem contDiffAt_radius (hx : x ≠ p) :
    ContDiffAt ℝ 1 (fun y => ‖y - p‖) x :=
  (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hx)

private theorem contDiffAt_unit (hx : x ≠ p) : ContDiffAt ℝ 1 (unit p) x :=
  ((contDiffAt_radius hx).inv (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))).smul
    (contDiffAt_id.sub contDiffAt_const)

private theorem contDiffAt_cosine (e : Euc d) (hx : x ≠ p) :
    ContDiffAt ℝ 1 (cosine p e) x :=
  (contDiffAt_unit hx).inner ℝ contDiffAt_const

private theorem deriv_radius_apply (hx : x ≠ p) (z : Euc d) :
    fderiv ℝ (fun y => ‖y - p‖) x z = inner ℝ (unit p x) z := by
  have hn : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have hs := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const p).norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [id_eq, Real.sqrt_sq (norm_nonneg _)] at hs
  rw [hs.fderiv, unit, real_inner_smul_left]
  change 1 / (2 * ‖x - p‖) * (2 • inner ℝ (x - p) z) = ‖x - p‖⁻¹ * inner ℝ (x - p) z
  rw [two_smul]
  field_simp
  ring

private theorem deriv_mul_apply {f g : Euc d → ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (z : Euc d) :
    fderiv ℝ (fun y => f y * g y) x z = f x * fderiv ℝ g x z + g x * fderiv ℝ f x z := by
  rw [fderiv_fun_mul hf hg]
  rfl

private theorem deriv_cosine_apply (hx : x ≠ p) (e z : Euc d) :
    ‖x - p‖ * fderiv ℝ (cosine p e) x z =
      inner ℝ e z - cosine p e x * inner ℝ (unit p x) z := by
  have ha : HasFDerivAt (fun y => ‖y - p‖ * cosine p e y) (innerSL ℝ e) x := by
    simp_rw [mul_cosine]
    exact (innerSL ℝ e).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const p)
  have h := congrArg (fun L : Euc d →L[ℝ] ℝ => L z) ha.fderiv
  change fderiv ℝ (fun y => ‖y - p‖ * cosine p e y) x z = inner ℝ e z at h
  rw [deriv_mul_apply ((contDiffAt_radius hx).differentiableAt one_ne_zero)
    ((contDiffAt_cosine e hx).differentiableAt one_ne_zero), deriv_radius_apply hx] at h
  exact eq_sub_of_add_eq h

private theorem deriv_cosine_radial (hx : x ≠ p) (e : Euc d) :
    fderiv ℝ (cosine p e) x (x - p) = 0 := by
  have h : inner ℝ (unit p x) (x - p) = ‖x - p‖ := by
    rw [unit, real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)), one_mul]
  apply mul_left_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
  rw [deriv_cosine_apply hx, h, ← mul_cosine]
  ring

private theorem deriv_cosine_tangent (he : ‖e‖ = 1) (hx : x ≠ p) :
    ‖x - p‖ * fderiv ℝ (cosine p e) x (tangent p x e) = 1 - cosine p e x ^ 2 := by
  rw [deriv_cosine_apply hx, unit_tangent e hx, tangent, inner_sub_right,
    inner_smul_right, real_inner_self_eq_norm_sq, he, real_inner_comm (unit p x) e, cosine]
  ring

/-- Divergence of the field F x • (‖x - p‖ • e - cosine p e x • (x - p)). -/
private def planeDiv (p e : Euc d) (F : Euc d → ℝ) (x : Euc d) : ℝ :=
  fderiv ℝ (fun y => ‖y - p‖ * F y) x e -
    (fderiv ℝ (fun y => cosine p e y * F y) x (x - p) + (d : ℝ) * (cosine p e x * F x))

private theorem planeDiv_eq (hd : d = 2) (e : Euc d) (hx : x ≠ p)
    {F : Euc d → ℝ} (hF : DifferentiableAt ℝ F x) :
    planeDiv p e F x = ‖x - p‖ * fderiv ℝ F x (tangent p x e) - cosine p e x * F x := by
  have h : ‖x - p‖ * fderiv ℝ F x (unit p x) = fderiv ℝ F x (x - p) := by
    rw [← smul_eq_mul, ← map_smul, smul_unit_eq]
  rw [planeDiv, deriv_mul_apply ((contDiffAt_radius hx).differentiableAt one_ne_zero) hF,
    deriv_mul_apply ((contDiffAt_cosine e hx).differentiableAt one_ne_zero) hF,
    deriv_radius_apply hx, deriv_cosine_radial hx, ← h, tangent, map_sub, map_smul, smul_eq_mul,
    show (d : ℝ) = 2 by simp [hd], cosine]
  ring

private theorem integral_deriv_const (e : Euc d) {f : Euc d → ℝ} (hf : ContDiff ℝ 1 f)
    (hk : HasCompactSupport f) :
    Integrable (fun x => fderiv ℝ f x e) ∧ (∫ x, fderiv ℝ f x e) = 0 := by
  have hi : Integrable (fun x => fderiv ℝ f x e) :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hk.fderiv_apply ℝ e)
  refine ⟨hi, ?_⟩
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ => (1 : ℝ)) (g := f) (v := e)
    (by simp) (by simpa using hi)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport (μ := volume) hk)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable one_ne_zero x)
  simpa using h

private theorem integral_planeDiv (p e : Euc d) {F : Euc d → ℝ}
    (hF : ∀ x, x ≠ p → ContDiffAt ℝ 1 F x) (hk : HasCompactSupport F) (hp : F =ᶠ[𝓝 p] 0) :
    Integrable (planeDiv p e F) ∧ (∫ x, planeDiv p e F x) = 0 := by
  have hprod (f : Euc d → ℝ) (hf : ∀ x, x ≠ p → ContDiffAt ℝ 1 f x) :
      ContDiff ℝ 1 (fun x => f x * F x) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = p
    · subst x
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hp] with y hy
      simp [hy]
    exact (hf x hx).mul (hF x hx)
  obtain ⟨hi, hz⟩ := integral_deriv_const e (hprod (fun x => ‖x - p‖)
    (fun _ hx => contDiffAt_radius hx)) (hk.mul_left (f := fun x => ‖x - p‖))
  obtain ⟨hi', hz'⟩ := integral_div_smul_sub p (hprod (cosine p e)
    (fun _ hx => contDiffAt_cosine e hx)) (hk.mul_left (f := cosine p e))
  refine ⟨hi.sub hi', ?_⟩
  unfold planeDiv
  rw [integral_sub hi hi', hz, hz', sub_zero]

private def amplitude (p e : Euc d) (R : ℝ) (v : Euc d → ℝ) (x : Euc d) : ℝ :=
  w R ‖x - p‖ ^ 3 * (sigma (cosine p e x) * v x ^ 2)

private theorem contDiffAt_weight_cube (hR : 0 < R) {r : ℝ} (hr : 0 ≤ r) :
    ContDiffAt ℝ 1 (fun s => w R s ^ 3) r :=
  ((contDiffAt_const.add contDiffAt_id).inv (add_pos_of_pos_of_nonneg hR hr).ne').pow 3

private theorem contDiffAt_spatial_weight (hR : 0 < R) (hx : x ≠ p) :
    ContDiffAt ℝ 1 (fun y => w R ‖y - p‖ ^ 3) x :=
  ((contDiffAt_const.add (contDiffAt_radius hx)).inv
    (add_pos_of_pos_of_nonneg hR (norm_nonneg (x - p))).ne').pow 3

private theorem contDiffAt_amplitude (hR : 0 < R) (hc : ContDiff ℝ ∞ v)
    (e : Euc d) (hx : x ≠ p) : ContDiffAt ℝ 1 (amplitude p e R v) x :=
  (contDiffAt_spatial_weight hR hx).mul
    ((contDiff_sigma.contDiffAt.comp x (contDiffAt_cosine e hx)).mul
      ((hc.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt.pow 2))

private theorem integral_div_amplitude (hR : 0 < R) (hc : ContDiff ℝ ∞ v)
    (hk : HasCompactSupport v) (hp : p ∉ tsupport v) (e : Euc d) :
    Integrable (planeDiv p e (amplitude p e R v)) ∧
      (∫ x, planeDiv p e (amplitude p e R v) x) = 0 := by
  refine integral_planeDiv p e (fun _ hx => contDiffAt_amplitude hR hc e hx) (hk.mono ?_) ?_
  · intro x hx
    change amplitude p e R v x ≠ 0 at hx
    intro hv
    exact hx (by simp [amplitude, hv])
  · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with x hx
    simp [amplitude, hx]

private theorem deriv_weight_tangent (hR : 0 < R) (e : Euc d) (hx : x ≠ p) :
    fderiv ℝ (fun y => w R ‖y - p‖ ^ 3) x (tangent p x e) = 0 := by
  have hw := (contDiffAt_weight_cube hR (norm_nonneg (x - p))).differentiableAt one_ne_zero
  change fderiv ℝ ((fun s => w R s ^ 3) ∘ (fun y => ‖y - p‖)) x (tangent p x e) = 0
  rw [fderiv_comp x hw ((contDiffAt_radius hx).differentiableAt one_ne_zero),
    ContinuousLinearMap.comp_apply, deriv_radius_apply hx, unit_tangent e hx, map_zero]

private theorem deriv_profile_tangent (he : ‖e‖ = 1) (hx : x ≠ p) :
    ‖x - p‖ * fderiv ℝ (fun y => sigma (cosine p e y)) x (tangent p x e) =
      (1 - cosine p e x ^ 2) * sigmaD (cosine p e x) := by
  have ht := (contDiffAt_cosine e hx).differentiableAt one_ne_zero
  have hs := (hasDerivAt_sigma (cosine p e x)).comp_hasFDerivAt x ht.hasFDerivAt
  change ‖x - p‖ * fderiv ℝ (sigma ∘ cosine p e) x (tangent p x e) = _
  rw [hs.fderiv]
  change ‖x - p‖ * (sigmaD (cosine p e x) * fderiv ℝ (cosine p e) x (tangent p x e)) = _
  rw [← deriv_cosine_tangent he hx]
  ring

private theorem div_amplitude (hd : d = 2) (hR : 0 < R) (hc : ContDiff ℝ ∞ v)
    (he : ‖e‖ = 1) (hx : x ≠ p) :
    planeDiv p e (amplitude p e R v) x =
      w R ‖x - p‖ ^ 3 * (((1 - cosine p e x ^ 2) * sigmaD (cosine p e x) -
        cosine p e x * sigma (cosine p e x)) * v x ^ 2 +
        2 * ‖x - p‖ * sigma (cosine p e x) * v x *
          inner ℝ (tangent p x (∇ v x)) (tangent p x e)) := by
  have hw : DifferentiableAt ℝ (fun y => w R ‖y - p‖ ^ 3) x :=
    (contDiffAt_spatial_weight hR hx).differentiableAt one_ne_zero
  have hs : DifferentiableAt ℝ (fun y => sigma (cosine p e y)) x :=
    (contDiff_sigma.contDiffAt.comp x (contDiffAt_cosine e hx)).differentiableAt one_ne_zero
  have hv := hc.differentiable (by simp) x
  have hsq : DifferentiableAt ℝ (fun y => v y ^ 2) x := hv.pow 2
  have hprod : DifferentiableAt ℝ (fun y => sigma (cosine p e y) * v y ^ 2) x := hs.mul hsq
  have hv2 (z : Euc d) : fderiv ℝ (fun y => v y ^ 2) x z = 2 * v x * fderiv ℝ v x z := by
    simp only [sq, deriv_mul_apply hv hv]
    ring
  rw [planeDiv_eq hd e hx ((contDiffAt_amplitude hR hc e hx).differentiableAt one_ne_zero)]
  unfold amplitude
  rw [deriv_mul_apply hw hprod, deriv_weight_tangent hR e hx,
    deriv_mul_apply hs hsq, hv2, tangent_gradient v e hx, ← deriv_profile_tangent he hx]
  ring

/-- Completing the square in the tangent plane. The extra nonnegative term
accounts for the factor (W * r)² in the cost of the multiplier. -/
private theorem angular_square (T Z : Euc d) {W r t s s' c a : ℝ}
    (hW : 0 ≤ W) (hr : 0 ≤ r) (hWr : W * r ≤ 1) (hZ : ‖Z‖ ^ 2 = 1 - t ^ 2)
    (hc : c ≤ (1 - t ^ 2) * (s' - s ^ 2) - t * s) :
    c * (W ^ 3 * a ^ 2) ≤ W * ‖T‖ ^ 2 +
      W ^ 3 * (((1 - t ^ 2) * s' - t * s) * a ^ 2 + 2 * r * s * a * inner ℝ T Z) := by
  have hsq := mul_nonneg hW (sq_nonneg ‖T + (W ^ 2 * r * s * a) • Z‖)
  rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hZ] at hsq
  have hrem : 0 ≤ 1 - (W * r) ^ 2 := by nlinarith [mul_nonneg hW hr]
  have hcost : 0 ≤ W ^ 3 * (1 - (W * r) ^ 2) * s ^ 2 * a ^ 2 * ‖Z‖ ^ 2 := by positivity
  rw [hZ] at hcost
  linarith only [hsq, hcost, mul_le_mul_of_nonneg_right hc
    (show 0 ≤ W ^ 3 * a ^ 2 by positivity)]

private theorem continuous_weight (p : Euc d) (hR : 0 < R) :
    Continuous (fun x => w R ‖x - p‖) :=
  (continuous_const.add (continuous_id.sub continuous_const).norm).inv₀
    (fun x => (add_pos_of_pos_of_nonneg hR (norm_nonneg (x - p))).ne')

private theorem integrable_plane_mass (p : Euc d) (hR : 0 < R)
    (hc : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) :
    Integrable (fun x => w R ‖x - p‖ ^ 3 * v x ^ 2) := by
  apply (((continuous_weight p hR).pow 3).mul (hc.continuous.pow 2)).integrable_of_hasCompactSupport
  refine hk.mono ?_
  intro x hx hv
  exact hx (by simp [hv])

private theorem integrable_plane_energy (hR : 0 < R) (hc : ContDiff ℝ ∞ v)
    (hk : HasCompactSupport v) (hp : p ∉ tsupport v) :
    Integrable (fun x => w R ‖x - p‖ * ‖tangent p x (∇ v x)‖ ^ 2) := by
  have hg : Continuous (fun x => ∇ v x) :=
    (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp
      (hc.continuous_fderiv (by simp))
  have ht : Continuous (fun x => tangent p x (∇ v x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = p
    · subst x
      have h0 : p ∉ tsupport (fderiv ℝ v) := fun h => hp (tsupport_fderiv_subset ℝ h)
      refine (continuousAt_const (y := (0 : Euc d))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h0] with y hy
      simp [tangent, gradient, hy]
    have hu := (contDiffAt_unit hx).continuousAt
    have hi : ContinuousAt (fun y => inner ℝ (unit p y) (∇ v y)) x :=
      hu.inner hg.continuousAt
    exact hg.continuousAt.sub (hi.smul hu)
  apply ((continuous_weight p hR).mul (ht.norm.pow 2)).integrable_of_hasCompactSupport
  refine (hk.fderiv ℝ).mono ?_
  intro x hx hzero
  exact hx (by simp [tangent, gradient, hzero])

private theorem planeDiv_at_center (R : ℝ) (e : Euc d) (hp : p ∉ tsupport v) :
    planeDiv p e (amplitude p e R v) p = 0 := by
  have h0 : (fun x => ‖x - p‖ * amplitude p e R v x) =ᶠ[𝓝 p] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with x hx
    simp [amplitude, hx]
  rw [planeDiv, h0.fderiv_eq]
  simp [cosine, unit]

private theorem pointwise_plane (hd : d = 2) (hR : 0 < R) (hc : ContDiff ℝ ∞ v)
    (hp : p ∉ tsupport v) (he : ‖e‖ = 1) (x : Euc d) :
    3 / 5 * (w R ‖x - p‖ ^ 3 * v x ^ 2) ≤
      w R ‖x - p‖ * ‖tangent p x (∇ v x)‖ ^ 2 +
        500 * {y : Euc d | 0 < inner ℝ e (y - p)}.indicator
          (fun y => w R ‖y - p‖ ^ 3 * v y ^ 2) x +
        planeDiv p e (amplitude p e R v) x := by
  by_cases hx : x = p
  · subst x
    have hv : v p = 0 := (notMem_tsupport_iff_eventuallyEq.mp hp).eq_of_nhds
    rw [planeDiv_at_center R e hp, Set.indicator_of_notMem (by simp), hv]
    simpa using mul_nonneg (w_pos hR (norm_nonneg (p - p))).le
      (sq_nonneg ‖tangent p p (∇ v p)‖)
  have hwr : w R ‖x - p‖ * ‖x - p‖ ≤ 1 :=
    (inv_mul_le_one₀ (add_pos_of_pos_of_nonneg hR (norm_nonneg (x - p)))).mpr
      (le_add_of_nonneg_left hR.le)
  have hsq {c : ℝ} := angular_square (c := c) (a := v x) (tangent p x (∇ v x)) (tangent p x e)
    (w_pos hR (norm_nonneg (x - p))).le (norm_nonneg _) hwr (tangent_sq he hx)
    (s := sigma (cosine p e x)) (s' := sigmaD (cosine p e x))
  obtain ⟨hlo, hhi⟩ := cosine_bounds he hx
  have hiff : x ∈ {y : Euc d | 0 < inner ℝ e (y - p)} ↔ 0 < cosine p e x := by
    rw [Set.mem_ofPred_eq, ← mul_cosine, mul_pos_iff_of_pos_left
      (norm_pos_iff.mpr (sub_ne_zero.mpr hx))]
  rw [div_amplitude hd hR hc he hx]
  by_cases ht : 0 < cosine p e x
  · rw [Set.indicator_of_mem (hiff.mpr ht)]
    linarith only [hsq (sigma_loss ht.le hhi)]
  · rw [Set.indicator_of_notMem (mt hiff.mp ht), mul_zero, add_zero]
    exact hsq (sigma_lower hlo (not_lt.mp ht))

/-- The tangential energy controls the weighted mass in the plane, up to
a loss on the half-plane to the right of the center. -/
theorem plane_angular {d : ℕ} (hd : d = 2) {p : Euc d} {R : ℝ} (hR : 0 < R)
    {v : Euc d → ℝ} (hc : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) (hp : p ∉ tsupport v) :
    (3 / 5 : ℝ) * (∫ x, w R ‖x - p‖ ^ 3 * v x ^ 2) ≤
      (∫ x, w R ‖x - p‖ * ‖tangent p x (∇ v x)‖ ^ 2) +
        500 * ∫ x in {x : Euc d | p ⟨0, by omega⟩ < x ⟨0, by omega⟩},
          w R ‖x - p‖ ^ 3 * v x ^ 2 := by
  let i : Fin d := ⟨0, by omega⟩
  let e := EuclideanSpace.basisFun (Fin d) ℝ i
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one i
  let S := {x : Euc d | 0 < inner ℝ e (x - p)}
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const
      ((innerSL ℝ e).continuous.comp (continuous_id.sub continuous_const))).measurableSet
  have hcoord : S = {x : Euc d | p i < x i} := by
    ext x
    simp [S, e, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, sub_pos]
  have hm := integrable_plane_mass p hR hc hk
  have hg := integrable_plane_energy hR hc hk hp
  have hs := (hm.indicator hS).const_mul (500 : ℝ)
  obtain ⟨hdiv, hz⟩ := integral_div_amplitude hR hc hk hp e
  have hi := integral_mono (hm.const_mul (3 / 5 : ℝ)) ((hg.add hs).add hdiv)
    (pointwise_plane hd hR hc hp he)
  rw [integral_const_mul, integral_add' (hg.add hs) hdiv, hz, add_zero, integral_add' hg hs,
    integral_const_mul, integral_indicator hS, hcoord] at hi
  exact hi

end PolyaHighDim.Radial
