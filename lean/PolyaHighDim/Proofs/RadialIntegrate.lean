-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.RadialDefs
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient InnerProductSpace

namespace PolyaHighDim.Radial

variable {d : ℕ} {p x : Euc d} {R ε r : ℝ}

private theorem deriv_w (hR : 0 < R) (hr : 0 < r) :
    HasDerivAt (w R) (-(w R r ^ 2)) r := by
  refine (((hasDerivAt_id' r).const_add R).inv (add_pos hR hr).ne').congr_deriv ?_
  simp [w, div_eq_mul_inv]

private theorem deriv_tau (hR : 0 < R) (hr : 0 < r) :
    HasDerivAt (tau R ε) (-ε * w R r ^ 2) r := by
  refine (((deriv_w hR hr).const_mul ε).const_add 1).congr_deriv ?_
  ring

private theorem deriv_lam (hR : 0 < R) (hr : 0 < r) :
    HasDerivAt (lam R ε) (-2 * ε * R * w R r ^ 3) r := by
  refine ((((deriv_w hR hr).fun_pow 2).const_mul (ε * R)).const_add 1).congr_deriv ?_
  norm_num
  ring

/-- The logarithmic derivative of the radial Jacobian is ε times ell. -/
theorem hasDerivAt_J (hd : 2 ≤ d) (hR : 0 < R) (he : 0 < ε) (hr : 0 < r) :
    HasDerivAt (J d R ε) (ε * ell d R ε r * J d R ε r) r := by
  have ht := (tau_pos hR he hr.le).ne'
  have hl := (lam_pos hR he hr.le).ne'
  have htau : HasDerivAt (fun t => tau R ε t ^ (d - 1))
      (-((d : ℝ) - 1) * ε * w R r ^ 2 / tau R ε r * tau R ε r ^ (d - 1)) r := by
    refine ((deriv_tau hR hr).fun_pow (d - 1)).congr_deriv ?_
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hp : tau R ε r ^ (d - 1) = tau R ε r ^ (d - 1 - 1) * tau R ε r := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d - 1)]
    rw [hp]
    field_simp
  refine ((deriv_lam hR hr).fun_mul htau).congr_deriv ?_
  unfold J ell
  field_simp
  ring

private theorem deriv_ell (d : ℕ) (hR : 0 < R) (he : 0 < ε) (hr : 0 < r) :
    HasDerivAt (ell d R ε) (ellD d R ε r) r := by
  have ht := (tau_pos hR he hr.le).ne'
  have hl := (lam_pos hR he hr.le).ne'
  have hw := deriv_w hR hr
  refine (((hw.fun_pow 3 |>.const_mul (-2 * R)).fun_div (deriv_lam hR hr) hl).fun_sub
    ((hw.fun_pow 2 |>.const_mul ((d : ℝ) - 1)).fun_div (deriv_tau hR hr) ht)).congr_deriv ?_
  unfold ellD
  norm_num
  field_simp
  ring

theorem hasDerivAt_drip (d : ℕ) (hR : 0 < R) (he : 0 < ε) (hr : 0 < r) :
    HasDerivAt (drip d R ε) (dripD d R ε r) r := by
  have hl := (lam_pos hR he hr.le).ne'
  refine ((deriv_ell d hR he hr).fun_div ((deriv_lam hR hr).fun_pow 2)
    (pow_ne_zero _ hl)).congr_deriv ?_
  unfold dripD
  norm_num
  field_simp
  ring

/-- Integrate the divergence of x ↦ f x • (x - p) by parts along an orthonormal basis. -/
theorem integral_div_smul_sub (p : Euc d) {f : Euc d → ℝ}
    (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) :
    Integrable (fun x => fderiv ℝ f x (x - p) + (d : ℝ) * f x) ∧
      (∫ x, fderiv ℝ f x (x - p) + (d : ℝ) * f x) = 0 := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let u (i : Fin d) : Euc d →L[ℝ] ℝ := innerSL ℝ (b i)
  let t (i : Fin d) (x : Euc d) := u i (x - p) * fderiv ℝ f x (b i)
  have hc (i : Fin d) : Continuous (fun x => u i (x - p)) :=
    (u i).continuous.comp (continuous_id.sub continuous_const)
  have hi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hk
  have hit (i : Fin d) : Integrable (t i) :=
    ((hc i).mul ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      ).integrable_of_hasCompactSupport ((hk.fderiv_apply ℝ (b i)).mul_left
        (f := fun x => u i (x - p)))
  have ht (i : Fin d) : (∫ x, t i x) = -(∫ x, f x) := by
    have hdu (x : Euc d) : HasFDerivAt (fun y => u i (y - p)) (u i) x := by
      exact (u i).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const p)
    have he (x : Euc d) : fderiv ℝ (fun y => u i (y - p)) x (b i) = 1 := by
      rw [(hdu x).fderiv]
      simp [u, b.norm_eq_one]
    have hfg : Integrable (fun x => u i (x - p) * f x) :=
      ((hc i).mul hf.continuous).integrable_of_hasCompactSupport
        (hk.mul_left (f := fun x => u i (x - p)))
    refine (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := fun y => u i (y - p)) (g := f) (v := b i) ?_ (hit i) hfg
      (fun x _ => (hdu x).differentiableAt) (fun x _ => hf.differentiable one_ne_zero x)).trans ?_
    · simpa only [he, one_mul] using hi
    · simp only [he, one_mul]
  have hs (x : Euc d) : fderiv ℝ f x (x - p) = ∑ i, t i x := by
    simpa only [map_sum, map_smul, smul_eq_mul, t, u, innerSL_apply_apply] using
      (congrArg (fderiv ℝ f x) (b.sum_repr' (x - p))).symm
  simp_rw [hs]
  have his := integrable_finsetSum (s := Finset.univ) (f := t) (fun i _ => hit i)
  refine ⟨his.add (hi.const_mul _), ?_⟩
  rw [integral_add his (hi.const_mul _), integral_const_mul,
    integral_finsetSum _ (f := t) (fun i _ => hit i)]
  simp [ht]

private theorem fderiv_norm_sub_self (hx : x ≠ p) :
    fderiv ℝ (fun y => ‖y - p‖) x (x - p) = ‖x - p‖ := by
  have hn : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have hs := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const p).norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [id_eq, Real.sqrt_sq (norm_nonneg _)] at hs
  rw [hs.fderiv]
  change 1 / (2 * ‖x - p‖) * (2 • inner ℝ (x - p) (x - p)) = ‖x - p‖
  rw [two_smul, real_inner_self_eq_norm_sq]
  field_simp
  ring

private theorem contDiffAt_drip (d : ℕ) (hR : 0 < R) (he : 0 < ε) (hr : 0 < r) :
    ContDiffAt ℝ 1 (drip d R ε) r := by
  have hw : ContDiffAt ℝ 1 (w R) r :=
    (contDiffAt_const.add contDiffAt_id).inv (add_pos hR hr).ne'
  have ht : ContDiffAt ℝ 1 (tau R ε) r := contDiffAt_const.add (contDiffAt_const.mul hw)
  have hl : ContDiffAt ℝ 1 (lam R ε) r := contDiffAt_const.add (contDiffAt_const.mul (hw.pow 2))
  have hl0 := (lam_pos hR he hr.le).ne'
  have ht0 := (tau_pos hR he hr.le).ne'
  exact (((contDiffAt_const.mul (hw.pow 3)).div hl hl0).sub
    ((contDiffAt_const.mul (hw.pow 2)).div ht ht0)).div (hl.pow 2) (pow_ne_zero 2 hl0)

/-- Integration by parts against a radial vector field of scalar profile L.
No regularity of the field at p is needed, since v vanishes near p. -/
theorem radial_integration_by_parts {G : Set (Euc d)} {v : Euc d → ℝ}
    {L L' : ℝ → ℝ} (hp : p ∉ G) (hv : v ∈ testFunctions G)
    (hc : ∀ r, 0 < r → ContDiffAt ℝ 1 L r)
    (hD : ∀ r, 0 < r → HasDerivAt L (L' r) r) :
    Integrable (fun x => L ‖x - p‖ * v x * inner ℝ (unit p x) (∇ v x)) ∧
    Integrable (fun x => (L' ‖x - p‖ + ((d : ℝ) - 1) / ‖x - p‖ * L ‖x - p‖) * v x ^ 2) ∧
    (∫ x, L ‖x - p‖ * v x * inner ℝ (unit p x) (∇ v x)) =
      -(1 / 2 : ℝ) * ∫ x, (L' ‖x - p‖ + ((d : ℝ) - 1) / ‖x - p‖ * L ‖x - p‖) * v x ^ 2 := by
  have hv1 : ContDiff ℝ 1 v := hv.1.of_le (by simp)
  have hvk : HasCompactSupport v := hv.2.1
  have hz : v =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hp (hv.2.2 h))
  let H (x : Euc d) := L ‖x - p‖ / ‖x - p‖ * v x
  let F (x : Euc d) := H x * v x
  let W (x : Euc d) := H x * fderiv ℝ v x (x - p)
  have hH : ContDiff ℝ 1 H := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = p
    · subst x
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hz] with y hy
      simp [H, hy]
    have hr : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    have hn : ContDiffAt ℝ 1 (fun y => ‖y - p‖) x :=
      (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hx)
    exact (((hc _ hr).comp x hn).div hn hr.ne').mul hv1.contDiffAt
  have hk : HasCompactSupport H := hvk.mul_left (f := fun x => L ‖x - p‖ / ‖x - p‖)
  have hW : Integrable W :=
    (hH.continuous.mul ((hv1.continuous_fderiv one_ne_zero).clm_apply
      (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
        (hk.mul_right (f' := fun x => fderiv ℝ v x (x - p)))
  have hleft (x : Euc d) : L ‖x - p‖ * v x * inner ℝ (unit p x) (∇ v x) = W x := by
    rw [unit, real_inner_smul_left, real_inner_comm, inner_gradient_left]
    dsimp [W, H]
    rw [div_eq_mul_inv]
    ring
  obtain ⟨hFi, hF0⟩ := integral_div_smul_sub p (f := F) (hH.mul hv1) (hk.mul_right (f' := v))
  have hright (x : Euc d) :
      (L' ‖x - p‖ + ((d : ℝ) - 1) / ‖x - p‖ * L ‖x - p‖) * v x ^ 2 =
        (fderiv ℝ F x (x - p) + (d : ℝ) * F x) - 2 * W x := by
    by_cases hx : x = p
    · subst x
      simp [F, W, H, show v p = 0 from hz.eq_of_nhds]
    have hr : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    have hn : DifferentiableAt ℝ (fun y => ‖y - p‖) x :=
      (differentiableAt_id.sub_const p).norm ℝ (sub_ne_zero.mpr hx)
    have hq := ((hD _ hr).fun_div (hasDerivAt_id' _) hr.ne').comp_hasFDerivAt x hn.hasFDerivAt
    have hdv := (hv1.differentiable one_ne_zero x).hasFDerivAt
    have hd := (hq.fun_mul hdv).fun_mul hdv
    change HasFDerivAt F _ x at hd
    rw [hd.fderiv]
    simp [F, H, W, fderiv_norm_sub_self hx, -map_sub]
    field_simp
    ring
  simp_rw [hleft, hright]
  refine ⟨hW, hFi.sub (hW.const_mul 2), ?_⟩
  rw [integral_sub hFi (hW.const_mul 2), hF0, integral_const_mul]
  ring

/-- Both terms of the integration by parts formula for drip are integrable. -/
theorem integrable_drip {G : Set (Euc d)} {v : Euc d → ℝ}
    (_hd : 2 ≤ d) (hR : 0 < R) (he : 0 < ε) (hp : p ∉ G) (hv : v ∈ testFunctions G) :
    Integrable (fun x => drip d R ε ‖x - p‖ * v x * inner ℝ (unit p x) (∇ v x)) ∧
    Integrable (fun x => (dripD d R ε ‖x - p‖ +
      ((d : ℝ) - 1) / ‖x - p‖ * drip d R ε ‖x - p‖) * v x ^ 2) := by
  obtain ⟨hi, hj, _⟩ := radial_integration_by_parts hp hv (fun _ hr => contDiffAt_drip d hR he hr)
    (fun _ hr => hasDerivAt_drip d hR he hr)
  exact ⟨hi, hj⟩

/-- Radial integration by parts for the profile drip. -/
theorem integral_drip_mul_inner_gradient {G : Set (Euc d)} {v : Euc d → ℝ}
    (_hd : 2 ≤ d) (hR : 0 < R) (he : 0 < ε) (hp : p ∉ G) (hv : v ∈ testFunctions G) :
    (∫ x, drip d R ε ‖x - p‖ * v x * inner ℝ (unit p x) (∇ v x)) =
      -(1 / 2 : ℝ) * ∫ x, (dripD d R ε ‖x - p‖ +
        ((d : ℝ) - 1) / ‖x - p‖ * drip d R ε ‖x - p‖) * v x ^ 2 :=
  (radial_integration_by_parts hp hv (fun _ hr => contDiffAt_drip d hR he hr)
    (fun _ hr => hasDerivAt_drip d hR he hr)).2.2

end PolyaHighDim.Radial
