-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.RadialDefs
public import PolyaHighDim.Proofs.PhaseODE
public import PolyaHighDim.Proofs.SparseEnergy
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient InnerProductSpace

namespace PolyaHighDim.Radial

variable {d : ℕ} {p : Euc d} {U : Set (Euc d)} {h R : ℝ} {v : Euc d → ℝ}

private theorem sparse_at_center (hd : 2 ≤ d) (hh : 0 < h)
    (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v)
    (hu : tsupport v ⊆ U) (hs : Cutting.Sparse hd U p h) :
    (∫ x in {x : Euc d | p ⟨0, by omega⟩ < x ⟨0, by omega⟩}, v x ^ 2) ≤
      2 * h ^ 2 * energy v := by
  let i : Fin d := ⟨0, by omega⟩
  let f := fun x => v (p + x)
  have hfc : ContDiff ℝ ∞ f := hv.comp (contDiff_const.add contDiff_id)
  have hfk : HasCompactSupport f := hk.comp_homeomorph (Homeomorph.addLeft p)
  have hfu : {x | f x ≠ 0} ⊆ (p + ·) ⁻¹' U :=
    fun _ hx => hu (subset_tsupport v hx)
  have he : energy f = energy v := by
    rw [energy, energy, ← integral_add_left_eq_self (gradSq v) p]
    simp only [gradSq, pd, f, fderiv_comp_add_left]
  have hc := PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i
  have hm : (∫ x in {x : Euc d | p i < x i}, v x ^ 2) =
      ∫ x in {x : Euc d | 0 < x i}, f x ^ 2 := by
    rw [← integral_indicator (isOpen_lt continuous_const hc).measurableSet,
      ← integral_add_left_eq_self _ p,
      ← integral_indicator (isOpen_lt continuous_const hc).measurableSet]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp [Set.indicator, f]
  rw [hm, ← he]
  refine sparse_energy hd hh hfc hfk ?_
  intro y hy
  have hpy : p i < (p + y) i := by simpa using (show 0 < y i from hy)
  have hb := hs (p + y) hpy
  have hball : (p + ·) ⁻¹' Metric.ball (p + y) h = Metric.ball y h := by
    ext x
    simp only [mem_preimage, Metric.mem_ball, dist_add_left]
  unfold vol at hb
  rw [← measure_preimage_add volume p (U ∩ Metric.ball (p + y) h),
    ← measure_preimage_add volume p (Metric.ball (p + y) h), preimage_inter, hball] at hb
  exact (measureReal_mono (inter_subset_inter hfu Subset.rfl)
    (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne)).trans hb

private def rootWeight (R r : ℝ) : ℝ := Real.sqrt (w R r ^ 3)

private theorem rootWeight_sq (hR : 0 < R) {r : ℝ} (hr : 0 ≤ r) :
    rootWeight R r ^ 2 = w R r ^ 3 :=
  Real.sq_sqrt (pow_nonneg (w_pos hR hr).le _)

private theorem rootWeight_deriv (hR : 0 < R) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (rootWeight R) (-(3 / 2 * w R r * rootWeight R r)) r := by
  have hw : HasDerivAt (w R) (-(w R r ^ 2)) r := by
    refine (((hasDerivAt_id' r).const_add R).inv (add_pos_of_pos_of_nonneg hR hr).ne').congr_deriv ?_
    simp [w, div_eq_mul_inv]
  have hw' := pow_pos (w_pos hR hr) 3
  refine (((hw.fun_pow 3).sqrt hw'.ne')).congr_deriv ?_
  rw [div_eq_iff (mul_pos (by norm_num) (Real.sqrt_pos.mpr hw')).ne']
  change _ = -(3 / 2 * w R r * rootWeight R r) * (2 * rootWeight R r)
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  linear_combination 3 * w R r * rootWeight_sq hR hr

private def weighted (p : Euc d) (R : ℝ) (v : Euc d → ℝ) :=
  (fun x => rootWeight R ‖x - p‖) * v

private theorem weighted_support : tsupport (weighted p R v) ⊆ tsupport v :=
  tsupport_mul_subset_right

private theorem weighted_smooth (hR : 0 < R) (hv : ContDiff ℝ ∞ v) (hp : p ∉ tsupport v) :
    ContDiff ℝ ∞ (weighted p R v) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = p
  · subst x
    have hz : p ∉ tsupport (weighted p R v) := fun h => hp (weighted_support h)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)
  have hn : ContDiffAt ℝ ∞ (fun y : Euc d => ‖y - p‖) x :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr hx)
  have hw : ContDiffAt ℝ ∞ (fun y => w R ‖y - p‖) x :=
    (contDiffAt_const.add hn).inv (show R + ‖x - p‖ ≠ 0 by positivity)
  exact ((hw.pow 3).sqrt (pow_pos (w_pos hR (norm_nonneg _)) 3).ne').mul hv.contDiffAt

private theorem gradSq_eq_gradient_sq (v : Euc d → ℝ) (x : Euc d) :
    gradSq v x = ‖∇ v x‖ ^ 2 := by
  simp [gradSq, pd, ← inner_gradient_left, EuclideanSpace.inner_single_right,
    EuclideanSpace.real_norm_sq_eq]

private theorem gradient_norm_eq (v : Euc d → ℝ) (x : Euc d) :
    ‖∇ v x‖ = ‖fderiv ℝ v x‖ := by
  simp [gradient]

private theorem weighted_gradSq (hR : 0 < R) (hv : ContDiff ℝ ∞ v) (hp : p ∉ tsupport v)
    (x : Euc d) :
    gradSq (weighted p R v) x ≤
      2 * (w R ‖x - p‖ ^ 3 * ‖∇ v x‖ ^ 2 +
        v x ^ 2 * ((3 / 2 * w R ‖x - p‖) ^ 2 * w R ‖x - p‖ ^ 3)) := by
  have hw := w_pos hR (norm_nonneg (x - p))
  rw [gradSq_eq_gradient_sq, gradient_norm_eq, gradient_norm_eq]
  by_cases hx : x = p
  · have hz : x ∉ tsupport (weighted p R v) := fun h => hp (hx ▸ weighted_support h)
    rw [fderiv_of_notMem_tsupport ℝ hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  let ρ := fun y : Euc d => ‖y - p‖
  have hρ : DifferentiableAt ℝ ρ x :=
    (differentiableAt_id.sub (differentiableAt_const p)).norm ℝ (sub_ne_zero.mpr hx)
  have hρ' : ‖fderiv ℝ ρ x‖ ≤ 1 := by
    unfold ρ
    rw [fderiv_comp_sub (f := norm)]
    exact norm_fderiv_le_of_lipschitz ℝ (f := norm) (x₀ := x - p) lipschitzWith_one_norm
  have hq := (rootWeight_deriv hR (norm_nonneg (x - p))).comp_hasFDerivAt x hρ.hasFDerivAt
  have hprod := hq.mul (hv.differentiable (by simp) x).hasFDerivAt
  change ‖fderiv ℝ ((rootWeight R ∘ ρ) * v) x‖ ^ 2 ≤ _
  rw [hprod.fderiv]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  refine add_sq_le.trans ?_
  simp only [Function.comp_apply, norm_smul, norm_neg, mul_pow, Real.norm_eq_abs, sq_abs,
    ρ, rootWeight_sq hR (norm_nonneg _)]
  have hρsq := pow_le_pow_left₀ (norm_nonneg _) hρ' 2
  rw [one_pow] at hρsq
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hρsq)
      (sq_nonneg _))) (by norm_num)

private theorem weighted_pointwise (hR : 1000000 ≤ R) (hv : ContDiff ℝ ∞ v)
    (hp : p ∉ tsupport v) (x : Euc d) :
    gradSq (weighted p R v) x ≤
      1 / 100000 * (w R ‖x - p‖ ^ 3 * v x ^ 2 +
        R * w R ‖x - p‖ ^ 2 * ‖∇ v x‖ ^ 2) := by
  have hR' : 0 < R := by linarith
  have hw := w_pos hR' (norm_nonneg (x - p))
  have hw' : w R ‖x - p‖ ≤ 1 / 1000000 := by
    rw [w, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [norm_nonneg (x - p)])
  have ha : 2 * w R ‖x - p‖ ≤ 1 / 100000 * R := by linarith
  have hb : 2 * (3 / 2 * w R ‖x - p‖) ^ 2 ≤ 1 / 100000 := by
    linarith [pow_le_pow_left₀ hw.le hw' 2]
  apply (weighted_gradSq hR' hv hp x).trans
  linarith only [mul_le_mul_of_nonneg_right ha
      (show 0 ≤ w R ‖x - p‖ ^ 2 * ‖∇ v x‖ ^ 2 by positivity),
    mul_le_mul_of_nonneg_right hb
      (show 0 ≤ w R ‖x - p‖ ^ 3 * v x ^ 2 by positivity)]

/-- The weighted mass on the sparse side of the plane through `p` is small. -/
theorem radial_sparse (hd : 2 ≤ d) (hh : 0 < h) (hh' : h ≤ 1 / 4)
    (hR : 1000000 ≤ R) (hv : ContDiff ℝ ∞ v) (hk : HasCompactSupport v)
    (hp : p ∉ tsupport v) (hu : tsupport v ⊆ U) (hs : Cutting.Sparse hd U p h) :
    (∫ x in {x : Euc d | p ⟨0, by omega⟩ < x ⟨0, by omega⟩},
      w R ‖x - p‖ ^ 3 * v x ^ 2) ≤
      (1 / 100000 : ℝ) * ((∫ x, w R ‖x - p‖ ^ 3 * v x ^ 2) +
        ∫ x, R * w R ‖x - p‖ ^ 2 * ‖∇ v x‖ ^ 2) := by
  have hR' : 0 < R := by linarith
  have hc := weighted_smooth hR' hv hp
  have hkc : HasCompactSupport (weighted p R v) := hk.mul_left
  have hmass (x : Euc d) : weighted p R v x ^ 2 = w R ‖x - p‖ ^ 3 * v x ^ 2 := by
    rw [weighted, Pi.mul_apply, mul_pow, rootWeight_sq hR' (norm_nonneg _)]
  have hbound := sparse_at_center hd hh hc hkc (weighted_support.trans hu) hs
  simp_rw [hmass] at hbound
  have he : 0 ≤ energy (weighted p R v) :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh2 : 2 * h ^ 2 ≤ 1 := by linarith [pow_le_pow_left₀ hh.le hh' 2]
  refine hbound.trans ((mul_le_of_le_one_left he hh2).trans ?_)
  have hm : Integrable (fun x => w R ‖x - p‖ ^ 3 * v x ^ 2) := by
    simp_rw [← hmass, sq]
    exact (hc.continuous.mul hc.continuous).integrable_of_hasCompactSupport hkc.mul_left
  have hg : Integrable (fun x => R * w R ‖x - p‖ ^ 2 * ‖∇ v x‖ ^ 2) := by
    simp_rw [← gradSq_eq_gradient_sq]
    have hw : Continuous (fun x => w R ‖x - p‖) :=
      (continuous_const.add (continuous_id.sub continuous_const).norm).inv₀
        (fun x => (show R + ‖x - p‖ ≠ 0 by positivity))
    apply ((continuous_const.mul (hw.pow 2)).mul
      (SparseEnergy.continuous_gradSq hv)).integrable_of_hasCompactSupport
    refine HasCompactSupport.intro hk fun x hx => ?_
    simp [gradSq, pd, fderiv_of_notMem_tsupport ℝ hx]
  rw [← integral_add hm hg, ← integral_const_mul]
  exact integral_mono (SparseEnergy.integrable_gradSq hc hkc)
    ((hm.add hg).const_mul _) (weighted_pointwise hR hv hp)

end PolyaHighDim.Radial
