-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Three-dimensional radial lifting for Gaussian tests

Write `g(-r,y) = r f(r,y)` and lift to `G(y,v) = f(‖v‖,y)`. Smooth division
by the first coordinate keeps the profile flat at zero. The energy correction
is the integral of the derivative of `r f(r,y)² exp(-r²/2)`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace PolyaHighDim
namespace RadialLift

variable {m : ℕ}

/-! ## Smooth profiles supported on the positive half-line -/

private structure Flat (u : ℝ × Euc m → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  van : ∀ p, p.1 ≤ 0 → u p = 0

variable {u : ℝ × Euc m → ℝ}

private lemma Flat.df_zero (hu : Flat u) (p : ℝ × Euc m) (hp : p.1 ≤ 0) :
    fderiv ℝ u p = 0 := by
  have he : EqOn (fderiv ℝ u) (fun _ => 0) (Iio (0 : ℝ) ×ˢ (univ : Set (Euc m))) := by
    intro q hq
    have h : u =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_Iio.prod isOpen_univ).mem_nhds hq] with w hw
      exact hu.van w (le_of_lt hw.1)
    rw [h.fderiv_eq]
    simp
  exact he.closure (hu.smooth.continuous_fderiv (by simp)) continuous_const
    (by rw [closure_prod_eq, closure_Iio, closure_univ]; exact ⟨hp, trivial⟩)

private lemma Flat.df (hu : Flat u) (w : ℝ × Euc m) :
    Flat (fun p => fderiv ℝ u p w) := by
  refine ⟨(hu.smooth.fderiv_right (by simp)).clm_apply contDiff_const, ?_⟩
  intro p hp
  rw [hu.df_zero p hp]
  rfl

/-- Hadamard's division formula including the boundary value, which is zero. -/
private lemma Flat.div (hu : Flat u) : Flat (fun p => u p / p.1) := by
  let D := fun p : ℝ × Euc m => fderiv ℝ u p (1, 0)
  let H := fun q : (ℝ × Euc m) × ℝ => D (q.2 * q.1.1, q.1.2)
  have hD : Flat D := hu.df (1, 0)
  have hH : ContDiff ℝ ∞ H := hD.smooth.comp (by fun_prop :
    ContDiff ℝ ∞ (fun q : (ℝ × Euc m) × ℝ => (q.2 * q.1.1, q.1.2)))
  have heq : (fun p => u p / p.1) = fun p => ∫ t in (0 : ℝ)..1, H (p, t) := by
    funext p
    by_cases h : p.1 = 0
    · have hz (t : ℝ) : H (p, t) = 0 := hD.van _ (by simp [h])
      simp [hz, h]
    have hd (t : ℝ) : HasDerivAt (fun s : ℝ => u (s * p.1, p.2)) (H (p, t) * p.1) t := by
      have hl : HasDerivAt (fun s : ℝ => (s * p.1, p.2)) (p.1, 0) t := by
        simpa using ((hasDerivAt_id' t).mul_const p.1).prodMk (hasDerivAt_const t p.2)
      have he : (p.1, (0 : Euc m)) = p.1 • ((1 : ℝ), (0 : Euc m)) := by simp
      have hh := (hu.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hl
      rw [he, map_smul, smul_eq_mul, mul_comm] at hh
      exact hh
    have hc : Continuous (fun t => H (p, t) * p.1) :=
      (hH.continuous.comp (continuous_const.prodMk continuous_id)).mul continuous_const
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := 1) (fun t _ => hd t) (hc.intervalIntegrable _ _)
    rw [intervalIntegral.integral_mul_const, one_mul, zero_mul, Prod.mk.eta,
      hu.van (0, p.2) le_rfl, sub_zero] at hi
    exact (div_eq_iff h).mpr hi.symm
  constructor
  · rw [heq]
    exact hH.parametric_intervalIntegral (n := ⊤)
  · intro p hp
    rw [hu.van p hp, zero_div]

private lemma Flat.factor (hu : Flat u) (p : ℝ × Euc m) : u p = p.1 * (u p / p.1) := by
  by_cases h : p.1 = 0
  · rw [hu.van p h.le, h, zero_mul]
  exact (mul_div_cancel₀ _ h).symm

/-! ## Coordinate splittings of the two Euclidean spaces -/

private def negFirstJoin (m : ℕ) : (ℝ × Euc m) ≃L[ℝ] Euc (m + 1) :=
  (((LinearEquiv.neg ℝ).prodCongr (WithLp.linearEquiv 2 ℝ (Fin m → ℝ))).trans
    ((Fin.consLinearEquiv ℝ (fun _ : Fin (m + 1) => ℝ)).trans
      (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm)).toContinuousLinearEquiv

private lemma join_zero (p : ℝ × Euc m) : negFirstJoin m p 0 = -p.1 := rfl

private lemma join_succ (p : ℝ × Euc m) (i : Fin m) :
    negFirstJoin m p i.succ = p.2 i := by
  change Fin.cons (α := fun _ : Fin (m+1) => ℝ) (-p.1) p.2.ofLp i.succ = _
  rw [Fin.cons_succ]

private lemma join_norm (p : ℝ × Euc m) :
    ‖negFirstJoin m p‖ ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, join_zero, neg_sq,
    EuclideanSpace.real_norm_sq_eq]
  simp_rw [join_succ]

private lemma mp_join (m : ℕ) : MeasurePreserving (negFirstJoin m) volume volume := by
  have h₁ := (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0).comp
    (PiLp.volume_preserving_ofLp (Fin (m+1)))
  have h₂ : MeasurePreserving (Prod.map (fun x : ℝ => -x) (WithLp.toLp 2 (V := Fin m → ℝ)))
      volume volume := by
    simpa only [Measure.volume_eq_prod, LinearIsometryEquiv.coe_neg] using!
      (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).measurePreserving.prod
        (PiLp.volume_preserving_toLp (Fin m))
  have h : MeasurePreserving (negFirstJoin m).toHomeomorph.toMeasurableEquiv.symm
      volume volume := by
    convert h₂.comp h₁ using 1
    funext x
    refine Prod.ext rfl (PiLp.ext fun i => ?_)
    change x i.succ = x ((0 : Fin (m+1)).succAbove i)
    rw [Fin.succAbove_zero]
  exact h.symm

private def splitIso (m : ℕ) : Euc (m + 3) ≃ₗᵢ[ℝ] WithLp 2 (Euc m × Euc 3) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ => ℝ))

private def splitEuc (m : ℕ) : Euc (m + 3) ≃L[ℝ] Euc m × Euc 3 :=
  (splitIso m).toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _)

private lemma mp_split (m : ℕ) : MeasurePreserving (splitEuc m).symm volume volume := by
  have h : MeasurePreserving (splitEuc m).toHomeomorph.toMeasurableEquiv volume volume :=
    (WithLp.volume_preserving_ofLp _ _).comp (splitIso m).measurePreserving
  exact h.symm

private def Y (m : ℕ) : Euc (m + 3) →L[ℝ] Euc m :=
  (ContinuousLinearMap.fst ℝ _ _).comp (splitEuc m).toContinuousLinearMap

private def V (m : ℕ) : Euc (m + 3) →L[ℝ] Euc 3 :=
  (ContinuousLinearMap.snd ℝ _ _).comp (splitEuc m).toContinuousLinearMap

private lemma split_norm (z : Euc (m + 3)) :
    ‖z‖ ^ 2 = ‖Y m z‖ ^ 2 + ‖V m z‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [Fin.sum_univ_add]
  rfl

private def T (z : Euc (m + 3)) : ℝ × Euc m := (‖V m z‖, Y m z)

private lemma T_symm (p : Euc m × Euc 3) :
    T ((splitEuc m).symm p) = (‖p.2‖, p.1) := by
  change (‖(splitEuc m _).2‖, (splitEuc m _).1) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

private lemma T_cont : Continuous (T (m := m)) :=
  (V m).continuous.norm.prodMk (Y m).continuous

/-! ## Smoothness across the axis -/

private def DT (z : Euc (m + 3)) : Euc (m + 3) →L[ℝ] ℝ × Euc m :=
  (‖V m z‖⁻¹ • (innerSL ℝ (V m z)).comp (V m)).prod (Y m)

private lemma Flat.lift_deriv (hu : Flat u) (z : Euc (m + 3)) :
    HasFDerivAt (u ∘ T) ((fderiv ℝ u (T z)).comp (DT z)) z := by
  have hd := (hu.smooth.differentiable (by simp) (T z)).hasFDerivAt
  by_cases hz : ‖V m z‖ = 0
  · -- At the axis, the outer derivative vanishes and the inner map is Lipschitz.
    have hz' : fderiv ℝ u (T z) = 0 := hu.df_zero _ hz.le
    rw [hz'] at hd ⊢
    have hl := (lipschitzWith_one_norm.comp (V m).lipschitzWith).prodMk (Y m).lipschitzWith
    have hb : (fun w => T w - T z) =O[𝓝 z] (fun w => w - z) :=
      Asymptotics.IsBigO.of_bound _ (.of_forall fun w => hl.norm_sub_le w z)
    rw [hasFDerivAt_iff_isLittleO] at hd ⊢
    simpa [Function.comp_def] using (hd.comp_tendsto (T_cont.tendsto z)).trans_isBigO hb
  · apply hd.comp z
    have h := (V m).hasFDerivAt (x := z) |>.norm_sq |>.sqrt (pow_ne_zero 2 hz)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    have he : (1 / (2 * ‖V m z‖)) • (2 • (innerSL ℝ (V m z)).comp (V m)) =
        ‖V m z‖⁻¹ • (innerSL ℝ (V m z)).comp (V m) := by
      rw [two_smul, smul_add, ← add_smul]
      congr 1
      field_simp
      norm_num
    rw [he] at h
    exact h.prodMk (Y m).hasFDerivAt

private lemma Flat.lift_df (hu : Flat u) (z w : Euc (m + 3)) :
    fderiv ℝ (u ∘ T) z w =
      (fderiv ℝ u (T z) (1, 0) / (T z).1) * ⟪V m z, V m w⟫ +
        fderiv ℝ u (T z) (0, Y m w) := by
  have he : DT z w = (‖V m z‖⁻¹ * ⟪V m z, V m w⟫) • ((1 : ℝ), (0 : Euc m)) +
      (0, Y m w) := by
    simp [DT, Prod.smul_mk]
  rw [(hu.lift_deriv z).fderiv, ContinuousLinearMap.comp_apply, he, map_add, map_smul,
    smul_eq_mul]
  simp only [T, div_eq_mul_inv]
  ring

private lemma Flat.lift_smooth (hu : Flat u) : ContDiff ℝ ∞ (u ∘ T) := by
  rw [contDiff_infty]
  intro k
  induction k generalizing u with
  | zero => exact contDiff_zero.mpr (hu.smooth.continuous.comp T_cont)
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun z => (hu.lift_deriv z).differentiableAt, by simp, fun w => ?_⟩
    simp_rw [hu.lift_df]
    have h₁ := ih (hu.df (1, 0)).div
    have h₂ := ih (hu.df (0, Y m w))
    exact (h₁.mul ((V m).contDiff.inner ℝ contDiff_const)).add h₂

/-! ## Pointwise energy formulas -/

private abbrev basisVec {d : ℕ} (i : Fin d) := EuclideanSpace.single i (1 : ℝ)

private lemma split_first (i : Fin m) :
    Y m (basisVec (i.castAdd 3)) = basisVec i ∧ V m (basisVec (i.castAdd 3)) = 0 := by
  constructor
  · apply PiLp.ext
    intro j
    change basisVec (i.castAdd 3) (j.castAdd 3) = _
    simp [basisVec, EuclideanSpace.single]
  · apply PiLp.ext
    intro j
    change basisVec (i.castAdd 3) (Fin.natAdd m j) = 0
    have h : Fin.natAdd m j ≠ i.castAdd 3 := by simp [Fin.ext_iff]; omega
    simp [basisVec, EuclideanSpace.single, h]

private lemma split_last (i : Fin 3) :
    Y m (basisVec (Fin.natAdd m i)) = 0 ∧ V m (basisVec (Fin.natAdd m i)) = basisVec i := by
  constructor
  · apply PiLp.ext
    intro j
    change basisVec (Fin.natAdd m i) (j.castAdd 3) = 0
    have h : j.castAdd 3 ≠ Fin.natAdd m i := by simp [Fin.ext_iff]; omega
    simp [basisVec, EuclideanSpace.single, h]
  · apply PiLp.ext
    intro j
    change basisVec (Fin.natAdd m i) (Fin.natAdd m j) = _
    simp [basisVec, EuclideanSpace.single, Fin.ext_iff]

private def dr (u : ℝ × Euc m → ℝ) (p : ℝ × Euc m) := fderiv ℝ u p (1, 0)

private def dySq (u : ℝ × Euc m → ℝ) (p : ℝ × Euc m) :=
  ∑ i : Fin m, (fderiv ℝ u p (0, basisVec i)) ^ 2

private def profileEnergy (u : ℝ × Euc m → ℝ) (p : ℝ × Euc m) :=
  dr u p ^ 2 + dySq u p

private lemma Flat.grad_lift (hu : Flat u) (z : Euc (m+3)) :
    gradSq (u ∘ T) z = profileEnergy u (T z) := by
  have hY (i : Fin m) :
      pd (i.castAdd 3) (u ∘ T) z = fderiv ℝ u (T z) (0, basisVec i) := by
    change fderiv ℝ (u ∘ T) z (basisVec _) = _
    rw [hu.lift_df, (split_first i).1, (split_first i).2, inner_zero_right, mul_zero, zero_add]
  have hV (i : Fin 3) : pd (Fin.natAdd m i) (u ∘ T) z =
      (dr u (T z) / ‖V m z‖) * V m z i := by
    change fderiv ℝ (u ∘ T) z (basisVec _) = _
    rw [hu.lift_df, (split_last i).1, (split_last i).2]
    simp [basisVec, EuclideanSpace.inner_single_right, dr, T]
    exact map_zero _
  unfold gradSq profileEnergy
  rw [Fin.sum_univ_add, add_comm]
  simp_rw [hY, hV, mul_pow, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  congr 1
  by_cases hz : ‖V m z‖ = 0
  · simp [dr, hu.df_zero (T z) hz.le]
  rw [← mul_pow, div_mul_cancel₀ _ hz]

private lemma join_radial : negFirstJoin m (1, 0) = -basisVec 0 := by
  apply PiLp.ext
  intro i
  cases i using Fin.cases <;> simp [join_zero, join_succ, basisVec, EuclideanSpace.single]

private lemma join_transverse (i : Fin m) :
    negFirstJoin m (0, basisVec i) = basisVec i.succ := by
  apply PiLp.ext
  intro j
  cases j using Fin.cases <;> simp [join_zero, join_succ, basisVec, EuclideanSpace.single]

variable {g : Euc (m+1) → ℝ}

private lemma grad_join (hg : IsSmoothGaussTest g) (p : ℝ × Euc m) :
    gradSq g (negFirstJoin m p) = profileEnergy (g ∘ negFirstJoin m) p := by
  have hd (w : ℝ × Euc m) : fderiv ℝ (g ∘ negFirstJoin m) p w =
      fderiv ℝ g (negFirstJoin m p) (negFirstJoin m w) := by
    rw [fderiv_comp p (hg.1.differentiable (by simp) _) ((negFirstJoin m).differentiable _),
      (negFirstJoin m).hasFDerivAt.fderiv]
    rfl
  unfold gradSq profileEnergy dr dySq
  rw [Fin.sum_univ_succ]
  simp_rw [hd, join_radial, map_neg, neg_sq, join_transverse]
  rfl

private lemma product_energy (hu : Flat u) (p : ℝ × Euc m) :
    profileEnergy (fun q => q.1 * u q) p =
      (u p + p.1 * dr u p) ^ 2 + p.1 ^ 2 * dySq u p := by
  have hd (w : ℝ × Euc m) : fderiv ℝ (fun q => q.1 * u q) p w =
      w.1 * u p + p.1 * fderiv ℝ u p w := by
    change fderiv ℝ (Prod.fst * u) p w = _
    rw [(hasFDerivAt_fst.mul (hu.smooth.differentiable (by simp) p).hasFDerivAt).fderiv]
    simp [add_comm, mul_comm]
  unfold profileEnergy dr dySq
  simp_rw [hd, one_mul, zero_mul, zero_add, mul_pow, Finset.mul_sum]

/-! ## The compactly supported lift -/

private def profile (g : Euc (m+1) → ℝ) (p : ℝ × Euc m) :=
  g (negFirstJoin m p) / p.1

private def radialLift (g : Euc (m+1) → ℝ) := profile g ∘ T

private lemma flat_join (hg : IsSmoothGaussTest g)
    (hv : ∀ x, 0 ≤ x 0 → g x = 0) : Flat (g ∘ negFirstJoin m) := by
  refine ⟨hg.1.comp (negFirstJoin m).contDiff, fun p hp => hv _ ?_⟩
  rw [join_zero]
  exact neg_nonneg.mpr hp

private lemma join_factor (hf : Flat (g ∘ negFirstJoin m)) :
    (g ∘ negFirstJoin m) = fun p => p.1 * profile g p :=
  funext hf.factor

private lemma norm_join_T (z : Euc (m+3)) : ‖negFirstJoin m (T z)‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), join_norm, split_norm z, add_comm]
  rfl

private lemma test_lift (hg : IsSmoothGaussTest g) (hf : Flat (g ∘ negFirstJoin m)) :
    IsSmoothGaussTest (radialLift g) := by
  refine ⟨hf.div.lift_smooth, ?_, fun z => div_nonneg (hg.2.2 _) (norm_nonneg _)⟩
  obtain ⟨R, hR⟩ := hg.2.1.isBounded.subset_closedBall (0 : Euc (m+1))
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) ?_
  intro z hz
  have hne : g (negFirstJoin m (T z)) ≠ 0 := by
    intro h
    exact hz (by simp [radialLift, profile, h])
  have h := hR (subset_tsupport g hne)
  simpa only [Metric.mem_closedBall, dist_zero_right, norm_join_T] using h

private lemma support_slice {h : Euc (m+1) → ℝ} (hh : HasCompactSupport h) (y : Euc m) :
    HasCompactSupport (fun r => h (negFirstJoin m (r, y))) := by
  obtain ⟨R, hR⟩ := hh.isBounded.subset_closedBall (0 : Euc (m+1))
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) ?_
  intro r hr
  have h := hR (subset_tsupport h (show h (negFirstJoin m (r, y)) ≠ 0 from hr))
  simp only [Metric.mem_closedBall, dist_zero_right] at h ⊢
  apply le_trans _ h
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), join_norm, Real.norm_eq_abs, sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-! ## Radial integration with Gaussian density -/

private lemma integral_radial_euc3 (φ : ℝ → ℝ) :
    (∫ v : Euc 3, φ ‖v‖) = 4 * Real.pi * ∫ r in Ioi (0 : ℝ), r ^ 2 * φ r := by
  rw [integral_fun_norm_addHaar volume φ, finrank_euclideanSpace_fin, nsmul_eq_mul,
    smul_eq_mul, measureReal_def, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity :
    0 ≤ Real.pi * 4 / 3), smul_eq_mul, show 3 - 1 = (2 : ℕ) by decide]
  push_cast
  ring

private lemma density_split (p : Euc m × Euc 3) :
    4 * Real.pi * gaussDensity ((splitEuc m).symm p) =
      2 * gaussDensity (negFirstJoin m (‖p.2‖, p.1)) := by
  have he := norm_join_T ((splitEuc m).symm p)
  rw [T_symm] at he
  unfold gaussDensity
  rw [he, show -(((m + 3 : ℕ) : ℝ) / 2) = -(((m + 1 : ℕ) : ℝ) / 2) - 1 by
    push_cast; ring, Real.rpow_sub_one (by positivity)]
  field_simp
  norm_num

private lemma integral_join {h : Euc (m+1) → ℝ} (hi : Integrable h)
    (hv : ∀ p : ℝ × Euc m, p.1 ≤ 0 → h (negFirstJoin m p) = 0) :
    (∫ x, h x) = ∫ y : Euc m, ∫ r in Ioi (0 : ℝ), h (negFirstJoin m (r, y)) := by
  have he := (negFirstJoin m).toHomeomorph.measurableEmbedding
  have hj := ((mp_join m).integrable_comp_emb he).mpr hi
  rw [Measure.volume_eq_prod, Function.comp_def] at hj
  rw [← (mp_join m).integral_comp he h, Measure.volume_eq_prod, integral_prod_symm _ hj]
  refine integral_congr_ae (.of_forall fun y => ?_)
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr =>
    hv (r, y) (le_of_not_gt hr)).symm

private lemma integral_lift (F : ℝ × Euc m → ℝ)
    (hi : Integrable (fun z => F (T z) * gaussDensity z)) :
    (∫ z, F (T z) * gaussDensity z) =
      2 * ∫ y : Euc m, ∫ r in Ioi (0 : ℝ),
        r ^ 2 * F (r, y) * gaussDensity (negFirstJoin m (r, y)) := by
  have he := (splitEuc m).symm.toHomeomorph.measurableEmbedding
  have hj := ((mp_split m).integrable_comp_emb he).mpr hi
  rw [Measure.volume_eq_prod, Function.comp_def] at hj
  rw [← (mp_split m).integral_comp he (fun z => F (T z) * gaussDensity z),
    Measure.volume_eq_prod, integral_prod _ hj, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  let φ := fun r : ℝ => F (r, y) * gaussDensity (negFirstJoin m (r, y))
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  calc
    _ = (2 / (4 * Real.pi)) * ∫ v : Euc 3, φ ‖v‖ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun v => ?_)
      dsimp only
      rw [T_symm]
      unfold φ
      have hd : gaussDensity ((splitEuc m).symm (y, v)) =
          (2 / (4 * Real.pi)) * gaussDensity (negFirstJoin m (‖v‖, y)) := by
        rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm]
        exact density_split (y, v)
      rw [hd, mul_left_comm]
    _ = _ := by
      rw [integral_radial_euc3, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      simp only [φ, mul_assoc]

private lemma density_cont (d : ℕ) : Continuous (gaussDensity (n := d)) := by
  unfold gaussDensity
  fun_prop

private lemma mass_data {d : ℕ} {f : Euc d → ℝ} (hf : IsSmoothGaussTest f) :
    Continuous (fun x => f x ^ 2 * gaussDensity x) ∧
      HasCompactSupport (fun x => f x ^ 2 * gaussDensity x) := by
  refine ⟨(hf.1.continuous.pow 2).mul (density_cont d), ?_⟩
  refine HasCompactSupport.intro hf.2.1 fun x hx => ?_
  simp [image_eq_zero_of_notMem_tsupport hx]

private lemma energy_data {d : ℕ} {f : Euc d → ℝ} (hf : IsSmoothGaussTest f) :
    Continuous (fun x => gradSq f x * gaussDensity x) ∧
      HasCompactSupport (fun x => gradSq f x * gaussDensity x) := by
  refine ⟨Continuous.mul ?_ (density_cont d), ?_⟩
  · have hd := hf.1.continuous_fderiv (by simp)
    exact continuous_finsetSum _ fun i _ => (hd.clm_apply continuous_const).pow 2
  · refine HasCompactSupport.intro hf.2.1 fun x hx => ?_
    simp [gradSq, pd, fderiv_of_notMem_tsupport ℝ hx]

private lemma mass_integrable {d : ℕ} {f : Euc d → ℝ} (hf : IsSmoothGaussTest f) :
    Integrable (fun x => f x ^ 2 * gaussDensity x) :=
  (mass_data hf).1.integrable_of_hasCompactSupport (mass_data hf).2

private lemma energy_integrable {d : ℕ} {f : Euc d → ℝ} (hf : IsSmoothGaussTest f) :
    Integrable (fun x => gradSq f x * gaussDensity x) :=
  (energy_data hf).1.integrable_of_hasCompactSupport (energy_data hf).2

private lemma gaussMass_radialLift (hg : IsSmoothGaussTest g) (hf : Flat (g ∘ negFirstJoin m)) :
    gaussMass (radialLift g) = 2 * gaussMass g := by
  have hv (p : ℝ × Euc m) (hp : p.1 ≤ 0) :
      g (negFirstJoin m p) ^ 2 * gaussDensity (negFirstJoin m p) = 0 := by
    rw [show g (negFirstJoin m p) = 0 from hf.van p hp]
    simp
  unfold gaussMass
  refine (integral_lift (fun p => profile g p ^ 2) (mass_integrable (test_lift hg hf))).trans ?_
  rw [integral_join (mass_integrable hg) hv]
  have he (p : ℝ × Euc m) : g (negFirstJoin m p) = p.1 * profile g p := hf.factor p
  simp_rw [he, mul_pow]

/-! ## The energy correction by integration by parts -/

private def weight (y : Euc m) (r : ℝ) := gaussDensity (negFirstJoin m (r, y))

private lemma weight_eq (y : Euc m) (r : ℝ) :
    weight y r = (2 * Real.pi) ^ (-(((m + 1 : ℕ) : ℝ) / 2)) *
      Real.exp (-(r ^ 2 + ‖y‖ ^ 2) / 2) := by
  unfold weight gaussDensity
  rw [join_norm]

private lemma weight_deriv (y : Euc m) (r : ℝ) :
    HasDerivAt (weight y) (-r * weight y r) r := by
  have hd := (((((hasDerivAt_id' r).pow 2).add_const (‖y‖ ^ 2)).neg.div_const 2).exp.const_mul
    ((2 * Real.pi) ^ (-(((m + 1 : ℕ) : ℝ) / 2))))
  rw [show weight y = _ from funext (weight_eq y)]
  convert hd using 1
  norm_num
  ring

private def flux (u : ℝ × Euc m → ℝ) (y : Euc m) (r : ℝ) :=
  r * u (r, y) ^ 2 * weight y r

private lemma flux_data (hg : IsSmoothGaussTest g) (hu : Flat (profile g)) (y : Euc m) :
    ContDiff ℝ 1 (flux (profile g) y) ∧ HasCompactSupport (flux (profile g) y) := by
  constructor
  · have hw : ContDiff ℝ 1 (weight y) := by
      rw [show weight y = _ from funext (weight_eq y)]
      fun_prop
    have hc : ContDiff ℝ 1 (fun r : ℝ => profile g (r, y)) :=
      (hu.smooth.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
    exact (contDiff_id.mul (hc.pow 2)).mul hw
  · refine HasCompactSupport.intro (support_slice hg.2.1 y) fun r hr => ?_
    have h := image_eq_zero_of_notMem_tsupport hr
    simp [flux, profile, h]

private lemma flux_deriv (hu : Flat u) (y : Euc m) (r : ℝ) :
    deriv (flux u y) r =
      (u (r, y) ^ 2 + 2 * r * u (r, y) * dr u (r, y) - r ^ 2 * u (r, y) ^ 2) *
        weight y r := by
  have hl := (hasDerivAt_id' r).prodMk (hasDerivAt_const r y)
  have hd : HasDerivAt (fun t => u (t, y)) (dr u (r, y)) r :=
    (hu.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hl
  refine (((hasDerivAt_id' r).mul (hd.pow 2)).mul (weight_deriv y r)).deriv.trans ?_
  norm_num
  ring

private def cost (g : Euc (m+1) → ℝ) (x : Euc (m+1)) :=
  gradSq g x * gaussDensity x - g x ^ 2 * gaussDensity x

private lemma cost_van (hg : IsSmoothGaussTest g) (hf : Flat (g ∘ negFirstJoin m))
    (p : ℝ × Euc m) (hp : p.1 ≤ 0) : cost g (negFirstJoin m p) = 0 := by
  have hz : g (negFirstJoin m p) = 0 := hf.van p hp
  simp [cost, grad_join hg, profileEnergy, dr, dySq, hf.df_zero p hp, hz]

private lemma energy_pointwise (hg : IsSmoothGaussTest g) (hf : Flat (g ∘ negFirstJoin m))
    (y : Euc m) (r : ℝ) :
    r ^ 2 * profileEnergy (profile g) (r, y) * gaussDensity (negFirstJoin m (r, y)) =
      cost g (negFirstJoin m (r, y)) - deriv (flux (profile g) y) r := by
  have hu : Flat (profile g) := hf.div
  have he : g (negFirstJoin m (r, y)) = r * profile g (r, y) := hf.factor (r, y)
  rw [cost, grad_join hg, join_factor hf, product_energy hu, he, flux_deriv hu]
  unfold weight profileEnergy
  ring

private lemma cost_slice_integrable (hg : IsSmoothGaussTest g) (y : Euc m) :
    Integrable (fun r => cost g (negFirstJoin m (r, y))) := by
  have hc : Continuous (cost g) := (energy_data hg).1.sub (mass_data hg).1
  have hs : HasCompactSupport (cost g) := (energy_data hg).2.sub (mass_data hg).2
  have h : Continuous (fun r => cost g (negFirstJoin m (r, y))) :=
    hc.comp ((negFirstJoin m).continuous.comp (continuous_id.prodMk continuous_const))
  exact h.integrable_of_hasCompactSupport (support_slice hs y)

private lemma gaussEnergy_radialLift (hg : IsSmoothGaussTest g)
    (hf : Flat (g ∘ negFirstJoin m)) :
    gaussEnergy (radialLift g) = 2 * (gaussEnergy g - gaussMass g) := by
  have hu : Flat (profile g) := hf.div
  have he : gradSq (radialLift g) = profileEnergy (profile g) ∘ T := funext hu.grad_lift
  have hi := energy_integrable (test_lift hg hf)
  have hc : Integrable (cost g) := (energy_integrable hg).sub (mass_integrable hg)
  have hc' : gaussEnergy g - gaussMass g = ∫ x, cost g x :=
    (integral_sub (energy_integrable hg) (mass_integrable hg)).symm
  rw [hc', integral_join hc (cost_van hg hf)]
  unfold gaussEnergy
  rw [he, Function.comp_def] at hi ⊢
  rw [integral_lift (profileEnergy (profile g)) hi]
  congr 1
  refine integral_congr_ae (.of_forall fun y => ?_)
  obtain ⟨hcd, hs⟩ := flux_data hg hu y
  have hdi : Integrable (deriv (flux (profile g) y)) :=
    (hcd.continuous_deriv le_rfl).integrable_of_hasCompactSupport hs.deriv
  simp_rw [energy_pointwise hg hf]
  rw [integral_sub (cost_slice_integrable hg y).integrableOn hdi.integrableOn,
    HasCompactSupport.integral_Ioi_deriv_eq hcd hs]
  simp [flux]

end RadialLift

open RadialLift in
/-- Three-dimensional radial lifting of a disjoint pair of smooth Gaussian tests
vanishing on the closed positive half-space. -/
theorem radial_lift_gauss {n : ℕ} (hn : 1 ≤ n) (g1 g2 : Euc n → ℝ)
    (hg1 : IsSmoothGaussTest g1) (hg2 : IsSmoothGaussTest g2)
    (hdisj : ∀ x, g1 x * g2 x = 0)
    (hvan : ∀ x : Euc n, 0 ≤ x ⟨0, hn⟩ → g1 x = 0 ∧ g2 x = 0)
    (_hm1 : 0 < gaussMass g1) (_hm2 : 0 < gaussMass g2) :
    ∃ (G1 G2 : Euc (n + 2) → ℝ),
      IsSmoothGaussTest G1 ∧ IsSmoothGaussTest G2 ∧
      (∀ z, G1 z * G2 z = 0) ∧
      gaussMass G1 = 2 * gaussMass g1 ∧
      gaussMass G2 = 2 * gaussMass g2 ∧
      gaussEnergy G1 = 2 * (gaussEnergy g1 - gaussMass g1) ∧
      gaussEnergy G2 = 2 * (gaussEnergy g2 - gaussMass g2) := by
  cases n with
  | zero => omega
  | succ m =>
    have h₁ := flat_join hg1 (fun x hx => (hvan x hx).1)
    have h₂ := flat_join hg2 (fun x hx => (hvan x hx).2)
    refine ⟨radialLift g1, radialLift g2, test_lift hg1 h₁, test_lift hg2 h₂, ?_,
      gaussMass_radialLift hg1 h₁, gaussMass_radialLift hg2 h₂,
      gaussEnergy_radialLift hg1 h₁, gaussEnergy_radialLift hg2 h₂⟩
    intro z
    simp only [radialLift, Function.comp_apply, profile, div_mul_div_comm, hdisj, zero_div]

end PolyaHighDim
