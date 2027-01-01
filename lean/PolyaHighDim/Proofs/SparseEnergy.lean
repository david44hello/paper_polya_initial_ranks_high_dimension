-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff

namespace PolyaHighDim

namespace SparseEnergy

variable {d : ℕ} {f : Euc d → ℝ}

theorem continuous_gradSq (hc : ContDiff ℝ (∞ : WithTop ℕ∞) f) :
    Continuous (gradSq f) := by
  unfold gradSq pd
  exact continuous_finsetSum _ fun _ _ =>
    ((hc.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2

theorem integrable_gradSq (hc : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hk : HasCompactSupport f) :
    Integrable (gradSq f) := by
  apply (continuous_gradSq hc).integrable_of_hasCompactSupport
  exact (hk.fderiv ℝ).comp_left
    (g := fun L : Euc d →L[ℝ] ℝ => ∑ i : Fin d, (L (EuclideanSpace.single i 1)) ^ 2)
    (by simp)

/-- Cauchy–Schwarz in the coordinate basis used in the definition of the energy. -/
theorem fderiv_sq_le (f : Euc d → ℝ) (x z : Euc d) :
    (fderiv ℝ f x z) ^ 2 ≤ ‖z‖ ^ 2 * gradSq f x := by
  have h : fderiv ℝ f x z = ∑ i, z i * pd i f x := by
    calc
      _ = fderiv ℝ f x (∑ i, z i • EuclideanSpace.single i 1) := by
        congr 1
        simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
          ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z).symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, pd]
  rw [h, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => z i) (fun i => pd i f x)

/-- Bound the squared increment by the average gradient energy along the segment. -/
theorem segment_sq_le (hc : ContDiff ℝ (∞ : WithTop ℕ∞) f) (x z : Euc d) :
    (f (x + z) - f x) ^ 2 ≤ ‖z‖ ^ 2 * ∫ t in Ioc (0 : ℝ) 1, gradSq f (x + t • z) := by
  let D (t : ℝ) := fderiv ℝ f (x + t • z) z
  have hpath : Continuous (fun t : ℝ => x + t • z) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hD : Continuous D :=
    ((hc.continuous_fderiv (by simp)).comp hpath).clm_apply continuous_const
  have hder : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (x + s • z)) (D t) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ => x + s • z) z t := by
      simpa using ((hasDerivAt_id' t).smul_const z).const_add x
    exact (hc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hline
  have hftc : (∫ t in Ioc (0 : ℝ) 1, D t) = f (x + z) - f x := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
        (hD.intervalIntegrable _ _)]
    simp
  let : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  calc
    _ = (∫ t in Ioc (0 : ℝ) 1, D t) ^ 2 := by rw [hftc]
    _ ≤ ∫ t in Ioc (0 : ℝ) 1, (D t) ^ 2 :=
      (even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le (continuous_id.pow 2).continuousOn
        isClosed_univ (Eventually.of_forall fun _ => mem_univ _) hD.integrableOn_Ioc
        (hD.pow 2).integrableOn_Ioc
    _ ≤ _ := by
      rw [← integral_const_mul]
      exact integral_mono (hD.pow 2).integrableOn_Ioc
        (continuous_const.mul ((continuous_gradSq hc).comp hpath)).integrableOn_Ioc
        (fun t => fderiv_sq_le f (x + t • z) z)

/-- Translating the space variable by a measurable family preserves integrability
when the parameter measure is finite. -/
theorem integrable_translate {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {v : α → Euc d} (hv : Measurable v) {g : Euc d → ℝ} (hg : Integrable g) :
    Integrable (fun p : Euc d × α => g (p.1 + v p.2)) (volume.prod μ) := by
  have hmp : MeasurePreserving (fun p : α × Euc d => (p.1, p.2 + v p.1))
      (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).skew_product (g := fun t x => x + v t)
      (measurable_snd.add (hv.comp measurable_fst))
      (Eventually.of_forall fun t => map_add_right_eq_self volume (v t))
  exact (hmp.integrable_comp_of_integrable (hg.comp_snd μ)).swap

/-- The squared L² norm of a translation difference is controlled by Dirichlet energy. -/
theorem integral_sub_sq_le (hc : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hk : HasCompactSupport f)
    (z : Euc d) : (∫ x, (f (x + z) - f x) ^ 2) ≤ ‖z‖ ^ 2 * energy f := by
  have hi : Integrable (fun p : Euc d × ℝ => gradSq f (p.1 + p.2 • z))
      (volume.prod (volume.restrict (Ioc 0 1))) :=
    integrable_translate (measurable_id.smul measurable_const) (integrable_gradSq hc hk)
  calc
    _ ≤ ∫ x, ‖z‖ ^ 2 * ∫ t in Ioc (0 : ℝ) 1, gradSq f (x + t • z) :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        (hi.integral_prod_left.const_mul _) (Eventually.of_forall fun x => segment_sq_le hc x z)
    _ = _ := by
      rw [integral_const_mul,
        integral_integral_swap (f := fun x (t : ℝ) => gradSq f (x + t • z)) hi]
      simp_rw [integral_add_right_eq_self (gradSq f)]
      simp [Real.volume_real_Ioc, energy]

theorem integrable_sub_sq (hc : Continuous f) (hk : HasCompactSupport f)
    (μ : Measure (Euc d)) [IsFiniteMeasure μ] :
    Integrable (fun p : Euc d × Euc d => (f (p.1 + p.2) - f p.1) ^ 2) (volume.prod μ) := by
  have hf : Integrable (fun x => f x ^ 2) := by
    apply (hc.pow 2).integrable_of_hasCompactSupport
    exact hk.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
  have h := integrable_translate (μ := μ) measurable_id hf
  refine ((h.add (hf.comp_fst μ)).const_mul (2 : ℝ)).mono' ?_ (Eventually.of_forall fun p => ?_)
  · exact (((hc.comp (continuous_fst.add continuous_snd)).sub
      (hc.comp continuous_fst)).pow 2).aestronglyMeasurable
  · change ‖(f (p.1 + p.2) - f p.1) ^ 2‖ ≤ 2 * (f (p.1 + p.2) ^ 2 + f p.1 ^ 2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith only [sq_nonneg (f (p.1 + p.2) + f p.1)]

/-- On the displacements landing in the zero set the increment has square `f x ^ 2`. -/
theorem half_ball_le (hc : Continuous f) (x : Euc d) {a : ℝ}
    (hs : vol ({y | f y ≠ 0} ∩ Metric.ball x a) ≤ (1 / 2) * vol (Metric.ball x a)) :
    (1 / 2) * vol (Metric.ball (0 : Euc d) a) * f x ^ 2 ≤
      ∫ z in Metric.ball (0 : Euc d) a, (f (x + z) - f x) ^ 2 := by
  let B := Metric.ball (0 : Euc d) a
  let N := {z | f (x + z) ≠ 0}
  have hN : MeasurableSet N :=
    (isOpen_ne_fun (hc.comp (continuous_const.add continuous_id)) continuous_const).measurableSet
  have hB : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hpre : (fun z => x + z) ⁻¹' Metric.ball x a = B := by
    ext z
    simp [B, Metric.mem_ball, dist_eq_norm]
  have hs' : volume.real (B ∩ N) ≤ (1 / 2) * volume.real B := by
    unfold vol at hs
    rw [← measure_preimage_add volume x ({y | f y ≠ 0} ∩ Metric.ball x a),
      ← measure_preimage_add volume x (Metric.ball x a), preimage_inter, hpre, inter_comm] at hs
    exact hs
  have hzero : (1 / 2) * volume.real B ≤ volume.real (B \ N) := by
    linarith only [hs', measureReal_sdiff_add_inter hN hB]
  have hi : IntegrableOn (fun z => (f (x + z) - f x) ^ 2) B := by
    have hcont : Continuous (fun z => (f (x + z) - f x) ^ 2) :=
      ((hc.comp (continuous_const.add continuous_id)).sub continuous_const).pow 2
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 a)).mono_set
      Metric.ball_subset_closedBall
  calc
    _ ≤ volume.real (B \ N) • f x ^ 2 := mul_le_mul_of_nonneg_right hzero (sq_nonneg _)
    _ ≤ ∫ z in B \ N, (f (x + z) - f x) ^ 2 := by
      refine setIntegral_ge_of_const_le (measurableSet_ball.diff hN)
        (measure_ne_top_of_subset sdiff_subset hB) ?_ (hi.mono_set sdiff_subset)
      intro z hz
      have hz' : f (x + z) = 0 := not_ne_iff.mp hz.2
      simp [hz']
    _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ hz => hz.1)

end SparseEnergy

/-- If the nonzero set of a smooth compactly supported function occupies at most half
of each radius-`a` ball centered in the positive half-space, the L² mass there is
bounded by `2 * a ^ 2` times its Dirichlet energy. -/
theorem sparse_energy {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) {f : Euc d → ℝ}
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hk : HasCompactSupport f)
    (hs : ∀ p : Euc d, 0 < p ⟨0, Nat.le_of_succ_le hd⟩ →
      vol ({x | f x ≠ 0} ∩ Metric.ball p a) ≤ (1 / 2) * vol (Metric.ball p a)) :
    (∫ x in {x : Euc d | 0 < x ⟨0, Nat.le_of_succ_le hd⟩}, f x ^ 2) ≤ 2 * a ^ 2 * energy f := by
  let B := Metric.ball (0 : Euc d) a
  let U := {x : Euc d | 0 < x ⟨0, Nat.le_of_succ_le hd⟩}
  have hU : MeasurableSet U :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ)
      ⟨0, Nat.le_of_succ_le hd⟩)).measurableSet
  have hB : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hvol : 0 < vol B :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_ne_zero volume ⟨0, Metric.mem_ball_self ha⟩) hB
  let : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hB
  have hi := SparseEnergy.integrable_sub_sq hc.continuous hk (volume.restrict B)
  have he : 0 ≤ energy f :=
    integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_mul_le_mul_left _ (show 0 < 1 / 2 * vol B by positivity)
  calc
    _ = ∫ x in U, (1 / 2) * vol B * f x ^ 2 := (integral_const_mul _ _).symm
    _ ≤ ∫ x in U, ∫ z in B, (f (x + z) - f x) ^ 2 := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_)
        hi.integral_prod_left.integrableOn ?_
      · exact mul_nonneg (by positivity) (sq_nonneg _)
      · filter_upwards [ae_restrict_mem hU] with x hx
        exact SparseEnergy.half_ball_le hc.continuous x (hs x hx)
    _ ≤ ∫ x, ∫ z in B, (f (x + z) - f x) ^ 2 :=
      setIntegral_le_integral hi.integral_prod_left
        (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    _ = ∫ z in B, ∫ x, (f (x + z) - f x) ^ 2 :=
      integral_integral_swap (f := fun x z => (f (x + z) - f x) ^ 2) hi
    _ ≤ ∫ _z in B, a ^ 2 * energy f := by
      refine setIntegral_mono_on hi.integral_prod_right (integrableOn_const hB)
        measurableSet_ball fun z hz => ?_
      have hz' : ‖z‖ < a := by simpa [B, Metric.mem_ball] using hz
      exact (SparseEnergy.integral_sub_sq_le hc hk z).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz'.le 2) he)
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul]
      change vol B * (a ^ 2 * energy f) = _
      ring

end PolyaHighDim
