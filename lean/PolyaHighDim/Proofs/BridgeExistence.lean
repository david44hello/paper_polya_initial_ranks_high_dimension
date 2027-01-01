-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.ContinuousBrownian
public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.Variance

/-!
# A continuous standard Brownian bridge

The projection and covariance arguments are adapted from
`PaperLib/Probability/BrownianMotion/Bridge.lean` by The Formal Papers Authors
(2026, https://github.com/google-deepmind/formal-papers, Apache 2.0).
We specialize to time one, use real time parameters, and take arbitrary linear
combinations of evaluations, allowing both repeated times and the empty grid.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace PolyaHighDim

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ}

private def unitBridge (W : ℝ≥0 → Ω → ℝ) (s : ℝ) (w : Ω) : ℝ :=
  W s.toNNReal w - s * W 1 w

private lemma unitBridge_gaussian (hW : IsPreBrownianReal W P) :
    IsGaussianProcess (unitBridge W) P := by
  apply hW.isGaussianProcess.of_isGaussianProcess
  intro s
  exact ⟨{s.toNNReal, 1},
    { toFun x := x ⟨s.toNNReal, by simp⟩ - s * x ⟨1, by simp⟩
      map_add' x y := by simp; ring
      map_smul' c x := by simp; ring },
    fun _ => rfl⟩

variable [IsProbabilityMeasure P]

private lemma unitBridge_covariance (hW : IsPreBrownianReal W P)
    {s t : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) :
    cov[unitBridge W s, unitBridge W t; P] = min s t - s * t := by
  have h2 (u : ℝ≥0) : MemLp (W u) 2 P := (hW.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  unfold unitBridge
  rw [covariance_fun_sub_fun_sub (h2 _) ((h2 1).const_mul s) (h2 _) ((h2 1).const_mul t),
    covariance_const_mul_right, covariance_const_mul_left, covariance_const_mul_left,
    covariance_const_mul_right]
  simp only [hW.covariance_eval, NNReal.coe_min, Real.coe_toNNReal _ hs.1,
    Real.coe_toNNReal _ ht.1, NNReal.coe_one, min_eq_left hs.2, min_eq_right ht.2, min_self]
  ring

private lemma unitBridge_law (hW : IsPreBrownianReal W P) {r : ℕ} (s : Fin r → ℝ)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (c : Fin r → ℝ) :
    ∃ σ : NNReal, (σ : ℝ) = (∑ i, ∑ j, c i * c j * (min (s i) (s j) - s i * s j)) ∧
      HasLaw (fun w => ∑ i, c i * unitBridge W (s i) w) (gaussianReal 0 σ) P := by
  let X (i : Fin r) (w : Ω) := c i * unitBridge W (s i) w
  have hX : IsGaussianProcess X P := ((unitBridge_gaussian hW).comp_right s).smul c
  have hsum : HasGaussianLaw (fun w => ∑ i, X i w) P := hX.hasGaussianLaw_fun_sum
  refine ⟨Var[fun w => ∑ i, X i w; P].toNNReal, ?_, hsum.aemeasurable, ?_⟩
  · rw [Real.coe_toNNReal _ (variance_nonneg _ _),
      variance_fun_sum (X := X) (fun i => (hX.hasGaussianLaw_eval i).memLp_two)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold X
    rw [covariance_const_mul_left, covariance_const_mul_right,
      unitBridge_covariance hW (hs i) (hs j), mul_assoc]
  · have hmean : ∫ w, ∑ i, X i w ∂P = 0 := by
      rw [integral_finsetSum _ fun i _ => (hX.hasGaussianLaw_eval i).integrable]
      apply Finset.sum_eq_zero
      intro i _
      unfold X unitBridge
      rw [integral_const_mul, integral_sub (hW.integrable_eval _)
        ((hW.integrable_eval 1).const_mul _), integral_const_mul, hW.integral_eval,
        hW.integral_eval]
      ring
    change P.map (fun w => ∑ i, X i w) = _
    rw [hsum.map_eq_gaussianReal, hmean]

/-- Projecting out the terminal value of a continuous Brownian motion yields a
standard bridge on the unit interval. -/
theorem exists_standard_bridge_of_brownian (hW : IsBrownianReal W P)
    (hm : ∀ t, Measurable (W t)) (h0 : ∀ w, W 0 w = 0) (hc : ∀ w, Continuous (W · w)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : Ω → ℝ → ℝ),
      (∀ w, ContinuousOn (B w) (Icc 0 1)) ∧ (∀ w, B w 0 = 0) ∧
      (∀ s, Measurable (fun w => B w s)) ∧
      (∀ (r : ℕ) (s : Fin r → ℝ), (∀ i, 0 ≤ s i ∧ s i ≤ 1) → ∀ c : Fin r → ℝ,
        ∃ σ : NNReal, (σ : ℝ) = (∑ i, ∑ j, c i * c j * (min (s i) (s j) - s i * s j)) ∧
          HasLaw (fun w => ∑ i, c i * B w (s i)) (gaussianReal 0 σ) P) := by
  refine ⟨Ω, inferInstance, P, inferInstance, fun w s => unitBridge W s w, ?_, ?_, ?_, ?_⟩
  · intro w
    exact ((hc w |>.comp continuous_real_toNNReal).sub
      (continuous_id.mul continuous_const)).continuousOn
  · intro w
    simp [unitBridge, h0]
  · intro s
    exact (hm _).sub (measurable_const.mul (hm 1))
  · exact fun _ s => unitBridge_law hW.toIsPreBrownianReal s

/-- A standard Brownian bridge with continuous paths and the prescribed joint
Gaussian laws, expressed through all finite real linear combinations. -/
theorem exists_standard_bridge :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : Ω → ℝ → ℝ),
      (∀ w, ContinuousOn (B w) (Icc 0 1)) ∧ (∀ w, B w 0 = 0) ∧
      (∀ s, Measurable (fun w => B w s)) ∧
      (∀ (r : ℕ) (s : Fin r → ℝ), (∀ i, 0 ≤ s i ∧ s i ≤ 1) → ∀ c : Fin r → ℝ,
        ∃ σ : NNReal, (σ : ℝ) = (∑ i, ∑ j, c i * c j * (min (s i) (s j) - s i * s j)) ∧
          HasLaw (fun w => ∑ i, c i * B w (s i)) (gaussianReal 0 σ) P) := by
  obtain ⟨Ω, m, P, W, hp, hW, hm, h0, hc⟩ := exists_continuous_isBrownianReal
  exact exists_standard_bridge_of_brownian hW hm h0 hc

end PolyaHighDim
