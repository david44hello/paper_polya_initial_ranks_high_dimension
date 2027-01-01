-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.GridLaw
public import PolyaHighDim.Proofs.GridShell
public import Mathlib.MeasureTheory.Integral.Prod

/-! Conditional estimate at a point of the ball. We discard an exceptional
set for the joint quadratic terms before projecting the linear terms. -/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Matrix InnerProductSpace
open Classical
namespace PolyaHighDim

namespace Grid
variable {d p r : ℕ} {a η δ R ε : ℝ} {s : Fin r → ℝ}
    {A : Matrix (Fin r) (Fin r) ℝ}

def quadBad (p : ℕ) (A : Matrix (Fin r) (Fin r) ℝ) (η : ℝ) :=
  {W : Fin r → Fin p → ℝ | ∃ j, ‖matVecApply A W j‖ ^ 2 <
    (p:ℝ) * ((∑ k, A j k ^ 2) - η)}

def shell (a η R : ℝ) (s : Fin r → ℝ) (x : Euc d) (v : Fin r → ℝ) : ℝ :=
  (closedBall (0:Euc d) (R * Real.exp (-loss a η s v / d))).indicator 1 x

def stayAt (hp : p ≤ d) (A : Matrix (Fin r) (Fin r) ℝ) (R : ℝ) (x : Euc d) : ℝ :=
  ∫ W, (if ∀ j, x + embedFirst d p hp (matVecApply A W j) ∈ ball (0:Euc d) R
    then (1:ℝ) else 0) ∂stdGaussMat r p

theorem quadBad_measurable : MeasurableSet (quadBad p A η) := by
  unfold quadBad
  simp only [ofPred_exists]
  refine MeasurableSet.iUnion fun j => measurableSet_lt ?_ measurable_const
  have hc : Continuous (fun W : Fin r → Fin p → ℝ => matVecApply A W j) := by
    unfold matVecApply
    exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)
  exact (hc.norm.pow 2).measurable

theorem shell_meas {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Euc d}
    {V : Ω → Fin r → ℝ} (hX : Measurable X) (hV : Measurable V) :
    Measurable (fun w => shell a η R s (X w) (V w)) := by
  have h := (score_continuous a s).measurable.comp hV
  unfold shell Set.indicator
  refine Measurable.ite ?_ measurable_const measurable_const
  simp only [mem_closedBall, dist_zero_right]
  exact measurableSet_le hX.norm (by unfold loss; fun_prop)

theorem shell_range (x : Euc d) (v : Fin r → ℝ) :
    0 ≤ shell a η R s x v ∧ shell a η R s x v ≤ 1 := by
  unfold shell Set.indicator; split <;> simp

theorem shell_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → Euc d} {V : Ω → Fin r → ℝ} (hX : Measurable X) (hV : Measurable V) :
    Integrable (fun w => shell a η R s (X w) (V w)) μ := by
  refine Integrable.of_bound (shell_meas hX hV).aestronglyMeasurable 1
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (shell_range _ _).1]
  exact (shell_range _ _).2

theorem stay_range (hp : p ≤ d) (A : Matrix (Fin r) (Fin r) ℝ) (R : ℝ) (x : Euc d) :
    0 ≤ stayAt hp A R x ∧ stayAt hp A R x ≤ 1 := by
  have : IsProbabilityMeasure (stdGaussMat r p) := by unfold stdGaussMat; infer_instance
  unfold stayAt
  refine ⟨integral_nonneg (fun _ => by split <;> simp), ?_⟩
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans (by simp)
  exact Eventually.of_forall fun _ => by split <;> simp

private theorem scale_event (hp : p ≤ d) (hd : 1 ≤ d) (hR : 0 < R) (hδ : 0 ≤ δ)
    (hA : A * Aᵀ = bridgeCovMatrix s) {W : Fin r → Fin p → ℝ}
    (hg : W ∉ quadBad p A η) (x : Euc d)
    (he : ∀ j, x + embedFirst d p hp
        (matVecApply ((a * Real.sqrt δ * R / d) • A) W j) ∈ ball (0:Euc d) R) :
    cutoff d p a η δ R s (fun j => ⟪x, embedFirst d p hp (matVecApply A W j)⟫_ℝ) x := by
  intro j
  let β := a * Real.sqrt δ * R / d
  let y := embedFirst d p hp (matVecApply A W j)
  have hsq : (∑ k, A j k ^ 2) = s j * (1 - s j) := by
    have h := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ => M j j) hA
    simp only [Matrix.mul_apply, Matrix.transpose_apply, bridgeCovMatrix, Matrix.of_apply,
      min_self] at h
    simp only [sq]; rw [h]; ring
  have hb : (p:ℝ) * (s j * (1 - s j) - η) ≤ ‖y‖ ^ 2 := by
    unfold y
    rw [← hsq, norm_embed]
    exact le_of_not_gt fun hh => hg ⟨j, hh⟩
  have hlin : embedFirst d p hp (matVecApply (β • A) W j) = β • y := by
    ext i
    simp only [y, embedFirst, matVecApply, WithLp.ofLp_toLp, PiLp.smul_apply,
      Matrix.smul_apply, smul_eq_mul]
    split <;> simp [Finset.mul_sum, mul_assoc]
  have hnorm := he j
  change x + embedFirst d p hp (matVecApply (β • A) W j) ∈ _ at hnorm
  rw [hlin, mem_ball, dist_zero_right] at hnorm
  have he' := pow_le_pow_left₀ (norm_nonneg _) hnorm.le 2
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs] at he'
  have haux : 2 * (β * ⟪x,y⟫_ℝ) + β ^ 2 * ((p:ℝ) * (s j * (1 - s j) - η)) ≤
      R ^ 2 - ‖x‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg β)]
  have hscaled := mul_le_mul_of_nonneg_left haux (show 0 ≤ (d:ℝ) / (2 * R ^ 2) by positivity)
  rw [div_mul_eq_mul_div (d:ℝ) (2 * R ^ 2) (R ^ 2 - ‖x‖ ^ 2)] at hscaled
  refine le_trans (le_of_eq ?_) hscaled
  dsimp only [β, y]
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hδ]
  field_simp

theorem point_bound (hs : ∀ i, 0 < s i ∧ s i < 1)
    (hη : 0 < η) (hη' : η < 1 / 2) (hδ : 1 - η ≤ δ) (hδ' : δ ≤ 1)
    (hp : p ≤ d) (hp1 : 1 ≤ p) (hpd : 1 - η ≤ (p:ℝ) / d) (hd : 1 ≤ d)
    (hR : 0 < R) {x : Euc d} (hx : ‖x‖ ≤ R) (hx' : (1 - η) * R ≤ rad hp x)
    (hA : A * Aᵀ = bridgeCovMatrix s) (hb : (stdGaussMat r p).real (quadBad p A η) ≤ ε) :
    stayAt hp ((a * Real.sqrt δ * R / d) • A) R x ≤
      (∫ z, shell a η R s x (fun j => ∑ k, A j k * z k)
        ∂Measure.pi (fun _ : Fin r => gaussianReal 0 1)) + ε := by
  let f : (Fin r → ℝ) → ℝ := fun v => if cutoff d p a η δ R s v x then 1 else 0
  have hf : Measurable f := by
    refine Measurable.ite ?_ measurable_const measurable_const
    unfold cutoff
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) measurable_const
  have : IsProbabilityMeasure (stdGaussMat r p) := by unfold stdGaussMat; infer_instance
  let g := fun W : Fin r → Fin p → ℝ => f (fun j => ⟪x, embedFirst d p hp (matVecApply A W j)⟫_ℝ)
  have hg : Integrable g (stdGaussMat r p) := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun W => ?_)
    · apply Measurable.aestronglyMeasurable
      unfold g; simp_rw [grid_projection_inner]
      exact hf.comp (by fun_prop)
    · unfold g f; split <;> simp
  have hbad : Integrable ((quadBad p A η).indicator (1 : (Fin r → Fin p → ℝ) → ℝ))
      (stdGaussMat r p) :=
    (integrable_const _).indicator quadBad_measurable
  calc
    _ ≤ ∫ W, g W + (quadBad p A η).indicator 1 W ∂stdGaussMat r p := by
      unfold stayAt
      apply integral_mono_of_nonneg _ (hg.add hbad)
      · refine Eventually.of_forall fun W => ?_
        simp only [Pi.add_apply]
        by_cases hw : W ∈ quadBad p A η
        · rw [indicator_of_mem hw]
          unfold g f; split <;> split <;> simp
        rw [indicator_of_notMem hw, add_zero]
        unfold g f
        split
        · next he => rw [ite_eq_left (scale_event hp hd hR (by linarith) hA hw x he)]
        · split <;> simp
      · exact Eventually.of_forall fun W => by simp only [Pi.zero_apply]; split <;> simp
    _ ≤ _ := by
      rw [integral_add hg hbad, integral_indicator_one quadBad_measurable]
      refine add_le_add ?_ hb
      unfold g
      rw [grid_projection_integral d p r hp hp1 x A f hf]
      refine integral_mono_of_nonneg ?_ (shell_int measurable_const (by fun_prop)) ?_
      · exact Eventually.of_forall fun z => by unfold f; simp only [Pi.zero_apply]; split <;> simp
      · refine Eventually.of_forall fun z => ?_
        simp only [f]; split
        · next h =>
          have he := loss_le (v := fun j => ∑ k, A j k * z k)
            hs hη hη' hδ hδ' hp hpd hd hR hx hx' h
          rw [shell, indicator_of_mem (shell_mem hd hR he)]
          exact le_refl _
        · exact (shell_range _ _).1

end Grid
end PolyaHighDim
