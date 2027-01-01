-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.GridPoint
public import PolyaHighDim.Proofs.GridRadius
public import PolyaHighDim.Proofs.GridNorm

/-! Integrating the radial shell bound. The two exceptional events are
paid for separately, so no independence between a row norm and its projection
is needed. -/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Matrix RealInnerProductSpace
open Classical
namespace PolyaHighDim

namespace Grid

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Ω → ℝ → ℝ} {d p r : ℕ} {a η δ R ε : ℝ} {s : Fin r → ℝ}
    {A : Matrix (Fin r) (Fin r) ℝ}

theorem exp_loss_int (a : ℝ) (hη : η < 1/2)
    {v : Ω → Fin r → ℝ} (hv : Measurable v) :
    Integrable (fun w => Real.exp (-loss a η s (v w))) P := by
  have hsc := (score_continuous a s).measurable.comp hv
  refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_)
    (Real.exp (a^2 / 2 * (3 * η))) (Eventually.of_forall fun w => ?_)
  · unfold loss; fun_prop
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, loss]
    linarith [mul_nonneg (show 0 ≤ 1 - 2 * η by linarith) (score_nonneg (a := a) s (v w))]

theorem average_bound (hm : ∀ t, Measurable (fun w => B w t))
    (hlaw : StandardBridgeLaw P B) (hs : ∀ i, 0 < s i ∧ s i < 1)
    (hη : 0 < η) (hη' : η < 1 / 2) (hδ : 1 - η ≤ δ) (hδ' : δ ≤ 1)
    (hp : p ≤ d) (hp1 : 1 ≤ p) (hpd : 1 - η ≤ (p:ℝ) / d) (hd : 1 ≤ d)
    (hR : 0 < R) (hA : A * Aᵀ = bridgeCovMatrix s)
    (hε : 0 < ε) (hb : (stdGaussMat r p).real (quadBad p A η) ≤ ε) :
    (vol (ball (0:Euc d) R))⁻¹ *
      (∫ x in ball (0:Euc d) R, stayAt hp ((a * Real.sqrt δ * R / d) • A) R x) ≤
      (∫ w, Real.exp (-loss a η s (fun j => B w (s j))) ∂P) + ε +
        ((d:ℝ) + 2 - p) / (((d:ℝ) + 2) * η) := by
  let U := ball (0:Euc d) R
  let D := {x : Euc d | rad hp x < (1-η)*R}
  let V := fun w j => B w (s j)
  let F := fun (x : Euc d) w => shell a η R s x (V w)
  let J := fun x : Euc d => ∫ w, F x w ∂P
  let m := volume.restrict U
  have : IsFiniteMeasure m := ⟨by simp only [m, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hvol : 0 < vol U := ENNReal.toReal_pos
    (measure_ball_pos volume (0:Euc d) hR).ne' measure_ball_lt_top.ne
  have hV : Measurable V := measurable_pi_iff.mpr fun j => hm (s j)
  have hD : MeasurableSet D := measurableSet_lt (by unfold rad; fun_prop) measurable_const
  have hF : Integrable (Function.uncurry F) (m.prod P) :=
    shell_int measurable_fst (hV.comp measurable_snd)
  have hJ : Integrable J m := hF.integral_prod_left
  have hDint : Integrable (D.indicator (1 : Euc d → ℝ)) m :=
    (integrable_const _).indicator hD
  have hEst : (∫ x, J x ∂m) ≤ vol U * ∫ w, Real.exp (-loss a η s (V w)) ∂P := by
    unfold J
    rw [integral_integral_swap hF, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun w =>
      integral_nonneg (fun x => (shell_range _ _).1))
      ((exp_loss_int _ hη' hV).const_mul _) (Eventually.of_forall fun w => ?_)
    simp only [F, shell, U]
    rw [integral_indicator_one measurableSet_closedBall, ← shell_vol hd hR]
    exact ENNReal.toReal_mono measure_closedBall_lt_top.ne (Measure.restrict_le_self _)
  have hmain :
      (∫ x, stayAt hp ((a * Real.sqrt δ * R / d) • A) R x ∂m) ≤
        ∫ x, J x + ε + D.indicator 1 x ∂m := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => (stay_range _ _ _ _).1)
      ((hJ.add (integrable_const _)).add hDint) ?_
    filter_upwards [show ∀ᵐ x ∂m, x ∈ U from ae_restrict_mem measurableSet_ball] with x hx
    change stayAt hp _ R x ≤ J x + ε + D.indicator 1 x
    by_cases hxD : x ∈ D
    · rw [indicator_of_mem hxD, Pi.one_apply]
      have hn : 0 ≤ J x := integral_nonneg fun w => (shell_range _ _).1
      exact (stay_range _ _ _ _).2.trans (by linarith)
    rw [indicator_of_notMem hxD, add_zero]
    have hx' : ‖x‖ ≤ R := by simpa only [U, mem_ball, dist_zero_right] using
      (show dist x 0 ≤ R from (mem_ball.mp hx).le)
    have hh := point_bound (a := a) hs hη hη' hδ hδ' hp hp1 hpd hd hR hx'
      (le_of_not_gt hxD) hA hb
    refine hh.trans_eq (congrArg (· + ε) ?_)
    have hmap := grid_law_map hm hlaw hs hA
    have hm' : Measurable (shell a η R s x) := shell_meas measurable_const measurable_id
    unfold J F V
    rw [← integral_map (Measurable.aemeasurable (by fun_prop :
      Measurable (fun z : Fin r → ℝ => fun j => ∑ k, A j k * z k))) hm'.aestronglyMeasurable,
      hmap, integral_map hV.aemeasurable hm'.aestronglyMeasurable]
  rw [integral_add (f := fun x => J x + ε) (hJ.add (integrable_const ε)) hDint, integral_add hJ (integrable_const ε),
    integral_const, smul_eq_mul, integral_indicator_one hD] at hmain
  have hdint : m.real D ≤ vol U * (((d:ℝ) + 2 - p) / (((d:ℝ) + 2) * η)) := by
    rw [show m = volume.restrict U from rfl, measureReal_restrict_apply hD, inter_comm]
    exact grid_radius_tail hd hp hR hη
  have he : m.real univ = vol U := by simp [m, measureReal_def, vol]
  rw [he] at hmain
  rw [inv_mul_le_iff₀ hvol, mul_add, mul_add]
  exact hmain.trans (add_le_add (add_le_add hEst (le_refl _)) hdint)

end Grid
end PolyaHighDim
