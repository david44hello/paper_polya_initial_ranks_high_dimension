-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.SectionDeficit

/-! Gaussian escape from finite-volume open sets by rearrangement. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open Classical

namespace PolyaHighDim

variable {p : ℕ} {U : Set (Euc p)} {σ : ℝ}

/-- Specialize Brascamp–Lieb–Luttinger to a single translated copy. -/
theorem section_gaussian_rearrangement (hBLL : BrascampLiebLuttingerThm34)
    (hp : 1 ≤ p) (hU : IsFiniteVolOpen U) (σ : ℝ) :
    (∫ x in U,
      ∫ G : Fin p → ℝ, if x + σ • WithLp.toLp 2 G ∈ U then (1 : ℝ) else 0
        ∂(Measure.pi (fun _ : Fin p => gaussianReal 0 1))) ≤
    (∫ x in equalVolBall U,
      ∫ G : Fin p → ℝ, if x + σ • WithLp.toLp 2 G ∈ equalVolBall U then (1 : ℝ) else 0
        ∂(Measure.pi (fun _ : Fin p => gaussianReal 0 1))) := by
  let μ := Measure.pi (fun _ : Fin p => gaussianReal 0 1)
  have hev : MeasurePreserving (Function.eval (0 : Fin 1)) (stdGaussMat 1 p) μ :=
    measurePreserving_eval (fun _ : Fin 1 => μ) 0
  have hrow (V : Set (Euc p)) (hV : IsOpen V) (x : Euc p) :
      (∫ G : Fin 1 → Fin p → ℝ,
        if x + WithLp.toLp 2 (fun c : Fin p => σ * G 0 c) ∈ V then (1 : ℝ) else 0
          ∂(stdGaussMat 1 p)) =
      (∫ G : Fin p → ℝ, if x + σ • WithLp.toLp 2 G ∈ V then (1 : ℝ) else 0 ∂μ) := by
    have hm : Measurable (fun G : Fin p → ℝ =>
        if x + σ • WithLp.toLp 2 G ∈ V then (1 : ℝ) else 0) := by
      have hc : Continuous (fun G : Fin p → ℝ => x + σ • WithLp.toLp 2 G) := by fun_prop
      exact Measurable.ite (hV.measurableSet.preimage hc.measurable)
        measurable_const measurable_const
    rw [← hev.map_eq, integral_map hev.measurable.aemeasurable hm.aestronglyMeasurable]
    rfl
  have h := hBLL p 1 1 hp le_rfl U hU (fun _ _ => σ)
  simp only [Fin.forall_fin_one, Fin.sum_univ_one] at h
  simp_rw [hrow U hU.1, hrow (equalVolBall U) isOpen_ball] at h
  exact h

/-- The Gaussian deficit in a finite-volume open set, in terms of its volume radius. -/
theorem section_deficit_open (hBLL : BrascampLiebLuttingerThm34)
    (hp : 1 ≤ p) (hU : IsFiniteVolOpen U) (hσ : 0 < σ) :
    (∫ x in U,
      ∫ G : Fin p → ℝ, if x + σ • WithLp.toLp 2 G ∈ U then (1 : ℝ) else 0
        ∂(Measure.pi (fun _ : Fin p => gaussianReal 0 1))) ≤
      vol U * (1 - sectionGaussianTail *
        (1 - Real.exp (-(min (1 / 2) ((p : ℝ) * σ / (2 * volRadius U)))))) := by
  have hv : 0 < vol U := ENNReal.toReal_pos hU.2.1.ne' hU.2.2.ne
  have hω := unitBallVol_pos hp
  have hR : 0 < volRadius U := Real.rpow_pos_of_pos (div_pos hv hω) _
  have hvol : vol (ball (0 : Euc p) (volRadius U)) = vol U := by
    have hpow : volRadius U ^ p = vol U / unitBallVol p := by
      rw [volRadius, one_div, Real.rpow_inv_natCast_pow (div_pos hv hω).le (by omega)]
    rw [vol, Measure.addHaar_ball_of_pos volume _ hR, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hpow]
    exact div_mul_cancel₀ _ hω.ne'
  have h := section_deficit_ball hp hR hσ
  rw [hvol] at h
  exact (section_gaussian_rearrangement hBLL hp hU σ).trans h

end PolyaHighDim
