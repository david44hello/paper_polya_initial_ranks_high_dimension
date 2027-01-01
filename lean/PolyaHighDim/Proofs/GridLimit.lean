-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.GridAverage
public import PolyaHighDim.Proofs.GridConvergence
public import PolyaHighDim.Proofs.GridRotation
public import PolyaHighDim.Proofs.BridgeLimitAndRanks

/-! Section 4. We need only the upper bound as dimension grows.
The grid and the error tolerance are fixed before the dimension threshold.
The estimate is uniform over all radius-energy pairs at the specified scale. -/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Matrix RealInnerProductSpace
open Classical
namespace PolyaHighDim

open Grid

theorem fixed_grid_ball_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → ℝ → ℝ}
    (hm : ∀ t, Measurable (fun w => B w t)) (hlaw : StandardBridgeLaw P B) :
    ∀ (a : ℝ), 0 < a → ∀ {r : ℕ} (_hr : 1 ≤ r) (s : Fin r → ℝ),
    (∀ i, 0 < s i ∧ s i < 1) → StrictMono s →
    ∀ (pSeq : ℕ → ℕ) (hp : ∀ d, 1 ≤ d → 1 ≤ pSeq d ∧ pSeq d ≤ d),
      Tendsto (fun d : ℕ => (pSeq d : ℝ) / (d : ℝ)) atTop (nhds 1) →
      ∀ ε : ℝ, 0 < ε →
        ∃ d0 : ℕ, ∃ hd0 : 1 ≤ d0, ∀ d : ℕ, ∀ hd : d0 ≤ d,
          ∀ (R E : ℝ), 0 < R → 0 < E →
            R * Real.sqrt E = (d : ℝ) ^ ((3 : ℝ) / 2) / a →
            let t := (1 - (d : ℝ) ^ (-(1 : ℝ) / 4)) * ((d : ℝ) / 2) / E
            gaussOverlapProb (pSeq d) (hp d (le_trans hd0 hd)).2 ((2 * t) • bridgeCovMatrix s)
              (Metric.ball 0 R) ≤
              (∫ w, Real.exp (-(bridgeGridMax a s (B w))) ∂P) + ε := by
  intro a ha r _hr s hs hm' p hp ht ε hε
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨η,hη,hη',hcost⟩ := choose_loss (P := P) hm s a hε'
  let A := psdSqrt (bridgeCovMatrix s)
  have hA : A * Aᵀ = bridgeCovMatrix s :=
    HeatDomain.psdSqrt_mul_transpose (bridgeCovMatrix_posSemidef s hs hm')
  obtain ⟨p₀,hp₀⟩ := grid_norm_tail A hη hε'
  obtain ⟨d₀,hd₀⟩ := eventually_atTop.1 (large_dim ht p₀ hη hε')
  refine ⟨d₀,(hd₀ d₀ le_rfl).1,?_⟩
  intro d hd R E hR hE hRE t
  obtain ⟨hd1,hp1,hδ,hpd,herr⟩ := hd₀ d hd
  let δ := 1 - (d:ℝ) ^ (-(1:ℝ)/4)
  have hδ' : δ ≤ 1 := sub_le_self _ (by positivity)
  let b := a * Real.sqrt δ * R / d
  have hscale : b^2 = 2 * t :=
    scale_sq hd1 ha (show 0 ≤ δ from (by linarith : 0 ≤ 1 - η).trans hδ) hE hRE
  have hfactor : (b • A) * (b • A)ᵀ = (2*t) • bridgeCovMatrix s := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hscale, hA]
  rw [grid_ball_factor (hp d hd1).2 (b • A) _ hfactor R]
  have hbound := average_bound (a := a) hm hlaw hs hη hη' hδ hδ' (hp d hd1).2
    (hp d hd1).1 hpd hd1 hR hA hε' (hp₀ (p d) hp1)
  exact hbound.trans (by linarith only [hcost,herr])

end PolyaHighDim
