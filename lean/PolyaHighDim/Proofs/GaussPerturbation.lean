-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.GaussLoss
public import PolyaHighDim.Proofs.GaussCutoff
public import PolyaHighDim.Proofs.RadialLift
public import PolyaHighDim.Proofs.SphereLimit

/-! Section 9.1. Choose a fixed pair of tests for the cases of large Rayleigh
quotient or large radius. In the remaining case one common smooth cutoff and
one translation preserve disjointness and yield a bound uniform over both tests. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Classical
namespace PolyaHighDim

open Perturb

theorem conjugate_cutoff_poincare : ∀ (d : ℕ) (hd : 2 ≤ d),
    ∃ C_d : ℝ, 0 < C_d ∧
    ∀ {a : ℝ}, 0 < a → a ≤ 1 →
      ∀ (g1 g2 : Euc d → ℝ),
        IsSmoothGaussTest g1 → IsSmoothGaussTest g2 →
        (∀ x, g1 x * g2 x = 0) →
        0 < gaussMass g1 → 0 < gaussMass g2 →
        (∀ p : Euc d, 0 < p ⟨0, Nat.le_of_succ_le hd⟩ →
          vol ({x | g1 x > 0 ∨ g2 x > 0} ∩ Metric.ball p a) ≤
            (1 / 2) * vol (Metric.ball p a)) →
        ∃ (h1 h2 : Euc d → ℝ),
          IsSmoothGaussTest h1 ∧ IsSmoothGaussTest h2 ∧
          (∀ x, h1 x * h2 x = 0) ∧
          (∀ x : Euc d, 0 ≤ x ⟨0, Nat.le_of_succ_le hd⟩ → h1 x = 0 ∧ h2 x = 0) ∧
          0 < gaussMass h1 ∧ 0 < gaussMass h2 ∧
          gaussRayleigh h1 + gaussRayleigh h2 ≤ gaussRayleigh g1 + gaussRayleigh g2 + C_d * Real.sqrt a := by
  intro d hd
  obtain ⟨f1,f2,hf1,hf2,hfdis,hfvan,hfm1,hfm2⟩ := gauss_pair d hd
  let B := gaussRayleigh f1 + gaussRayleigh f2 + 1
  have hB : 0 < B := by
    unfold B
    linarith [gaussRayleigh_nonneg f1, gaussRayleigh_nonneg f2]
  let K := 2 * (B + (d:ℝ)/2)
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨C,hC,hχ⟩ := gauss_cutoff d hd
  let D := 4 * cost B K C
  have hD : 0 < D := by unfold D cost; positivity
  refine ⟨D, hD, ?_⟩
  intro a ha ha' g1 g2 hg1 hg2 hdis hm1 hm2 hs
  let b := Real.sqrt a
  have hb : 0 < b := Real.sqrt_pos.mpr ha
  have hb' : b ≤ 1 := Real.sqrt_le_one.mpr ha'
  have hn1 := gaussRayleigh_nonneg g1
  have hn2 := gaussRayleigh_nonneg g2
  by_cases hbig : gaussRayleigh f1 + gaussRayleigh f2 ≤
      gaussRayleigh g1 + gaussRayleigh g2 + D * b
  · exact ⟨f1,f2,hf1,hf2,hfdis,hfvan,hfm1,hfm2,hbig⟩
  have hsmall : gaussRayleigh g1 + gaussRayleigh g2 + D * b < B :=
    (lt_of_not_ge hbig).trans (lt_add_of_pos_right _ one_pos)
  have hk : K * b ≤ 1/2 := by
    have h4 : 4 * (B * K) ≤ D := by unfold D cost; linarith [mul_pos hC hK]
    apply le_of_mul_le_mul_left _ hB
    linarith [mul_le_mul_of_nonneg_right h4 hb.le]
  obtain ⟨χ,hvan,hcut⟩ := hχ b hb hb'
  have hsub (g : Euc d → ℝ) (hsub : ∀ x, g x > 0 → g1 x > 0 ∨ g2 x > 0)
      (p : Euc d) (hp : 0 < p ⟨0,Nat.le_of_succ_le hd⟩) :
      vol ({x | g x > 0} ∩ Metric.ball p a) ≤ (1/2)*vol (Metric.ball p a) := by
    refine le_trans ?_ (hs p hp)
    exact measureReal_mono (Set.inter_subset_inter (fun x hx => hsub x hx) (Set.Subset.refl _))
      (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne)
  obtain ⟨h1,hv1,m1,r1⟩ := adjust hd hB hC ha ha' hk χ g1 hg1 hm1
    (by linarith [mul_pos hD hb]) (hsub g1 (fun _ hx => .inl hx)) hvan (hcut _ hg1)
  obtain ⟨h2,hv2,m2,r2⟩ := adjust hd hB hC ha ha' hk χ g2 hg2 hm2
    (by linarith [mul_pos hD hb]) (hsub g2 (fun _ hx => .inr hx)) hvan (hcut _ hg2)
  refine ⟨_,_,h1,h2,?_,fun x hx => ⟨hv1 x hx,hv2 x hx⟩,m1,m2,?_⟩
  · intro x
    let y := x + b • EuclideanSpace.single ⟨0,Nat.le_of_succ_le hd⟩ 1
    rcases mul_eq_zero.mp (hdis y) with h | h
    · exact mul_eq_zero_of_left (shift_zero hd b _ x (by
        change χ y * g1 y = 0; rw [h,mul_zero])) _
    · exact mul_eq_zero_of_right _ (shift_zero hd b _ x (by
        change χ y * g2 y = 0; rw [h,mul_zero]))
  · unfold D K
    linarith only [r1,r2]

end PolyaHighDim
