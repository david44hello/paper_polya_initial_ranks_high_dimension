-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import HeatDomain.Phase

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff

namespace PolyaHighDim

variable {d : ℕ}

private theorem phase_scale_test {r : ℝ} (hr : 0 < r) (p : Euc d)
    {f : Euc d → ℝ} (hf : IsSmoothGaussTest f) :
    IsSmoothGaussTest (fun x => f (p + r • x)) := by
  have hT : ContDiff ℝ ∞ (fun x : Euc d => p + r • x) := by fun_prop
  refine ⟨hf.1.comp hT, ?_, fun x => hf.2.2 _⟩
  exact hf.2.1.comp_homeomorph ((Homeomorph.smulOfNeZero r hr.ne').trans
    (Homeomorph.addLeft p))

private theorem phase_scale_gradSq (r : ℝ) (p : Euc d)
    {f : Euc d → ℝ} (hf : IsSmoothGaussTest f) (x : Euc d) :
    gradSq (fun z => f (p + r • z)) x = r ^ 2 * gradSq f (p + r • x) := by
  have hT : HasFDerivAt (fun z => p + r • z) (r • ContinuousLinearMap.id ℝ (Euc d)) x :=
    ((hasFDerivAt_id x).const_smul r).const_add p
  have hcomp := ((hf.1.differentiable (by simp)) (p + r • x)).hasFDerivAt.comp x hT
  unfold gradSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold pd
  rw [← mul_pow]
  change (fderiv ℝ (f ∘ fun z => p + r • z) x (EuclideanSpace.single i 1)) ^ 2 = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ f (p + r • x) (r • EuclideanSpace.single i 1)) ^ 2 = _
  rw [map_smul, smul_eq_mul]

private theorem phase_gauss_density (x : Euc d) :
    TauCeti.heatKernel (1 / 2) x = gaussDensity x := by
  rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, gaussDensity,
    show 4 * Real.pi * (1 / 2) = 2 * Real.pi by ring,
    show (4 : ℝ) * (1 / 2) = 2 by norm_num, neg_div]

/-- Pull back a heat integral by the dilation of ratio `√(2s)` about `p`.
The factor in the parabolic scaling law is the inverse volume factor. -/
private theorem phase_scale_integral {s : ℝ} (hs : 0 < s) (p : Euc d)
    {U : Set (Euc d)} (F : Euc d → ℝ) (hF : ∀ x, x ∉ U → F x = 0) :
    (∫ x, F (p + Real.sqrt (2 * s) • x) * gaussDensity x) =
      ∫ x in U, TauCeti.heatKernel s (x - p) * F x := by
  let r := Real.sqrt (2 * s)
  have hr : 0 < r := by unfold r; positivity
  have hk (y : Euc d) :
      TauCeti.heatKernel s y =
        (r ^ Module.finrank ℝ (Euc d))⁻¹ * gaussDensity (r⁻¹ • y) := by
    have H := TauCeti.heatKernel_mul_eq_mul_heatKernel_smul (t := 2 * s) (s := 1 / 2)
      (by positivity) y
    rw [show 2 * s * (1 / 2) = s by ring, inv_pow, phase_gauss_density] at H
    exact H
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [hF x hx, mul_zero]),
    ← integral_add_left_eq_self (fun x => TauCeti.heatKernel s (x - p) * F x) p]
  calc
    _ = ∫ x : Euc d, F (p + r • x) * gaussDensity (r⁻¹ • r • x) := by
      simp only [inv_smul_smul₀ hr.ne', r]
    _ = (r ^ Module.finrank ℝ (Euc d))⁻¹ •
        ∫ y, F (p + y) * gaussDensity (r⁻¹ • y) :=
      Measure.integral_comp_smul_of_nonneg volume
        (fun y => F (p + y) * gaussDensity (r⁻¹ • y)) r (hR := hr.le)
    _ = _ := by
      rw [smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [add_sub_cancel_left, hk]
      ring

private theorem phase_scale_vol {r : ℝ} (hr : 0 < r) (p : Euc d) (S : Set (Euc d)) :
    vol ((fun x => p + r • x) ⁻¹' S) = (r ^ d)⁻¹ * vol S := by
  change (volume ((r • ·) ⁻¹' ((p + ·) ⁻¹' S))).toReal = _
  rw [Measure.addHaar_preimage_smul volume hr.ne', measure_preimage_add,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (by positivity)]
  rfl

/-- The relative volume bound survives pullback, even when `U` is arbitrary. -/
private theorem phase_scale_sparse {r h : ℝ} (hr : 0 < r) (p q : Euc d)
    {U A : Set (Euc d)} (hA : A ⊆ (fun x => p + r • x) ⁻¹' U)
    (hb : vol (U ∩ Metric.ball (p + r • q) h) ≤ (1 / 2) * vol (Metric.ball (p + r • q) h)) :
    vol (A ∩ Metric.ball q (h / r)) ≤ (1 / 2) * vol (Metric.ball q (h / r)) := by
  let T := fun x : Euc d => p + r • x
  let B := Metric.ball (T q) h
  have hB : T ⁻¹' B = Metric.ball q (h / r) := by
    ext x
    simp only [T, B, Set.mem_preimage, Metric.mem_ball, dist_add_left, dist_smul₀,
      Real.norm_of_nonneg hr.le, lt_div_iff₀ hr, mul_comm r]
  have hfin : volume (T ⁻¹' (U ∩ B)) ≠ ⊤ := by
    apply measure_ne_top_of_subset (Set.preimage_mono Set.inter_subset_right)
    rw [hB]
    exact measure_ball_lt_top.ne
  rw [← hB]
  calc
    _ ≤ vol (T ⁻¹' (U ∩ B)) :=
      measureReal_mono (Set.inter_subset_inter hA Set.Subset.rfl) hfin
    _ = (r ^ d)⁻¹ * vol (U ∩ B) := phase_scale_vol hr p _
    _ ≤ (r ^ d)⁻¹ * ((1 / 2) * vol B) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by rw [mul_left_comm, phase_scale_vol hr p B]

private theorem phase_scale_mass {s : ℝ} (hs : 0 < s) (p : Euc d)
    {U : Set (Euc d)} {f : Euc d → ℝ} (hfu : tsupport f ⊆ U) :
    gaussMass (fun x => f (p + Real.sqrt (2 * s) • x)) =
      ∫ x in U, TauCeti.heatKernel s (x - p) * (f x) ^ 2 := by
  refine phase_scale_integral hs p (fun x => (f x) ^ 2) ?_
  intro x hx
  have hx' : x ∉ tsupport f := fun h => hx (hfu h)
  simp [image_eq_zero_of_notMem_tsupport hx']

private theorem phase_scale_energy {s : ℝ} (hs : 0 < s) (p : Euc d)
    {U : Set (Euc d)} {f : Euc d → ℝ} (hf : IsSmoothGaussTest f) (hfu : tsupport f ⊆ U) :
    gaussEnergy (fun x => f (p + Real.sqrt (2 * s) • x)) =
      (2 * s) * ∫ x in U, TauCeti.heatKernel s (x - p) * gradSq f x := by
  have hgrad (x : Euc d) (hx : x ∉ U) : gradSq f x = 0 := by
    have hx' : x ∉ tsupport f := fun h => hx (hfu h)
    simp [gradSq, pd, fderiv_of_notMem_tsupport ℝ hx']
  rw [gaussEnergy, ← phase_scale_integral hs p (gradSq f) hgrad, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [phase_scale_gradSq _ p hf, Real.sq_sqrt (by positivity : 0 ≤ 2 * s), mul_assoc]

/-- Lemma 9.1 for smooth disjoint phases with a heat weight centered at `p`.
The change of variables `x ↦ p + √(2s) • x` gives radius `h / √(2s)` in Gaussian
coordinates and a factor of `2s` in the Dirichlet energies. -/
theorem phase_scale
    {d : ℕ} (hd : 2 ≤ d) {C : ℝ}
    (h91 : ∀ {a : ℝ}, 0 < a → a ≤ 1 →
      ∀ (g1 g2 : Euc d → ℝ),
        IsSmoothGaussTest g1 → IsSmoothGaussTest g2 →
        (∀ x, g1 x * g2 x = 0) →
        0 < gaussMass g1 → 0 < gaussMass g2 →
        (∀ q : Euc d, 0 < q ⟨0, by omega⟩ →
          vol ({x | g1 x > 0 ∨ g2 x > 0} ∩ Metric.ball q a) ≤
            (1 / 2) * vol (Metric.ball q a)) →
        4 - C * Real.sqrt a ≤ gaussRayleigh g1 + gaussRayleigh g2)
    (p : Euc d) (U : Set (Euc d)) {h s : ℝ} (hh : 0 < h) (hs : h ^ 2 ≤ s)
    (h_abs : ∀ y : Euc d, p ⟨0, by omega⟩ < y ⟨0, by omega⟩ →
      vol (U ∩ Metric.ball y h) ≤ (1 / 2) * vol (Metric.ball y h))
    (f g : Euc d → ℝ) (hf : IsSmoothGaussTest f) (hg : IsSmoothGaussTest g)
    (hfu : tsupport f ⊆ U) (hgu : tsupport g ⊆ U) (hdisj : ∀ x, f x * g x = 0)
    (hmf : 0 < ∫ x in U, TauCeti.heatKernel s (x - p) * (f x) ^ 2)
    (hmg : 0 < ∫ x in U, TauCeti.heatKernel s (x - p) * (g x) ^ 2) :
    4 - C * Real.sqrt (h / Real.sqrt (2 * s)) ≤
      (2 * s) * ((∫ x in U, TauCeti.heatKernel s (x - p) * gradSq f x) /
        (∫ x in U, TauCeti.heatKernel s (x - p) * (f x) ^ 2) +
        (∫ x in U, TauCeti.heatKernel s (x - p) * gradSq g x) /
        (∫ x in U, TauCeti.heatKernel s (x - p) * (g x) ^ 2)) := by
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs
  let r := Real.sqrt (2 * s)
  have hr : 0 < r := by unfold r; positivity
  have ha : h / r ≤ 1 := by
    rw [div_le_one hr]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hsparse (q : Euc d) (hq : 0 < q ⟨0, by omega⟩) :
      vol ({x | f (p + r • x) > 0 ∨ g (p + r • x) > 0} ∩ Metric.ball q (h / r)) ≤
        (1 / 2) * vol (Metric.ball q (h / r)) := by
    refine phase_scale_sparse hr p q (U := U) ?_ (h_abs _ ?_)
    · intro x hx
      rcases hx with hfx | hgx
      · exact hfu (subset_tsupport f (ne_of_gt hfx))
      · exact hgu (subset_tsupport g (ne_of_gt hgx))
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact lt_add_of_pos_right _ (mul_pos hr hq)
  have H := h91 (div_pos hh hr) ha _ _ (phase_scale_test hr p hf) (phase_scale_test hr p hg)
    (fun x => hdisj (p + r • x))
    (by rw [phase_scale_mass hs' p hfu]; exact hmf)
    (by rw [phase_scale_mass hs' p hgu]; exact hmg) hsparse
  rw [gaussRayleigh, gaussRayleigh, phase_scale_mass hs' p hfu, phase_scale_mass hs' p hgu,
    phase_scale_energy hs' p hf hfu, phase_scale_energy hs' p hg hgu,
    mul_div_assoc, mul_div_assoc, ← mul_add] at H
  exact H

end PolyaHighDim
