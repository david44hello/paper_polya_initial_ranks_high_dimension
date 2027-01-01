-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HeatDomain.Smoothing
public import HeatDomain.Positive
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

theorem Flow.apply_norm_le (F : Flow volume U) (t : ℝ) (f : L2On volume U) :
    ‖F.heat t f‖ ≤ ‖f‖ :=
  (F.heat t).le_of_opNorm_le (F.norm_le t) f |>.trans_eq (one_mul _)

theorem Flow.diff_le (F : Flow volume U) (hs : 0 ≤ s) (hst : s ≤ t)
    (f : L2On volume U) :
    dist (F.heat t f) (F.heat s f) ≤ dist (F.heat (t-s) f) f := by
  have he := F.compose hs (sub_nonneg.mpr hst) f
  rw [add_sub_cancel] at he
  rw [dist_eq_norm, dist_eq_norm, he, ← map_sub]
  exact F.apply_norm_le _ _

theorem Flow.strong_continuity (F : Flow volume U) (f : L2On volume U) :
    ContinuousOn (fun t => F.heat t f) (Set.Ici 0) := by
  intro t ht
  refine Metric.continuousWithinAt_iff.mpr ?_
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousWithinAt_iff.mp
    (show ContinuousWithinAt (fun s => F.heat s f) (Set.Ici 0) 0 from by
      simpa only [ContinuousWithinAt, F.initial, ContinuousLinearMap.id_apply] using F.at_zero f)
    ε hε
  refine ⟨δ,hδ,?_⟩
  intro s hs hst
  simp only [F.initial, ContinuousLinearMap.id_apply] at hd
  rcases le_total t s with h|h
  · refine lt_of_le_of_lt (F.diff_le ht h f) (hd (sub_nonneg.mpr h) ?_)
    rwa [dist_zero_right, ← dist_eq_norm]
  rw [dist_comm]
  refine lt_of_le_of_lt (F.diff_le hs h f) (hd (sub_nonneg.mpr h) ?_)
  rwa [dist_zero_right, ← dist_eq_norm, dist_comm]

theorem Flow.laplace_integrable (F : Flow volume U) (hs : 0 < s) (f : L2On volume U) :
    IntegrableOn (fun t => Real.exp (-s*t) • F.heat t f) (Set.Ioi (0:ℝ)) := by
  have hi := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).mul_const ‖f‖
  have hc : ContinuousOn (fun t : ℝ => Real.exp (-s*t) • F.heat t f) (Set.Ioi 0) :=
    (show Continuous (fun t : ℝ => Real.exp (-s*t)) by fun_prop).continuousOn.smul
      ((F.strong_continuity f).mono Set.Ioi_subset_Ici_self)
  refine hi.mono' (hc.aestronglyMeasurable measurableSet_Ioi) (Eventually.of_forall fun t => ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (F.apply_norm_le t f) (Real.exp_pos _).le

theorem Flow.laplace_strong (F : Flow volume U) (hs : 0 < s) (f : L2On volume U) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s*t) • F.heat t f) = F.resolvent s hs f := by
  apply ext_inner_left ℝ
  intro g
  have he := (innerSL ℝ g).integral_comp_comm (F.laplace_integrable hs f)
  simp only [innerSL_apply_apply, real_inner_smul_right] at he
  rw [← he, real_inner_comm (F.resolvent s hs f) g, ← F.laplace s hs f g]
  exact integral_congr_ae (Eventually.of_forall fun t => by dsimp only; rw [real_inner_comm _ g])

/-- Spectral characterization of the inverse of H minus E for every E below the first
Dirichlet eigenvalue. The inverse preserves almost-everywhere nonnegativity. -/
theorem SpectralFlow.positive_below (F : SpectralFlow volume U) (h : RegularData U)
    {E : ℝ} (hE : E < eigenvalue U 0) :
    ∃ K : L2On volume U →L[ℝ] L2On volume U,
      (∀ f : L2On volume U, 0 ≤ᵐ[volume.restrict U] (f : Space d → ℝ) →
        0 ≤ᵐ[volume.restrict U] (K f : Space d → ℝ)) ∧
      ∀ k, K (F.basis k) = (eigenvalue U k - E)⁻¹ • F.basis k := by
  let a := |E| + 1
  have ha : 0 < a := by unfold a; positivity
  have hEa : 0 ≤ E + a := by unfold a; linarith [neg_le_abs E]
  obtain ⟨K, _, hpos, hK⟩ :=
    exists_positive_resolvent_below (F.resolvent a ha) (F.resolvent_positive a ha) F.basis
      (eigenvalue U) (bounded_identification h).2.1 (bounded_identification h).2.2.1
      ha (F.resolvent_modes a ha) hE hEa
  exact ⟨K, hpos, hK⟩

end HeatDomain
