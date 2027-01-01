-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HeatDomain.Reflection
public import HeatDomain.Support
public import HeatDomain.FiniteVolume

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

/-- The image comparison extends to arbitrary open sets on one side of a bisector. -/
theorem kernel_le_image (hd : 1 ≤ d) (ho : IsOpen U) (hx : x ∈ U) (hy : y ∈ U) (ht : 0 < t)
    (hz : z ∉ U) (hside : ∀ w ∈ U, ‖w - y‖ ≤ ‖w - z‖) :
    kernel U t x y ≤ heatKernel t (x - y) - heatKernel t (x - z) := by
  refine le_of_tendsto (tendsto_kernel ho t x y) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (dist x 0),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (dist y 0)] with n hnx hny
  have hn : RegularData (sectionAt U n) :=
    ⟨hd, section_open ho n, section_bounded U n, x, hx, hnx⟩
  rw [← kernel_of_bounded hn.isOpen hn.bounded]
  exact kernel_le_image_bounded hn ⟨hx, hnx⟩ ⟨hy, hny⟩ ht (fun hw => hz hw.1)
    (fun w hw => hside w hw.1)

/-- A bounded open convex set lies on the near side of the bisector determined by
a point and its image in a nearest supporting plane. -/
theorem kernel_diag_le_halfSpace (hd : 1 ≤ d) (ho : IsOpen U) (hb : IsBounded U)
    (hc : Convex ℝ U) (ht : 0 < t) (hx : x ∈ U) :
    kernel U t x x ≤ (4 * Real.pi * t) ^ (-((d : ℝ) / 2)) *
      (1 - Real.exp (-(Metric.infDist x (frontier U) ^ 2) / t)) := by
  obtain ⟨y, hy, hs, hlen⟩ := exists_reflected_point hd hb ho hc hx
  refine (kernel_le_image hd ho hx hx ht hy hs).trans ?_
  simp only [heatKernel_apply, Space, finrank_euclideanSpace_fin, sub_self, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, neg_div]
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.exp_le_exp.mpr ?_) _) (by positivity)
  have he := pow_le_pow_left₀ (norm_nonneg _) hlen 2
  field_simp
  nlinarith

end HeatDomain
