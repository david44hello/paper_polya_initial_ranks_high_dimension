-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HeatDomain.Operators
public import HeatDomain.Product

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

theorem kernel_memLp (h : RegularData U) (hx : x ∈ U) (ht : 0 < t) :
    MemLp (kernel U t x) 2 (volume.restrict U) := by
  have he := memLp_domainHeatKernel_right (𝓡 d) h.rank h.opens h.nonempty h.compact
    (x := x) hx ht
  rw [flat_volume] at he
  rw [funext (kernel_eq_domain h t x)]
  exact he

theorem row_inner (h : RegularData U) (hx : x ∈ U) (ht : 0 < t)
    (f : L2On volume U) :
    ⟪(kernel_memLp h hx ht).toLp _, f⟫_ℝ = ∫ y in U, kernel U t x y * f y := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(kernel_memLp h hx ht).coeFn_toLp] with y hy
  rw [RCLike.inner_apply, conj_trivial, hy, mul_comm]

theorem row_norm_sq (h : RegularData U) (hx : x ∈ U) (ht : 0 < t) :
    ‖(kernel_memLp h hx ht).toLp _‖ ^ 2 = kernel U (2 * t) x x := by
  rw [← real_inner_self_eq_norm_sq, row_inner h hx ht, two_mul, kernel_compose h.isOpen ht ht]
  refine integral_congr_ae ?_
  filter_upwards [(kernel_memLp h hx ht).coeFn_toLp] with y hy
  rw [hy, kernel_symm U t y x]

theorem pointwise_smoothing (h : RegularData U) (hx : x ∈ U) (ht : 0 < t)
    (f : L2On volume U) :
    |∫ y in U, kernel U t x y * f y| ≤
      Real.sqrt ((4 * Real.pi * (2*t)) ^ (-(d : ℝ) / 2)) * ‖f‖ := by
  rw [← row_inner h hx ht]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg f))
  exact Real.le_sqrt_of_sq_le ((row_norm_sq h hx ht).trans_le
    (kernel_le_peak U (mul_pos two_pos ht) x x))

theorem Flow.smoothing (F : Flow volume U) (h : RegularData U) (ht : 0 < t)
    (f : L2On volume U) :
    ∀ᵐ x ∂volume.restrict U,
      |F.heat t f x| ≤ Real.sqrt ((4 * Real.pi * (2*t)) ^ (-(d:ℝ) / 2)) * ‖f‖ := by
  filter_upwards [F.represents ht f, ae_restrict_mem h.isOpen.measurableSet] with x he hx
  rw [he]
  exact pointwise_smoothing h hx ht f

end HeatDomain
