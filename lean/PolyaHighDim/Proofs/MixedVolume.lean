-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.CoreSpectral
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Topology

/-! Minkowski's first inequality in its surface area measure formulation.
The measure is viewed on Euclidean space, supported on the unit sphere.
For an open convex body its outer parallel derivative agrees with that
of its closure since the boundaries have zero volume. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff Pointwise ENNReal InnerProductSpace
open Classical
namespace PolyaHighDim.ConvexBody
variable {d p : ℕ} {L : ℝ}

def supportAt (A : Set (Euc d)) (ν : Euc d) :=
  sSup ((fun x => inner ℝ ν x) '' A)

structure FirstVariation (U : Set (Euc d)) (μ : Measure (Euc d)) : Prop where
  finite : IsFiniteMeasure μ
  unit : ∀ᵐ ν ∂μ, ‖ν‖ = 1
  total : μ.real univ = surfaceArea U
  mass : (∫ ν, supportAt (closure U) ν ∂μ) = d * vol U
  first : ∀ A : Set (Euc d), IsCompact A → Convex ℝ A → A.Nonempty →
    Integrable (supportAt A) μ ∧
      vol A ^ ((1:ℝ) / d) * (d * vol U) ≤
        vol U ^ ((1:ℝ) / d) * ∫ ν, supportAt A ν ∂μ

/-- Classical Minkowski first inequality, integral representation and
the first variation in the direction of the unit ball. See Schneider
and Weil, Stochastic and Integral Geometry, Section 14.3, (14.20)–(14.23)
and (14.30). The comparison includes lower-dimensional bodies. -/
def MinkowskiFirst : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsBoundedPosOpen U → Convex ℝ U →
    ∃ μ : Measure (Euc d), FirstVariation U μ

variable {U : Set (Euc d)} {μ : Measure (Euc d)}

theorem FirstVariation.support_integrable (h : FirstVariation U μ)
    (hU : IsBoundedPosOpen U) (hc : Convex ℝ U) :
    Integrable (supportAt (closure U)) μ :=
  (h.first _ hU.2.1.isCompact_closure hc.closure
    (nonempty_of_measure_ne_zero hU.2.2.ne').closure).1

theorem le_support {K : Set (Euc d)} (hK : IsCompact K) (ν : Euc d) {x : Euc d}
    (hx : x ∈ K) : inner ℝ ν x ≤ supportAt K ν :=
  le_csSup (hK.image (by fun_prop : Continuous (fun x => inner ℝ ν x))).bddAbove
    ⟨x,hx,rfl⟩

theorem FirstVariation.compare (h : FirstVariation U μ)
    {A : Set (Euc d)} (ha : Bornology.IsBounded A) (hne : A.Nonempty)
    {f : Euc d → ℝ} (hf : Integrable f μ)
    (hbound : ∀ᵐ ν ∂μ, ∀ x ∈ A, inner ℝ ν x ≤ f ν) :
    vol A ^ ((1:ℝ) / d) * (d * vol U) ≤ vol U ^ ((1:ℝ) / d) * ∫ ν, f ν ∂μ := by
  let K := closure (convexHull ℝ A)
  have hsub : A ⊆ K := (subset_convexHull ℝ A).trans subset_closure
  obtain ⟨R,hR⟩ := ha.subset_ball (0 : Euc d)
  have hK : Bornology.IsBounded (convexHull ℝ A) :=
    Metric.isBounded_ball.subset (convexHull_min hR (convex_ball _ _))
  have hk : IsCompact K := hK.isCompact_closure
  have hn := hne.mono hsub
  obtain ⟨hi, hcmp⟩ := h.first K hk (convex_convexHull ℝ A).closure hn
  have hm : vol A ≤ vol K := measureReal_mono hsub hk.measure_lt_top.ne
  have hu : 0 ≤ vol U := ENNReal.toReal_nonneg
  have hv : 0 ≤ vol A := ENNReal.toReal_nonneg
  refine le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hv hm (by positivity))
    (by positivity : 0 ≤ d * vol U)) (hcmp.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hu _)
  refine integral_mono_ae hi hf ?_
  filter_upwards [hbound] with ν hν
  let H := {x : Euc d | inner ℝ ν x ≤ f ν}
  have hcl : IsClosed H := isClosed_le (by fun_prop) continuous_const
  have hcv : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change inner ℝ ν x ≤ _ at hx
    change inner ℝ ν y ≤ _ at hy
    change inner ℝ ν (a • x + b • y) ≤ _
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
      congrArg (fun t => t * f ν) hab]
  have hkH : K ⊆ H := closure_minimal (convexHull_min (fun x hx => hν x hx) hcv) hcl
  exact csSup_le (hn.image _) (by rintro _ ⟨x,hx,rfl⟩; exact hkH hx)

end PolyaHighDim.ConvexBody
