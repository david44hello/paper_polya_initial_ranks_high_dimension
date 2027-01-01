-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.SharedEvolution
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public noncomputable section

open MeasureTheory TauCeti HeatDomain HeatDomain.LowModes
open scoped InnerProductSpace RealInnerProductSpace

namespace PolyaHighDim

private theorem phaseKernel_memLp {d : ℕ} {U : Set (Euc d)} (hU : RegularData U)
    (p : Euc d) {t : ℝ} (ht : 0 < t) :
    MemLp (fun y => heatKernel t (y - p)) 2 (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by simpa using hU.bounded.measure_lt_top (μ := volume)⟩
  have hc : Continuous (fun y : Euc d => heatKernel t (y - p)) :=
    (contDiff_heatKernel (E := Euc d) (k := 0) t).continuous.comp
      (continuous_id.sub continuous_const)
  refine MemLp.of_bound hc.aestronglyMeasurable ((4 * Real.pi * t) ^ (-(d : ℝ) / 2)) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_pos (heatKernel_pos ht _)]
  simpa only [Euc, finrank_euclideanSpace_fin] using heatKernel_le ht (y - p)

/-- Vanishing of the Gaussian average after backward evolution costs at most
one dimension in the low spectral subspace. -/
theorem phase_subspace {d : ℕ} {U : Set (Euc d)} {F : HeatDomain.SpectralFlow volume U}
    {S : Finset ℕ} (hF : SharedEvolution U F S) (p : Euc d) {h : ℝ} (hh : 0 < h) :
    ∃ V : Submodule ℝ (HeatDomain.L2On volume U),
      V ≤ HeatDomain.LowModes.modeSpan F.basis S ∧
      dirichletCount U 1 - 1 ≤ Module.finrank ℝ V ∧
      ∀ f ∈ V, (∫ y in U, TauCeti.heatKernel (3 * h ^ 2 / 2) (y - p) *
        HeatDomain.LowModes.evol F.basis (dirichletEig0 U) S (h ^ 2) f y) = 0 := by
  let W := modeSpan F.basis S
  have : FiniteDimensional ℝ W := hF.finite
  have hg := phaseKernel_memLp hF.regular p (t := 3 * h ^ 2 / 2) (by positivity)
  let A : L2On volume U →ₗ[ℝ] L2On volume U :=
    ∑ k ∈ S, Real.exp (h ^ 2 * dirichletEig0 U k) •
      (innerₗ _ (F.basis k)).smulRight (F.basis k)
  have hA (f : L2On volume U) : A f = evol F.basis (dirichletEig0 U) S (h ^ 2) f := by
    simp only [A, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      innerₗ_apply_apply, evol, diag]
  let L : W →ₗ[ℝ] ℝ := ((innerₗ _ (hg.toLp _)).comp A).comp W.subtype
  refine ⟨(LinearMap.ker L).map W.subtype, ?_, ?_, ?_⟩
  · rintro _ ⟨f, _, rfl⟩
    exact f.property
  · have hr : Module.finrank ℝ (LinearMap.range L) ≤ 1 := by
      simpa using (LinearMap.range L).finrank_le
    rw [Submodule.finrank_map_subtype_eq, ← hF.finrank]
    change Module.finrank ℝ W - 1 ≤ _
    rw [← L.finrank_range_add_finrank_ker]
    omega
  · rintro _ ⟨f, hf, rfl⟩
    have hz : ⟪hg.toLp _, A (W.subtype f)⟫_ℝ = 0 := LinearMap.mem_ker.mp hf
    rw [hA, L2.inner_def] at hz
    refine Eq.trans (integral_congr_ae ?_) hz
    filter_upwards [hg.coeFn_toLp] with y hy
    rw [RCLike.inner_apply, conj_trivial, hy, mul_comm]

end PolyaHighDim
