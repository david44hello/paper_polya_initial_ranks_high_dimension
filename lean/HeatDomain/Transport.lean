-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeatDomain.Content
public import HeatDomain.SobolevTests
import PaperLib.Geometry.Riemannian.HeatKernel.DomainRellich
import TauCeti.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public noncomputable section

open Bundle Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal

namespace HeatDomain

variable {d : ℕ} {U : Set (Space d)}

theorem transfer_L2 {X : Type*} [MeasurableSpace X] {μ ν : Measure X} (he : μ = ν) :
    ∃ T : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 ν, ∀ f x, T f x = f x := by
  subst ν
  exact ⟨LinearIsometryEquiv.refl ℝ _, fun _ _ => rfl⟩

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- Transport the completed Dirichlet equation to the zero-boundary
Sobolev space, preserving the underlying L² function. -/
theorem exists_W1p0_of_weak_equation
    (h : RegularData U)
    (w : DomainH10 (𝓡 d) h.opens)
    (F : HilbertOn U)
    (he : ∀ v, DomainH10.dirichletForm w v =
      ⟪F, DomainH10.toLpRestrict (𝓡 d) h.opens v⟫_ℝ) :
    ∃ v : W1p0 volume h.opens 2,
      (W1p.value (v : W1p volume h.opens 2) =ᵐ[volume.restrict U]
        DomainH10.toLpRestrict (𝓡 d) h.opens w) ∧
      ∀ z : W1p0 volume h.opens 2,
        ⟪W1p.gradient (v : W1p volume h.opens 2),
          W1p.gradient (z : W1p volume h.opens 2)⟫_ℝ =
          ∫ x in U, F x * W1p.value (z : W1p volume h.opens 2) x := by
  -- The two graph norms agree on the common smooth core.
  have hn₀ (u : testFunctions U) :
      ‖embedTestsW h.isOpen 2 u‖ = ‖embedTests h u‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_embedTestsW_sq, mass_embed h, energy_embed h,
      ← real_inner_self_eq_norm_sq, DomainH10.inner_toLpRestrict,
      DomainH10.dirichletForm_apply, add_comm, sub_add_cancel,
      real_inner_self_eq_norm_sq]

  -- Extend the smooth identification to the Hilbert completion.
  let f : DomainSmoothCompact (𝓡 d) h.opens →ₗ[ℝ]
      W1p0 volume h.opens 2 :=
    (embedTestsW h.isOpen 2).comp (testsEquiv h).symm.toLinearMap
  have hf (u : testFunctions U) :
      f (testsEquiv h u) = embedTestsW h.isOpen 2 u := by
    change embedTestsW h.isOpen 2 ((testsEquiv h).symm (testsEquiv h u)) = _
    rw [LinearEquiv.symm_apply_apply]
  have hb (φ : DomainSmoothCompact (𝓡 d) h.opens) :
      ‖f φ‖ ≤ 1 * ‖DomainH10.ofSmoothCompact φ‖ := by
    obtain ⟨u, rfl⟩ := (testsEquiv h).surjective φ
    rw [hf, one_mul]
    exact (hn₀ u).le
  obtain ⟨T, hT⟩ := DomainH10.exists_fromCompletion f hb
  have ht (u : testFunctions U) :
      T (embedTests h u) = embedTestsW h.isOpen 2 u :=
    (hT (testsEquiv h u)).trans (hf u)

  -- Norm preservation extends by continuity.
  have hn (x : DomainH10 (𝓡 d) h.opens) : ‖T x‖ = ‖x‖ := by
    refine (embedTests_dense h).induction_on x ?_ fun u => ?_
    · exact isClosed_eq T.continuous.norm continuous_norm
    · rw [ht]
      exact hn₀ u
  let i : DomainH10 (𝓡 d) h.opens →ₗᵢ[ℝ] W1p0 volume h.opens 2 :=
    ⟨T.toLinearMap, hn⟩
  have hi (u : testFunctions U) :
      i (embedTests h u) = embedTestsW h.isOpen 2 u :=
    ht u
  have hd : DenseRange i := by
    refine (embedTestsW_dense h.isOpen 2).mono ?_
    rintro _ ⟨u, rfl⟩
    exact ⟨embedTests h u, hi u⟩

  -- Identify the two restricted measures without changing representatives.
  let J : DomainH10 (𝓡 d) h.opens →L[ℝ] HilbertOn U :=
    DomainH10.toLpRestrict (𝓡 d) h.opens
  have hμ : baseMeasure U = volume.restrict (h.opens : Set (Space d)) := by
    change baseMeasure U = volume.restrict U
    rw [baseMeasure, flat_volume]
  obtain ⟨C,hc⟩ := transfer_L2 hμ

  -- The value maps agree as L²-valued continuous linear maps.
  have hv (x : DomainH10 (𝓡 d) h.opens) :
      W1p.value (i x : W1p volume h.opens 2) = C (J x) := by
    refine (W1p0.valueL_apply (i x)).symm.trans ?_
    refine (embedTests_dense h).induction_on x ?_ fun u => ?_
    · exact isClosed_eq
        ((W1p0.valueL (mu := volume) (Omega := h.opens) (p := 2)).continuous.comp
          i.continuous)
        (C.continuous.comp J.continuous)
    · erw [hi, W1p0.valueL_apply]
      apply Lp.ext
      have hj : (J (embedTests h u) : Space d → ℝ) =ᵐ[baseMeasure U] u.val := by
        have hu : (testsEquiv h u : Space d → ℝ) = u.val :=
          asSmooth_coe h u
        rw [← hu]
        exact DomainH10.toLpRestrict_ofSmoothCompact_ae_eq (testsEquiv h u)
      filter_upwards [value_embedTestsW_ae h.isOpen 2 u,
        hj.filter_mono (ae_mono hμ.ge)] with t ht₁ ht₂
      exact ht₁.trans (ht₂.symm.trans (hc (J (embedTests h u)) t).symm)

  refine ⟨i w, ?_, ?_⟩
  · refine Eventually.of_forall fun x => ?_
    rw [hv w]
    exact hc (J w) x

  -- Completeness and density give a preimage of every Sobolev test.
  intro z
  obtain ⟨y, rfl⟩ := i.surjective_of_denseRange hd z

  -- Subtract the L² pairing from the polarized graph pairing.
  have hm : ⟪J w, J y⟫_ℝ =
      ⟪DomainH10.toLp w, DomainH10.toLp y⟫_ℝ :=
    DomainH10.inner_toLpRestrict w y
  have hinner :
      ⟪(i w : W1p volume h.opens 2), (i y : W1p volume h.opens 2)⟫_ℝ =
        ⟪w, y⟫_ℝ :=
    i.inner_map_map w y
  rw [W1p.inner_eq_inner_value_add_inner_gradient,
    hv w, hv y, C.inner_map_map, hm] at hinner
  calc
    _ = DomainH10.dirichletForm w y := by
      rw [DomainH10.dirichletForm_apply, ← hinner, add_sub_cancel_left]
    _ = ⟪F, J y⟫_ℝ := he y
    _ = ⟪C F, W1p.value (i y : W1p volume h.opens 2)⟫_ℝ := by
      rw [hv y, C.inner_map_map]
    _ = _ := by
      erw [L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [RCLike.inner_apply, conj_trivial, hc, mul_comm]

end HeatDomain
