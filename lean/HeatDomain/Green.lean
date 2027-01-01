-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeatDomain.Flat
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Set
open TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Distributions Gradient InnerProductSpace

namespace HeatDomain

variable {d : ℕ} {Ω : Opens (Space d)} {ψ : Space d → ℝ}

/-- Green's identity against a smooth compact test. -/
private theorem green_test
    (hΩ : IsBounded (Ω : Set (Space d)))
    (hψ : ContDiff ℝ 2 ψ) (q : 𝓓(Ω, ℝ)) :
    (∫ x in (Ω : Set (Space d)),
      ⟪∇ (q : Space d → ℝ) x, ∇ ψ x⟫_ℝ) =
      -(∫ x in (Ω : Set (Space d)), q x * Δ ψ x) := by
  let S := (Ω : Set (Space d))
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hD : ContDiff ℝ 1 (fderiv ℝ ψ) :=
    hψ.fderiv_right (m := 1) (by norm_num)

  -- Represent each directional derivative of ψ in H¹(Ω).
  choose u hu hgu using fun i : Fin d =>
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Ω) (p := 2) isOpen_univ
      (hD.clm_apply contDiff_const :
        ContDiff ℝ 1 (fun x => fderiv ℝ ψ x (b i))).contDiffOn
      hΩ.isCompact_closure subset_closure (subset_univ _)

  obtain ⟨K, hK⟩ :=
    q.contDiff.lipschitzWith_of_hasCompactSupport
      q.hasCompactSupport (by simp)

  let A (i : Fin d) (x : Space d) :=
    lineDeriv ℝ (q : Space d → ℝ) x (b i) * W1p.value (u i) x
  let B (i : Fin d) (x : Space d) :=
    q x * ⟪W1p.gradient (u i) x, b i⟫_ℝ

  have hA (i : Fin d) : Integrable (A i) (volume.restrict S) :=
    W1p.integrable_lineDeriv_mul_value
      (u i) hK q.hasCompactSupport (b i)
  have hB (i : Fin d) : Integrable (B i) (volume.restrict S) :=
    W1p.integrable_mul_inner_gradient
      (u i) q.continuous q.hasCompactSupport (b i)
  have hparts (i : Fin d) :
      (∫ x in S, A i x) = -(∫ x in S, B i x) :=
    W1p.setIntegral_lineDeriv_mul_value_eq_neg
      (by norm_num) (u i) hK q.hasCompactSupport
      q.tsupport_subset (b i)

  calc
    _ = ∫ x in S, ∑ i, A i x := by
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.2 hu] with x hx
      rw [← b.sum_inner_mul_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [A, hx i, q.lineDeriv_eq_fderiv le_top,
        inner_gradient_left]
      rw [real_inner_comm, inner_gradient_left]
    _ = ∑ i, ∫ x in S, A i x :=
      integral_finsetSum _ fun i _ => hA i
    _ = ∑ i, -(∫ x in S, B i x) :=
      Finset.sum_congr rfl fun i _ => hparts i
    _ = -(∫ x in S, ∑ i, B i x) := by
      rw [integral_finsetSum _ fun i _ => hB i,
        Finset.sum_neg_distrib]
    _ = _ := by
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.2 hgu] with x hx
      rw [laplacian_eq_sum_fderiv_fderiv_apply b
        (hD.differentiable one_ne_zero x), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [B, hx i, inner_gradient_left]

section

attribute [local instance] instSeminormedAddCommGroupW1p
  instNormedSpaceW1p

/-- Continuity of the diagonal lower-order Sobolev energy form. -/
private theorem continuous_lower_diag
    (hΩ : IsBounded (Ω : Set (Space d)))
    {b : Space d → Space d} {c : Space d → ℝ}
    (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun u : W1p volume Ω 2 =>
      energyFormH1 (fun _ => 0) b c u u) := by
  have hcoeff := memLp_energyIntegrand_of_continuousOn
    (ι := Fin d) (mu := volume) (Omega := Ω)
    (a := fun _ => 0) (b := b) (c := c)
    hΩ.isCompact_closure continuousOn_const
    hb.continuousOn hc.continuousOn
  have hcont : Continuous (fun u : W1p volume Ω 2 =>
      energyFormH1L hcoeff u u) :=
    (energyFormH1L hcoeff).continuous.clm_apply continuous_id
  exact hcont.congr fun u => energyFormH1L_apply hcoeff u u

end

/-- Integration by parts against the square of an arbitrary
zero-boundary Sobolev function on a bounded open set. -/
theorem setIntegral_laplacian_mul_value_sq
    (hΩ : IsBounded (Ω : Set (Space d)))
    (hψ : ContDiff ℝ ∞ ψ)
    (v : W1p0 volume Ω 2) :
    (∫ x in (Ω : Set (Space d)),
      Δ ψ x * (W1p.value (v : W1p volume Ω 2) x) ^ 2) =
      -2 * ∫ x in (Ω : Set (Space d)),
        W1p.value (v : W1p volume Ω 2) x *
          ⟪∇ ψ x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ := by
  let S := (Ω : Set (Space d))
  have hψ₂ : ContDiff ℝ 2 ψ := hψ.of_le (by simp)

  let M (u : W1p volume Ω 2) : ℝ :=
    ∫ x in S, Δ ψ x * (jetField u x).1 ^ 2
  let D (u : W1p volume Ω 2) : ℝ :=
    ∫ x in S, (jetField u x).1 *
      ⟪∇ ψ x, (jetField u x).2⟫_ℝ

  -- Pure mass coefficient c = Δψ.
  have hM : Continuous M := by
    refine (continuous_lower_diag hΩ (b := fun _ => 0)
      continuous_const hψ₂.continuous_laplacian).congr ?_
    intro u
    simp [M, S, energyFormH1_def, sq, mul_assoc]

  -- Pure drift coefficient b = ∇ψ.
  have hD : Continuous D := by
    refine (continuous_lower_diag hΩ (c := fun _ => 0)
      (hψ.continuous_gradient (by simp)) continuous_const).congr ?_
    intro u
    unfold D
    rw [energyFormH1_def]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp
    exact mul_comm _ _

  have hclosed : IsClosed {u : W1p volume Ω 2 |
      M u = -2 * D u} :=
    isClosed_eq hM (hD.const_mul (-2))

  have h : M v.val = -2 * D v.val := by
    refine w1p0Submodule_subset_of_isClosed hclosed
      (fun φ => ?_) v.property
    let u := W1p.ofTestFunctionₗ volume Ω 2 φ
    change M u = -2 * D u

    have hj : ∀ᵐ x ∂volume.restrict S,
        jetField u x = (φ x, ∇ (φ : Space d → ℝ) x) :=
      jetField_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ

    -- The square is an admissible compact test, with its gradient.
    obtain ⟨q, hq, hgq⟩ := exists_testFunction_mul
      (Ω := Ω) (U := Ω) (n := ⊤)
      (ζ := (φ : Space d → ℝ)) le_top
      φ.contDiff.contDiffOn φ
      (fun _ hx => φ.tsupport_subset hx.2)

    have hmass : M u = ∫ x in S, q x * Δ ψ x := by
      unfold M
      refine integral_congr_ae ?_
      filter_upwards [hj] with x hx
      rw [hx, congrFun hq x, sq, mul_comm]

    have hdrift :
        (∫ x in S, ⟪∇ (q : Space d → ℝ) x, ∇ ψ x⟫_ℝ) =
          2 * D u := by
      unfold D
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hj] with x hx
      rw [hx, real_inner_comm, hgq x, inner_add_right,
        real_inner_smul_right, two_mul]

    rw [hmass, neg_mul, ← hdrift]
    exact (neg_eq_iff_eq_neg.mpr (green_test hΩ hψ₂ q)).symm

  simpa only [M, D, S, jetField_apply] using h

end HeatDomain
