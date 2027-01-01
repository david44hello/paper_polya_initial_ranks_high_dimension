-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import HeatDomain.SobolevTests
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# Smooth approximation of a finite-dimensional negative subspace

Strict negativity on the unit sphere persists under small simultaneous changes
of the basis images. Density then lets us choose all these images from smooth
tests, and homogeneity extends negativity to every nonzero vector.
-/

@[expose] public noncomputable section

open MeasureTheory TauCeti
open scoped Topology

namespace PolyaHighDim

variable {d : ℕ} {U : Set (Euc d)}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem lift_neg_of_dense {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] (j : F →ₗ[ℝ] E) (hj : DenseRange j)
    (Q : E → ℝ) (hQ : Continuous Q) (hhom : ∀ r : ℝ, ∀ v, Q (r • v) = r ^ 2 * Q v)
    (L : V →ₗ[ℝ] E) (hL : ∀ x : V, x ≠ 0 → Q (L x) < 0) :
    ∃ B : V →ₗ[ℝ] F, ∀ x : V, x ≠ 0 → Q (j (B x)) < 0 := by
  let ι := Fin (Module.finrank ℝ V)
  let b : Module.Basis ι ℝ V := Module.finBasis ℝ V
  have hc : Continuous (fun p : (ι → E) × V => b.constr ℝ p.1 p.2) := by
    simp only [Module.Basis.constr_apply_fintype]
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((continuous_apply i).comp ((continuous_equivFun_basis b).comp continuous_snd)).smul
      ((continuous_apply i).comp continuous_fst)
  have hgood : {a : ι → E | ∀ x ∈ Metric.sphere (0 : V) 1, Q (b.constr ℝ a x) < 0} ∈
      𝓝 (fun i => L (b i)) := by
    refine (isCompact_sphere (0 : V) 1).eventually_forall_of_forall_eventually
      (P := fun a x => Q (b.constr ℝ a x) < 0) ?_
    intro x hx
    refine (hQ.comp hc).continuousAt.eventually_lt continuousAt_const ?_
    change Q (b.constr ℝ (fun i => L (b i)) x) < 0
    rw [b.constr_self]
    exact hL x (Metric.ne_of_mem_sphere hx one_ne_zero)
  have hd : DenseRange (fun a : ι → F => fun i => j (a i)) :=
    DenseRange.piMap (f := fun _ : ι => (j : F → E)) (fun _ => hj)
  obtain ⟨a, ha⟩ := hd.mem_nhds hgood
  have heq : b.constr ℝ (fun i => j (a i)) = j.comp (b.constr ℝ a) := by
    apply b.ext
    intro i
    rw [Module.Basis.constr_basis, LinearMap.comp_apply, Module.Basis.constr_basis]
  refine ⟨b.constr ℝ a, fun x hx => ?_⟩
  have hs : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : V) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hx)
  have hn := ha (‖x‖⁻¹ • x) hs
  rw [heq, map_smul, hhom, LinearMap.comp_apply] at hn
  exact neg_of_mul_neg_right hn (sq_nonneg _)

variable (H : HeatDomain.RegularData U)
local notation "H₀" => W1p0 volume H.opens 2

/-- A finite-dimensional family in the zero-boundary Sobolev space on which
`Q` is strictly negative off zero can be replaced by a linear family of smooth
compactly supported tests with the same strict negativity. -/
theorem cut_approx (Q : H₀ → ℝ) (hQ : Continuous Q)
    (hhom : ∀ r : ℝ, ∀ v, Q (r • v) = r ^ 2 * Q v)
    (L : V →ₗ[ℝ] H₀) (hL : ∀ x : V, x ≠ 0 → Q (L x) < 0) :
    ∃ A : V →ₗ[ℝ] (Euc d → ℝ), ∀ x, A x ∈ testFunctions U ∧
      ∃ u : H₀, (W1p.value u.val =ᵐ[volume.restrict U] A x) ∧ (x ≠ 0 → Q u < 0) := by
  obtain ⟨B, hB⟩ := lift_neg_of_dense (HeatDomain.embedTestsW H.isOpen 2)
    (HeatDomain.embedTestsW_dense H.isOpen 2) Q hQ hhom L hL
  exact ⟨(HeatDomain.testFunctions U).subtype.comp B, fun x =>
    ⟨(B x).property, HeatDomain.embedTestsW H.isOpen 2 (B x),
      HeatDomain.value_embedTestsW_ae H.isOpen 2 (B x), hB x⟩⟩

end PolyaHighDim
