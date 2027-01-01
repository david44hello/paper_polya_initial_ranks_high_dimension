-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HeatDomain.SmoothModes

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

namespace Modes
variable {h : RegularData U} (M : Modes h) (S : Finset ℕ)

theorem linear_combination_ae (a : ℕ → ℝ) :
    ((∑ i ∈ S, a i • M.b i : HilbertOn U) : Space d → ℝ) =ᵐ[baseMeasure U]
      fun x => ∑ i ∈ S, a i * M.φ i x := by
  refine (Lp.coeFn_finsetSum S (fun i => a i • M.b i)).trans ?_
  have he : ∀ᵐ x ∂baseMeasure U, ∀ i, (a i • M.b i : HilbertOn U) x = a i * M.φ i x :=
    ae_all_iff.mpr fun i => by
      filter_upwards [Lp.coeFn_smul (a i) (M.b i), M.represents i] with x hx hx'
      rw [hx, Pi.smul_apply, smul_eq_mul, hx']
  filter_upwards [he] with x hx
  simp only [Finset.sum_apply, hx]

theorem field_weak (c : ℕ → ℝ) (s : ℝ) :
    ∃ w : DomainH10 (𝓡 d) h.opens, ∃ f : HilbertOn U,
      ((DomainH10.toLpRestrict (𝓡 d) h.opens w : Space d → ℝ) =ᵐ[baseMeasure U] M.field S c s) ∧
      ((f : Space d → ℝ) =ᵐ[baseMeasure U] M.velocity S c s) ∧
      ∀ v, DomainH10.dirichletForm w v =
        ⟪f, DomainH10.toLpRestrict (𝓡 d) h.opens v⟫_ℝ := by
  let a := coeff (U := U) c s
  let b := fun i => eigenvalue U i * a i
  refine ⟨∑ i ∈ S, a i • M.u i, ∑ i ∈ S, b i • M.b i, ?_, M.linear_combination_ae S b, ?_⟩
  · have he : DomainH10.toLpRestrict (𝓡 d) h.opens (∑ i ∈ S, a i • M.u i) =
        ∑ i ∈ S, a i • M.b i := by
      simp only [map_sum, map_smul, M.values]
      rfl
    erw [he]
    exact M.linear_combination_ae S a
  intro v
  erw [energy_symm h, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [map_smul, smul_eq_mul, energy_symm h, M.weak, real_inner_smul_left]
  unfold b
  ring

end Modes
end HeatDomain
