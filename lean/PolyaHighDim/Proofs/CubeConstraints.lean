-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.CubeDefs
public import PolyaHighDim.Proofs.CubeCoeff
public import PolyaHighDim.Proofs.CubeConstraint
public import PolyaHighDim.Proofs.CubeSections
public import PolyaHighDim.Proofs.CubeFinite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public noncomputable section

namespace PolyaHighDim.Cubes
variable {d p : ℕ} {L : ℝ}

/-- A single nonzero test function satisfies the energy bounds for all selected
cube projections when the total number of constraints is below the dimension. -/
theorem project_constraints (hBLY : BerezinLiYau) (hp : 1 ≤ p) (hL : 0 < L)
    {U : Set (Euc d)} {h4 : 4 + p = d} {O : OrthGroup d} {n : ℕ}
    {a : Fin n → Euc 4} {G : Fin n → Set (Euc p)} {ψ : Fin n → Mode → Euc 4 → ℝ}
    (hpack : Pack h4 O U L n a G) (hspec : ∀ j, Expansion (a j) L (ψ j))
    (S : Finset Mode) (T : ℝ) (V : Submodule ℝ (Euc d → ℝ)) [FiniteDimensional ℝ V]
    (hV : V ≤ testFunctions U)
    (hdim : (∑ j, ∑ k ∈ S, dirichletCount (G j) (T - freq L k)) < Module.finrank ℝ V) :
    ∃ u ∈ V, u ≠ 0 ∧ ∀ j, ∀ k ∈ S,
      (T - freq L k) * mass (project h4 O (a j) L (ψ j k) u) ≤
        energy (project h4 O (a j) L (ψ j k) u) := by
  classical
  let F (j : Fin n) (k : S) : V →ₗ[ℝ] (Euc p → ℝ) :=
    (sliceCoeffLinear h4 O U (a j) L ((hspec j).1 k)).comp (Submodule.inclusion hV)
  have ht (j : Fin n) (k : S) (v : V) : F j k v ∈ testFunctions (G j) :=
    coeff_ltPair_test h4 O (a j) hL ((hspec j).1 k) (hpack.inside j) (hV v.property)
  choose C hC using fun (j : Fin n) (k : S) =>
    cube_constraint hBLY hp (hpack.bounded j).1 (T - freq L k) (F j k) (ht j k)
  let A : V →ₗ[ℝ] (∀ (j : Fin n) (k : S), Fin (dirichletCount (G j) (T - freq L k)) → ℝ) :=
    LinearMap.pi fun j => LinearMap.pi (C j)
  have hker : LinearMap.ker A ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    refine lt_of_eq_of_lt ?_ hdim
    rw [Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_pi, Fintype.card_fin]
    exact Finset.sum_attach S fun k => dirichletCount (G j) (T - freq L k)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨v.val, v.property, fun h => hv0 (Subtype.ext h), ?_⟩
  intro j k hk
  have hz : A v = 0 := LinearMap.mem_ker.mp hv
  exact hC j ⟨k, hk⟩ v (congrFun (congrFun hz j) ⟨k, hk⟩)

end PolyaHighDim.Cubes
