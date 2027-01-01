-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.CutProfile
public import PolyaHighDim.Proofs.CutApprox
public import PolyaHighDim.Proofs.CutQuadratic
public import PolyaHighDim.Proofs.CutAgree

/-! Strict form bounds on a low spectral band transfer to smooth trials
by simultaneous finite-dimensional approximation. Smooth cutoff follows
approximation, so the trials vanish on a neighborhood of the closed hole. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE HeatDomain
open scoped ContDiff Gradient InnerProductSpace
namespace PolyaHighDim
namespace Cutting
variable {d : ℕ} {U : Set (Euc d)}

def weight (p : Euc d) (u : Euc d → ℝ) := ∫ x, u x ^ 2 / (1 + ‖x-p‖)^4

def TrialSpace (G : Set (Euc d)) (p : Euc d) (α : ℝ) (n : ℕ) : Prop :=
  ∃ W : Submodule ℝ (Euc d → ℝ), W ≤ testFunctions G ∧ n ≤ Module.finrank ℝ W ∧
    ∀ u ∈ W, u ≠ 0 → energy u - mass u < α * weight p u

variable (H : RegularData U)
local notation "H₀" => W1p0 volume H.opens 2

theorem trial_space {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ} (hn : n ≤ Module.finrank ℝ V)
    (p : Euc d) (h θ : ℝ) (χ : Euc d → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hd : Disjoint (tsupport χ) (Metric.closedBall p h))
    (D : H₀ →L[ℝ] H₀)
    (hD : ∀ u : H₀, W1p.value (D u).val =ᵐ[volume.restrict U] fun x => χ x * W1p.value u.val x)
    (L : V →ₗ[ℝ] H₀) (hL : ∀ x : V, x ≠ 0 → shiftedQ H p θ (D (L x)) < 0) :
    TrialSpace (U \ Metric.closedBall p h) p (4*θ) n := by
  let Q := fun u => shiftedQ H p θ (D u)
  have hQ : Continuous Q := (continuous_shiftedQ H p θ).comp D.continuous
  have hhom (r : ℝ) (v : H₀) : Q (r • v) = r^2 * Q v := by
    unfold Q
    rw [map_smul, shiftedQ_smul]
  obtain ⟨A,hA⟩ := cut_approx H Q hQ hhom L hL
  let B : V →ₗ[ℝ] (Euc d → ℝ) :=
    { toFun := fun x => χ * A x
      map_add' := fun x y => by rw [map_add,mul_add]
      map_smul' := fun r x => by simp }
  have hmem (x : V) : B x ∈ testFunctions (U \ Metric.closedBall p h) :=
    cut_mem (hA x).1 hχ hd
  have hneg (x : V) (hx : x ≠ 0) : energy (B x) - mass (B x) < 4*θ * weight p (B x) := by
    obtain ⟨-,u,hu,hneg⟩ := hA x
    have hval : W1p.value (D u).val =ᵐ[volume.restrict U] B x := by
      filter_upwards [hD u,hu] with y hy hy'
      rw [hy,hy']
      rfl
    have hg : B x ∈ testFunctions U :=
      ⟨(hmem x).1,(hmem x).2.1,(hmem x).2.2.trans sdiff_subset⟩
    obtain ⟨he, hm, hw⟩ := trial_agree H p hg (D u) hval
    have hlt := hneg hx
    unfold Q shiftedQ at hlt
    rw [he, hm, hw] at hlt
    exact sub_neg.mp hlt
  have hinj : Function.Injective B := by
    refine (injective_iff_map_eq_zero B).mpr fun x hx => ?_
    by_contra hne
    have ht := hneg x hne
    simp [hx, energy, mass, weight, gradSq, pd] at ht
  refine ⟨LinearMap.range B,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact hmem x
  · rwa [LinearMap.finrank_range_of_inj hinj]
  · rintro _ ⟨x,rfl⟩ hne
    exact hneg x (fun hx => hne (hx ▸ map_zero B))

end Cutting
end PolyaHighDim
