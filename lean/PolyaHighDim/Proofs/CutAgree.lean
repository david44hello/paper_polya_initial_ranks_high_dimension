-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.CutEstimate
import TauCeti.Analysis.Calculus.Gradient

@[expose] public noncomputable section

open MeasureTheory TauCeti
open scoped ContDiff Gradient InnerProductSpace

namespace PolyaHighDim
namespace Cutting

variable {d : ℕ} {U : Set (Euc d)}

/-- A smooth test and its Sobolev representative have the same energy, mass
and weighted mass at every cutting point. -/
theorem trial_agree (H : HeatDomain.RegularData U) (p : Euc d) {g : Euc d → ℝ}
    (hg : g ∈ testFunctions U) (v : W1p0 volume H.opens 2)
    (hv : W1p.value v.val =ᵐ[volume.restrict U] g) :
    ‖W1p.gradient v.val‖ ^ 2 = energy g ∧
    ‖W1p.value v.val‖ ^ 2 = mass g ∧
    localMass U p (W1p.value v.val) = ∫ x, g x ^ 2 / (1 + ‖x - p‖) ^ 4 := by
  have hout (x : Euc d) (hx : x ∉ U) : x ∉ tsupport g :=
    fun h => hx (hg.2.2 h)
  have hsq (x : Euc d) (hx : x ∉ U) : g x ^ 2 = 0 := by
    simp [image_eq_zero_of_notMem_tsupport (hout x hx)]
  refine ⟨?_, ?_, ?_⟩
  · have hgrad := W1p.gradient_ae_eq_of_contDiffOn v.val
      ((hg.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn) hv
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, energy]
    trans ∫ x in U, gradSq g x
    · apply integral_congr_ae
      filter_upwards [hgrad] with x hx
      rw [real_inner_self_eq_norm_sq, hx, ← (EuclideanSpace.basisFun (Fin d) ℝ).sum_sq_inner_left]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_gradient_left, EuclideanSpace.basisFun_apply]
      rfl
    · apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      simp [gradSq, pd, fderiv_of_notMem_tsupport ℝ (hout x hx)]
  · rw [← real_inner_self_eq_norm_sq, L2.inner_def, mass]
    trans ∫ x in U, g x ^ 2
    · apply integral_congr_ae
      filter_upwards [hv] with x hx
      simp only [hx, RCLike.inner_apply, conj_trivial, sq]
    · exact setIntegral_eq_integral_of_forall_compl_eq_zero hsq
  · unfold localMass
    trans ∫ x in U, g x ^ 2 / (1 + ‖x - p‖) ^ 4
    · apply integral_congr_ae
      filter_upwards [hv] with x hx
      rw [hx]
    · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hsq x hx, zero_div]

end Cutting
end PolyaHighDim
