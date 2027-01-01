-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.RadialDefs
public import PolyaHighDim.Proofs.RadialJac
public import PolyaHighDim.Proofs.RadialHomeo
public import Mathlib.MeasureTheory.Function.Jacobian

/-! Change of variables and preservation of mass under the radial stretch. -/

@[expose] public noncomputable section
open MeasureTheory Set

namespace PolyaHighDim.Radial

variable {d : ℕ} {R ε : ℝ} {G : Set (Euc d)}

theorem isOpen_image (p : Euc d) (hR : 0 < R) (he : 0 < ε) (hG : IsOpen G) :
    IsOpen (phi p R ε '' G) :=
  (stretch p hR he).isOpenMap G hG

theorem isBounded_image (p : Euc d) (hR : 0 < R) (he : 0 < ε)
    (hG : Bornology.IsBounded G) : Bornology.IsBounded (phi p R ε '' G) :=
  (hG.isCompact_closure.image (stretch p hR he).continuous).isBounded.subset
    (image_mono subset_closure)

theorem nonempty_image (p : Euc d) (R ε : ℝ) (hG : G.Nonempty) :
    (phi p R ε '' G).Nonempty :=
  hG.image _

theorem isBoundedPosOpen_image (p : Euc d) (hR : 0 < R) (he : 0 < ε)
    (hG : IsOpen G) (hb : Bornology.IsBounded G) (hne : G.Nonempty) :
    IsBoundedPosOpen (phi p R ε '' G) := by
  have ho := isOpen_image p hR he hG
  exact ⟨ho, isBounded_image p hR he hb, ho.measure_pos volume (nonempty_image p R ε hne)⟩

/-- Change of variables on an open set avoiding the center of the stretch. -/
theorem move_integral (hd : 2 ≤ d) (p : Euc d) (hR : 0 < R) (he : 0 < ε)
    (hG : IsOpen G) (hp : p ∉ G) (f : Euc d → ℝ) :
    (∫ y in phi p R ε '' G, f y) = ∫ x in G, J d R ε ‖x - p‖ * f (phi p R ε x) := by
  have hne : ∀ x ∈ G, x ≠ p := fun _ hx h => hp (h ▸ hx)
  have hder : ∀ x ∈ G, HasFDerivWithinAt (phi p R ε) (fderiv ℝ (phi p R ε) x) G x :=
    fun x hx => (phi_fderiv p hR he (hne x hx)).1.hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hG.measurableSet hder
    (stretch p hR he).injective.injOn f]
  refine setIntegral_congr_fun hG.measurableSet fun x hx => ?_
  rw [phi_det hd p hR he (hne x hx), abs_of_pos (J_pos d hR he (norm_nonneg _)), smul_eq_mul]

theorem vol_image (hd : 2 ≤ d) (p : Euc d) (hR : 0 < R) (he : 0 < ε)
    (hG : IsOpen G) (hp : p ∉ G) :
    vol (phi p R ε '' G) = ∫ x in G, J d R ε ‖x - p‖ := by
  simpa only [setIntegral_one_eq_measureReal, measureReal_def, vol, mul_one] using
    move_integral hd p hR he hG hp (fun _ => 1)

theorem move_linear (p : Euc d) (hR : 0 < R) (he : 0 < ε) :
    IsLinearMap ℝ (move p hR he) where
  map_add u v := by
    funext y
    simp only [move, Pi.add_apply, add_div]
  map_smul c v := by
    funext y
    simp only [move, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

/-- The transport bundled as a linear map on real-valued functions. -/
def moveLinear (p : Euc d) (hR : 0 < R) (he : 0 < ε) :
    (Euc d → ℝ) →ₗ[ℝ] (Euc d → ℝ) :=
  IsLinearMap.mk' _ (move_linear p hR he)

@[simp] theorem moveLinear_apply (p : Euc d) (hR : 0 < R) (he : 0 < ε) (v : Euc d → ℝ) :
    moveLinear p hR he v = move p hR he v := rfl

private theorem mass_on_domain {v : Euc d → ℝ} (hv : v ∈ testFunctions G) :
    mass v = ∫ x in G, (v x) ^ 2 := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : v x = 0 := by
    by_contra h
    exact hx (hv.2.2 (subset_tsupport v h))
  simp [hz]

/-- The square of the transport factor cancels the Jacobian exactly. -/
theorem mass_move (hd : 2 ≤ d) (p : Euc d) (hR : 0 < R) (he : 0 < ε)
    (hG : IsOpen G) (hp : p ∉ G) {v : Euc d → ℝ} (hv : v ∈ testFunctions G) :
    mass (move p hR he v) = mass v := by
  rw [mass_on_domain (move_test p hR he hv hp), mass_on_domain hv,
    move_integral hd p hR he hG hp]
  refine setIntegral_congr_fun hG.measurableSet fun x _ => ?_
  have hinv : (stretch p hR he).symm (phi p R ε x) = x :=
    (stretch p hR he).symm_apply_apply x
  have hj := J_pos d hR he (norm_nonneg (x - p))
  simp only [move, hinv, div_pow, Real.sq_sqrt hj.le, mul_div_cancel₀ _ hj.ne']

end PolyaHighDim.Radial
