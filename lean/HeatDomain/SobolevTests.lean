-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeatDomain.TestSpace
public import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Calculus.Gradient

@[expose] public noncomputable section

open Filter MeasureTheory TopologicalSpace TauCeti
open scoped Distributions ENNReal Gradient

namespace HeatDomain

variable {d : ℕ} {U : Set (Space d)} (hU : IsOpen U)

/-- Bundle an ordinary HeatDomain test function as a Mathlib test function. -/
def asTestFunction (u : testFunctions U) : 𝓓(⟨U, hU⟩, ℝ) :=
  ⟨u.val, u.property.1, u.property.2.1, u.property.2.2⟩

@[simp]
theorem asTestFunction_coe (u : testFunctions U) :
    (asTestFunction hU u : Space d → ℝ) = u.val :=
  TestFunction.coe_mk

@[simp]
theorem asTestFunction_apply (u : testFunctions U) (x : Space d) :
    asTestFunction hU u x = u.val x :=
  congrFun (asTestFunction_coe hU u) x

/-- The two descriptions of smooth compactly supported functions agree. -/
def testFunctionEquiv :
    testFunctions U ≃ₗ[ℝ] 𝓓(⟨U, hU⟩, ℝ) where
  toFun := asTestFunction hU
  invFun φ := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩
  left_inv u := Subtype.ext (asTestFunction_coe hU u)
  right_inv φ := TestFunction.ext fun x => by simp
  map_add' u v := TestFunction.ext fun x => by
    simp
  map_smul' c u := TestFunction.ext fun x => by
    simp

section Sobolev

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The canonical linear embedding into the zero-boundary Sobolev space. -/
def embedTestsW :
    testFunctions U →ₗ[ℝ] W1p0 volume ⟨U, hU⟩ p :=
  ((W1p.ofTestFunctionₗ volume ⟨U, hU⟩ p).comp
    (testFunctionEquiv hU).toLinearMap).codRestrict
      (w1p0Submodule volume ⟨U, hU⟩ p).toSubmodule
      fun u => W1p.ofTestFunctionₗ_mem_w1p0Submodule
        (testFunctionEquiv hU u)

@[simp]
theorem coe_embedTestsW (u : testFunctions U) :
    (embedTestsW hU p u : W1p volume ⟨U, hU⟩ p) =
      W1p.ofTestFunctionₗ volume ⟨U, hU⟩ p (asTestFunction hU u) :=
  rfl

theorem embedTestsW_injective :
    Function.Injective (embedTestsW hU p) := by
  intro u v huv
  apply (testFunctionEquiv hU).injective
  apply W1p.ofTestFunctionₗ_injective
    (mu := volume) (Omega := ⟨U, hU⟩) (p := p)
  exact congrArg Subtype.val huv

/-- Density in the Sobolev graph norm. -/
theorem embedTestsW_dense :
    DenseRange (embedTestsW hU p) := by
  rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
  change (w1p0Submodule volume ⟨U, hU⟩ p :
      Set (W1p volume ⟨U, hU⟩ p)) ⊆
    closure (Set.range
      (W1p.ofTestFunctionₗ volume ⟨U, hU⟩ p ∘ testFunctionEquiv hU))
  rw [(testFunctionEquiv hU).surjective.range_comp]
  exact (coe_w1p0Submodule
    (mu := volume) (Omega := ⟨U, hU⟩) (p := p)).subset

/-- The Sobolev value agrees almost everywhere with the original function. -/
theorem value_embedTestsW_ae (u : testFunctions U) :
    W1p.value (embedTestsW hU p u : W1p volume ⟨U, hU⟩ p)
      =ᵐ[volume.restrict U] u.val := by
  rw [coe_embedTestsW, ← asTestFunction_coe hU u]
  exact W1p.value_ofTestFunctionₗ_ae
    (mu := volume) (p := p) (asTestFunction hU u)

/-- The weak gradient agrees almost everywhere with the classical gradient. -/
theorem gradient_embedTestsW_ae (u : testFunctions U) :
    W1p.gradient (embedTestsW hU p u : W1p volume ⟨U, hU⟩ p)
      =ᵐ[volume.restrict U] ∇ u.val := by
  rw [coe_embedTestsW, W1p.gradient_ofTestFunctionₗ,
    ← asTestFunction_coe hU u]
  exact gradientTestFunctionLp_apply_ae
    (mu := volume) (Omega := ⟨U, hU⟩) p (asTestFunction hU u)

end Sobolev

/-- The coordinate expression for energy is the squared gradient norm. -/
theorem energy_eq_integral_norm_gradient_sq (f : Space d → ℝ) :
    energy f = ∫ x, ‖∇ f x‖ ^ 2 := by
  simp only [energy, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
    sq_abs, TauCeti.gradient_apply_eq_fderiv_apply_single]

/-- Ambient mass agrees with the squared Sobolev value norm. -/
theorem mass_embedTestsW (u : testFunctions U) :
    mass u.val =
      ‖W1p.value (embedTestsW hU 2 u : W1p volume ⟨U, hU⟩ 2)‖ ^ 2 := by
  rw [mass, ← W1p.integral_value_sq_eq_norm_value_sq]
  calc
    _ = ∫ x in U, (u.val x) ^ 2 := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero
        fun x hx => ?_
      have hs : x ∉ tsupport u.val :=
        fun h => hx (u.property.2.2 h)
      rw [image_eq_zero_of_notMem_tsupport hs, zero_pow two_ne_zero]
    _ = _ :=
      integral_congr_ae ((value_embedTestsW_ae hU 2 u).mono
        fun _ hx => by rw [hx])

/-- The same identity using the canonical value map on W1p0. -/
theorem mass_embedTestsW_valueL (u : testFunctions U) :
    mass u.val = ‖W1p0.valueL (embedTestsW hU 2 u)‖ ^ 2 := by
  rw [W1p0.valueL_apply]
  exact mass_embedTestsW hU u

/-- Ambient energy agrees with the squared weak-gradient norm. -/
theorem energy_embedTestsW (u : testFunctions U) :
    energy u.val =
      ‖W1p.gradient (embedTestsW hU 2 u : W1p volume ⟨U, hU⟩ 2)‖ ^ 2 := by
  rw [energy_eq_integral_norm_gradient_sq,
    ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  calc
    _ = ∫ x in U, ‖∇ u.val x‖ ^ 2 := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero
        fun x hx => ?_
      have hs : x ∉ tsupport u.val :=
        fun h => hx (u.property.2.2 h)
      rw [TauCeti.gradient_of_notMem_tsupport hs,
        norm_zero, zero_pow two_ne_zero]
    _ = _ :=
      integral_congr_ae ((gradient_embedTestsW_ae hU 2 u).mono
        fun _ hx => by rw [hx])

/-- The full Sobolev graph norm is mass plus energy. -/
theorem norm_embedTestsW_sq (u : testFunctions U) :
    ‖embedTestsW hU 2 u‖ ^ 2 = mass u.val + energy u.val := by
  rw [mass_embedTestsW hU u, energy_embedTestsW hU u]
  exact W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
    (embedTestsW hU 2 u : W1p volume ⟨U, hU⟩ 2)

end HeatDomain
