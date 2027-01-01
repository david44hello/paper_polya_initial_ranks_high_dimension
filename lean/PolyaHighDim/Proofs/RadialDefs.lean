-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.Jacobian

/-! The radial stretch is evaluated off its center. R is a large
dimension-dependent scale, independent of the domain and of the hole.
The factors lam and tau are the radial and tangential stretches.
The logarithmic derivative of J is ε times ell. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient InnerProductSpace
namespace PolyaHighDim.Radial
variable {d : ℕ} {p x : Euc d} {R ε r : ℝ}

def w (R r : ℝ) := (R+r)⁻¹
def tau (R ε r : ℝ) := 1 + ε * w R r
def lam (R ε r : ℝ) := 1 + ε * R * w R r ^ 2
def J (d : ℕ) (R ε r : ℝ) := lam R ε r * tau R ε r ^ (d-1)
def phi (p : Euc d) (R ε : ℝ) (x : Euc d) := p + tau R ε ‖x-p‖ • (x-p)
def unit (p x : Euc d) := ‖x-p‖⁻¹ • (x-p)
def tangent (p x g : Euc d) := g - inner ℝ (unit p x) g • unit p x
def ell (d : ℕ) (R ε r : ℝ) :=
  -2*R*w R r ^ 3 / lam R ε r - ((d:ℝ)-1) * w R r ^ 2 / tau R ε r
def drip (d : ℕ) (R ε r : ℝ) := ell d R ε r / lam R ε r ^ 2
def ellD (d : ℕ) (R ε r : ℝ) :=
  6*R*w R r ^ 4 / lam R ε r - 4*ε*R^2*w R r ^ 6 / lam R ε r ^ 2 +
  2*((d:ℝ)-1)*w R r ^ 3 / tau R ε r - ((d:ℝ)-1)*ε*w R r ^ 4 / tau R ε r ^ 2
def dripD (d : ℕ) (R ε r : ℝ) :=
  ellD d R ε r / lam R ε r ^ 2 + 4*ε*R*w R r ^ 3*ell d R ε r / lam R ε r ^ 3
def risk (d : ℕ) (R ε r : ℝ) :=
  (dripD d R ε r + ((d:ℝ)-1) / r * drip d R ε r) / 2 +
    ε / 4 * ell d R ε r ^ 2 / lam R ε r ^ 2

theorem w_pos (hR : 0 < R) (hr : 0 ≤ r) : 0 < w R r := by unfold w; positivity
theorem lam_pos (hR : 0 < R) (he : 0 < ε) (_hr : 0 ≤ r) : 0 < lam R ε r := by
  unfold lam; positivity
theorem tau_pos (hR : 0 < R) (he : 0 < ε) (hr : 0 ≤ r) : 0 < tau R ε r := by
  unfold tau w; positivity
theorem J_pos (d : ℕ) (hR : 0 < R) (he : 0 < ε) (hr : 0 ≤ r) : 0 < J d R ε r :=
  mul_pos (lam_pos hR he hr) (pow_pos (tau_pos hR he hr) _)
theorem unit_norm (hx : x ≠ p) : ‖unit p x‖ = 1 := by
  rw [unit, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))]

end PolyaHighDim.Radial
