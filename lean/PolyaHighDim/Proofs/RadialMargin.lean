-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.RadialAlgebra
public import PolyaHighDim.Proofs.RadialRisk
public import PolyaHighDim.Proofs.CutTrials
import TauCeti.Analysis.Calculus.Gradient

/-! A lower estimate for the differential gain after the mixed term
has been integrated. The planar expression is signed. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient InnerProductSpace
namespace PolyaHighDim.Radial
variable {d : ℕ} {p x : Euc d} {R ε r : ℝ}

def margin (p : Euc d) (R : ℝ) (v : Euc d → ℝ) (x : Euc d) :=
  if d = 2 then
    loss p R x (∇ v x) - (4/5:ℝ) * (w R ‖x-p‖ ^ 3 * v x ^ 2)
  else (1/4:ℝ) * (R * w R ‖x-p‖ ^ 4 * v x ^ 2)

theorem margin_bound (hd : 2 ≤ d) (hR : 1000000 * ((d:ℝ)+1)^2 ≤ R)
    (he : 0 < ε) (he' : ε ≤ 1/20) (hx : x ≠ p) (v : Euc d → ℝ) :
    margin p R v x ≤ loss p R x (∇ v x) - risk d R ε ‖x-p‖ * v x ^ 2 := by
  have hr := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hrisk := risk_bound hd hR he he' hr
  have hpR : 0 < R := lt_of_lt_of_le (by positivity) hR
  unfold margin
  split
  · next h =>
    rw [ite_eq_left h] at hrisk
    linarith only [mul_le_mul_of_nonneg_right hrisk (sq_nonneg (v x))]
  · next h =>
    rw [ite_eq_right h] at hrisk
    have h0 : 0 ≤ loss p R x (∇ v x) := by unfold loss w; positivity
    linarith only [h0, mul_le_mul_of_nonneg_right hrisk (sq_nonneg (v x))]

end PolyaHighDim.Radial
