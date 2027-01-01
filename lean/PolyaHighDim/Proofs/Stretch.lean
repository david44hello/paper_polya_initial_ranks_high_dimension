-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.CutReduction
public import PolyaHighDim.Proofs.RadialVolume
public import PolyaHighDim.Proofs.RadialEnergy

/-! Section 10. Stretch a punctured domain and transport all smooth
compact trials by the same linear map. A large dimensional scale allows
the half-volume sparse estimate in the planar case. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient InnerProductSpace
namespace PolyaHighDim.Radial
variable {d : ℕ} {p x : Euc d} {R ε r : ℝ}

open Cutting

def MarginLower : Prop :=
  ∀ {d : ℕ} {R h : ℝ} {p : Euc d} {v : Euc d → ℝ} {U : Set (Euc d)}
    (hd : 2 ≤ d), 0 < h → h ≤ 1/4 → 1000000 ≤ R →
      ContDiff ℝ ∞ v → HasCompactSupport v → p ∉ tsupport v → tsupport v ⊆ U →
      Sparse hd U p h → Integrable (margin p R v) ∧
       1/(10*R^3) * weight p v ≤ ∫ x, margin p R v x

theorem stretch_of_margin (hlower : MarginLower) : StretchEstimate := by
  intro d hd
  obtain ⟨C,hC,hvol⟩ := radial_volume d hd
  let R := 1000000 * ((d:ℝ)+1)^2
  have hR : 0 < R := by unfold R; positivity
  have hR' : 1000000 ≤ R := by
    unfold R; nlinarith [Nat.cast_nonneg (α := ℝ) d]
  refine ⟨1/(10*R^3), C, by positivity, hC, ?_⟩
  intro U hU p h hh hh' hsp ε he he' G hne
  have hG : IsOpen G := hU.1.sdiff Metric.isClosed_closedBall
  have hsub : G ⊆ U := sdiff_subset
  have hp : p ∉ G := fun h => h.2 (Metric.mem_closedBall_self hh.le)
  refine ⟨phi p R ε '' G, moveLinear p hR he,
    isBoundedPosOpen_image p hR he hG (hU.2.1.subset hsub) hne, ?_, ?_⟩
  · rw [vol_image hd p hR he hG hp]
    exact hvol R ε p G U (by linarith) he he' hsub hG hU
  intro v hv
  rw [moveLinear_apply]
  refine ⟨move_test p hR he hv hp, mass_move hd p hR he hG hp hv, ?_⟩
  obtain ⟨hi,hm⟩ := hlower (R := R) hd hh hh' hR' hv.1 hv.2.1 (fun h => hp (hv.2.2 h))
    (hv.2.2.trans hsub) hsp
  refine (energy_le hd hR le_rfl he he' hG hp hv hi).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hm he.le]

end PolyaHighDim.Radial
