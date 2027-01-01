-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.BridgeTrace
public import PolyaHighDim.Proofs.GridLimit

/-! Construct all the data and proofs for Sections 4 and 5 on one probability
space. The only outside assumption in this construction is Darling (1983). -/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Matrix RealInnerProductSpace
open Classical
namespace PolyaHighDim

theorem bridge_of_darling (hD : Darling1983) : Nonempty BrownianBridgeAiryStandard := by
  obtain ⟨Ω, m, P, hP, B, hc, hz, hm, hl⟩ := exists_standard_bridge
  let Y := fun w => ∫ s in Icc (0:ℝ) 1, B w s
  let M := fun w => sSup (B w '' Icc 0 1)
  have hY : Measurable Y := measurable_bridge_area B hc hm
  have hj : BridgeAreaGaussianLaw P B Y :=
    bridge_area_law P B Y hc hm (fun _ => rfl) hl
  exact ⟨{
    Ω := Ω
    instMeas := m
    P := P
    isProb := hP
    B := B
    B_continuous := hc
    B_zero := hz
    B_measurable := hm
    bridgeMax := M
    bridgeInt := Y
    bridgeMax_eq := fun _ => rfl
    bridgeInt_eq := fun _ => rfl
    bridgeMax_measurable := measurable_bridge_max B hc hz hm
    bridgeInt_measurable := hY
    H_full := fun a => ∫ w, Real.exp (-(sSup ((fun s =>
      a * B w s + a ^ 2 / 2 * s * (1 - s)) '' Icc 0 1))) ∂P
    H_full_eq := fun _ => rfl
    bridge_tilt_eq := bridge_tilt_eq_of_gaussian P B Y M hc hz hm hY (fun _ => rfl) hj
    airy_feynman_kac := bridge_trace_of_darling P B hD hc hz hm hl
    fixed_grid_ball_tendsto := fixed_grid_ball_tendsto hm hl
  }⟩

end PolyaHighDim
