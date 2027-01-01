-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import PolyaHighDim.Defs.Core
public import HeatDomain.Sectional
public import HeatDomain.Convex

@[expose] public section
open HeatDomain
noncomputable def PolyaHighDim.sharedConvexHeat : PolyaHighDim.ConvexHeatKernelStandard where
  kernel := HeatDomain.kernel
  heatTrace_eq_integral_diag := fun {_} hd {_} hS {_} ht =>
    heatTrace_eq_integral hd hS.1 hS.2.1.measure_lt_top.ne ht
  kernel_diag_le_halfSpace := fun {_} hd {_} hG hc {_} ht _ hx =>
    HeatDomain.kernel_diag_le_halfSpace hd hG.1 hG.2.1 hc ht hx
  kernel_diag_integrable := fun {_} _ {_} hG {_} ht =>
    HeatDomain.integrable_diag hG.1 hG.2.1.measure_lt_top.ne ht

set_option maxRecDepth 5000 in
theorem PolyaHighDim.sharedSectionalHeat : PolyaHighDim.SectionalHeatBridgeStandard := by
  constructor
  intro d p k r hpk hp _hr O U hU t ht s hs hm
  have he := (HeatDomain.sectional_bridge hpk hp O hU.1 hU.2.1 ht s hs hm).2
  unfold HeatDomain.stay HeatDomain.sectionShift at he
  exact he
