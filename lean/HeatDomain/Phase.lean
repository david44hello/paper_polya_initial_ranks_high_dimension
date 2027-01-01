-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HeatDomain.ModeTest
public import HeatDomain.Transport
public import HeatDomain.WeightedTest

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

namespace Modes
variable {h : RegularData U} (M : Modes h) (S : Finset ℕ) (c : ℕ → ℝ)

theorem sobolev_phase (s : ℝ) :
    ∃ w : W1p0 volume h.opens 2, ∃ f : Lp ℝ 2 (volume.restrict (h.opens : Set (Space d))),
      (W1p.value (w : W1p volume h.opens 2) =ᵐ[volume.restrict U] M.field S c s) ∧
      ((f : Space d → ℝ) =ᵐ[volume.restrict U] M.velocity S c s) ∧
      ∀ v : W1p0 volume h.opens 2,
        ⟪W1p.gradient (w : W1p volume h.opens 2), W1p.gradient (v : W1p volume h.opens 2)⟫_ℝ =
          ⟪f, W1p.value (v : W1p volume h.opens 2)⟫_ℝ := by
  obtain ⟨u, F, hu, hF, he⟩ := M.field_weak S c s
  obtain ⟨w, hw, hh⟩ := exists_W1p0_of_weak_equation h u F he
  have hm : baseMeasure U = volume.restrict (h.opens : Set (Space d)) := by
    change baseMeasure U = volume.restrict U
    rw [baseMeasure, flat_volume]
  obtain ⟨C,hC⟩ := transfer_L2 hm
  let f := C F
  have hf (x : Space d) : f x = F x := hC F x
  refine ⟨w, f, hw.trans (hu.filter_mono (ae_mono hm.ge)), ?_, ?_⟩
  · filter_upwards [hF.filter_mono (ae_mono hm.ge)] with x hfx
    exact (hf x).trans hfx
  intro v
  rw [hh v, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [RCLike.inner_apply, conj_trivial, hf, mul_comm]

theorem pos_value {w : W1p0 volume h.opens 2} {g : Space d → ℝ}
    (hw : W1p.value (w : W1p volume h.opens 2) =ᵐ[volume.restrict U] g) :
    W1p.value (W1p0.posPart (p := 2) ENNReal.ofNat_ne_top w : W1p volume h.opens 2)
      =ᵐ[volume.restrict U] fun x => max (g x) 0 := by
  rw [W1p0.coe_posPart, W1p.value_posPart]
  filter_upwards [Lp.coeFn_posPart (W1p.value (w : W1p volume h.opens 2)), hw] with x h1 h2
  rw [h1]
  simp [h2]

end Modes
end HeatDomain
