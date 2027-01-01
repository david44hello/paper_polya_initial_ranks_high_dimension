-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HeatDomain.Phase
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}
open scoped Gradient
open InnerProductSpace Laplacian

variable {Ω : Opens (Space d)}
local notation "H" => W1p volume Ω 2
local notation "H₀" => W1p0 volume Ω 2
local notation "μΩ" => volume.restrict (Ω : Set (Space d))

theorem heatKernelDt_eq (s : ℝ) (p x : Space d) :
    heatKernelDt s (x-p) = Δ (fun y => heatKernel s (y-p)) x := by
  simp only [sub_eq_add_neg, laplacian_comp_add_right, laplacian_heatKernel, heatKernelDt,
    Space, finrank_euclideanSpace_fin]

theorem cancel_mixed (hb : IsBounded (Ω : Set (Space d)))
    (w : H₀) (f : Lp ℝ 2 μΩ)
    (hw : ∀ u : H₀,
      ⟪W1p.gradient (w : H), W1p.gradient (u : H)⟫_ℝ = ⟪f, W1p.value (u : H)⟫_ℝ)
    (hs : 0 < s) (p : Space d) :
    let ψ := fun x => heatKernel s (x-p)
    let v := W1p0.posPart (p := 2) ENNReal.ofNat_ne_top w
    let V := W1p.value (v : H)
    let G := W1p.gradient (v : H)
    (∫ x in Ω, Δ ψ x * (V x)^2) = -2 * (∫ x in Ω, V x * ⟪∇ ψ x, G x⟫_ℝ) →
    (∫ x in Ω, heatKernelDt s (x-p) * (V x)^2 + ψ x * (2 * V x * f x)) =
      2 * (∫ x in Ω, ψ x * ‖G x‖ ^ 2) := by
  intro ψ v V G hid
  have hc : ContDiff ℝ ∞ ψ :=
    (contDiff_heatKernel s).comp (contDiff_id.sub contDiff_const)
  obtain ⟨_, _, hwg⟩ := weak_posPart_weighted_energy hb w f hw ψ hc
  obtain ⟨A,hA⟩ := heatKernel_local_bounds hb hs p
  have hA' := hA s (show s ∈ Set.Icc (s/2) (s+1) from ⟨by linarith, by linarith⟩)
  have hD : Integrable (fun x => heatKernelDt s (x-p) * V x ^ 2) μΩ := by
    have hc' : Continuous (fun x : Space d => heatKernelDt s (x-p)) := by
      unfold heatKernelDt
      exact (by fun_prop : Continuous (fun x : Space d =>
        ‖x-p‖ ^ 2 / (4 * s ^ 2) - (d : ℝ) / (2*s))).mul hc.continuous
    refine (Lp.memLp V).integrable_sq.bdd_mul hc'.aestronglyMeasurable (c := A) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact (Real.norm_eq_abs _).trans_le (hA' x hx).2
  have hm : Integrable (fun x => ψ x * (2 * V x * f x)) μΩ := by
    have hi := ((Lp.memLp V).integrable_mul (Lp.memLp f)).const_mul 2
    have he : Integrable (fun x => 2 * V x * f x) μΩ := by
      simpa only [mul_assoc, Pi.mul_apply] using hi
    refine he.bdd_mul hc.continuous.aestronglyMeasurable (c := A) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact (Real.norm_eq_abs _).trans_le (hA' x hx).1
  have he : (∫ x in Ω, ψ x * (2 * V x * f x)) =
      2 * ∫ x in Ω, f x * (ψ x * V x) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)
  rw [integral_add hD hm, he]
  simp_rw [heatKernelDt_eq]
  change (∫ x in Ω, Δ ψ x * (V x)^2) + 2 * (∫ x in Ω, f x * (ψ x * V x)) =
    2 * (∫ x in Ω, ψ x * ‖G x‖ ^ 2)
  rw [hid]
  change (∫ x in Ω, f x * (ψ x * V x)) =
    (∫ x in Ω, ψ x * ‖G x‖ ^ 2) + ∫ x in Ω, V x * ⟪∇ ψ x, G x⟫_ℝ at hwg
  rw [hwg]
  ring

end HeatDomain
