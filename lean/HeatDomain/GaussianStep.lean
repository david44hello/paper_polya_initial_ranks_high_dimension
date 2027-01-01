-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HeatDomain.Product
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

open Real ProbabilityTheory

def between (a : ℝ) (x z : Space d) := (1 - a) • x + a • z

theorem gaussian_split {a : ℝ} (ha : 0 < a) (ha' : a < 1) (ht : 0 < t)
    (x y z : Space d) :
    heatKernel (a*t) (x-y) * heatKernel ((1-a)*t) (y-z) =
      heatKernel t (x-z) * heatKernel (t*a*(1-a)) (y-between a x z) := by
  have h1 : 0 < 1-a := sub_pos.mpr ha'
  have hsq : ‖y-between a x z‖ ^ 2 =
      (1-a)*‖x-y‖ ^ 2 + a*‖y-z‖ ^ 2 - a*(1-a)*‖x-z‖ ^ 2 := by
    have hvec : y - between a x z = (1-a) • (y-x) + a • (y-z) := by
      unfold between
      module
    rw [hvec, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg h1.le,
      Real.norm_of_nonneg ha.le, real_inner_smul_left, real_inner_smul_right, norm_sub_rev x y,
      show x-z = (y-z) - (y-x) by abel, norm_sub_sq_real (y-z) (y-x), real_inner_comm (y-x) (y-z)]
    ring
  simp only [heatKernel_apply]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (a := (4 * π * t) ^ (-(Module.finrank ℝ (Space d) : ℝ) / 2)),
    ← Real.exp_add, ← Real.exp_add, ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  congr 2
  · ring
  · rw [hsq]
    field_simp
    ring

theorem step_integrable (ht : 0 < t) (hs : 0 < s) (x z : Space d) {H : Space d → ℝ}
    (hm : Measurable H) (hb : ∀ y, 0 ≤ H y ∧ H y ≤ 1) :
    Integrable (fun y => heatKernel s (x - y) * (heatKernel t (y - z) * H y)) := by
  have hc (a : ℝ) : Continuous (heatKernel a : Space d → ℝ) :=
    (contDiff_heatKernel a (k := 0)).continuous
  have hi := (free_integrable hs x).mul_const ((4 * π * t) ^ (-(d : ℝ)/2))
  refine hi.mono' ((show Measurable (fun y => heatKernel s (x - y) * (heatKernel t (y - z) * H y))
    from (((hc s).comp (continuous_const.sub continuous_id)).measurable.mul
      (((hc t).comp (continuous_id.sub continuous_const)).measurable.mul hm))).aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_pos hs _).le
    (mul_nonneg (heatKernel_pos ht _).le (hb y).1))]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (heatKernel_pos ht _).le (hb y).2).trans
    (by simpa only [Space, finrank_euclideanSpace_fin] using heatKernel_le ht (y-z)))
    (heatKernel_pos hs _).le

theorem killed_step (ho : IsOpen U) {a : ℝ} (ha : 0 < a) (ha' : a < 1) (ht : 0 < t)
    (x z : Space d) {H : Space d → ℝ}
    (hm : Measurable H) (hb : ∀ y, 0 ≤ H y ∧ H y ≤ 1)
    (htail : ∀ y ∈ U, kernel U ((1-a)*t) y z ≤ heatKernel ((1-a)*t) (y-z) * H y) :
    kernel U t x z ≤ heatKernel t (x-z) *
      ∫ y, heatKernel (t*a*(1-a)) (y-between a x z) * U.indicator H y := by
  have hs := mul_pos ha ht
  have hr := mul_pos (sub_pos.mpr ha') ht
  have he := kernel_compose ho hs hr x z
  rw [show a*t+(1-a)*t = t by ring] at he
  rw [he, ← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := U) (μ := volume) (fun y hy => by rw [Set.indicator_of_notMem hy, mul_zero, mul_zero])]
  let F := fun y => heatKernel (a*t) (x-y) * (heatKernel ((1-a)*t) (y-z) * H y)
  have heq : (∫ y in U, heatKernel t (x-z) *
      (heatKernel (t*a*(1-a)) (y-between a x z) * U.indicator H y)) = ∫ y in U, F y := by
    refine setIntegral_congr_fun ho.measurableSet (fun y hy => ?_)
    simp only [F, Set.indicator_of_mem hy, ← mul_assoc, gaussian_split ha ha' ht]
  rw [heq]
  have hi : IntegrableOn F U := (step_integrable hr hs x z hm hb).integrableOn
  have hb' (y) (hy : y ∈ U) :
      kernel U (a*t) x y * kernel U ((1-a)*t) y z ≤ F y :=
    mul_le_mul (kernel_le_free U hs x y) (htail y hy) (kernel_nonneg _ _ _ _) (heatKernel_pos hs _).le
  have hm' : AEStronglyMeasurable (fun y => kernel U (a*t) x y * kernel U ((1-a)*t) y z)
      (volume.restrict U) := by
    simp_rw [kernel_symm U ((1-a)*t) _ z]
    exact ((kernel_integrable ho hs x).aestronglyMeasurable.mul
      (kernel_integrable ho hr z).aestronglyMeasurable).restrict
  refine integral_mono_ae (hi.mono' hm' ?_) hi ((ae_restrict_mem ho.measurableSet).mono hb')
  filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (kernel_nonneg _ _ _ _) (kernel_nonneg _ _ _ _))]
  exact hb' y hy

end HeatDomain
