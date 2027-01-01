-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HeatDomain.GaussianStep
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

open ProbabilityTheory Set
variable {r : ℕ}
abbrev Rows (r d : ℕ) := Fin r → Space d
abbrev normals (r d : ℕ) : Measure (Rows r d) := Measure.pi fun _ => stdGaussian (Space d)
abbrev Square (r : ℕ) := Matrix (Fin r) (Fin r) ℝ

open Classical in
/-- Indicator of membership at the specified observation times. -/
def visits (U : Set (Space d)) (s : Fin r → ℝ) (A : Square r)
    (x z : Space d) (W : Rows r d) : ℝ :=
  if ∀ j, between (s j) x z + ∑ k, A j k • W k ∈ U then 1 else 0

def chance (U : Set (Space d)) (s : Fin r → ℝ) (A : Square r) (x z : Space d) : ℝ :=
  ∫ W, visits U s A x z W ∂normals r d

theorem visits_bounds (U : Set (Space d)) (s : Fin r → ℝ) (A : Square r)
    (x z : Space d) (W : Rows r d) :
    0 ≤ visits U s A x z W ∧ visits U s A x z W ≤ 1 := by
  unfold visits
  split <;> simp

theorem visits_measurable (ho : IsOpen U) (s : Fin r → ℝ) (A : Square r) (z : Space d) :
    Measurable (fun w : Space d × Rows r d => visits U s A w.1 z w.2) := by
  classical
  unfold visits
  refine Measurable.ite ?_ measurable_const measurable_const
  apply IsOpen.measurableSet
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j => ho.preimage
    (show Continuous (fun w : Space d × Rows r d =>
      between (s j) w.1 z + ∑ k, A j k • w.2 k) by unfold between; fun_prop)

theorem chance_measurable (ho : IsOpen U) (s : Fin r → ℝ) (A : Square r) (z : Space d) :
    Measurable (fun x => chance U s A x z) :=
  (visits_measurable ho s A z).stronglyMeasurable.integral_prod_right'.measurable

theorem chance_bounds (U : Set (Space d)) (s : Fin r → ℝ) (A : Square r) (x z : Space d) :
    0 ≤ chance U s A x z ∧ chance U s A x z ≤ 1 := by
  refine ⟨integral_nonneg (fun W => (visits_bounds U s A x z W).1), ?_⟩
  have hb : ∀ W, ‖visits U s A x z W‖ ≤ 1 := fun W => by
    rw [Real.norm_eq_abs, abs_of_nonneg (visits_bounds U s A x z W).1]
    exact (visits_bounds U s A x z W).2
  exact (le_abs_self _).trans (by
    simpa [chance, Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
      (μ := normals r d) (Eventually.of_forall hb))

theorem chance_split (ho : IsOpen U) (x z : Space d)
    (s : Fin (r+1) → ℝ) (A : Square (r+1)) (v : Fin r → ℝ) (B : Square r)
    (Y : Space d → Space d) (hY : Continuous Y)
    (hzero : ∀ W : Rows (r+1) d, between (s 0) x z + ∑ k, A 0 k • W k = Y (W 0))
    (hsucc : ∀ (W : Rows (r+1) d) (i : Fin r),
      between (s i.succ) x z + ∑ k, A i.succ k • W k =
      between (v i) (Y (W 0)) z + ∑ k, B i k • W k.succ) :
    chance U s A x z =
      ∫ w, U.indicator (fun y => chance U v B y z) (Y w) ∂stdGaussian (Space d) := by
  classical
  let F := fun w : Space d × Rows r d =>
    if Y w.1 ∈ U then visits U v B (Y w.1) z w.2 else 0
  have hm : Measurable F := by
    unfold F
    refine Measurable.ite ?_ ?_ measurable_const
    · exact ho.measurableSet.preimage (show Measurable (fun w : Space d × Rows r d => Y w.1)
        from hY.measurable.comp measurable_fst)
    · unfold visits
      refine Measurable.ite ?_ measurable_const measurable_const
      apply IsOpen.measurableSet
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j => ho.preimage
        (show Continuous (fun w : Space d × Rows r d =>
          between (v j) (Y w.1) z + ∑ k, B j k • w.2 k) by unfold between; fun_prop)
  have hi : Integrable F ((stdGaussian (Space d)).prod (normals r d)) := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun w => ?_)
    unfold F
    split
    · obtain ⟨h,h'⟩ := visits_bounds U v B (Y w.1) z w.2
      rwa [Real.norm_eq_abs, abs_of_nonneg h]
    · simp
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+1) => Space d) 0
  have hpres : MeasurePreserving e (normals (r+1) d) ((stdGaussian (Space d)).prod (normals r d)) :=
    measurePreserving_piFinSuccAbove (fun _ => stdGaussian (Space d)) 0
  have heq (W : Rows (r+1) d) : visits U s A x z W = F (e W) := by
    have he : e W = (W 0, fun i : Fin r => W i.succ) := by
      simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
      rfl
    rw [he]
    simp only [F, visits, Fin.forall_fin_succ, hzero, hsucc]
    by_cases hw : Y (W 0) ∈ U <;> simp [hw]
  unfold chance
  simp_rw [heq]
  rw [hpres.integral_comp' F, integral_prod F hi]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  by_cases hw : Y w ∈ U <;> simp [F, hw]

end HeatDomain
