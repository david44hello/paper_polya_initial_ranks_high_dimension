-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HeatDomain.Grid
public import HeatDomain.GaussianLaw
public import HeatDomain.NormalDensity
public import HeatDomain.BridgeMatrix

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

open ProbabilityTheory
open scoped Matrix
variable {r : ℕ}

/-- Some square factor of the bridge covariance realizes the discrete survival bound. -/
theorem exists_grid_factor (ho : IsOpen U) (ht : 0 < t) (s : Fin r → ℝ)
    (hs : ∀ i, 0 < s i ∧ s i < 1) (hm : StrictMono s) :
    ∃ A : Square r, A * Aᵀ = (2*t) • bridgeCovMatrix s ∧
      ∀ x z, kernel U t x z ≤ heatKernel t (x-z) * chance U s A x z := by
  induction r generalizing t with
  | zero =>
    refine ⟨0, by ext i; exact Fin.elim0 i, ?_⟩
    intro x z
    have he : visits U s 0 x z = fun _ => 1 := by
      ext W
      simp [visits]
    simpa only [chance, he, integral_const, probReal_univ, one_smul, mul_one] using
      kernel_le_free U ht x z
  | succ r ih =>
    obtain ⟨hv, hvm⟩ := bridgeTail_times hs hm
    obtain ⟨B, hB, htail⟩ := ih (bridgeTail_time_pos ht (hs 0).2) (bridgeTail s) hv hvm
    refine ⟨bridgeStepMatrix s t B, bridgeStepMatrix_cov ht hs hm B hB, ?_⟩
    intro x z
    let H := fun y => chance U (bridgeTail s) B y z
    have hH : Measurable H := chance_measurable ho _ _ _
    have ha := (hs 0).1
    have ha' := (hs 0).2
    have ht' : 0 < t * s 0 * (1 - s 0) := mul_pos (mul_pos ht ha) (sub_pos.mpr ha')
    rw [chance_split ho x z s (bridgeStepMatrix s t B) (bridgeTail s) B
      (bridgeFirst t (s 0) x z) (by unfold bridgeFirst; fun_prop)
      (fun W => bridgeStep_zero (s := s) t B x z W)
      (fun W i => bridgeStep_succ t B x z W ha' i)]
    have hi := integral_stdGaussian_eq_integral_heatKernel ht' (between (s 0) x z)
      (U.indicator H) (hH.indicator ho.measurableSet)
    have he : 2 * (t * s 0 * (1-s 0)) = 2 * t * s 0 * (1-s 0) := by ring
    rw [he] at hi
    exact (killed_step ho ha ha' ht x z hH (fun y => chance_bounds _ _ _ _ _)
      (fun y _ => htail y z)).trans_eq (congrArg (heatKernel t (x-z) * ·) hi.symm)

theorem chance_factor_eq (ho : IsOpen U) (s : Fin r → ℝ) (A B : Square r)
    (h : A * Aᵀ = B * Bᵀ) (x z : Space d) :
    chance U s A x z = chance U s B x z := by
  classical
  let f : Rows r d → ℝ := fun w => if ∀ j, between (s j) x z + w j ∈ U then 1 else 0
  have hf : Measurable f := by
    unfold f
    refine Measurable.ite ?_ measurable_const measurable_const
    apply IsOpen.measurableSet
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => ho.preimage
      (show Continuous (fun w : Rows r d => between (s j) x z + w j) by fun_prop)
  let T := fun (M : Square r) (w : Rows r d) (j : Fin r) => ∑ k, M j k • w k
  have hT (M) : Measurable (T M) := by
    refine measurable_pi_iff.mpr fun j => ?_
    exact Finset.measurable_sum _ (by fun_prop)
  have he (M : Square r) : chance U s M x z = ∫ w, f w ∂(normals r d).map (T M) := by
    rw [integral_map (hT M).aemeasurable hf.aestronglyMeasurable]
    rfl
  have hmap : (normals r d).map (T A) = (normals r d).map (T B) :=
    map_stdGaussian_matrix_eq_of_mul_transpose_eq r d A B h
  rw [he A, he B, hmap]

theorem grid_upper (ho : IsOpen U) (ht : 0 < t) (s : Fin r → ℝ)
    (hs : ∀ i, 0 < s i ∧ s i < 1) (hm : StrictMono s) (A : Square r)
    (hA : A * Aᵀ = (2*t) • bridgeCovMatrix s) (x z : Space d) :
    kernel U t x z ≤ heatKernel t (x-z) * chance U s A x z := by
  obtain ⟨B, hB, hb⟩ := exists_grid_factor ho ht s hs hm
  rw [chance_factor_eq ho s A B (hA.trans hB.symm)]
  exact hb x z

end HeatDomain
