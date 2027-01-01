-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HeatDomain.FiniteBridge
public import HeatDomain.MatrixRoot
public import HeatDomain.Slice

@[expose] public noncomputable section
open MeasureTheory Set ProbabilityTheory Bornology
open scoped Matrix ENNReal
open Classical
namespace HeatDomain
variable {d p k r : ℕ} {U : Set (Space d)} {t : ℝ}

def sectionShift (hpk : p+k=d) (O : OrthGroup d) (v : Space p) :=
  actOrth O (embedFirst d p (hpk ▸ Nat.le_add_right p k) v)

theorem continuous_sectionShift (hpk : p+k=d) (O : OrthGroup d) :
    Continuous (sectionShift hpk O) := by
  have he : sectionShift hpk O =
      fun v => actOrth O (pairCoord hpk v 0) - actOrth O (pairCoord hpk 0 0) := by
    ext v : 1
    simpa [sectionShift] using
      (eq_sub_iff_add_eq'.mpr (actOrth_pairCoord_add hpk O 0 0 v).symm)
  rw [he]
  exact (continuous_affineSlice_map hpk O 0).sub continuous_const

def stay (hpk : p+k=d) (O : OrthGroup d) (U : Set (Space d)) (A : Square r)
    (x : Space d) : ℝ :=
  ∫ W : Fin r → Fin p → ℝ,
    (if ∀ j, x + sectionShift hpk O (matVecApply A W j) ∈ U then (1:ℝ) else 0)
    ∂stdGaussMat r p

theorem stay_rows (hpk : p+k=d) (O : OrthGroup d) (U : Set (Space d))
    (A : Square r) (x : Space d) :
    stay hpk O U A x =
      ∫ W : Rows r p,
        (if ∀ j, x + sectionShift hpk O (∑ l, A j l • W l) ∈ U then (1:ℝ) else 0)
        ∂normals r p :=
  integral_matVecApply_stdGaussMat A (fun w : Fin r → Space p =>
    if ∀ j, x + sectionShift hpk O (w j) ∈ U then (1:ℝ) else 0)

theorem stay_measurable (hpk : p+k=d) (O : OrthGroup d) (ho : IsOpen U) (A : Square r) :
    Measurable (stay hpk O U A) := by
  rw [funext (stay_rows hpk O U A)]
  refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right ?_)
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry
  refine Measurable.ite ?_ measurable_const measurable_const
  apply IsOpen.measurableSet
  rw [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun j => ho.preimage ?_
  exact continuous_fst.add ((continuous_sectionShift hpk O).comp
    (show Continuous (fun w : Space d × Rows r p => ∑ l, A j l • w.2 l) by fun_prop))

theorem stay_bounds (hpk : p+k=d) (O : OrthGroup d) (U : Set (Space d)) (A : Square r)
    (x : Space d) : 0 ≤ stay hpk O U A x ∧ stay hpk O U A x ≤ 1 := by
  rw [stay_rows]
  refine ⟨integral_nonneg (fun _ => by split <;> simp), ?_⟩
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans (by simp)
  exact Filter.Eventually.of_forall fun _ => by split <;> simp

theorem chance_on_slice (hpk : p+k=d) (O : OrthGroup d) (U : Set (Space d)) (A : Square r)
    (s : Fin r → ℝ) (x : Space p) (y : Space k) :
    chance (affineSlice hpk O U y) s A x x = stay hpk O U A (actOrth O (pairCoord hpk x y)) := by
  rw [stay_rows]
  have he (a : ℝ) : between a x x = x := by
    unfold between
    rw [← add_smul, sub_add_cancel, one_smul]
  unfold chance
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [visits, he, affineSlice, mem_ofPred_eq, actOrth_pairCoord_add, sectionShift]
  split
  · next h => exact (ite_eq_left h).symm
  · next h => exact (ite_eq_right h).symm

theorem trace_slice_le (hpk : p+k=d) (hp : 1 ≤ p) (O : OrthGroup d)
    (ho : IsOpen U) (hb : IsBounded U) (ht : 0 < t)
    (s : Fin r → ℝ) (hs : ∀ i, 0 < s i ∧ s i < 1) (hm : StrictMono s)
    (y : Space k) :
    (4 * Real.pi * t) ^ ((p:ℝ)/2) * heatTrace (affineSlice hpk O U y) t ≤
      ∫ x in affineSlice hpk O U y,
        stay hpk O U (psdSqrt ((2*t) • bridgeCovMatrix s)) (actOrth O (pairCoord hpk x y)) := by
  let S := affineSlice hpk O U y
  have hsO : IsOpen S := isOpen_affineSlice hpk O ho y
  have hv : volume S ≠ ⊤ := (isBounded_affineSlice hpk O hb y).measure_lt_top.ne
  let A := psdSqrt ((2*t) • bridgeCovMatrix s)
  obtain ⟨B, hB, _⟩ := exists_grid_factor hsO ht s hs hm
  have hA : A * Aᵀ = (2*t) • bridgeCovMatrix s := psdSqrt_mul_transpose_of_factor B hB
  let F := fun x => stay hpk O U A (actOrth O (pairCoord hpk x y))
  have hi : IntegrableOn F S := by
    have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using (lt_top_iff_ne_top.mpr hv)⟩
    have hmeas : Measurable F :=
      (stay_measurable hpk O ho A).comp (continuous_affineSlice_map hpk O y).measurable
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
    obtain ⟨h1,h2⟩ := stay_bounds hpk O U A (actOrth O (pairCoord hpk x y))
    rwa [Real.norm_eq_abs, abs_of_nonneg h1]
  rw [heatTrace_eq_integral hp hsO hv ht, ← integral_const_mul]
  refine integral_mono ((integrable_diag hsO hv ht).const_mul _) hi fun x => ?_
  have he := grid_upper hsO ht s hs hm A hA x x
  have hpos : 0 < (4 * Real.pi * t) ^ ((p:ℝ)/2) := by positivity
  rw [chance_on_slice hpk O U A s x y, TauCeti.heatKernel_apply, sub_self, norm_zero,
    show Module.finrank ℝ (Space p) = p from finrank_euclideanSpace_fin, neg_div,
    Real.rpow_neg (by positivity)] at he
  apply (le_inv_mul_iff₀ hpos).mp
  simpa [F] using he

end HeatDomain
