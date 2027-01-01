-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance

/-!
# Lower tails for the Gaussian grid norms (§4)

After transposing the Gaussian matrix, each squared row norm is a sum over
independent columns. Apply Chebyshev's inequality and sum the bounds over rows.
-/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PolyaHighDim

private abbrev gridGauss (r : ℕ) : Measure (Fin r → ℝ) :=
  Measure.pi (fun _ : Fin r => gaussianReal 0 1)

private lemma grid_uncurry (r p : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin r) (Fin p) ℝ).symm (stdGaussMat r p)
      (Measure.pi (fun _ : Fin r × Fin p => gaussianReal 0 1)) := by
  let e := (MeasurableEquiv.curry (Fin r) (Fin p) ℝ).symm
  refine ⟨e.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
  have hpre : e ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun k : Fin r => Set.univ.pi (fun c : Fin p => s (k, c))) := by
    ext W
    simp [e, MeasurableEquiv.coe_curry_symm, Prod.forall]
  rw [hpre, stdGaussMat, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun kc : Fin r × Fin p => gaussianReal 0 1 (s kc))).symm

private lemma grid_transpose (r p : ℕ) :
    MeasurePreserving (fun (W : Fin r → Fin p → ℝ) c k => W k c)
      (stdGaussMat r p) (stdGaussMat p r) := by
  have h := measurePreserving_arrowCongr'
    (fun _ : Fin r × Fin p => gaussianReal 0 1) (fun _ : Fin p × Fin r => gaussianReal 0 1)
    (Equiv.prodComm _ _) (MeasurableEquiv.refl ℝ) (fun _ => MeasurePreserving.id _)
  exact (grid_uncurry p r).symm.comp (h.comp (grid_uncurry r p))

section Product

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n : ℕ} {X : Fin n → Ω → ℝ}

private lemma grid_sum_memLp {q : ℝ≥0∞} (h : ∀ i, MemLp (X i) q μ) :
    MemLp (∑ i, fun ω : Fin n → Ω => X i (ω i)) q (Measure.pi fun _ => μ) :=
  memLp_finsetSum' _ fun i _ => (h i).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin n => μ) i)

private lemma grid_sum_integral (h : ∀ i, MemLp (X i) 2 μ) :
    (∫ ω, (∑ i, fun x : Fin n → Ω => X i (x i)) ω ∂(Measure.pi fun _ => μ)) =
      ∑ i, ∫ x, X i x ∂μ := by
  simp only [Finset.sum_apply]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ =>
      integral_comp_eval (μ := fun _ : Fin n => μ) (i := i) (h i).aestronglyMeasurable
  · exact fun i _ => ((h i).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => μ) i)).integrable (by norm_num)

/-- Chebyshev for a sum of independent copies, written with the factor `1 / p`
separate from the constant depending on the single observation. -/
private lemma grid_sum_lower_tail {f : Ω → ℝ} (hf : MemLp f 2 μ)
    {η : ℝ} (hη : 0 < η) {p : ℕ} (hp : 0 < (p : ℝ)) :
    (Measure.pi (fun _ : Fin p => μ)).real
      {ω | (∑ c, f (ω c)) < (p : ℝ) * ((∫ x, f x ∂μ) - η)} ≤
      variance f μ / η ^ 2 / (p : ℝ) := by
  let ν := Measure.pi (fun _ : Fin p => μ)
  let S := ∑ c : Fin p, fun ω : Fin p → Ω => f (ω c)
  have hS : MemLp S 2 ν := grid_sum_memLp (X := fun _ : Fin p => f) (fun _ => hf)
  have hmean : (∫ ω, S ω ∂ν) = (p : ℝ) * ∫ x, f x ∂μ := by
    dsimp only [S, ν]
    rw [grid_sum_integral (X := fun _ : Fin p => f) (fun _ => hf)]
    simp
  have hvar : variance S ν = (p : ℝ) * variance f μ := by
    dsimp only [S, ν]
    rw [variance_sum_pi (μ := fun _ : Fin p => μ) (X := fun _ => f) (fun _ => hf)]
    simp
  have hcheb := meas_ge_le_variance_div_sq hS (mul_pos hp hη)
  refine (measureReal_mono (s₂ := {ω | (p : ℝ) * η ≤ |S ω - ∫ x, S x ∂ν|}) ?_).trans ?_
  · intro ω hω
    change (∑ c, f (ω c)) < (p : ℝ) * ((∫ x, f x ∂μ) - η) at hω
    change (p : ℝ) * η ≤ |S ω - ∫ x, S x ∂ν|
    rw [hmean]
    refine le_trans ?_ (neg_le_abs _)
    simp only [S, Finset.sum_apply]
    linarith
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rw [ENNReal.toReal_ofReal (by positivity), hvar] at h
    exact h.trans_eq (by field_simp)

end Product

private def gridForm {r : ℕ} (a : Fin r → ℝ) : (Fin r → ℝ) → ℝ :=
  ∑ k, fun x => a k * x k

private lemma grid_form_sq_memLp {r : ℕ} (a : Fin r → ℝ) :
    MemLp (fun x => gridForm a x ^ 2) 2 (gridGauss r) := by
  have h4 : MemLp (gridForm a) (↑(4 : ℕ)) (gridGauss r) :=
    grid_sum_memLp (μ := gaussianReal 0 1) (X := fun k t => a k * t) fun k =>
      (memLp_id_gaussianReal' _ (by simp)).const_mul (a k)
  apply (memLp_two_iff_integrable_sq (h4.aemeasurable.pow_const 2).aestronglyMeasurable).2
  simpa only [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.norm_eq_abs, sq_abs] using
    h4.integrable_norm_pow'

private lemma grid_form_sq_integral {r : ℕ} (a : Fin r → ℝ) :
    (∫ x, gridForm a x ^ 2 ∂(gridGauss r)) = ∑ k, a k ^ 2 := by
  have h : ∀ k, MemLp (fun t => a k * t) 2 (gaussianReal 0 1) :=
    fun k => (memLp_id_gaussianReal' 2 (by simp)).const_mul (a k)
  have hmean : (∫ x, gridForm a x ∂(gridGauss r)) = 0 := by
    rw [gridForm, grid_sum_integral (X := fun k t => a k * t) h]
    exact Finset.sum_eq_zero fun k _ => by
      rw [integral_const_mul (a k) (fun t => t), integral_id_gaussianReal, mul_zero]
  have hm : AEMeasurable (gridForm a) (gridGauss r) :=
    (grid_sum_memLp (X := fun k t => a k * t) h).aemeasurable
  rw [← variance_of_integral_eq_zero hm hmean, gridForm,
    variance_sum_pi (μ := fun _ : Fin r => gaussianReal 0 1) (X := fun k t => a k * t) h]
  exact Finset.sum_congr rfl fun k _ => by
    rw [variance_const_mul (a k) (fun t => t), variance_fun_id_gaussianReal]
    simp

private lemma grid_row_lower_tail {r p : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (j : Fin r)
    {η : ℝ} (hη : 0 < η) (hp : 0 < (p : ℝ)) :
    (stdGaussMat r p).real
      {W | ‖matVecApply A W j‖ ^ 2 < (p : ℝ) * ((∑ k, A j k ^ 2) - η)} ≤
      variance (fun x => gridForm (A j) x ^ 2) (gridGauss r) / η ^ 2 / (p : ℝ) := by
  let B : Set (Fin p → Fin r → ℝ) :=
    {V | (∑ c, gridForm (A j) (V c) ^ 2) < (p : ℝ) * ((∑ k, A j k ^ 2) - η)}
  have hB : (stdGaussMat p r).real B ≤
      variance (fun x => gridForm (A j) x ^ 2) (gridGauss r) / η ^ 2 / (p : ℝ) := by
    have h := grid_sum_lower_tail (grid_form_sq_memLp (A j)) hη hp
    rw [grid_form_sq_integral] at h
    exact h
  have hpre : {W | ‖matVecApply A W j‖ ^ 2 < (p : ℝ) * ((∑ k, A j k ^ 2) - η)} =
      (fun (W : Fin r → Fin p → ℝ) c k => W k c) ⁻¹' B := by
    ext W
    simp [EuclideanSpace.real_norm_sq_eq, matVecApply, B, gridForm, Finset.sum_apply]
  rw [hpre]
  refine le_trans ?_ hB
  exact ENNReal.toReal_mono (by unfold stdGaussMat; finiteness)
    ((grid_transpose r p).measure_preimage_le B)

/-- With high probability, every squared row norm of `A W` is at least
`p` times the corresponding squared row norm of `A` minus `p * η`. -/
theorem grid_norm_tail {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, (stdGaussMat r p).real
      {W | ∃ j, ‖matVecApply A W j‖ ^ 2 < (p : ℝ) * ((∑ k, A j k ^ 2) - η)} ≤ ε := by
  let C := ∑ j, variance (fun x => gridForm (A j) x ^ 2) (gridGauss r) / η ^ 2
  have hlim := (tendsto_natCast_atTop_atTop.const_div_atTop C).eventually (gt_mem_nhds hε)
  apply eventually_atTop.1
  filter_upwards [eventually_gt_atTop 0, hlim] with p hp hbound
  change C / (p : ℝ) < ε at hbound
  rw [Set.ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans (le_trans ?_ hbound.le)
  dsimp only [C]
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun j _ => grid_row_lower_tail A j hη (by positivity)

end PolyaHighDim
