-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.GridProjection

/-! # The axial Gaussian bridge on a cycle of length 2N -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace PolyaHighDim.Cycle

variable {r N : ℕ}

local instance (p r : ℕ) : IsProbabilityMeasure (stdGaussMat p r) := by
  unfold stdGaussMat
  infer_instance

/-- The vertex half a cycle after `i`. -/
def opposite (i : Fin (2 * N)) : Fin (2 * N) :=
  ⟨(i.val + N) % (2 * N), Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- The centered coefficient of the increment `j` at vertex `i`. -/
def coeff (i j : Fin (2 * N)) : ℝ :=
  (if j < i then 2 else 0) - 2 * (i.val : ℝ) / (2 * N : ℕ)

/-- An axial position, with the mean increment removed to close the cycle. -/
def position (σ : ℝ) (i : Fin (2 * N)) (z : Euc r × (Fin (2 * N) → Fin r → ℝ)) :
    Euc r :=
  z.1 + (σ / Real.sqrt (2 * N : ℕ)) • ∑ j, coeff i j • WithLp.toLp 2 (z.2 j)

/-- Lebesgue base point and independent standard Gaussian increments. -/
def loopMeasure (r N : ℕ) : Measure (Euc r × (Fin (2 * N) → Fin r → ℝ)) :=
  volume.prod (stdGaussMat (2 * N) r)

/-- Lebesgue base point paired with its Gaussian translate. -/
def pairMeasure (r : ℕ) (σ : ℝ) : Measure (Euc r × Euc r) :=
  ((volume : Measure (Euc r)).prod (Measure.pi fun _ : Fin r => gaussianReal 0 1)).map
    (fun z => (z.1, z.1 + σ • WithLp.toLp 2 z.2))

@[fun_prop]
theorem measurable_position (σ : ℝ) (i : Fin (2 * N)) :
    Measurable (position (r := r) σ i) := by
  unfold position
  exact Continuous.measurable (by fun_prop)

/-- Translating the base point at a fixed matrix preserves the full product measure. -/
theorem measurePreserving_position_matrix (σ : ℝ) (i : Fin (2 * N)) :
    MeasurePreserving (fun z => (position σ i z, z.2))
      (loopMeasure r N) (loopMeasure r N) := by
  have h := (MeasurePreserving.id (stdGaussMat (2 * N) r)).skew_product
    (μc := (volume : Measure (Euc r))) (μd := volume)
    (g := fun W y => position σ i (y, W))
    ((measurable_position σ i).comp measurable_swap)
    (ae_of_all _ fun W => (measurePreserving_add_right volume
      ((σ / Real.sqrt (2 * N : ℕ)) • ∑ j, coeff i j • WithLp.toLp 2 (W j))).map_eq)
  exact Measure.measurePreserving_swap.comp (h.comp Measure.measurePreserving_swap)

/-- Each vertex has Lebesgue marginal. -/
theorem measurePreserving_position (σ : ℝ) (i : Fin (2 * N)) :
    MeasurePreserving (position σ i) (loopMeasure r N) volume := by
  exact (measurePreserving_fst (ν := stdGaussMat (2 * N) r)).comp
    (measurePreserving_position_matrix σ i)

private theorem transpose_law (p r : ℕ) :
    MeasurePreserving (fun W k j => W j k) (stdGaussMat p r) (stdGaussMat r p) := by
  let e := (MeasurableEquiv.curry (Fin r) (Fin p) ℝ).symm
  have ht : Measurable (fun (W : Fin p → Fin r → ℝ) k j => W j k) := by fun_prop
  refine ⟨ht, e.measurableEmbedding.map_injective ?_⟩
  rw [Measure.map_map e.measurable ht]
  trans Measure.pi (fun _ : Fin r × Fin p => gaussianReal 0 1)
  · refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply (e.measurable.comp ht) (MeasurableSet.univ_pi hs)]
    have hpre : (e ∘ (fun (W : Fin p → Fin r → ℝ) k j => W j k)) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun j => Set.univ.pi (fun k => s (k, j))) := by
      ext W
      simp [e, MeasurableEquiv.coe_curry_symm, Function.uncurry, Prod.forall]
      exact forall_comm
    rw [hpre, Fintype.prod_prod_type_right]
    simp only [stdGaussMat, Measure.pi_pi]
  · refine Measure.pi_eq fun s _ => ?_
    rw [e.map_apply]
    have hpre : e ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun k => Set.univ.pi (fun j => s (k, j))) := by
      ext W
      simp [e, MeasurableEquiv.coe_curry_symm, Function.uncurry, Prod.forall]
    rw [hpre, Fintype.prod_prod_type]
    simp only [stdGaussMat, Measure.pi_pi]

private theorem coeff_sub_sq (i k j : Fin (2 * N)) (h : k.val = i.val + N) :
    (coeff k j - coeff i j) ^ 2 = 1 := by
  have hN : 0 < N := by omega
  have hcenter : 2 * (k.val : ℝ) / (2 * N : ℕ) - 2 * (i.val : ℝ) / (2 * N : ℕ) = 1 := by
    rw [← sub_div, div_eq_iff (by positivity), h]
    push_cast
    ring
  unfold coeff
  rw [sub_sub_sub_comm, hcenter]
  simp only [Fin.lt_def]
  split_ifs <;> norm_num
  omega

private theorem opposite_coeff_sub_sq (i j : Fin (2 * N)) :
    (coeff (opposite i) j - coeff i j) ^ 2 = 1 := by
  by_cases hi : i.val < N
  · apply coeff_sub_sq
    exact Nat.mod_eq_of_lt (by omega)
  · rw [sub_sq_comm]
    apply coeff_sub_sq
    change i.val = (i.val + N) % (2 * N) + N
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private def weight (i j : Fin (2 * N)) : ℝ :=
  (coeff (opposite i) j - coeff i j) / Real.sqrt (2 * N : ℕ)

private theorem sum_weight_sq (i : Fin (2 * N)) :
    ∑ j, weight i j ^ 2 = 1 := by
  have hn : (0 : ℝ) < (2 * N : ℕ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  simp only [weight, div_pow, opposite_coeff_sub_sq, Real.sq_sqrt hn.le,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel hn.ne'

private def projection (i : Fin (2 * N)) (W : Fin (2 * N) → Fin r → ℝ) (k : Fin r) : ℝ :=
  ∑ j, weight i j * W j k

private theorem projection_law (i : Fin (2 * N)) :
    MeasurePreserving (projection i) (stdGaussMat (2 * N) r)
      (Measure.pi fun _ : Fin r => gaussianReal 0 1) := by
  have h : MeasurePreserving
      (fun (W : Fin r → Fin (2 * N) → ℝ) k => ∑ j, weight i j * W k j)
      (stdGaussMat r (2 * N)) (Measure.pi fun _ : Fin r => gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [grid_projection_map, sum_weight_sq, Real.sqrt_one]
    simp only [one_mul]
    exact Measure.map_id
  exact h.comp (transpose_law (2 * N) r)

private theorem position_opposite (σ : ℝ) (i : Fin (2 * N))
    (z : Euc r × (Fin (2 * N) → Fin r → ℝ)) :
    position σ (opposite i) z = position σ i z + σ • WithLp.toLp 2 (projection i z.2) := by
  rw [← sub_eq_iff_eq_add']
  unfold position
  rw [add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
  apply WithLp.ofLp_injective
  funext k
  simp only [← sub_smul, WithLp.ofLp_smul, WithLp.ofLp_sum,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, projection, weight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The joint law at opposite vertices is a Gaussian displacement of scale `σ`
from a Lebesgue base point. -/
theorem map_position_opposite (σ : ℝ) (i : Fin (2 * N)) :
    (loopMeasure r N).map (fun z => (position σ i z, position σ (opposite i) z)) =
      pairMeasure r σ := by
  have h := ((MeasurePreserving.id (volume : Measure (Euc r))).prod
    (projection_law (r := r) i)).comp (measurePreserving_position_matrix σ i)
  unfold pairMeasure
  rw [← h.map_eq, Measure.map_map (Continuous.measurable (by fun_prop)) h.measurable]
  simp only [position_opposite σ i]
  rfl

end PolyaHighDim.Cycle
