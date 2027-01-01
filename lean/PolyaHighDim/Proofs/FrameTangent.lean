-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.MixedVolume
public import PolyaHighDim.Proofs.FrameAverage

/-! Apply the same first mixed volume comparison to the outer sum and
the set with prescribed transverse depth. The only change in the
support bound is a constant shift and the width of the cube. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff Pointwise ENNReal InnerProductSpace
open Classical
namespace PolyaHighDim.ConvexBody
variable {d p : ℕ} {L : ℝ}

def normalMeasure (hM : MinkowskiFirst) {d : ℕ} (U : Set (Euc d)) : Measure (Euc d) :=
  if h : 2 ≤ d ∧ IsBoundedPosOpen U ∧ Convex ℝ U then
    Classical.choose (hM h.1 h.2.1 h.2.2)
  else 0

theorem normal_spec (hM : MinkowskiFirst) (hd : 2 ≤ d) {U : Set (Euc d)}
    (hU : IsBoundedPosOpen U) (hc : Convex ℝ U) :
    FirstVariation U (normalMeasure hM U) := by
  unfold normalMeasure
  rw [dite_eq_left (show 2 ≤ d ∧ IsBoundedPosOpen U ∧ Convex ℝ U from ⟨hd,hU,hc⟩)]
  exact Classical.choose_spec (hM hd hU hc)

theorem normal_unit (hM : MinkowskiFirst) {U : Set (Euc d)}
    (hU : IsBoundedPosOpen U) (hc : Convex ℝ U) :
    IsFiniteMeasure (normalMeasure hM U) ∧ ∀ᵐ ν ∂normalMeasure hM U, ‖ν‖ = 1 := by
  by_cases h : 2 ≤ d
  · exact ⟨(normal_spec hM h hU hc).finite, (normal_spec hM h hU hc).unit⟩
  simp [normalMeasure,h]
  infer_instance

def projection (hM : MinkowskiFirst) {d : ℕ} (U : Set (Euc d)) : Euc d → ℝ :=
  area (normalMeasure hM U)

theorem projection_average (hM : MinkowskiFirst) (hd : 1 ≤ d) {U : Set (Euc d)}
    (hU : IsBoundedPosOpen U) (hc : Convex ℝ U) (i : Fin d) :
    (∫ O : OrthGroup d, (projection hM U (actOrth O (EuclideanSpace.single i 1)))^2
      ∂haarProbOd d) ≤ surfaceArea U ^ 2 / (d : ℝ) := by
  by_cases hd2 : 2 ≤ d
  · have hm := normal_spec hM hd2 hU hc
    let _ := hm.finite
    rw [← hm.total]
    exact area_average hd _ hm.unit i
  simp only [projection, area, normalMeasure, hd2, false_and, ↓reduceDIte, integral_zero_measure,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
  positivity

theorem tangent (hM : MinkowskiFirst) (hd : 2 ≤ d) {U A : Set (Euc d)}
    (hU : IsBoundedPosOpen U) (hc : Convex ℝ U) (e : Fin 4 → Euc d) (b h : ℝ)
    (ha : Bornology.IsBounded A)
    (hbound : ∀ ν : Euc d, ‖ν‖ = 1 → ∀ x ∈ A,
      inner ℝ ν x ≤ supportAt (closure U) ν + b * (∑ i, |inner ℝ ν (e i)|) - h)
    (hne : A.Nonempty) :
    vol A ^ ((1:ℝ) / d) ≤ vol U ^ ((1:ℝ) / d) *
      (1 + (b * (∑ i, projection hM U (e i)) - h * surfaceArea U) / ((d:ℝ)*vol U)) := by
  let μ := normalMeasure hM U
  have hm : FirstVariation U μ := normal_spec hM hd hU hc
  let _ := hm.finite
  have hi (i : Fin 4) : Integrable (fun ν => |inner ℝ ν (e i)|) μ := by
    refine Integrable.of_bound (by fun_prop) ‖e i‖ ?_
    filter_upwards [hm.unit] with ν hν
    rw [Real.norm_eq_abs, abs_abs]
    simpa only [hν, one_mul] using abs_real_inner_le_norm ν (e i)
  have hi' := integrable_finsetSum Finset.univ (fun i _ => hi i)
  have hj := hm.support_integrable hU hc
  let g := fun ν => supportAt (closure U) ν + b * (∑ i, |inner ℝ ν (e i)|) - h
  have hg : Integrable g μ := (hj.add (hi'.const_mul b)).sub (integrable_const _)
  have ht := hm.compare ha hne hg (hm.unit.mono fun ν hν => hbound ν hν)
  have he : (∫ ν, g ν ∂μ) =
      d * vol U + b * (∑ i, projection hM U (e i)) - h * surfaceArea U := by
    unfold g
    erw [integral_sub (hj.add (hi'.const_mul b)) (integrable_const h),
      integral_add hj (hi'.const_mul b), hm.mass, integral_const_mul,
      integral_finsetSum _ (fun i _ => hi i), integral_const, smul_eq_mul, hm.total]
    rw [mul_comm (surfaceArea U)]
    rfl
  rw [he] at ht
  have hv := hU.isFiniteVolOpen.vol_pos
  have hpos : 0 < (d:ℝ)*vol U := by positivity
  apply le_of_mul_le_mul_right _ hpos
  refine ht.trans_eq ?_
  field_simp
  ring

end PolyaHighDim.ConvexBody
