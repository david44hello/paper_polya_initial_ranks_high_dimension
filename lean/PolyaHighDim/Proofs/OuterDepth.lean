-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.MixedVolume
public import Mathlib.Analysis.Normed.Group.Pointwise

/-! Support bounds for adding a rotated four-dimensional cube and taking
inner depth in the orthogonal complement of its span. -/

@[expose] public noncomputable section

open Set
open scoped Pointwise Matrix

namespace PolyaHighDim.ConvexBody

variable {d : ℕ}

/-- Support of the rotated four-dimensional cube of half-side one. -/
def width (hd : 5 ≤ d) (O : OrthGroup d) (ν : Euc d) : ℝ :=
  ∑ i : Fin 4, |inner ℝ ν (actOrth O (EuclideanSpace.single ⟨i.val, by omega⟩ 1))|

private theorem norm_rotate (O : OrthGroup d) (v : Euc d) : ‖actOrth O v‖ = ‖v‖ := by
  have hO : O.1ᵀ * O.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp O.2
  have hsq : (O.1.mulVec v.ofLp) ⬝ᵥ (O.1.mulVec v.ofLp) = v.ofLp ⬝ᵥ v.ofLp := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hO, Matrix.one_mulVec]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simpa only [actOrth, WithLp.ofLp_toLp, dotProduct, sq] using hsq

private theorem rotate_four (hd : 5 ≤ d) (O : OrthGroup d) (v : Euc d)
    (hv : ∀ i : Fin d, 4 ≤ i.val → v i = 0) :
    let j : Fin 4 → Fin d := fun i => ⟨i.val, by omega⟩
    actOrth O v = ∑ i : Fin 4, v (j i) • actOrth O (EuclideanSpace.single (j i) 1) := by
  intro j
  have hj : Function.Injective j := fun _ _ e => Fin.ext (congrArg (Fin.val (n := d)) e)
  have he : (∑ i : Fin 4, v (j i) • EuclideanSpace.single (j i) 1) = v := by
    refine (Fintype.sum_of_injective j hj _ (fun k => v k • EuclideanSpace.single k 1)
      ?_ (fun _ => rfl)).trans ?_
    · intro k hk
      have h4 : 4 ≤ k.val := le_of_not_gt fun h => hk ⟨⟨k.val, h⟩, rfl⟩
      rw [hv k h4, zero_smul]
    · simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  change O.1.toEuclideanLin v =
    ∑ i : Fin 4, v (j i) • O.1.toEuclideanLin (EuclideanSpace.single (j i) 1)
  simpa only [map_sum, map_smul] using congrArg O.1.toEuclideanLin he.symm

/-- The support increment from adding the rotated cube is at most its support. -/
theorem outer_support (hd : 5 ≤ d) {U : Set (Euc d)}
    (hU : IsBoundedPosOpen U) (hc : Convex ℝ U) (O : OrthGroup d) {L : ℝ} (hL : 0 ≤ L) :
    let Q := {v : Euc d | (∀ i : Fin 4, |v ⟨i.val, by omega⟩| ≤ L) ∧
                          (∀ i : Fin d, 4 ≤ i.val → v i = 0)}
    let A := closure U + (actOrth O '' Q)
    Bornology.IsBounded A ∧ ∀ ν : Euc d, ‖ν‖ = 1 → ∀ x ∈ A,
      inner ℝ ν x ≤ supportAt (closure U) ν + L * width hd O ν := by
  -- Keep the convexity hypothesis of the tangent inequality for its application at integration.
  let _ := hc
  intro Q A
  constructor
  · apply hU.2.1.closure.add
    refine isBounded_iff_forall_norm_le.mpr
      ⟨‖(WithLp.toLp 2 (fun _ : Fin d => L) : Euc d)‖, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    rw [norm_rotate]
    apply norm_le_norm_of_abs_le_abs
    intro i
    change |v i| ≤ |L|
    rw [abs_of_nonneg hL]
    by_cases hi : i.val < 4
    · exact hv.1 ⟨i.val, hi⟩
    · rwa [hv.2 i (le_of_not_gt hi), abs_zero]
  · rintro ν _ _ ⟨u, hu, _, ⟨v, hv, rfl⟩, rfl⟩
    rw [inner_add_right]
    refine add_le_add (le_support hU.2.1.isCompact_closure ν hu) ?_
    rw [rotate_four hd O v hv.2, inner_sum, width, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [real_inner_smul_right]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hv.1 i) (abs_nonneg _)

/-- Testing depth in the complementary coordinates gains the term `-h`. -/
theorem depth_support (hd : 5 ≤ d) {U : Set (Euc d)}
    (hU : IsBoundedPosOpen U) (hc : Convex ℝ U) (O : OrthGroup d) {L h : ℝ}
    (hL : 0 ≤ L) (hh : 0 ≤ h) :
    let Q := {v : Euc d | (∀ i : Fin 4, |v ⟨i.val, by omega⟩| ≤ L) ∧
                          (∀ i : Fin d, 4 ≤ i.val → v i = 0)}
    let Pball := {v : Euc d | (∀ i : Fin 4, v ⟨i.val, by omega⟩ = 0) ∧ ‖v‖ ≤ h}
    let Kh := {x : Euc d | ∀ v ∈ Pball, x + actOrth O v ∈ closure U + (actOrth O '' Q)}
    Bornology.IsBounded Kh ∧ ∀ ν : Euc d, ‖ν‖ = 1 → ∀ x ∈ Kh,
      inner ℝ ν x ≤ supportAt (closure U) ν + (L + h) * width hd O ν - h := by
  intro Q Pball Kh
  constructor
  · apply (outer_support hd hU hc O hL).1.subset
    intro x hx
    have hzero : (0 : Euc d) ∈ Pball := ⟨fun _ => rfl, by simpa using hh⟩
    simpa [actOrth] using hx 0 hzero
  · intro ν hν x hx
    rw [le_sub_iff_add_le]
    have hs := (outer_support hd hU hc O (add_nonneg hL hh)).2 ν hν (x + h • ν)
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hν,
      one_pow, mul_one] at hs
    apply hs
    -- In the frame of O, split hν into a tail t and a cube vector w - t.
    let w := actOrth O⁻¹ (h • ν)
    have hw : ‖w‖ = h := by
      unfold w
      rw [norm_rotate, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh, hν, mul_one]
    have hw' : actOrth O w = h • ν := by
      simp [w, actOrth, Matrix.mulVec_mulVec]
    let t : Euc d := WithLp.toLp 2 fun i => if i.val < 4 then 0 else w i
    have ht : t ∈ Pball := by
      refine ⟨fun i => ite_eq_left i.isLt, ?_⟩
      rw [← hw]
      apply norm_le_norm_of_abs_le_abs
      intro i
      change |if i.val < 4 then 0 else w i| ≤ |w i|
      split <;> simp
    obtain ⟨u, hu, _, ⟨v, hv, rfl⟩, he⟩ := Set.mem_add.mp (hx t ht)
    refine ⟨u, hu, _, ⟨v + (w - t), ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · intro i
      let k : Fin d := ⟨i.val, by omega⟩
      have htk : t k = 0 := ite_eq_left i.isLt
      change |v k + (w k - t k)| ≤ L + h
      rw [htk, sub_zero]
      refine (abs_add_le _ _).trans (add_le_add (hv.1 i) ?_)
      simpa only [Real.norm_eq_abs, hw] using PiLp.norm_apply_le w k
    · intro i hi
      have hti : t i = w i := ite_eq_right (not_lt.mpr hi)
      change v i + (w i - t i) = 0
      rw [hv.2 i hi, hti, sub_self, add_zero]
    · change u + O.1.toEuclideanLin (v + (w - t)) = _
      rw [map_add, map_sub, ← add_assoc]
      change u + actOrth O v + (actOrth O w - actOrth O t) = _
      rw [he, hw']
      abel

end PolyaHighDim.ConvexBody
