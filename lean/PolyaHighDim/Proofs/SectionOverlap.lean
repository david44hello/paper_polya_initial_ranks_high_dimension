-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.FrameTangent
public import PolyaHighDim.Proofs.OuterDepth
public import PolyaHighDim.Proofs.ConvexRange

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped Pointwise InnerProductSpace

namespace PolyaHighDim.ConvexBody

/-- The overlap estimate of §7.3 for a convex section enlarged by a rotated four-cube. -/
theorem section_overlap (hM : MinkowskiFirst) {m : ℕ} (hd : 5 ≤ m) {U : Set (Euc m)}
    (hU : IsBoundedPosOpen U) (hc : Convex ℝ U) (O : OrthGroup m) {s : ℝ} (hs : 0 ≤ s)
    (z : Euc m) :
    let M := ∑ i : Fin 4, projection hM U (actOrth O (EuclideanSpace.single ⟨i.val, by omega⟩ 1))
    let Q := {v : Euc m | (∀ i : Fin 4, |v ⟨i.val, by omega⟩| ≤ s) ∧
                          (∀ i : Fin m, 4 ≤ i.val → v i = 0)}
    let W := closure U + (actOrth O '' Q)
    vol (W ∩ translateSet W (-z)) ≤
      vol U * Real.exp ((s * M - projection hM U z / 2) / vol U) := by
  intro M Q W
  have hv := hU.isFiniteVolOpen.vol_pos
  rcases (W ∩ translateSet W (-z)).eq_empty_or_nonempty with hempty | hne
  · rw [hempty, show vol (∅ : Set (Euc m)) = 0 by simp [vol]]
    exact mul_nonneg hv.le (Real.exp_pos _).le
  obtain ⟨hb, hsup⟩ := outer_support hd hU hc O hs
  -- The translated overlap consists of midpoints of segments with both endpoints in W.
  let t := (1 / 2 : ℝ) • z
  let A := translateSet (W ∩ translateSet W (-z)) t
  have ha : Bornology.IsBounded A := by
    refine (hb.add (Bornology.isBounded_singleton (x := t))).subset ?_
    intro x hx
    exact ⟨x - t, hx.1, t, rfl, sub_add_cancel x t⟩
  have hn : A.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x + t, by change x + t - t ∈ W ∩ translateSet W (-z); rwa [add_sub_cancel_right]⟩
  let g := fun ν => supportAt (closure U) ν + s * width hd O ν - |inner ℝ ν z| / 2
  have hbound (ν : Euc m) (hν : ‖ν‖ = 1) (x : Euc m) (hx : x ∈ A) :
      inner ℝ ν x ≤ g ν := by
    have hl := hsup ν hν (x - t) hx.1
    have hr := hsup ν hν (x - t - -z) hx.2
    simp only [t, inner_sub_right, inner_neg_right, real_inner_smul_right] at hl hr
    unfold g
    rcases le_total 0 (inner ℝ ν z) with hz | hz
    · rw [abs_of_nonneg hz]
      linarith only [hr]
    · rw [abs_of_nonpos hz]
      linarith only [hl]
  -- Integrate the support majorant against the first variation of U.
  let μ := normalMeasure hM U
  have hm : FirstVariation U μ := normal_spec hM (by omega) hU hc
  let _ := hm.finite
  have hi (v : Euc m) : Integrable (fun ν => |inner ℝ ν v|) μ := by
    refine Integrable.of_bound (by fun_prop) ‖v‖ ?_
    filter_upwards [hm.unit] with ν hν
    rw [Real.norm_eq_abs, abs_abs]
    simpa only [hν, one_mul] using abs_real_inner_le_norm ν v
  let e := fun i : Fin 4 => actOrth O (EuclideanSpace.single ⟨i.val, by omega⟩ 1)
  have hw : Integrable (width hd O) μ := integrable_finsetSum Finset.univ (fun i _ => hi (e i))
  have hk := hm.support_integrable hU hc
  have hg : Integrable g μ := (hk.add (hw.const_mul s)).sub ((hi z).div_const 2)
  have ht := hm.compare ha hn hg (hm.unit.mono fun ν hν => hbound ν hν)
  have he : (∫ ν, g ν ∂μ) = m * vol U + s * M - projection hM U z / 2 := by
    unfold g
    erw [integral_sub (hk.add (hw.const_mul s)) ((hi z).div_const 2),
      integral_add hk (hw.const_mul s), hm.mass, integral_const_mul,
      integral_finsetSum _ (fun i _ => hi (e i)), integral_div]
    rfl
  rw [he, show vol A = vol (W ∩ translateSet W (-z)) from vol_translateSet _ _] at ht
  -- Normalize the root bound, then raise to the dimension.
  let a := (s * M - projection hM U z / 2) / vol U
  have hroot : vol (W ∩ translateSet W (-z)) ^ ((1 : ℝ) / m) ≤
      vol U ^ ((1 : ℝ) / m) * (1 + a / m) := by
    apply le_of_mul_le_mul_right _ (show 0 < (m : ℝ) * vol U by positivity)
    refine ht.trans_eq ?_
    unfold a
    field_simp
    ring
  have hy : 0 ≤ vol (W ∩ translateSet W (-z)) := ENNReal.toReal_nonneg
  have hnn := (Real.rpow_nonneg hy _).trans hroot
  have hbase : 0 ≤ 1 + a / m := nonneg_of_mul_nonneg_right hnn (Real.rpow_pos_of_pos hv _)
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hy _) hroot m
  rw [one_div, Real.rpow_inv_natCast_pow hy (by omega), mul_pow,
    Real.rpow_inv_natCast_pow hv.le (by omega)] at hpow
  exact hpow.trans (mul_le_mul_of_nonneg_left (one_add_div_pow_le_exp (by omega) hbase) hv.le)

end PolyaHighDim.ConvexBody
