-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HeatDomain.FiniteVolume
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

open Real
variable {γ E : ℝ}

open Classical in
def rieszMean (γ : ℝ) (U : Set (Space d)) (E : ℝ) : ℝ :=
  if U = ∅ then 0 else ∑' k, max (E - eigenvalue U k) 0 ^ γ

theorem hasSum_riesz (hd : 1 ≤ d) (ho : IsOpen U) (hne : U.Nonempty)
    (hv : volume U ≠ ⊤) (hγ : 0 < γ) (E : ℝ) :
    HasSum (fun k => max (E - eigenvalue U k) 0 ^ γ) (rieszMean γ U E) := by
  rw [rieszMean, ite_eq_right hne.ne_empty]
  apply Summable.hasSum
  obtain ⟨N,hN⟩ := ((eigenvalue_atTop hd ho hne hv).eventually_ge_atTop E).exists_forall_of_atTop
  refine summable_of_ne_finset_zero (s := Finset.range N) (fun k hk => ?_)
  rw [max_eq_right (sub_nonpos.mpr (hN k (le_of_not_gt (mt Finset.mem_range.mpr hk)))),
    Real.zero_rpow hγ.ne']

theorem power_gap {a b : ℝ} (hγ : 1 ≤ γ) (hb : 0 ≤ b) (hba : b ≤ a) (haE : a ≤ E) :
    a ^ γ - b ^ γ ≤ γ * E ^ (γ-1) * (a-b) := by
  have hγ' : 0 < γ := by linarith
  rcases eq_or_lt_of_le (hb.trans hba) with h0|ha
  · have h : b = 0 := le_antisymm (hba.trans_eq h0.symm) hb
    simp [← h0, h]
  have hh := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ b / a - 1 by linarith [div_nonneg hb ha.le]) hγ
  rw [show 1 + (b/a - 1) = b/a by ring, Real.div_rpow hb ha.le] at hh
  have hp := (le_div_iff₀ (Real.rpow_pos_of_pos ha γ)).mp hh
  refine le_trans (b := γ * a ^ (γ-1) * (a-b)) ?_ ?_
  · rw [Real.rpow_sub_one ha.ne']
    have he : γ * (a ^ γ / a) * (a-b) = a ^ γ - (1 + γ * (b/a - 1)) * a ^ γ := by
      field_simp
      ring
    rw [he]
    exact sub_le_sub_left hp _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow ha.le haE (sub_nonneg.mpr hγ)) hγ'.le) (sub_nonneg.mpr hba)

theorem ramp_gap {a b : ℝ} (hab : a ≤ b) (ht : 0 < t) (E : ℝ) :
    max (E-a) 0 - max (E-b) 0 ≤ exp (t*E) / t * (exp (-t*a) - exp (-t*b)) := by
  have hdecr : exp (-t*b) ≤ exp (-t*a) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hab (neg_nonpos.mpr ht.le))
  by_cases hea : E ≤ a
  · rw [max_eq_right (sub_nonpos.mpr hea), max_eq_right (sub_nonpos.mpr (hea.trans hab)), sub_self]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hdecr)
  let c := min b E
  have hac : a ≤ c := le_min hab (le_of_not_ge hea)
  have hce : c ≤ E := min_le_right _ _
  have hcb : c ≤ b := min_le_left _ _
  have he : max (E-a) 0 - max (E-b) 0 = c-a := by
    rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hea))]
    unfold c
    rcases le_total b E with h|h
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
    rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), sub_zero]
  rw [he, div_mul_eq_mul_div, le_div_iff₀ ht]
  calc
    _ ≤ exp (t*(c-a)) - 1 := by linarith [Real.add_one_le_exp (t*(c-a))]
    _ = exp (t*c) * (exp (-t*a) - exp (-t*c)) := by
      rw [mul_sub (exp (t*c)), ← Real.exp_add, ← Real.exp_add, show t*c + -t*c = 0 by ring,
        show t*c + -t*a = t*(c-a) by ring, Real.exp_zero]
    _ ≤ _ := by
      have hca : exp (-t*c) ≤ exp (-t*a) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hac (neg_nonpos.mpr ht.le))
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hce ht.le))
        (sub_le_sub_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left hcb (neg_nonpos.mpr ht.le))) _)
        (sub_nonneg.mpr hca) (Real.exp_pos _).le

/-- Transfer a heat trace gap into a Riesz gap with no regularity of either boundary. -/
theorem riesz_gap_le_heat_gap (hd : 1 ≤ d) (hu : IsOpen U) (hv : IsOpen V)
    (hne : U.Nonempty) (hUV : U ⊆ V) (hvol : volume V ≠ ⊤)
    (ht : 0 < t) (hE : 0 ≤ E) (hγ : 1 ≤ γ) :
    rieszMean γ V E - rieszMean γ U E ≤
      (γ * E ^ (γ-1) * (exp (t*E) / t)) * (heatTrace V t - heatTrace U t) := by
  have he := hne.mono hUV
  have hγ' : 0 < γ := by linarith
  have hfin := ne_top_of_le_ne_top hvol (measure_mono hUV)
  have hL := (hasSum_riesz hd hv he hvol hγ' E).sub (hasSum_riesz hd hu hne hfin hγ' E)
  have hR := (hasSum_heatTrace hd hv he hvol ht).sub (hasSum_heatTrace hd hu hne hfin ht)
  rw [heatTrace_eq_integral hd hv hvol ht, heatTrace_eq_integral hd hu hfin ht]
  refine hasSum_le (fun k => ?_) hL (hR.mul_left (γ * E ^ (γ-1) * (exp (t*E) / t)))
  have h := eigenvalue_mono_domain hd hu hne hUV k
  refine (power_gap hγ (le_max_right _ _) (max_le_max (sub_le_sub_left h E) (le_refl 0))
      (max_le (sub_le_self _ (eigenvalue_nonneg hd hv he k)) hE)).trans ?_
  rw [mul_assoc (γ * E ^ (γ-1))]
  exact mul_le_mul_of_nonneg_left (ramp_gap h ht E) (by positivity)

end HeatDomain
