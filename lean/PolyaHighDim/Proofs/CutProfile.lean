-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public noncomputable section

open Filter
open scoped ContDiff Gradient Topology

namespace PolyaHighDim

/-- A smooth cutoff around a closed ball, with a uniform bound on the rescaled gradient. -/
theorem cut_profile (d : ℕ) (hd : 2 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (p : Euc d) (h : ℝ), 0 < h →
      ∃ χ : Euc d → ℝ, ContDiff ℝ ∞ χ ∧ Disjoint (tsupport χ) (Metric.closedBall p h) ∧
        (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x, ‖∇ χ x‖ ^ 2 ≤ K / h ^ 2) ∧
        (∀ x, 2 * h < ‖x - p‖ → χ x = 1 ∧ ∇ χ x = 0) := by
  have _ := hd -- The construction works in every dimension.
  let b : ContDiffBump (0 : Euc d) := ⟨5 / 4, 2, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨C, hC⟩ := hb.lipschitzWith_of_hasCompactSupport b.hasCompactSupport (by simp)
  refine ⟨(C : ℝ) ^ 2 + 1, by positivity, ?_⟩
  intro p h hh
  let T (x : Euc d) := h⁻¹ • (x - p)
  let χ (x : Euc d) := 1 - b (T x)
  have hT : ContDiff ℝ ∞ T := by
    unfold T
    fun_prop
  have hdist (x : Euc d) : dist (T x) 0 = ‖x - p‖ / h := by
    unfold T
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hh, div_eq_inv_mul]
  refine ⟨χ, contDiff_const.sub (hb.comp hT), ?_, ?_, ?_, ?_⟩
  · -- The inner plateau extends past the closed ball, so even the support closure misses it.
    refine Set.disjoint_left.mpr fun x hx hball => ?_
    have hin : T x ∈ Metric.ball 0 b.rIn := by
      rw [Metric.mem_ball, hdist]
      exact lt_of_le_of_lt ((div_le_one hh).mpr (mem_closedBall_iff_norm.mp hball))
        (show (1 : ℝ) < 5 / 4 by norm_num)
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [(b.eventuallyEq_one_of_mem_ball hin).comp_tendsto
      hT.continuous.continuousAt] with y hy
    exact sub_eq_zero.mpr hy.symm
  · intro x
    exact ⟨sub_nonneg.mpr b.le_one, sub_le_self _ b.nonneg⟩
  · intro x
    have hgrad : ‖∇ χ x‖ ≤ (C : ℝ) / h := by
      rw [gradient, LinearIsometryEquiv.norm_map]
      apply norm_fderiv_le_of_lip' ℝ (div_nonneg C.coe_nonneg hh.le)
      refine Eventually.of_forall fun y => ?_
      calc
        ‖χ y - χ x‖ = ‖b (T y) - b (T x)‖ := by
          dsimp only [χ]
          rw [sub_sub_sub_cancel_left, norm_sub_rev]
        _ ≤ C * ‖T y - T x‖ := hC.norm_sub_le _ _
        _ = (C : ℝ) / h * ‖y - x‖ := by
          dsimp only [T]
          rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv, Real.norm_eq_abs,
            abs_of_pos hh, div_eq_mul_inv, mul_assoc]
    calc
      ‖∇ χ x‖ ^ 2 ≤ ((C : ℝ) / h) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgrad 2
      _ = (C : ℝ) ^ 2 / h ^ 2 := div_pow _ _ _
      _ ≤ ((C : ℝ) ^ 2 + 1) / h ^ 2 :=
        div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg h)
  · intro x hx
    have hout : T x ∉ tsupport (b : Euc d → ℝ) := by
      rw [b.tsupport_eq, Metric.mem_closedBall, hdist, not_le]
      exact (lt_div_iff₀ hh).mpr hx
    have he : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hout).comp_tendsto
        hT.continuous.continuousAt] with y hy
      change b (T y) = 0 at hy
      exact sub_eq_self.mpr hy
    exact ⟨he.eq_of_nhds, he.gradient_eq.trans (gradient_fun_const x 1)⟩

/-- Multiplying by the cutoff gives a test function on the domain with the ball removed. -/
theorem cut_mem {d : ℕ} {U : Set (Euc d)} {f χ : Euc d → ℝ} {p : Euc d} {h : ℝ}
    (hf : f ∈ testFunctions U) (hc : ContDiff ℝ ∞ χ)
    (hdis : Disjoint (tsupport χ) (Metric.closedBall p h)) :
    χ * f ∈ testFunctions (U \ Metric.closedBall p h) := by
  refine ⟨hc.mul hf.1, hf.2.1.mul_left, ?_⟩
  intro x hx
  exact ⟨hf.2.2 (tsupport_mul_subset_right (f := χ) (g := f) hx),
    Set.disjoint_left.mp hdis (tsupport_mul_subset_left (f := χ) (g := f) hx)⟩

end PolyaHighDim
