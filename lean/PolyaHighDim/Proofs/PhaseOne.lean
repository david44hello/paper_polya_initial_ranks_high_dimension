-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.SharedEvolution

/-!
# A weighted bound for the two phases at time one

Split the backward evolution into `exp 1 • f` and its spectral residual.
The Gaussian supplies the weight on the first term, while the second
term only needs the uniform bound on the kernel.
-/

@[expose] public noncomputable section

open MeasureTheory TauCeti HeatDomain HeatDomain.LowModes

namespace PolyaHighDim

variable {d : ℕ} {U : Set (Euc d)}

/-- Four copies of the elementary exponential bound absorb the fourth power. -/
private theorem phase_one_tail (hd : 2 ≤ d) (y : Euc d) :
    heatKernel 1 y ≤ (4 * Real.pi)⁻¹ * 3 ^ 4 / (1 + ‖y‖) ^ 4 := by
  have hA : (4 * Real.pi * 1) ^ (-(Module.finrank ℝ (Euc d) : ℝ) / 2) ≤
      (4 * Real.pi)⁻¹ := by
    simp only [mul_one, Euc, finrank_euclideanSpace_fin]
    rw [← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi])
    linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  have h : 1 + ‖y‖ ≤ 3 * Real.exp (‖y‖ ^ 2 / 16) := by
    nlinarith only [sq_nonneg (3 * ‖y‖ - 8), Real.add_one_le_exp (‖y‖ ^ 2 / 16)]
  rw [le_div_iff₀ (by positivity), heatKernel_apply, mul_assoc]
  refine mul_le_mul hA ?_ (by positivity) (by positivity)
  calc
    _ ≤ Real.exp (-‖y‖ ^ 2 / (4 * 1)) * (3 * Real.exp (‖y‖ ^ 2 / 16)) ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 4) (Real.exp_pos _).le
    _ = 3 ^ 4 := by
      rw [mul_pow, ← Real.exp_mul_natCast, mul_left_comm, ← Real.exp_add]
      rw [show -‖y‖ ^ 2 / (4 * 1) + ‖y‖ ^ 2 / 16 * (↑(4 : ℕ) : ℝ) = 0 by
        push_cast; ring, Real.exp_zero, mul_one]

private theorem phase_one_pointwise {C : ℝ} (hC : 0 < C) (y : Euc d)
    (hy : heatKernel 1 y ≤ C / (1 + ‖y‖) ^ 4)
    (u v σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    heatKernel 1 y * (max (σ * u) 0) ^ 2 ≤
      2 * C * (Real.exp 1 ^ 2 * (v ^ 2 / (1 + ‖y‖) ^ 4) + (u - Real.exp 1 * v) ^ 2) := by
  have hbound : heatKernel 1 y ≤ C :=
    hy.trans (div_le_self hC.le (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg y))))
  have hmax : max (σ * u) 0 ≤ |u| := by
    refine max_le ?_ (abs_nonneg _)
    rcases hσ with rfl | rfl
    · simpa using le_abs_self u
    · simpa using neg_le_abs u
  have hsq : (max (σ * u) 0) ^ 2 ≤ u ^ 2 :=
    (pow_le_pow_left₀ (le_max_right _ _) hmax 2).trans_eq (sq_abs u)
  have hsplit : u ^ 2 ≤ 2 * ((Real.exp 1 * v) ^ 2 + (u - Real.exp 1 * v) ^ 2) := by
    calc
      _ = (Real.exp 1 * v + (u - Real.exp 1 * v)) ^ 2 := by ring
      _ ≤ _ := add_sq_le
  calc
    _ ≤ heatKernel 1 y * (2 * ((Real.exp 1 * v) ^ 2 + (u - Real.exp 1 * v) ^ 2)) :=
      mul_le_mul_of_nonneg_left (hsq.trans hsplit) (heatKernel_pos one_pos _).le
    _ = 2 * (heatKernel 1 y * (Real.exp 1 * v) ^ 2 +
        heatKernel 1 y * (u - Real.exp 1 * v) ^ 2) := by ring
    _ ≤ 2 * (C / (1 + ‖y‖) ^ 4 * (Real.exp 1 * v) ^ 2 +
        C * (u - Real.exp 1 * v) ^ 2) := by gcongr
    _ = _ := by ring

private theorem phase_one_integral {C : ℝ} (hC : 0 < C)
    (htail : ∀ y : Euc d, heatKernel 1 y ≤ C / (1 + ‖y‖) ^ 4)
    (p : Euc d) (f g : L2On volume U) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (∫ x in U, heatKernel 1 (x - p) * (max (σ * g x) 0) ^ 2) ≤
      2 * C * (Real.exp 1 ^ 2 * (∫ x in U, f x ^ 2 / (1 + ‖x - p‖) ^ 4) +
        ‖g - Real.exp 1 • f‖ ^ 2) := by
  let r := g - Real.exp 1 • f
  let w := fun x => f x ^ 2 / (1 + ‖x - p‖) ^ 4
  let a := fun x => heatKernel 1 (x - p) * (max (σ * g x) 0) ^ 2
  let b := fun x => 2 * C * (Real.exp 1 ^ 2 * w x + r x ^ 2)
  have hw : Integrable w (volume.restrict U) := by
    refine (Lp.memLp f).integrable_sq.mono_nonneg ?_ ?_ ?_
    · have hc : Continuous (fun x : Euc d => (1 + ‖x - p‖) ^ 4) := by fun_prop
      exact (((Lp.memLp f).integrable_sq.aemeasurable).div
        hc.aemeasurable).aestronglyMeasurable
    · exact ae_of_all _ fun x => by dsimp [w]; positivity
    · exact ae_of_all _ fun x =>
        div_le_self (sq_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  have hr := (Lp.memLp r).integrable_sq
  have hb : Integrable b (volume.restrict U) :=
    ((hw.const_mul (Real.exp 1 ^ 2)).add hr).const_mul (2 * C)
  have hab : a ≤ᵐ[volume.restrict U] b := by
    filter_upwards [Lp.coeFn_sub g (Real.exp 1 • f), Lp.coeFn_smul (Real.exp 1) f]
      with x hx hx'
    simp only [a, b, w, r, hx, Pi.sub_apply, hx', Pi.smul_apply, smul_eq_mul]
    exact phase_one_pointwise hC (x - p) (htail _) (g x) (f x) σ hσ
  have ha : Integrable a (volume.restrict U) := by
    refine hb.mono_nonneg ?_ ?_ hab
    · have hk : Continuous (fun x : Euc d => heatKernel 1 (x - p)) :=
        (contDiff_heatKernel (k := 1) 1).continuous.comp (continuous_id.sub continuous_const)
      have hs : Continuous (fun z : ℝ => (max (σ * z) 0) ^ 2) := by fun_prop
      exact hk.aestronglyMeasurable.mul
        (hs.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g))
    · exact ae_of_all _ fun x => mul_nonneg (heatKernel_pos one_pos _).le (sq_nonneg _)
  have heq : (∫ x in U, r x ^ 2) = ‖r‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial, sq]
  refine (integral_mono_ae ha hb hab).trans_eq ?_
  unfold b
  rw [integral_const_mul, integral_add (hw.const_mul _) hr, integral_const_mul, heq]

/-- At time one, either sign of the evolution is controlled by the weighted
initial mass and the squared spectral defect from eigenvalue one. -/
theorem phase_at_one (d : ℕ) (hd : 2 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ {U : Set (Euc d)} {F : HeatDomain.SpectralFlow volume U}
      {S : Finset ℕ}, SharedEvolution U F S →
      ∀ (p : Euc d) (f : HeatDomain.L2On volume U),
        f ∈ HeatDomain.LowModes.modeSpan F.basis S →
        ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
          (∫ x in U, TauCeti.heatKernel 1 (x - p) *
            (max (σ * HeatDomain.LowModes.evol F.basis (dirichletEig0 U) S 1 f x) 0) ^ 2) ≤
          K * ((∫ x in U, (f x) ^ 2 / (1 + ‖x - p‖) ^ 4) +
            ‖f - HeatDomain.LowModes.diag F.basis S (dirichletEig0 U) f‖ ^ 2) := by
  let C : ℝ := (4 * Real.pi)⁻¹ * 3 ^ 4
  have hC : 0 < C := by unfold C; positivity
  refine ⟨2 * C * Real.exp 1 ^ 2, by positivity, ?_⟩
  intro U F S h p f hf σ hσ
  let g := evol F.basis (dirichletEig0 U) S 1 f
  have hr := pow_le_pow_left₀ (norm_nonneg _) (h.residual hf) 2
  rw [mul_pow] at hr
  refine (phase_one_integral hC (phase_one_tail hd) p f g σ hσ).trans ?_
  rw [mul_assoc (2 * C), mul_add (Real.exp 1 ^ 2)]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hr _) (by positivity)

end PolyaHighDim
