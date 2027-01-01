-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.RadialDerivative
public import PolyaHighDim.Proofs.RadialMeasure
public import PolyaHighDim.Proofs.RadialMargin

/-! The loss of Dirichlet energy is bounded below by ε times the integral
of the margin. The support condition keeps the computation off the center. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient InnerProductSpace
namespace PolyaHighDim.Radial
variable {d : ℕ} {p x : Euc d} {R ε r : ℝ}

variable {G : Set (Euc d)} {v : Euc d → ℝ}

private theorem grad_norm (v : Euc d → ℝ) (x : Euc d) :
    gradSq v x = ‖∇ v x‖ ^ 2 := by
  simp [gradSq, pd, ← inner_gradient_left, EuclideanSpace.inner_single_right,
    EuclideanSpace.real_norm_sq_eq]

def cancellation (p : Euc d) (R ε : ℝ) (v : Euc d → ℝ) (x : Euc d) :=
  drip d R ε ‖x-p‖ * v x * inner ℝ (unit p x) (∇ v x) +
    1/2 * ((dripD d R ε ‖x-p‖ + ((d:ℝ)-1)/‖x-p‖ * drip d R ε ‖x-p‖) * v x ^ 2)

private theorem density_bound (hd : 2 ≤ d) (hR : 0 < R)
    (hR' : 1000000*((d:ℝ)+1)^2 ≤ R) (he : 0 < ε) (he' : ε ≤ 1/20)
    (hp : p ∉ G) (hv : v ∈ testFunctions G) (hx : x ≠ p) :
    J d R ε ‖x-p‖ * gradSq (move p hR he v) (phi p R ε x) ≤
      gradSq v x - ε * margin p R v x - ε * cancellation p R ε v x := by
  have h1 : 1 ≤ R := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hh := energy_algebra h1 he he' hx (∇ v x)
    (∇ (move p hR he v) (phi p R ε x)) (v x) (move_gradient hd hR he hp hv hx)
  have h := mul_le_mul_of_nonneg_left (margin_bound hd hR' he he' hx v) he.le
  rw [grad_norm,grad_norm]
  unfold risk at h
  refine hh.trans ?_
  calc
    _ = ‖∇ v x‖ ^ 2 - ε * (loss p R x (∇ v x) - risk d R ε ‖x-p‖ * v x^2) -
        ε * cancellation p R ε v x := by unfold risk cancellation; ring
    _ ≤ _ := sub_le_sub (sub_le_sub (le_refl _) h) (le_refl _)

private theorem cancellation_integral (hd : 2 ≤ d) (hR : 0 < R) (he : 0 < ε)
    (hp : p ∉ G) (hv : v ∈ testFunctions G) :
    Integrable (cancellation p R ε v) ∧ (∫ x, cancellation p R ε v x) = 0 := by
  obtain ⟨h₁,h₂⟩ := integrable_drip hd hR he hp hv
  refine ⟨h₁.add (h₂.const_mul _), ?_⟩
  unfold cancellation
  rw [integral_add h₁ (h₂.const_mul _), integral_const_mul,
    integral_drip_mul_inner_gradient hd hR he hp hv]
  ring

private theorem moved_energy (hd : 2 ≤ d) (hR : 0 < R) (he : 0 < ε)
    (hG : IsOpen G) (hp : p ∉ G) (hv : v ∈ testFunctions G) :
    energy (move p hR he v) =
      ∫ x, G.indicator (fun y => J d R ε ‖y-p‖ * gradSq (move p hR he v) (phi p R ε y)) x := by
  rw [integral_indicator hG.measurableSet, ← move_integral hd p hR he hG hp]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  have hnot : x ∉ tsupport (move p hR he v) := fun h => hx ((move_test p hR he hv hp).2.2 h)
  simp [gradSq, pd, fderiv_of_notMem_tsupport ℝ hnot]

theorem energy_le (hd : 2 ≤ d) (hR : 0 < R)
    (hR' : 1000000*((d:ℝ)+1)^2 ≤ R) (he : 0 < ε) (he' : ε ≤ 1/20)
    (hG : IsOpen G) (hp : p ∉ G) (hv : v ∈ testFunctions G)
    (hm : Integrable (margin p R v)) :
    energy (move p hR he v) ≤ energy v - ε * ∫ x, margin p R v x := by
  obtain ⟨hcan,h0⟩ := cancellation_integral hd hR he hp hv
  have hg : Integrable (gradSq v) := by
    have hc : Continuous (fun x => ‖∇ v x‖^2) := (hv.1.continuous_gradient (by simp)).norm.pow 2
    have hk : HasCompactSupport (fun x => ‖∇ v x‖^2) :=
      hv.2.1.gradient.comp_left (g := fun z => ‖z‖^2) (by simp)
    rw [show gradSq v = _ from funext (grad_norm v)]
    exact hc.integrable_of_hasCompactSupport hk
  rw [moved_energy hd hR he hG hp hv]
  calc
    _ ≤ ∫ x, gradSq v x - ε * margin p R v x - ε * cancellation p R ε v x := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_)
        ((hg.sub (hm.const_mul _)).sub (hcan.const_mul _)) (ae_of_all _ fun x => ?_)
      · by_cases hx : x ∈ G
        · rw [indicator_of_mem hx]
          exact mul_nonneg (J_pos d hR he (norm_nonneg _)).le
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        · rw [indicator_of_notMem hx]; exact le_rfl
      · dsimp only
        by_cases hx : x ∈ G
        · rw [indicator_of_mem hx]
          exact density_bound hd hR hR' he he' hp hv (fun heq => hp (heq ▸ hx))
        · have hxv : x ∉ tsupport v := fun h => hx (hv.2.2 h)
          have hv0 := image_eq_zero_of_notMem_tsupport hxv
          have hg0 : ∇ v x = 0 := by simp [gradient,fderiv_of_notMem_tsupport ℝ hxv]
          rw [indicator_of_notMem hx, grad_norm]
          simp [margin, cancellation, loss, tangent, hv0, hg0]
    _ = _ := by
      erw [integral_sub (hg.sub (hm.const_mul ε)) (hcan.const_mul ε),
        integral_sub hg (hm.const_mul ε), integral_const_mul, integral_const_mul, h0,
        mul_zero, sub_zero]
      rfl
end PolyaHighDim.Radial
