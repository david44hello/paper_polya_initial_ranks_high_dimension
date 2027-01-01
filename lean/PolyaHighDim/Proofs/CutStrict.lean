-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.CutEstimate

/-! Keep strict slack for approximation by compactly supported tests. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE HeatDomain
open scoped ContDiff Gradient InnerProductSpace
namespace PolyaHighDim
namespace Cutting
variable {d : ℕ} {U : Set (Euc d)}

theorem sq_norm (f : L2On volume U) :
    ‖f‖ ^ 2 = ∫ x in U, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial, sq]

theorem cont_mul_int (H : RegularData U) {g : Euc d → ℝ} (hg : Continuous g)
    {f : Euc d → ℝ} (hf : IntegrableOn f U volume) :
    IntegrableOn (fun x => g x * f x) U volume := by
  obtain ⟨M,hM⟩ := H.bounded.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.bdd_mul (c := M) hf hg.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem H.isOpen.measurableSet] with x hx
  exact hM x (subset_closure hx)

theorem strict_cut (H : RegularData U) (f g u : L2On volume U)
    (p : Euc d) (χ : Euc d → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hc : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1/8)
    (hf : f ≠ 0) (hu : u =ᵐ[volume.restrict U] fun x => χ x * f x)
    (hspec : inner ℝ g f - ‖f‖ ^ 2 ≤ -‖f-g‖ ^ 2)
    (herr : (∫ x in U, ((1 - χ x^2) + ‖∇ χ x‖^2) * (f x)^2) ≤
      θ * (localMass U p f + ‖f-g‖^2)) :
    (∫ x in U, g x * χ x ^ 2 * f x) + (∫ x in U, ‖∇ χ x‖^2 * (f x)^2) -
      ‖u‖^2 - 4*θ * localMass U p u < 0 := by
  let μ := volume.restrict U
  have hi := (Lp.memLp f).integrable_sq
  have hj : Integrable (fun x => g x * f x) (volume.restrict U) :=
    (Lp.memLp g).integrable_mul (Lp.memLp f)
  have he : Integrable (fun x => g x * χ x^2 * f x) μ := by
    have hc' := cont_mul_int H (hχ.continuous.pow 2) hj
    simpa only [mul_left_comm, mul_assoc, Pi.pow_apply] using! hc'
  have hgc : Continuous (fun x => ‖∇ χ x‖^2) :=
    (hχ.continuous_gradient (by simp)).norm.pow 2
  have hi' := cont_mul_int H hgc hi
  have hi'' : Integrable (fun x => (1-χ x^2 + ‖∇ χ x‖^2) * f x^2) (volume.restrict U) :=
    cont_mul_int H (g := fun x => 1-χ x^2 + ‖∇ χ x‖^2)
      ((continuous_const.sub (hχ.continuous.pow 2)).add hgc) hi
  have hR : (∫ x in U, g x * f x) = inner ℝ g f := by
    rw [L2.inner_def]
    simp [RCLike.inner_apply, mul_comm]
  have hbound :
      (∫ x in U, g x * χ x ^ 2 * f x) + (∫ x in U, ‖∇ χ x‖^2 * (f x)^2) -
          ‖u‖^2 - 4*θ * localMass U p u ≤
        inner ℝ g f - ‖f‖ ^ 2 + ‖f-g‖ ^ 2 / 2 - 4*θ * localMass U p f +
          (∫ x in U, ((1 - χ x^2) + ‖∇ χ x‖^2) * (f x)^2) := by
    rw [← hR, sq_norm f, sq_norm u, sq_norm (f-g)]
    unfold localMass
    erw [← integral_add he hi', ← integral_sub (he.add hi') (Lp.memLp u).integrable_sq,
      ← integral_const_mul, ← integral_sub ((he.add hi').sub (Lp.memLp u).integrable_sq)
        ((mass_integrable p u).const_mul _), ← integral_sub hj hi, ← integral_div,
      ← integral_add (hj.sub hi) ((Lp.memLp (f-g)).integrable_sq.div_const _),
      ← integral_const_mul, ← integral_sub
        ((hj.sub hi).add ((Lp.memLp (f-g)).integrable_sq.div_const _))
        ((mass_integrable p f).const_mul _), ← integral_add
        (((hj.sub hi).add ((Lp.memLp (f-g)).integrable_sq.div_const _)).sub
          ((mass_integrable p f).const_mul _)) hi'']
    refine integral_mono_ae ?_ ?_ ?_
    · exact ((he.add hi').sub (Lp.memLp u).integrable_sq).sub
        ((mass_integrable p u).const_mul _)
    · exact (((hj.sub hi).add ((Lp.memLp (f-g)).integrable_sq.div_const _)).sub
          ((mass_integrable p f).const_mul _)).add hi''
    · filter_upwards [hu, Lp.coeFn_sub f g] with x hx hr
      simp only [hx, hr, Pi.sub_apply, Pi.add_apply]
      exact cut_scalar (hc x).1 (hc x).2
        (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))) hθ hθ'
  refine lt_of_le_of_lt hbound ?_
  have hp := localMass_pos p hf
  linarith only [hspec,herr, mul_pos hθ hp, mul_le_mul_of_nonneg_right hθ' (sq_nonneg ‖f-g‖),
    sq_nonneg ‖f-g‖]

end Cutting
end PolyaHighDim
