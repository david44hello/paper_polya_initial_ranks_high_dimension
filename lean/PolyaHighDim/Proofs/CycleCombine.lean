-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.ParallelSections
public import Mathlib.MeasureTheory.Integral.Prod

/-! The two positions argument of Section 7.2, after the pointwise
operator estimates. The axial measure can be infinite. Only the indicated
scalar marginals need to be integrable. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Classical
namespace PolyaHighDim

namespace Cycle
open Classical
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure (Y × Y)} {N : ℕ}

private theorem mean_integral {n : ℕ} (hn : 0 < n) (f : Fin n → X → ℝ)
    (hf : ∀ i, Integrable (f i) μ) {c : ℝ} (hc : ∀ i, (∫ x, f i x ∂μ) = c) :
    Integrable (fun x => (∑ i, f i x) / (n:ℝ)) μ ∧
      (∫ x, (∑ i, f i x) / (n:ℝ) ∂μ) = c := by
  refine ⟨(integrable_finsetSum _ (fun i _ => hf i)).div_const _,?_⟩
  rw [integral_div,integral_finsetSum _ (fun i _ => hf i)]
  simp_rw [hc]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀ _
    (by positivity : (n:ℝ) ≠ 0)]

def twice (i : Fin (2*N)) : Fin (2*N) :=
  ⟨(i.val + N) % (2 * N), Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem combine (hN : 1 ≤ N) (A : Fin (2*N) → X → Y)
    (hA : ∀ i, MeasurePreserving (A i) μ ν)
    (hAA : ∀ i, MeasurePreserving (fun x => (A i x,A (twice i) x)) μ ρ)
    (H : Set Y) (hH : MeasurableSet H)
    (f : Y → ℝ) (hf : Integrable f ν) (hfn : ∀ y, 0 ≤ f y)
    (M : Y × Y → ℝ) (hM : Integrable ((H ×ˢ H).indicator M) ρ)
    (hMn : ∀ y, 0 ≤ M y) (S : X → ℝ) (hS : Measurable S)
    (hSn : ∀ᵐ x ∂μ, 0 ≤ S x)
    (hprod : ∀ᵐ x ∂μ, S x ≤ (∏ i, f (A i x)) ^ ((1:ℝ)/(2*N:ℕ)))
    (hpair : ∀ᵐ x ∂μ, ∀ i, Real.exp (-2 *
      ((∑ j, if A j x ∈ H then (0:ℝ) else 1) / (2*N:ℕ))) * S x ≤
        M (A i x, A (twice i) x)) :
    (∫ x, S x ∂μ) ≤ (∫ y, f y ∂ν) ∧
      5 * (∫ x, S x ∂μ) ≤ (∫ y in H ×ˢ H, M y ∂ρ) +
        4 * (∫ y, f y ∂ν) + 4 * (Real.exp 1 - 1) * (∫ y in Hᶜ, f y ∂ν) := by
  let n := 2*N
  have hn : 0 < 2*N := by omega
  let F := fun x => (∑ i, f (A i x)) / (2*N:ℕ)
  let B := fun x => (∑ i, Hᶜ.indicator f (A i x)) / (2*N:ℕ)
  let P := fun x => (∑ i, (H ×ˢ H).indicator M (A i x,A (twice i) x)) / (2*N:ℕ)
  have hmean {g : Y → ℝ} (hg : Integrable g ν) :
      Integrable (fun x => (∑ i, g (A i x)) / (2*N:ℕ)) μ ∧
      (∫ x, (∑ i, g (A i x)) / (2*N:ℕ) ∂μ) = ∫ y, g y ∂ν := by
    refine mean_integral hn (fun i x => g (A i x))
      (fun i => (hA i).integrable_comp_of_integrable hg) (fun i => ?_)
    exact (integral_map (hA i).measurable.aemeasurable
      ((hA i).map_eq.symm ▸ hg.aestronglyMeasurable)).symm.trans
        (by rw [(hA i).map_eq])
  obtain ⟨hFi,hFe⟩ := hmean hf
  obtain ⟨hBi,hBe⟩ := hmean (hf.indicator hH.compl)
  rw [integral_indicator hH.compl] at hBe
  have hp : Integrable P μ ∧ (∫ x, P x ∂μ) = ∫ y in H ×ˢ H, M y ∂ρ := by
    rw [← integral_indicator (hH.prod hH)]
    refine mean_integral hn (fun i x => (H ×ˢ H).indicator M (A i x,A (twice i) x))
      (fun i => (hAA i).integrable_comp_of_integrable hM) (fun i => ?_)
    have hm : AEStronglyMeasurable ((H ×ˢ H).indicator M)
        (μ.map fun x => (A i x,A (twice i) x)) := by rw [(hAA i).map_eq]; exact hM.aestronglyMeasurable
    exact (integral_map (hAA i).measurable.aemeasurable hm).symm.trans (by rw [(hAA i).map_eq])
  have hle : S ≤ᵐ[μ] F := hprod.mono fun x hx =>
    am_gm_simple hn (fun i => f (A i x)) (fun i => hfn _) hx
  have hSi : Integrable S μ := hFi.mono_nonneg hS.aestronglyMeasurable hSn hle
  refine ⟨(integral_mono_ae hSi hFi hle).trans_eq hFe, ?_⟩
  have hpt : ∀ᵐ x ∂μ, 5*S x ≤ P x + 4*F x + 4*(Real.exp 1-1)*B x := by
    filter_upwards [hSn,hprod,hpair] with x h0 h1 h2
    let b := fun i => if A i x ∈ H then (0:ℝ) else 1
    have hb : ∀ i, b i = 0 ∨ b i = 1 := fun i => by unfold b; split <;> simp
    have ht := weighted_am_gm_bad_fraction hn (fun i => f (A i x)) (fun i => hfn _) b hb h0 h1
    have ho := opposite_pair_pointwise hN (fun i => A i x ∈ H)
      (fun i => M (A i x,A (twice i) x)) (fun i => hMn _) h0 h2
    have heB : B x = (∑ i, b i * f (A i x)) / (2*N:ℕ) := by
      unfold B b
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      by_cases ha : A i x ∈ H <;> simp [ha]
    rw [heB]
    simp only [b,F,P,indicator,mem_prod,twice] at ht ho ⊢
    linarith only [ht,ho]
  have hi := integral_mono_ae (hSi.const_mul 5)
    ((hp.1.add (hFi.const_mul 4)).add (hBi.const_mul (4*(Real.exp 1 - 1)))) hpt
  erw [integral_add (hp.1.add (hFi.const_mul 4)) (hBi.const_mul _),
    integral_add hp.1 (hFi.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, hp.2, hFe, hBe] at hi
  exact hi

end Cycle
end PolyaHighDim
