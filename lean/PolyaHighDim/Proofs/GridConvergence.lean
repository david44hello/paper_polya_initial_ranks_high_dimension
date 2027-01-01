-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.GridShell
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Uniform error parameters for the fixed grid. -/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Matrix RealInnerProductSpace
open Classical
namespace PolyaHighDim

namespace Grid

theorem choose_loss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Ω → ℝ → ℝ} (hm : ∀ t, Measurable (fun w => B w t)) {r : ℕ}
    (s : Fin r → ℝ) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1/2 ∧
      (∫ w, Real.exp (-loss a η s (fun j => B w (s j))) ∂P) ≤
        (∫ w, Real.exp (-bridgeGridMax a s (B w)) ∂P) + ε := by
  let F := fun (η : ℝ) (w : Ω) => Real.exp (-loss a η s (fun j => B w (s j)))
  have he : ∀ᶠ η : ℝ in 𝓝[>] 0, η < 1/2 :=
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ))) (gt_mem_nhds (by norm_num))
  have ht : Tendsto (fun η => ∫ w, F η w ∂P) (𝓝[>] 0)
      (𝓝 (∫ w, Real.exp (-bridgeGridMax a s (B w)) ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (a^2))
    · refine Eventually.of_forall fun η => ?_
      have hsc := (score_continuous a s).measurable.comp
        (show Measurable (fun w j => B w (s j)) from measurable_pi_iff.mpr fun j => hm (s j))
      unfold F loss
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · filter_upwards [he] with η hη
      refine Eventually.of_forall fun w => ?_
      unfold F
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, loss]
      nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * η by linarith)
        (score_nonneg (a := a) s (fun j => B w (s j))), sq_nonneg a,
        mul_le_mul_of_nonneg_right hη.le (sq_nonneg a)]
    · exact integrable_const _
    · refine Eventually.of_forall fun w => ?_
      have ht : Continuous (fun η => F η w) := by unfold F loss; fun_prop
      have h0 : F 0 w = Real.exp (-bridgeGridMax a s (B w)) := by
        simp [F, loss, score, bridgeGridMax]
      rw [← h0]
      exact (ht.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  obtain ⟨η,h0,h1,h2⟩ := (hpos.and (he.and
    (ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))))).exists
  exact ⟨η,h0,h1,h2.le⟩

theorem large_dim {p : ℕ → ℕ}
    (ht : Tendsto (fun d => (p d : ℝ) / d) atTop (𝓝 1))
    (p₀ : ℕ) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop,
      1 ≤ d ∧ p₀ ≤ p d ∧
      1 - η ≤ 1 - (d:ℝ) ^ (-(1:ℝ)/4) ∧
      1 - η ≤ (p d : ℝ) / d ∧
      ((d:ℝ) + 2 - p d) / (((d:ℝ) + 2) * η) ≤ ε := by
  have hd : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun d => (p d : ℝ)) atTop atTop := by
    have h := ht.pos_mul_atTop (by norm_num) hd
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd'
    exact div_mul_cancel₀ _ (by positivity)
  have hr : Tendsto (fun d : ℕ => (d:ℝ) ^ (-(1:ℝ)/4)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp hd
  have hs : Tendsto (fun d : ℕ => 1 + 2 / (d:ℝ)) atTop (𝓝 1) := by
    simpa using (hd.const_div_atTop 2).const_add 1
  have he : Tendsto (fun d : ℕ => ((d:ℝ)+2-p d) / (((d:ℝ)+2)*η)) atTop (𝓝 0) := by
    have h := (hs.sub ht).div (hs.mul_const η) (by positivity)
    rw [sub_self, zero_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd'
    simp only [Pi.div_apply]
    field_simp
  filter_upwards [eventually_ge_atTop 1, hp.eventually (eventually_ge_atTop (p₀:ℝ)),
    hr.eventually (gt_mem_nhds hη), ht.eventually (lt_mem_nhds (sub_lt_self 1 hη)),
    he.eventually (gt_mem_nhds hε)] with d hd' hp' hr' ht' he'
  exact ⟨hd', by exact_mod_cast hp', sub_le_sub_left hr'.le _, ht'.le, he'.le⟩

theorem scale_sq {d : ℕ} (hd : 1 ≤ d) {a δ R E : ℝ}
    (ha : 0 < a) (hδ : 0 ≤ δ) (hE : 0 < E)
    (hR : R * Real.sqrt E = (d:ℝ)^((3:ℝ)/2)/a) :
    (a * Real.sqrt δ * R / d)^2 = 2 * (δ * ((d:ℝ)/2) / E) := by
  have hp : ((d:ℝ)^((3:ℝ)/2))^2 = (d:ℝ)^3 := by
    rw [← Real.rpow_natCast ((d:ℝ)^((3:ℝ)/2)) 2, ← Real.rpow_mul (by positivity : (0:ℝ) ≤ d),
        show (3:ℝ)/2 * ((2:ℕ):ℝ) = (3:ℕ) by norm_num, Real.rpow_natCast]
  have h := congrArg (fun u : ℝ => u^2) hR
  simp only [mul_pow, div_pow, Real.sq_sqrt hE.le, hp] at h
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hδ]
  field_simp at h ⊢
  nlinarith [congrArg (fun u : ℝ => δ * u) h]

end Grid
end PolyaHighDim
