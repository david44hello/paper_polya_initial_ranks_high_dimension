-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import HeatDomain.Phase
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth approximation of disjoint Sobolev phases

Split a signed smooth test using two opposite smooth ramps. The derivatives of
the ramps are bounded by one and converge even at zero. This gives convergence
in the Sobolev norm, and continuity of the positive part extends the construction
from tests to their closure.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set TauCeti HeatDomain TopologicalSpace
open scoped ContDiff Topology

namespace PolyaHighDim

/-! ### A smooth approximation to the positive part -/

private def rampSlope (n : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) * t - 1)

private def ramp (n : ℕ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, rampSlope n s

private theorem rampSlope_smooth (n : ℕ) : ContDiff ℝ ∞ (rampSlope n) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem ramp_hasDerivAt (n : ℕ) (t : ℝ) :
    HasDerivAt (ramp n) (rampSlope n t) t := by
  have hc := (rampSlope_smooth n).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private theorem ramp_deriv (n : ℕ) : deriv (ramp n) = rampSlope n :=
  funext fun t => (ramp_hasDerivAt n t).deriv

private theorem ramp_smooth (n : ℕ) : ContDiff ℝ ∞ (ramp n) := by
  rw [contDiff_infty_iff_deriv, ramp_deriv]
  exact ⟨fun t => (ramp_hasDerivAt n t).differentiableAt, rampSlope_smooth n⟩

private theorem rampSlope_bound (n : ℕ) (t : ℝ) : ‖rampSlope n t‖ ≤ 1 := by
  unfold rampSlope
  rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private theorem ramp_deriv_bound (n : ℕ) (t : ℝ) : ‖deriv (ramp n) t‖₊ ≤ 1 := by
  rw [ramp_deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
  exact rampSlope_bound n t

private theorem rampSlope_zero (n : ℕ) {t : ℝ} (ht : t ≤ 0) : rampSlope n t = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr
    ((mul_nonpos_of_nonneg_of_nonpos (by positivity) ht).trans zero_le_one))

private theorem ramp_zero_of_le (n : ℕ) {t : ℝ} (ht : ((n : ℝ) + 1) * t ≤ 1) :
    ramp n t = 0 := by
  have he : ramp n t = ∫ _s in (0 : ℝ)..t, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rcases le_total t 0 with h | h
    · rw [uIcc_of_ge h] at hs
      exact rampSlope_zero n hs.2
    rw [uIcc_of_le h] at hs
    exact Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ((mul_le_mul_of_nonneg_left hs.2 (by positivity)).trans ht))
  rw [he, intervalIntegral.integral_zero]

private theorem ramp_zero (n : ℕ) {t : ℝ} (ht : t ≤ 0) : ramp n t = 0 :=
  ramp_zero_of_le n ((mul_nonpos_of_nonneg_of_nonpos (by positivity) ht).trans zero_le_one)

private theorem ramp_nonneg (n : ℕ) (t : ℝ) : 0 ≤ ramp n t := by
  rcases le_total t 0 with ht | ht
  · exact (ramp_zero n ht).ge
  exact intervalIntegral.integral_nonneg ht fun _ _ => Real.smoothTransition.nonneg _

private theorem ramp_le (n : ℕ) (t : ℝ) : ramp n t ≤ max t 0 := by
  rcases le_total t 0 with ht | ht
  · rw [ramp_zero n ht]
    exact le_max_right _ _
  rw [max_eq_left ht]
  have he : ramp n t ≤ ∫ _s in (0 : ℝ)..t, (1 : ℝ) :=
    intervalIntegral.integral_mono_on ht
      ((rampSlope_smooth n).continuous.intervalIntegrable _ _) intervalIntegrable_const
      fun _ _ => Real.smoothTransition.le_one _
  simpa using he

private theorem rampSlope_limit (t : ℝ) :
    Tendsto (fun n => rampSlope n t) atTop (𝓝 (if 0 < t then 1 else 0)) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [ite_eq_right (not_lt.mpr ht)]
    exact tendsto_const_nhds.congr fun n => (rampSlope_zero n ht).symm
  rw [ite_eq_left ht]
  have hlarge : ∀ᶠ n : ℕ in atTop, 2 < ((n : ℝ) + 1) * t :=
    (Tendsto.atTop_mul_const ht (tendsto_natCast_atTop_atTop.atTop_add
      tendsto_const_nhds)).eventually_gt_atTop 2
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hlarge] with n hn
  exact (Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ ((n : ℝ) + 1) * t - 1)).symm

private theorem ramp_limit (t : ℝ) :
    Tendsto (fun n => ramp n t) atTop (𝓝 (max t 0)) := by
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht]
    exact tendsto_const_nhds.congr fun n => (ramp_zero n ht).symm
  have he : Tendsto (fun n => ∫ s in Ioc 0 t, rampSlope n s) atTop
      (𝓝 (∫ _s in Ioc 0 t, (1 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (rampSlope_smooth n).continuous.aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall (rampSlope_bound n)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simpa only [ite_eq_left hs.1] using rampSlope_limit s
  simp only [ramp, intervalIntegral.integral_of_le ht, max_eq_left ht]
  simpa [max_eq_left ht] using he

/-! ### Sobolev convergence of the ramps -/

private theorem tendsto_two_of_norm_le {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {v : ℕ → Lp F 2 μ} {w : Lp F 2 μ}
    {f : ℕ → α → F} {g : α → F} (hv : ∀ n, v n =ᵐ[μ] f n) (hw : w =ᵐ[μ] g)
    (hle : ∀ n x, ‖f n x‖ ≤ ‖g x‖) (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto v atTop (𝓝 w) := by
  have hf (n : ℕ) : MemLp (f n) 2 μ := (Lp.memLp (v n)).ae_eq (hv n)
  refine (tendsto_toLp_of_ae_tendsto_of_norm_le ENNReal.ofNat_ne_top hf hw
    (fun n => .of_forall (hle n)) (.of_forall hlim)).congr fun n => ?_
  exact Lp.ext ((hf n).coeFn_toLp.trans (hv n).symm)

variable {d : ℕ}

section Sobolev

variable {Ω : Opens (Euc d)}

local notation "H" => W1p volume Ω 2
local notation "H₀" => W1p0 volume Ω 2
local notation "μΩ" => volume.restrict (Ω : Set (Euc d))

private def rampW (n : ℕ) (u : H₀) : H₀ :=
  ⟨W1p.contDiffComp ENNReal.ofNat_ne_top (ramp_smooth n |>.of_le (by simp))
    (ramp_deriv_bound n) (ramp_zero n le_rfl) (u : H),
   W1p.contDiffComp_mem_w1p0Submodule ENNReal.ofNat_ne_top _ _ _ u.property⟩

private theorem rampW_value (n : ℕ) (u : H₀) :
    W1p.value (rampW n u : H) =ᵐ[μΩ] fun x => ramp n (W1p.value (u : H) x) :=
  W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top _ _ _ (u : H)

private theorem rampW_gradient (n : ℕ) (u : H₀) :
    W1p.gradient (rampW n u : H) =ᵐ[μΩ] fun x =>
      rampSlope n (W1p.value (u : H) x) • W1p.gradient (u : H) x := by
  rw [← ramp_deriv]
  exact W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top _ _ _ (u : H)

private theorem rampW_limit (u : H₀) :
    Tendsto (fun n => rampW n u) atTop (𝓝 (W1p0.posPart ENNReal.ofNat_ne_top u)) := by
  apply tendsto_subtype_rng.mpr
  rw [W1p0.coe_posPart, W1p.tendsto_iff_value_gradient]
  constructor
  · have hv : W1p.value (W1p.posPart ENNReal.ofNat_ne_top (u : H)) =ᵐ[μΩ]
        fun x => max (W1p.value (u : H) x) 0 := by
      rw [W1p.value_posPart]
      filter_upwards [Lp.coeFn_posPart (W1p.value (u : H))] with x hx
      simp [hx]
    refine tendsto_two_of_norm_le (fun n => rampW_value n u) hv (fun n x => ?_)
      (fun x => ramp_limit _)
    rw [Real.norm_of_nonneg (ramp_nonneg _ _), Real.norm_of_nonneg (le_max_right _ _)]
    exact ramp_le _ _
  · refine tendsto_two_of_norm_le (fun n => rampW_gradient n u)
      (W1p.gradient_posPart_ae ENNReal.ofNat_ne_top (u : H)) ?_ ?_
    · intro n x
      by_cases ht : 0 < W1p.value (u : H) x
      · rw [indicator_of_mem (show x ∈ {y | 0 < W1p.value (u : H) y} from ht), norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (rampSlope_bound _ _)
      · simp [rampSlope_zero n (le_of_not_gt ht), ht]
    · intro x
      have he := (rampSlope_limit (W1p.value (u : H) x)).smul_const (W1p.gradient (u : H) x)
      by_cases ht : 0 < W1p.value (u : H) x <;> simpa [ht] using he

end Sobolev

/-! ### Simultaneous approximation of the two phases -/

variable {U : Set (Euc d)}

private def smoothPairs (h : RegularData U) :
    Set (W1p0 volume h.opens 2 × W1p0 volume h.opens 2) :=
  {p | ∃ f g : Euc d → ℝ, IsSmoothGaussTest f ∧ IsSmoothGaussTest g ∧
    tsupport f ⊆ U ∧ tsupport g ⊆ U ∧ Disjoint (tsupport f) (tsupport g) ∧
    (W1p.value (p.1 : W1p volume h.opens 2) =ᵐ[volume.restrict U] f) ∧
    (W1p.value (p.2 : W1p volume h.opens 2) =ᵐ[volume.restrict U] g)}

/-- The shift in the slope leaves a gap at zero, even after closing the support. -/
private theorem ramp_tsupport (n : ℕ) {f : Euc d → ℝ} (hf : Continuous f) :
    tsupport (ramp n ∘ f) ⊆ {x | 0 < f x} := by
  refine Subset.trans (b := {x | 1 ≤ ((n : ℝ) + 1) * f x})
    (closure_minimal ?_ (isClosed_le continuous_const (continuous_const.mul hf))) ?_
  · intro x hx
    exact le_of_not_gt fun hl => hx (ramp_zero_of_le n hl.le)
  · intro x hx
    change 1 ≤ ((n : ℝ) + 1) * f x at hx
    exact pos_of_mul_pos_right (zero_lt_one.trans_le hx) (by positivity)

private theorem ramp_test (h : RegularData U) (a : HeatDomain.testFunctions U) (n : ℕ) :
    IsSmoothGaussTest (ramp n ∘ a.val) ∧ tsupport (ramp n ∘ a.val) ⊆ U ∧
    (W1p.value (rampW n (embedTestsW h.isOpen 2 a)).val
      =ᵐ[volume.restrict U] ramp n ∘ a.val) := by
  refine ⟨⟨(ramp_smooth n).comp a.property.1, a.property.2.1.comp_left (ramp_zero n le_rfl),
    fun x => ramp_nonneg n _⟩, (tsupport_comp_subset (ramp_zero n le_rfl) a.val).trans
      a.property.2.2, ?_⟩
  refine (rampW_value n (embedTestsW h.isOpen 2 a)).trans ?_
  filter_upwards [value_embedTestsW_ae h.isOpen 2 a] with x hx
  exact congrArg (ramp n) hx

private theorem split_test_mem (h : RegularData U) (a : HeatDomain.testFunctions U) (n : ℕ) :
    (rampW n (embedTestsW h.isOpen 2 a), rampW n (-(embedTestsW h.isOpen 2 a)))
      ∈ smoothPairs h := by
  rw [← map_neg]
  obtain ⟨hf, hfu, hfv⟩ := ramp_test h a n
  obtain ⟨hg, hgu, hgv⟩ := ramp_test h (-a) n
  refine ⟨_, _, hf, hg, hfu, hgu, ?_, hfv, hgv⟩
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have hp : 0 < a.val x := ramp_tsupport n a.property.1.continuous hx
  have hn : 0 < -a.val x := ramp_tsupport n (-a).property.1.continuous hy
  exact (neg_pos.mp hn).not_ge hp.le

private theorem split_mem_closure (h : RegularData U) (u : W1p0 volume h.opens 2) :
    (W1p0.posPart ENNReal.ofNat_ne_top u, W1p0.posPart ENNReal.ofNat_ne_top (-u))
      ∈ closure (smoothPairs h) := by
  let P : W1p0 volume h.opens 2 → W1p0 volume h.opens 2 := W1p0.posPart ENNReal.ofNat_ne_top
  have hc : Continuous P := W1p0.continuous_posPart ENNReal.ofNat_ne_top
  refine (embedTestsW_dense h.isOpen 2).induction_on
    (p := fun w => (P w, P (-w)) ∈ closure (smoothPairs h)) u ?_ ?_
  · exact isClosed_closure.preimage (hc.prodMk (hc.comp isometry_neg.continuous))
  · intro a
    exact mem_closure_iff_seq_limit.mpr ⟨_, split_test_mem h a,
      (rampW_limit _).prodMk_nhds (rampW_limit _)⟩

private theorem phase_pos_sub (h : HeatDomain.RegularData U) (v w : W1p0 volume h.opens 2)
    (hvw : ∀ᵐ x ∂volume.restrict U,
      0 ≤ W1p.value (v : W1p volume h.opens 2) x ∧
      0 ≤ W1p.value (w : W1p volume h.opens 2) x ∧
      W1p.value (v : W1p volume h.opens 2) x * W1p.value (w : W1p volume h.opens 2) x = 0) :
    W1p0.posPart ENNReal.ofNat_ne_top (v - w) = v := by
  apply Subtype.ext
  apply W1p.ext_value_ae
  have hval := Modes.pos_value (h := h) (w := v - w)
    (W1p.value_sub_ae (v : W1p volume h.opens 2) (w : W1p volume h.opens 2))
  filter_upwards [hval, hvw] with x hx hpair
  rw [hx, Pi.sub_apply]
  obtain ⟨hv, hw, hm⟩ := hpair
  rcases mul_eq_zero.mp hm with hv0 | hw0
  · rw [hv0, zero_sub, max_eq_right (neg_nonpos.mpr hw)]
  · rw [hw0, sub_zero, max_eq_left hv]

/-- Disjoint nonnegative Sobolev phases allow simultaneous smooth approximation
with disjoint topological supports inside the domain. -/
theorem phase_density_disjoint (h : HeatDomain.RegularData U) (v w : W1p0 volume h.opens 2)
    (hvw : ∀ᵐ x ∂volume.restrict U,
      0 ≤ W1p.value (v : W1p volume h.opens 2) x ∧
      0 ≤ W1p.value (w : W1p volume h.opens 2) x ∧
      W1p.value (v : W1p volume h.opens 2) x * W1p.value (w : W1p volume h.opens 2) x = 0) :
    ∃ (V W : ℕ → W1p0 volume h.opens 2) (f g : ℕ → Euc d → ℝ),
      Tendsto V atTop (𝓝 v) ∧ Tendsto W atTop (𝓝 w) ∧
      ∀ n, IsSmoothGaussTest (f n) ∧ IsSmoothGaussTest (g n) ∧
        tsupport (f n) ⊆ U ∧ tsupport (g n) ⊆ U ∧
        Disjoint (tsupport (f n)) (tsupport (g n)) ∧
        (W1p.value (V n : W1p volume h.opens 2) =ᵐ[volume.restrict U] f n) ∧
        (W1p.value (W n : W1p volume h.opens 2) =ᵐ[volume.restrict U] g n) := by
  have hwv := phase_pos_sub h w v (by
    filter_upwards [hvw] with x hx
    exact ⟨hx.2.1, hx.1, (mul_comm _ _).trans hx.2.2⟩)
  have hc := split_mem_closure h (v - w)
  rw [neg_sub, phase_pos_sub h v w hvw, hwv] at hc
  obtain ⟨p, hp, hlim⟩ := mem_closure_iff_seq_limit.mp hc
  simp only [smoothPairs, mem_ofPred_eq] at hp
  choose f g hfg using hp
  exact ⟨fun n => (p n).1, fun n => (p n).2, f, g, hlim.fst_nhds, hlim.snd_nhds, hfg⟩

/-- Simultaneous approximation of two nonnegative zero-boundary Sobolev functions
whose product vanishes almost everywhere, with zero product at every point. -/
theorem phase_density (h : HeatDomain.RegularData U) (v w : W1p0 volume h.opens 2)
    (hvw : ∀ᵐ x ∂volume.restrict U,
      0 ≤ W1p.value (v : W1p volume h.opens 2) x ∧
      0 ≤ W1p.value (w : W1p volume h.opens 2) x ∧
      W1p.value (v : W1p volume h.opens 2) x * W1p.value (w : W1p volume h.opens 2) x = 0) :
    ∃ (V W : ℕ → W1p0 volume h.opens 2) (f g : ℕ → Euc d → ℝ),
      Tendsto V atTop (𝓝 v) ∧ Tendsto W atTop (𝓝 w) ∧
      ∀ n, IsSmoothGaussTest (f n) ∧ IsSmoothGaussTest (g n) ∧
        tsupport (f n) ⊆ U ∧ tsupport (g n) ⊆ U ∧
        (∀ x, f n x * g n x = 0) ∧
        (W1p.value (V n : W1p volume h.opens 2) =ᵐ[volume.restrict U] f n) ∧
        (W1p.value (W n : W1p volume h.opens 2) =ᵐ[volume.restrict U] g n) := by
  obtain ⟨V, W, f, g, hV, hW, hfg⟩ := phase_density_disjoint h v w hvw
  refine ⟨V, W, f, g, hV, hW, fun n => ?_⟩
  obtain ⟨hf, hg, hfu, hgu, hd, hfv, hgw⟩ := hfg n
  refine ⟨hf, hg, hfu, hgu, fun x => ?_, hfv, hgw⟩
  by_cases hx : f n x = 0
  · exact mul_eq_zero_of_left hx _
  · exact mul_eq_zero_of_right _ (by
      by_contra hy
      exact Set.disjoint_left.mp hd (subset_tsupport (f n) hx) (subset_tsupport (g n) hy))

end PolyaHighDim
