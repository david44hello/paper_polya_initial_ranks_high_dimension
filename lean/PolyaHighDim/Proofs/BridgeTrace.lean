-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.BridgeLimitAndRanks
public import PolyaHighDim.Proofs.BridgeTilt
public import PolyaHighDim.Proofs.BridgeArea
public import PolyaHighDim.Proofs.BridgeExistence
public import PolyaHighDim.Proofs.GridLaw

/-! Section 5, by an alternative route. Darling's transform of the maximum
of the centered bridge is a published result. The parabolic drift is absent
in that result; it enters only through the Gaussian tilt proved here.
The layer-cake argument is applied before constructing the heat-trace interface. -/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Matrix RealInnerProductSpace
open Classical
namespace PolyaHighDim

/-- Darling (1983), *On the supremum of a certain Gaussian process*.
The normalization here is Janson, *Brownian excursion area, Wright's
constants in graph enumeration, and other Brownian areas* (2007),
arXiv:0704.2289 equations (18) and (80). The zeros are positive magnitudes.
The input uses only the usual centered, continuous bridge of length one. -/
def Darling1983 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Ω → ℝ → ℝ), (∀ w, ContinuousOn (B w) (Icc 0 1)) →
    (∀ w, B w 0 = 0) → (∀ t, Measurable (fun w => B w t)) → StandardBridgeLaw P B →
    ∀ a : ℝ, 0 < a →
    (∫ w, Real.exp (-a * (sSup (B w '' Icc 0 1) - ∫ t in Icc (0:ℝ) 1, B w t)) ∂P) =
      Real.sqrt (2 * Real.pi) * a * ∑' j : ℕ,
        Real.exp (-((2:ℝ) ^ (-(1:ℝ) / 3) * airyZero (j + 1) * a ^ ((2:ℝ)/3)))

variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Ω → ℝ → ℝ)

private theorem layer_before_trace
    (hc : ∀ w, ContinuousOn (B w) (Icc 0 1)) (hz : ∀ w, B w 0 = 0)
    (hm : ∀ s, Measurable (fun w => B w s)) {a : ℝ} (ha : 0 < a) :
    let Y := fun w => ∫ s in Icc (0:ℝ) 1, B w s
    let M := fun w => sSup (B w '' Icc 0 1)
    (∫ w, Real.exp (a * Y w - a * M w) ∂P) =
      a * ∫ x in Ioi (0 : ℝ), ∫ w, (if M w < x then Real.exp (-a * (x - Y w)) else 0) ∂P := by
  intro Y M
  have hY : Measurable Y := measurable_bridge_area B hc hm
  have hM : Measurable M := measurable_bridge_max B hc hz hm
  have hane : a ≠ 0 := ne_of_gt ha
  have hinner : ∀ w : Ω,
      a * ∫ x in Set.Ioi (0 : ℝ),
        (if M w < x then Real.exp (-a * (x - Y w)) else 0) =
      Real.exp (a * Y w - a * M w) := by
    intro w
    have hM0 : 0 ≤ M w := le_csSup (isCompact_Icc.image_of_continuousOn (hc w)).bddAbove ⟨0, ⟨le_rfl, zero_le_one⟩, hz w⟩
    have hsplit : (fun x : ℝ => if M w < x then Real.exp (-a * (x - Y w)) else 0) =
        (Set.Ioi (M w)).indicator (fun x => Real.exp (a * Y w) * Real.exp (-a * x)) := by
      ext x
      by_cases hx : M w < x
      · simp only [hx, ↓reduceIte, Set.indicator_of_mem (Set.mem_Ioi.mpr hx), ← Real.exp_add]
        congr 1; ring
      · simp [hx, Set.indicator_of_notMem]
    rw [hsplit, MeasureTheory.integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hM0),
        MeasureTheory.integral_const_mul]
    have hint : ∫ x in Set.Ioi (M w), Real.exp (-a * x) =
        Real.exp (-a * M w) / a := by
      have hderiv : ∀ x ∈ Set.Ici (M w),
          HasDerivAt (fun t => -Real.exp (-a * t) / a) (Real.exp (-a * x)) x := by
        intro x _
        have h2 : HasDerivAt (fun t => Real.exp (-a * t)) (Real.exp (-a * x) * (-a)) x := by
          simpa using ((hasDerivAt_id x).const_mul (-a)).exp
        have h3 : HasDerivAt (fun t => -Real.exp (-a * t) / a) (-(Real.exp (-a * x) * (-a)) / a) x :=
          (h2.neg).div_const a
        convert h3 using 1
        field_simp [hane]
      have hlim : Tendsto (fun t => -Real.exp (-a * t) / a) atTop (nhds 0) := by
        have hneg : Tendsto (fun t => -a * t) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id
        have hexp0 : Tendsto (fun t => Real.exp (-a * t)) atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp hneg
        simpa [Function.comp_def] using (hexp0.neg).div_const a
      have hint_eq := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
        (fun x _ => le_of_lt (Real.exp_pos _)) hlim
      simpa [sub_zero, neg_div] using hint_eq
    rw [hint]
    have hmul : a * (Real.exp (a * Y w) * (Real.exp (-a * M w) / a)) =
        Real.exp (a * Y w) * Real.exp (-a * M w) := by field_simp [hane]
    rw [hmul, ← Real.exp_add]
    congr 1; ring
  let F : ℝ × Ω → ℝ := fun p =>
    if M p.2 < p.1 then Real.exp (-a * (p.1 - Y p.2)) else 0
  have hF_nn : ∀ p, 0 ≤ F p := fun p => by dsimp [F]; split_ifs <;> positivity
  have hF_meas : Measurable F := by
    apply Measurable.ite
    · exact measurableSet_lt (hM.comp measurable_snd) measurable_fst
    · exact Real.measurable_exp.comp (measurable_const.mul (measurable_fst.sub
        (hY.comp measurable_snd)))
    · exact measurable_const
  have hYM : ∀ w : Ω, Y w ≤ M w := by
    intro w
    have hbdd : BddAbove ((B w) '' Set.Icc (0 : ℝ) 1) :=
      (isCompact_Icc.image_of_continuousOn (hc w)).bddAbove
    have hint_B : IntegrableOn (B w) (Set.Icc (0 : ℝ) 1) volume :=
      (hc w).integrableOn_Icc
    have hle : ∫ s in Set.Icc (0 : ℝ) 1, B w s ≤
        ∫ _s in Set.Icc (0 : ℝ) 1, sSup ((B w) '' Set.Icc (0 : ℝ) 1) := by
      apply setIntegral_mono_on hint_B integrableOn_const measurableSet_Icc
      intro s hs; exact le_csSup hbdd ⟨s, hs, rfl⟩
    simpa [Real.volume_Icc] using hle
  -- Prove integrability of `F` on `(volume.restrict (Ioi 0)).prod P` via `integrable_prod_iff'`:
  have hF_int : Integrable F ((volume.restrict (Set.Ioi (0 : ℝ))).prod P) := by
    rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun w => ?_, ?_⟩
    · have hsplit : (fun x : ℝ => F (x, w)) =
          (Set.Ioi (M w)).indicator (fun x => Real.exp (a * Y w) * Real.exp (-a * x)) := by
        ext x; dsimp [F]; by_cases hx : M w < x
        · simp only [hx, ↓reduceIte, Set.indicator_of_mem (Set.mem_Ioi.mpr hx), ← Real.exp_add]
          congr 1; ring
        · simp [hx, Set.indicator_of_notMem]
      rw [hsplit]
      apply Integrable.indicator _ measurableSet_Ioi
      exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul _
    · have heq_norm : (fun w : Ω => ∫ x in Set.Ioi (0 : ℝ), ‖F (x, w)‖) =
          fun w => a⁻¹ * Real.exp (a * Y w - a * M w) := by
        ext w
        have h1 : ∀ x, ‖F (x, w)‖ = F (x, w) := fun x => Real.norm_of_nonneg (hF_nn (x, w))
        simp_rw [h1]
        have h2 := hinner w
        dsimp [F] at h2 ⊢
        field_simp [hane] at h2 ⊢
        linarith
      rw [heq_norm]
      refine Integrable.mono' (integrable_const a⁻¹) ?_ (Eventually.of_forall fun w => ?_)
      · exact ((Real.measurable_exp.comp
          ((measurable_const.mul hY).sub
            (measurable_const.mul hM))).const_mul a⁻¹).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt ha)) (le_of_lt (Real.exp_pos _)))]
        have hle1 : Real.exp (a * Y w - a * M w) ≤ 1 := by
          rw [Real.exp_le_one_iff]; have := hYM w; nlinarith
        calc a⁻¹ * Real.exp (a * Y w - a * M w)
            ≤ a⁻¹ * 1 := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr (le_of_lt ha))
          _ = a⁻¹ := mul_one _
  have hswap := MeasureTheory.integral_integral_swap (f := fun x w => F (x, w)) hF_int
  change (∫ w, Real.exp (a * Y w - a * M w) ∂P) =
      a * ∫ x in Set.Ioi (0 : ℝ), ∫ w, F (x, w) ∂P
  rw [hswap, ← MeasureTheory.integral_const_mul]
  congr 1; ext w; exact (hinner w).symm


/-- The half-line integral with the exact normalization used in Section 5.
No assertion about a differential operator is needed. -/
theorem bridge_trace_of_darling (hD : Darling1983)
    (hc : ∀ w, ContinuousOn (B w) (Icc 0 1)) (hz : ∀ w, B w 0 = 0)
    (hm : ∀ s, Measurable (fun w => B w s)) (hl : StandardBridgeLaw P B)
    (a : ℝ) (ha : 0 < a) :
    let Y := fun w => ∫ s in Icc (0:ℝ) 1, B w s
    let M := fun w => sSup (B w '' Icc 0 1)
    (∫ x in Ioi (0 : ℝ), ∫ w, (if M w < x then Real.exp (-a * (x - Y w)) else 0) ∂P) =
      Real.sqrt (2 * Real.pi) * ∑' j : ℕ, Real.exp (-((a ^ 2 / 2) ^
        ((1 : ℝ) / 3) * airyZero (j + 1))) := by
  intro Y M
  have he (b : ℝ) : (2:ℝ)^(-(1:ℝ)/3) * b * a^((2:ℝ)/3) =
      (a^2/2)^((1:ℝ)/3) * b := by
    rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul ha.le,
      show (-(1:ℝ)/3) = -((1:ℝ)/3) by ring, Real.rpow_neg (by positivity),
      show ((2:ℕ):ℝ) * ((1:ℝ)/3) = (2:ℝ)/3 by norm_num]
    ring
  have h := hD P B hc hz hm hl a ha
  simp_rw [he] at h
  apply mul_left_cancel₀ ha.ne'
  rw [← layer_before_trace P B hc hz hm ha, ← mul_assoc, mul_comm a, ← h]
  apply integral_congr_ae
  exact Eventually.of_forall fun w => congrArg Real.exp (by dsimp only [M,Y]; ring)

end PolyaHighDim
