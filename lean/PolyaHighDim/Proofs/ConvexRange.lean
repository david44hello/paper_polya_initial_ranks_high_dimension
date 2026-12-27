-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Inputs.Published
public import PolyaHighDim.Inputs.Standard
public import PolyaHighDim.Proofs.CoreSpectral
public import PolyaHighDim.Proofs.YangGammaTrace
public import PolyaHighDim.Proofs.AiryRationalBounds
public import PolyaHighDim.Proofs.BridgeLimitAndRanks

/-!
# Section 6: Proof of Theorem 6.1 (Convex Bodies `(c d)^d` Initial Rank Range)

Proof of Section 6 (bounded open convex sets):
- `wall_heat_bound` (eq. (6.1)): `|G| Z_G(t) ≤ |G| - ∫_G exp(-dist(x, ∂G)² / t) dx`.
- `inner_parallel_vol_exp`: `|{x ∈ U : dist(x, ∂U) > h}| ≤ |U| exp(-(S/V) h)`.
- `exists_good_four_frame`: selects an orthonormal 4-frame `O ∈ O(d)` with `M ≤ 4 S / √d`
  from `projArea_rot_avg_le` via Cauchy–Schwarz and averaging on `O(d)`.
- `outer_four_bound` (eq. (6.2)): `|W| / V ≤ e^{F/256} ≤ 1 + F/240` for `F ≤ 8`, `L = d/1024`.
- `inner_four_bound` (eq. (6.3)): `|K_h| / V ≤ e^{-F/3}` for `h = √d / 2` and large `d`.
- `riesz_low_order_bounds`: scalar tangent bounds for `σ = 0, 1/2` + Berezin–Li–Yau for `i = 0..3`.
- `surfaceArea_dilateSet`: scaling `surfaceArea (dilateSet r U) = r^{d-1} surfaceArea U`.
- `theorem_6_1_proof`: combines `F ≥ 8` and `F ≤ 8`, scales `E = 1`, and applies Euclidean
  isoperimetry + `weyl_radius_energy_le_linear` to obtain `(c d)^d` initial ranks.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real BigOperators Pointwise

noncomputable section

namespace PolyaHighDim

/-- **Equation (6.1) (Wall-heat bound for convex domains):**
For bounded open convex `G ⊂ ℝ^p` (`p ≥ 1`) and `t > 0`,
`|G| Z_G(t) ≤ |G| - ∫_G exp(-dist(x, ∂G)² / t) dx`. -/
theorem wall_heat_bound (hHeat : ConvexHeatKernelStandard)
    {p : ℕ} (hp : 1 ≤ p) {G : Set (Euc p)} (hG : IsBoundedPosOpen G) (hconv : Convex ℝ G)
    {t : ℝ} (ht : 0 < t) :
    vol G * normHeatTrace G t ≤
      vol G - ∫ x in G, Real.exp (-(Metric.infDist x (frontier G) ^ 2) / t) := by
  have hG_fvo : IsFiniteVolOpen G := hG.isFiniteVolOpen
  have hV_pos : 0 < vol G := hG_fvo.vol_pos
  have hV_ne : vol G ≠ 0 := ne_of_gt hV_pos
  unfold normHeatTrace
  rw [mul_div_cancel₀ _ hV_ne, hHeat.heatTrace_eq_integral_diag hp hG ht]
  have h4pi_pos : 0 < 4 * Real.pi * t := by positivity
  have hcancel : (4 * Real.pi * t) ^ ((p : ℝ) / 2) * (4 * Real.pi * t) ^ (-((p : ℝ) / 2)) = 1 := by
    rw [← Real.rpow_add h4pi_pos, add_neg_cancel, Real.rpow_zero]
  have hpt : ∀ x ∈ G,
      (4 * Real.pi * t) ^ ((p : ℝ) / 2) * hHeat.kernel G t x x ≤
        1 - Real.exp (-(Metric.infDist x (frontier G) ^ 2) / t) := by
    intro x hx
    have hle := hHeat.kernel_diag_le_halfSpace hp hG hconv ht x hx
    calc (4 * Real.pi * t) ^ ((p : ℝ) / 2) * hHeat.kernel G t x x
        ≤ (4 * Real.pi * t) ^ ((p : ℝ) / 2) *
            ((4 * Real.pi * t) ^ (-((p : ℝ) / 2)) *
              (1 - Real.exp (-(Metric.infDist x (frontier G) ^ 2) / t))) :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (le_of_lt h4pi_pos) _)
      _ = ((4 * Real.pi * t) ^ ((p : ℝ) / 2) * (4 * Real.pi * t) ^ (-((p : ℝ) / 2))) *
            (1 - Real.exp (-(Metric.infDist x (frontier G) ^ 2) / t)) := by ring
      _ = 1 - Real.exp (-(Metric.infDist x (frontier G) ^ 2) / t) := by rw [hcancel, one_mul]
  have : IsFiniteMeasure (volume.restrict G) := ⟨by simp [hG_fvo.2.2]⟩
  have hint_exp : IntegrableOn (fun x => Real.exp (-(Metric.infDist x (frontier G) ^ 2) / t)) G volume := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (Eventually.of_forall fun x => ?_)
    · exact (Real.continuous_exp.comp
        (((Metric.continuous_infDist_pt (frontier G)).pow 2).neg.div_const t)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _)), Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (le_of_lt ht)
  rw [← MeasureTheory.integral_const_mul]
  calc ∫ x in G, (4 * Real.pi * t) ^ ((p : ℝ) / 2) * hHeat.kernel G t x x
      ≤ ∫ x in G, (1 - Real.exp (-(Metric.infDist x (frontier G) ^ 2) / t)) :=
        setIntegral_mono_on ((hHeat.kernel_diag_integrable hp hG ht).const_mul _)
          ((integrableOn_const (hs := ne_of_lt hG_fvo.2.2)).sub hint_exp) hG.1.measurableSet hpt
    _ = (∫ _x in G, (1 : ℝ)) - ∫ x in G, Real.exp (-(Metric.infDist x (frontier G) ^ 2) / t) :=
        integral_sub (integrableOn_const (hs := ne_of_lt hG_fvo.2.2)) hint_exp
    _ = vol G - ∫ x in G, Real.exp (-(Metric.infDist x (frontier G) ^ 2) / t) := by simp [vol, Measure.real]

/-- Elementary exponential bound: `(1 + x / d)^d ≤ exp x` for `d ≥ 1` and `1 + x / d ≥ 0`. -/
theorem one_add_div_pow_le_exp {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hnn : 0 ≤ 1 + x / (d : ℝ)) :
    (1 + x / (d : ℝ)) ^ d ≤ Real.exp x := by
  have h1 : 1 + x / (d : ℝ) ≤ Real.exp (x / (d : ℝ)) := by
    have := Real.add_one_le_exp (x / (d : ℝ)); linarith
  calc (1 + x / (d : ℝ)) ^ d
      ≤ (Real.exp (x / (d : ℝ))) ^ d := pow_le_pow_left₀ hnn h1 d
    _ = Real.exp ((d : ℕ) * (x / (d : ℝ))) := (Real.exp_natCast_mul d (x / (d : ℝ))).symm
    _ = Real.exp x := by congr 1; field_simp

/-- Inner parallel volume exponential bound (§6, "Large surface area"):
`|{x ∈ U : dist(x, ∂U) > h}| ≤ |U| * exp(-(S/V) h)` for `h ≥ 0`. -/
theorem inner_parallel_vol_exp (hConv : ConvexGeometryStandard)
    {d : ℕ} (hd : 2 ≤ d) {U : Set (Euc d)} (hU : IsBoundedPosOpen U) (hconv : Convex ℝ U)
    {h : ℝ} (hh : 0 ≤ h) :
    vol {x ∈ U | h < Metric.infDist x (frontier U)} ≤
      vol U * Real.exp (-(surfaceArea U / vol U) * h) := by
  have hV_pos : 0 < vol U := hU.isFiniteVolOpen.vol_pos
  have hrt := hConv.inner_parallel_root_tangent hd hU hconv hh
  have hnn_lhs : 0 ≤ vol {x ∈ U | h < Metric.infDist x (frontier U)} := ENNReal.toReal_nonneg
  have hpow : (vol {x ∈ U | h < Metric.infDist x (frontier U)} ^ ((1 : ℝ) / d)) ^ d =
      vol {x ∈ U | h < Metric.infDist x (frontier U)} := by
    rw [← Real.rpow_natCast _ d, ← Real.rpow_mul hnn_lhs]
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    have : (1 : ℝ) / (d : ℝ) * (d : ℝ) = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hpowV : (vol U ^ ((1 : ℝ) / d)) ^ d = vol U := by
    rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (le_of_lt hV_pos)]
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    have : (1 : ℝ) / (d : ℝ) * (d : ℝ) = 1 := by field_simp
    rw [this, Real.rpow_one]
  by_cases hneg : 1 - h * (surfaceArea U / vol U) / (d : ℝ) ≤ 0
  · have hmax0 : max (1 - h * (surfaceArea U / vol U) / (d : ℝ)) 0 = 0 := max_eq_right hneg
    rw [hmax0, mul_zero] at hrt
    have h0 : vol {x ∈ U | h < Metric.infDist x (frontier U)} = 0 := by
      have hge0 : 0 ≤ vol {x ∈ U | h < Metric.infDist x (frontier U)} ^ ((1 : ℝ) / d) :=
        Real.rpow_nonneg hnn_lhs _
      have heq0 : vol {x ∈ U | h < Metric.infDist x (frontier U)} ^ ((1 : ℝ) / d) = 0 :=
        le_antisymm hrt hge0
      rw [← hpow, heq0, zero_pow (by omega : d ≠ 0)]
    rw [h0]
    exact mul_nonneg (le_of_lt hV_pos) (le_of_lt (Real.exp_pos _))
  · push_neg at hneg
    have hmax_eq : max (1 - h * (surfaceArea U / vol U) / (d : ℝ)) 0 =
        1 - h * (surfaceArea U / vol U) / (d : ℝ) := max_eq_left (le_of_lt hneg)
    rw [hmax_eq] at hrt
    have hraised := pow_le_pow_left₀ (Real.rpow_nonneg hnn_lhs _) hrt d
    rw [hpow, mul_pow, hpowV] at hraised
    have hexp : (1 - h * (surfaceArea U / vol U) / (d : ℝ)) ^ d ≤
        Real.exp (-(surfaceArea U / vol U) * h) := by
      have hrew : 1 - h * (surfaceArea U / vol U) / (d : ℝ) =
          1 + (-(surfaceArea U / vol U) * h) / (d : ℝ) := by ring
      rw [hrew]
      exact one_add_div_pow_le_exp (by omega) (by linarith)
    exact le_trans hraised (mul_le_mul_of_nonneg_left hexp (le_of_lt hV_pos))

/-- Mean squared boundary distance bound (§6, "Large surface area"):
from `inner_parallel_vol_exp` and layer-cake integration,
`∫_U dist(x, ∂U)² dx ≤ (2 / (S/V)²) * V`. -/
private theorem mean_sq_dist_le (hConv : ConvexGeometryStandard)
    {d : ℕ} (hd : 2 ≤ d) {U : Set (Euc d)} (hU : IsBoundedPosOpen U) (hconv : Convex ℝ U)
    (hS_pos : 0 < surfaceArea U) :
    ∫ x in U, Metric.infDist x (frontier U) ^ 2 ≤ 2 * vol U / (surfaceArea U / vol U) ^ 2 := by
  have hU_fvo : IsFiniteVolOpen U := hU.isFiniteVolOpen
  have hV_pos : 0 < vol U := hU_fvo.vol_pos
  set s := surfaceArea U / vol U
  have hs_pos : 0 < s := div_pos hS_pos hV_pos
  have : IsFiniteMeasure (volume.restrict U) := ⟨by simp [hU_fvo.2.2]⟩
  -- Boundedness of `dist(x, frontier U)` on bounded `U` gives integrability:
  obtain ⟨R0, hR0⟩ := hU.2.1.subset_closedBall (0 : Euc d)
  -- Layer-cake: `dist(x, ∂U)² = ∫_{0}^{∞} 2 h * 1_{h < dist(x, ∂U)} dh`, apply Tonelli!
  let F : Euc d × ℝ → ℝ := fun p =>
    if p.2 < Metric.infDist p.1 (frontier U) then 2 * p.2 else 0
  have hF_meas : Measurable F := by
    apply Measurable.ite _ (measurable_const.mul measurable_snd) measurable_const
    exact measurableSet_lt measurable_snd
      ((Metric.continuous_infDist_pt (frontier U)).measurable.comp measurable_fst)
  have hinner_x : ∀ x : Euc d, ∫ h in Set.Ioi (0 : ℝ), F (x, h) = Metric.infDist x (frontier U) ^ 2 := by
    intro x
    set r := Metric.infDist x (frontier U)
    have hr0 : 0 ≤ r := Metric.infDist_nonneg
    have hsplit : (fun h : ℝ => F (x, h)) = (Set.Iio r).indicator (fun h => 2 * h) := by
      ext h; dsimp [F, r]; by_cases hh : h < r
      · rw [if_pos hh, Set.indicator_of_mem hh]
      · rw [if_neg hh, Set.indicator_of_notMem hh]
    rw [hsplit, MeasureTheory.integral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio]
    have hinter : Set.Iio r ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) r := Set.inter_comm _ _
    rw [hinter, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr0]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun h : ℝ => h ^ 2)
      (f' := fun h : ℝ => 2 * h) (a := 0) (b := r)
      (fun h _ => by simpa using hasDerivAt_pow 2 h)
      ((continuous_const.mul continuous_id : Continuous fun h : ℝ => 2 * h).intervalIntegrable 0 r)
    simpa using hftc
  have hinner_h : ∀ h : ℝ, 0 < h →
      ∫ x in U, F (x, h) = 2 * h * vol {x ∈ U | h < Metric.infDist x (frontier U)} := by
    intro h _
    have hsplit : (fun x : Euc d => F (x, h)) =
        {x : Euc d | h < Metric.infDist x (frontier U)}.indicator (fun _ => 2 * h) := by
      ext x; dsimp [F]; by_cases hh : h < Metric.infDist x (frontier U)
      · simp [hh, Set.indicator_of_mem]
      · simp [hh, Set.indicator_of_notMem]
    have hmeas_S : MeasurableSet {x : Euc d | h < Metric.infDist x (frontier U)} :=
      measurableSet_lt measurable_const (Metric.continuous_infDist_pt (frontier U)).measurable
    rw [hsplit, MeasureTheory.integral_indicator hmeas_S, Measure.restrict_restrict hmeas_S]
    have hinter : {x : Euc d | h < Metric.infDist x (frontier U)} ∩ U =
        {x ∈ U | h < Metric.infDist x (frontier U)} := Set.inter_comm _ _
    rw [hinter, setIntegral_const, smul_eq_mul, mul_comm]; rfl
  -- Check `∫_0^∞ 2 h * vol U * exp(-s h) dh = 2 vol U / s²`:
  have hgamma2 : ∫ h in Set.Ioi (0 : ℝ), 2 * h * (vol U * Real.exp (-s * h)) = 2 * vol U / s ^ 2 := by
    have hderiv : ∀ h ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ => -2 * vol U * ((t / s + 1 / s ^ 2) * Real.exp (-s * t)))
          (2 * h * (vol U * Real.exp (-s * h))) h := by
      intro h _
      have hd1 : HasDerivAt (fun t : ℝ => t / s + 1 / s ^ 2) s⁻¹ h := by
        simpa using ((hasDerivAt_id h).div_const s).add_const (1 / s ^ 2)
      have hd2 : HasDerivAt (fun t : ℝ => Real.exp (-s * t)) (Real.exp (-s * h) * (-s)) h := by
        simpa using ((hasDerivAt_id h).const_mul (-s)).exp
      have hd3 := (hd1.mul hd2).const_mul (-2 * vol U)
      convert hd3 using 1
      have hsne : s ≠ 0 := ne_of_gt hs_pos
      field_simp [hsne]; ring
    have hlim : Tendsto (fun t : ℝ => -2 * vol U * ((t / s + 1 / s ^ 2) * Real.exp (-s * t))) atTop (nhds 0) := by
      have h1 : Tendsto (fun t : ℝ => t * Real.exp (-s * t)) atTop (nhds 0) := by
        have hst := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hcomp := hst.comp (Tendsto.const_mul_atTop hs_pos tendsto_id)
        have hrew : ∀ t : ℝ, t * Real.exp (-s * t) = s⁻¹ * ((s * t) ^ 1 * Real.exp (-(s * t))) := by
          intro t; simp only [pow_one, neg_mul]; field_simp [ne_of_gt hs_pos]
        simp_rw [hrew]
        simpa [Function.comp_def] using (tendsto_const_nhds (x := s⁻¹)).mul hcomp
      have h2 : Tendsto (fun t : ℝ => Real.exp (-s * t)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hs_pos) tendsto_id)
      have hrew : ∀ t : ℝ, -2 * vol U * ((t / s + 1 / s ^ 2) * Real.exp (-s * t)) =
          (-2 * vol U / s) * (t * Real.exp (-s * t)) + (-2 * vol U / s ^ 2) * Real.exp (-s * t) := by
        intro t; ring
      simp_rw [hrew]
      simpa using ((tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul h2))
    have hftc := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
      (fun h hh => by have : 0 ≤ h := le_of_lt hh; positivity) hlim
    rw [div_eq_mul_inv]
    simpa [sub_zero, mul_assoc] using hftc
  have hint_dom : IntegrableOn (fun h : ℝ => 2 * h * (vol U * Real.exp (-s * h))) (Set.Ioi 0) volume := by
    refine integrableOn_Ioi_deriv_of_nonneg (g := fun t : ℝ => -2 * vol U * ((t / s + 1 / s ^ 2) * Real.exp (-s * t)))
      (a := 0) (l := 0) ?_ ?_ ?_ ?_
    · exact (show Continuous fun t : ℝ => -2 * vol U * ((t / s + 1 / s ^ 2) * Real.exp (-s * t)) by fun_prop).continuousWithinAt
    · intro h _
      have hd1 : HasDerivAt (fun t : ℝ => t / s + 1 / s ^ 2) s⁻¹ h := by
        simpa using ((hasDerivAt_id h).div_const s).add_const (1 / s ^ 2)
      have hd2 : HasDerivAt (fun t : ℝ => Real.exp (-s * t)) (Real.exp (-s * h) * (-s)) h := by
        simpa using ((hasDerivAt_id h).const_mul (-s)).exp
      convert (hd1.mul hd2).const_mul (-2 * vol U) using 1
      field_simp [ne_of_gt hs_pos]; ring
    · intro h hh; have : 0 ≤ h := le_of_lt hh; positivity
    · have h1 : Tendsto (fun t : ℝ => t * Real.exp (-s * t)) atTop (nhds 0) := by
        have hst := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hcomp := hst.comp (Tendsto.const_mul_atTop hs_pos tendsto_id)
        have hrew : ∀ t : ℝ, t * Real.exp (-s * t) = s⁻¹ * ((s * t) ^ 1 * Real.exp (-(s * t))) := by
          intro t; simp only [pow_one, neg_mul]; field_simp [ne_of_gt hs_pos]
        simp_rw [hrew]; simpa [Function.comp_def] using (tendsto_const_nhds (x := s⁻¹)).mul hcomp
      have h2 : Tendsto (fun t : ℝ => Real.exp (-s * t)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hs_pos) tendsto_id)
      have hrew : ∀ t : ℝ, -2 * vol U * ((t / s + 1 / s ^ 2) * Real.exp (-s * t)) =
          (-2 * vol U / s) * (t * Real.exp (-s * t)) + (-2 * vol U / s ^ 2) * Real.exp (-s * t) := by
        intro t; ring
      simp_rw [hrew]; simpa using ((tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul h2))
  have hF_int : Integrable F ((volume.restrict U).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
      refine Integrable.mono' (integrable_const (2 * h))
        (hF_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      dsimp [F]; split_ifs
      · exact le_of_eq (abs_of_pos (by linarith [Set.mem_Ioi.mp hh]))
      · simp; linarith [Set.mem_Ioi.mp hh]
    · have hcongr : (fun h : ℝ => ∫ x in U, ‖F (x, h)‖) =ᵐ[volume.restrict (Set.Ioi 0)]
          fun h : ℝ => 2 * h * vol {x ∈ U | h < Metric.infDist x (frontier U)} := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
        have hnn : ∀ x, ‖F (x, h)‖ = F (x, h) := fun x =>
          Real.norm_of_nonneg (by dsimp [F]; split_ifs <;> linarith [Set.mem_Ioi.mp hh])
        simp_rw [hnn]; exact hinner_h h hh
      refine Integrable.mono' hint_dom ?_ ?_
      · exact ((show StronglyMeasurable (Function.uncurry fun x h => ‖F (x, h)‖) from
          hF_meas.norm.stronglyMeasurable).integral_prod_left (μ := volume.restrict U)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi, hcongr] with h hh heq
        rw [Real.norm_of_nonneg (setIntegral_nonneg hU.1.measurableSet fun x _ => norm_nonneg _), heq]
        exact mul_le_mul_of_nonneg_left (inner_parallel_vol_exp hConv hd hU hconv (le_of_lt hh)) (by linarith [Set.mem_Ioi.mp hh])
  have hswap := MeasureTheory.integral_integral_swap (f := fun x h => F (x, h)) hF_int
  have hlhs : ∫ x in U, Metric.infDist x (frontier U) ^ 2 = ∫ x in U, ∫ h in Set.Ioi (0 : ℝ), F (x, h) := by
    congr 1; ext x; exact (hinner_x x).symm
  rw [hlhs, hswap, ← hgamma2]
  have hint_lhs : IntegrableOn (fun h : ℝ => ∫ x in U, F (x, h)) (Set.Ioi 0) volume := by
    have hm : AEStronglyMeasurable (fun h : ℝ => ∫ x in U, F (x, h)) (volume.restrict (Set.Ioi 0)) :=
      ((show StronglyMeasurable (Function.uncurry fun x h => F (x, h)) from
        hF_meas.stronglyMeasurable).integral_prod_left (μ := volume.restrict U)).aestronglyMeasurable
    refine Integrable.mono' hint_dom hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
    have hnn : 0 ≤ ∫ x in U, F (x, h) := setIntegral_nonneg hU.1.measurableSet fun x _ => by
      dsimp [F]; split_ifs <;> linarith [Set.mem_Ioi.mp hh]
    rw [Real.norm_of_nonneg hnn, hinner_h h hh]
    exact mul_le_mul_of_nonneg_left (inner_parallel_vol_exp hConv hd hU hconv (le_of_lt hh)) (by linarith [Set.mem_Ioi.mp hh])
  refine setIntegral_mono_on hint_lhs hint_dom measurableSet_Ioi fun h hh => ?_
  rw [hinner_h h hh]
  exact mul_le_mul_of_nonneg_left (inner_parallel_vol_exp hConv hd hU hconv (le_of_lt hh)) (by linarith [Set.mem_Ioi.mp hh])

/-- **Selection of a good orthonormal 4-frame (§6, "Two convex volume estimates"):**
From `projArea_rot_avg_le` and Cauchy–Schwarz on `Fin 4`, there exists `O ∈ O(d)` with
`M = ∑_{i : Fin 4} projArea U (O e_i) ≤ 4 S / √d`. -/
theorem exists_good_four_frame (hConv : ConvexGeometryStandard)
    {d : ℕ} (hd : 5 ≤ d) {U : Set (Euc d)} (hU : IsBoundedPosOpen U) (hconv : Convex ℝ U) :
    ∃ O : OrthGroup d,
      (∑ i : Fin 4, hConv.projArea U (actOrth O (EuclideanSpace.single ⟨i.1, by omega⟩ 1))) ≤
        4 * surfaceArea U / Real.sqrt (d : ℝ) := by
  haveI : IsProbabilityMeasure (haarProbOd d) := haarProbOd_isProb d
  let g : OrthGroup d → ℝ := fun O =>
    ∑ i : Fin 4, hConv.projArea U (actOrth O (EuclideanSpace.single ⟨i.1, by omega⟩ 1))
  have hg_cont : Continuous g := by
    have hterm : ∀ i : Fin 4, Continuous (fun O : OrthGroup d =>
        hConv.projArea U (actOrth O (EuclideanSpace.single ⟨i.1, by omega⟩ 1))) := by
      intro i
      apply (hConv.projArea_continuous hU hconv).comp
      have h1 : Continuous (fun O : OrthGroup d =>
          (fun r : Fin d => (O.1.mulVec (EuclideanSpace.single (⟨i.1, by omega⟩ : Fin d) (1 : ℝ)).ofLp) r)) := by
        apply continuous_pi; intro r
        simp only [Matrix.mulVec, dotProduct]
        have hsum : ∀ (S : Finset (Fin d)), Continuous (fun O : OrthGroup d =>
            ∑ c ∈ S, O.1 r c * (EuclideanSpace.single (⟨i.1, by omega⟩ : Fin d) (1 : ℝ)).ofLp c) := by
          intro S; induction S using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            have hO : Continuous (fun O : OrthGroup d => O.1 r a) :=
              ((continuous_apply a).comp
                (continuous_apply r : Continuous fun M : Matrix (Fin d) (Fin d) ℝ => M r)).comp
                (continuous_subtypeVal : Continuous fun O : OrthGroup d => (O.1 : Matrix (Fin d) (Fin d) ℝ))
            exact (hO.mul continuous_const).add ih
        exact hsum Finset.univ
      exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp h1
    have h4 : ∀ (S : Finset (Fin 4)), Continuous (fun O : OrthGroup d =>
        ∑ i ∈ S, hConv.projArea U (actOrth O (EuclideanSpace.single ⟨i.1, by omega⟩ 1))) := by
      intro S; induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hterm a).add ih
    exact h4 Finset.univ
  have hsq_le : ∀ O : OrthGroup d,
      (g O) ^ 2 ≤ 4 * ∑ i : Fin 4, (hConv.projArea U (actOrth O (EuclideanSpace.single ⟨i.1, by omega⟩ 1))) ^ 2 := by
    intro O; dsimp [g]
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    generalize hConv.projArea U (actOrth O (EuclideanSpace.single ⟨(0 : Fin 4).1, by omega⟩ 1)) = a0
    generalize hConv.projArea U (actOrth O (EuclideanSpace.single ⟨(1 : Fin 4).1, by omega⟩ 1)) = a1
    generalize hConv.projArea U (actOrth O (EuclideanSpace.single ⟨(2 : Fin 4).1, by omega⟩ 1)) = a2
    generalize hConv.projArea U (actOrth O (EuclideanSpace.single ⟨(3 : Fin 4).1, by omega⟩ 1)) = a3
    nlinarith [sq_nonneg (a0 - a1), sq_nonneg (a0 - a2), sq_nonneg (a0 - a3),
      sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a2 - a3)]
  have hint_sq : Integrable (fun O : OrthGroup d => (g O) ^ 2) (haarProbOd d) :=
    (hg_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_term : ∀ i : Fin 4,
      Integrable (fun O : OrthGroup d =>
        (hConv.projArea U (actOrth O (EuclideanSpace.single ⟨i.1, by omega⟩ 1))) ^ 2) (haarProbOd d) := by
    intro i
    have hcont_i : Continuous (fun O : OrthGroup d =>
        (hConv.projArea U (actOrth O (EuclideanSpace.single ⟨i.1, by omega⟩ 1))) ^ 2) := by
      apply Continuous.pow _ 2
      apply (hConv.projArea_continuous hU hconv).comp
      have h1 : Continuous (fun O : OrthGroup d =>
          (fun r : Fin d => (O.1.mulVec (EuclideanSpace.single (⟨i.1, by omega⟩ : Fin d) (1 : ℝ)).ofLp) r)) := by
        apply continuous_pi; intro r
        simp only [Matrix.mulVec, dotProduct]
        have hsum : ∀ (S : Finset (Fin d)), Continuous (fun O : OrthGroup d =>
            ∑ c ∈ S, O.1 r c * (EuclideanSpace.single (⟨i.1, by omega⟩ : Fin d) (1 : ℝ)).ofLp c) := by
          intro S; induction S using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            have hO : Continuous (fun O : OrthGroup d => O.1 r a) :=
              ((continuous_apply a).comp
                (continuous_apply r : Continuous fun M : Matrix (Fin d) (Fin d) ℝ => M r)).comp
                (continuous_subtypeVal : Continuous fun O : OrthGroup d => (O.1 : Matrix (Fin d) (Fin d) ℝ))
            exact (hO.mul continuous_const).add ih
        exact hsum Finset.univ
      exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp h1
    exact hcont_i.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_avg : ∫ O : OrthGroup d, (g O) ^ 2 ∂(haarProbOd d) ≤ (4 * surfaceArea U / Real.sqrt (d : ℝ)) ^ 2 := by
    have h1 : ∫ O : OrthGroup d, (g O) ^ 2 ∂(haarProbOd d) ≤
        4 * ∑ i : Fin 4, ∫ O : OrthGroup d,
          (hConv.projArea U (actOrth O (EuclideanSpace.single ⟨i.1, by omega⟩ 1))) ^ 2 ∂(haarProbOd d) := by
      rw [← MeasureTheory.integral_finsetSum _ (fun i _ => hint_term i), ← MeasureTheory.integral_const_mul]
      exact integral_mono hint_sq ((integrable_finsetSum _ fun i _ => hint_term i).const_mul 4) hsq_le
    have h2 : ∑ i : Fin 4, ∫ O : OrthGroup d,
        (hConv.projArea U (actOrth O (EuclideanSpace.single ⟨i.1, by omega⟩ 1))) ^ 2 ∂(haarProbOd d) ≤
        ∑ _i : Fin 4, (surfaceArea U) ^ 2 / (d : ℝ) :=
      Finset.sum_le_sum fun i _ => hConv.projArea_rot_avg_le (by omega) hU hconv ⟨i.1, by omega⟩
    have h3 : 4 * ∑ _i : Fin 4, (surfaceArea U) ^ 2 / (d : ℝ) =
        (4 * surfaceArea U / Real.sqrt (d : ℝ)) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    linarith
  -- By contradiction, if `(g O)^2 > B^2` for all `O`, then `∫ (g O)^2 > B^2` on compact `O(d)`:
  by_contra hnone
  push_neg at hnone
  have hS_nn : 0 ≤ surfaceArea U := by
    have hV_pos : 0 < vol U := hU.isFiniteVolOpen.vol_pos
    have hR_pos : 0 < volRadius U := Real.rpow_pos_of_pos (div_pos hV_pos (unitBallVol_pos (by omega))) _
    have hiso := hConv.isoperimetric (by omega) hU hconv
    have : 0 < (d : ℝ) / volRadius U := by positivity
    have : 0 < surfaceArea U / vol U := lt_of_lt_of_le this hiso
    exact le_of_lt ((div_pos_iff_of_pos_right hV_pos).mp this)
  have hB_nn : 0 ≤ 4 * surfaceArea U / Real.sqrt (d : ℝ) := by positivity
  -- Compact `O(d)` is nonempty (`1 ∈ O(d)`), so continuous `g` attains its minimum `m > B`:
  obtain ⟨O0, _, hO0_min⟩ := isCompact_univ.exists_isMinOn ⟨(1 : OrthGroup d), Set.mem_univ _⟩ hg_cont.continuousOn
  have hm_gt : 4 * surfaceArea U / Real.sqrt (d : ℝ) < g O0 := hnone O0
  have hsq_gt : (4 * surfaceArea U / Real.sqrt (d : ℝ)) ^ 2 < (g O0) ^ 2 := by nlinarith
  have hle_int : (g O0) ^ 2 ≤ ∫ O : OrthGroup d, (g O) ^ 2 ∂(haarProbOd d) := by
    have hconst : ∫ _O : OrthGroup d, (g O0) ^ 2 ∂(haarProbOd d) = (g O0) ^ 2 := by
      simp [integral_const, probReal_univ]
    rw [← hconst]
    exact integral_mono (integrable_const _) hint_sq fun O => by
      have h1 : g O0 ≤ g O := hO0_min (Set.mem_univ O)
      have h0 : 0 ≤ g O0 := Finset.sum_nonneg fun i _ => hConv.projArea_nonneg U _
      nlinarith
  linarith

/-- **Outer 4-cube volume bound (eq. (6.2)):**
For `F = √d * (S / V) ≤ 8`, `L = d / 1024`, and `M ≤ 4 S / √d`,
`|W| / V ≤ exp(F / 256) ≤ 1 + F / 240`. -/
theorem outer_four_bound {d : ℕ} (hd : 5 ≤ d) {V S M : ℝ}
    (hV : 0 < V) (hS : 0 ≤ S) (hM0 : 0 ≤ M) (hM : M ≤ 4 * S / Real.sqrt d)
    (hF8 : Real.sqrt d * (S / V) ≤ 8) :
    let F := Real.sqrt d * (S / V)
    let L : ℝ := (d : ℝ) / 1024
    (1 + L * M / ((d : ℝ) * V)) ^ d ≤ Real.exp (F / 256) ∧
    Real.exp (F / 256) ≤ 1 + F / 240 := by
  intro F L
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hF0 : 0 ≤ F := by dsimp [F]; positivity
  have hLM : L * M / V ≤ F / 256 := by
    have h1 : L * M ≤ ((d : ℝ) / 1024) * (4 * S / Real.sqrt (d : ℝ)) :=
      mul_le_mul_of_nonneg_left hM (by dsimp [L]; positivity)
    have h2 : ((d : ℝ) / 1024) * (4 * S / Real.sqrt (d : ℝ)) / V = F / 256 := by
      dsimp [F]
      have hds : (d : ℝ) / Real.sqrt (d : ℝ) = Real.sqrt (d : ℝ) := by
        rw [div_eq_iff (ne_of_gt hsd_pos), Real.mul_self_sqrt (le_of_lt hd_pos)]
      calc ((d : ℝ) / 1024) * (4 * S / Real.sqrt (d : ℝ)) / V
          = ((d : ℝ) / Real.sqrt (d : ℝ)) * (S / V) / 256 := by ring
        _ = Real.sqrt (d : ℝ) * (S / V) / 256 := by rw [hds]
    calc L * M / V ≤ ((d : ℝ) / 1024) * (4 * S / Real.sqrt (d : ℝ)) / V :=
          div_le_div_of_nonneg_right h1 (le_of_lt hV)
      _ = F / 256 := h2
  constructor
  · have hrew : 1 + L * M / ((d : ℝ) * V) = 1 + (L * M / V) / (d : ℝ) := by ring
    rw [hrew]
    exact le_trans (one_add_div_pow_le_exp (by omega) (by positivity)) (Real.exp_le_exp.mpr hLM)
  · set u := F / 256
    have hu0 : 0 ≤ u := by dsimp [u]; positivity
    have h1mu : 0 < 1 - u := by dsimp [u]; linarith
    have hexp_inv : 1 - u ≤ Real.exp (-u) := by have := Real.add_one_le_exp (-u); linarith
    have hexp_le : Real.exp u ≤ (1 - u)⁻¹ := by
      rw [← inv_inv (Real.exp u), ← Real.exp_neg]; exact inv_anti₀ h1mu hexp_inv
    have hrat : (1 - u)⁻¹ ≤ 1 + F / 240 := by
      rw [inv_le_comm₀ h1mu (by positivity : 0 < 1 + F / 240)]
      rw [inv_le_iff_one_le_mul₀ (by positivity : 0 < 1 + F / 240)]
      dsimp [u]; nlinarith
    exact le_trans hexp_le hrat

/-- **Inner depth bound (eq. (6.3)):**
For `d ≥ 100`, `L = d / 1024`, `h = √d / 2`, `M ≤ 4 S / √d`,
`max (1 + ((L + h) M - h S) / (d V)) 0 ^ d ≤ exp (-F / 3)`. -/
theorem inner_four_bound {d : ℕ} (hd : 200 ≤ d) {V S M : ℝ}
    (hV : 0 < V) (hS : 0 ≤ S) (hM0 : 0 ≤ M) (hM : M ≤ 4 * S / Real.sqrt d) :
    let F := Real.sqrt d * (S / V)
    let L : ℝ := (d : ℝ) / 1024
    let h : ℝ := Real.sqrt d / 2
    max (1 + ((L + h) * M - h * S) / ((d : ℝ) * V)) 0 ^ d ≤ Real.exp (-F / 3) := by
  intro F L h
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hsd_ge14 : (14 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show 14 ^ 2 ≤ d by omega))
  by_cases hneg : 1 + ((L + h) * M - h * S) / ((d : ℝ) * V) ≤ 0
  · rw [max_eq_right hneg, zero_pow (by omega : d ≠ 0)]
    exact le_of_lt (Real.exp_pos _)
  · push_neg at hneg
    rw [max_eq_left (le_of_lt hneg)]
    have hnum : ((L + h) * M - h * S) / V ≤ -F / 3 := by
      have h1 : (L + h) * M ≤ (L + h) * (4 * S / Real.sqrt (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hM (by dsimp [L, h]; positivity)
      have h2 : (L + h) * (4 * S / Real.sqrt (d : ℝ)) - h * S =
          (4 * L / Real.sqrt (d : ℝ) + 2 - Real.sqrt (d : ℝ) / 2) * S := by
        dsimp [L, h]; field_simp; ring
      have hds : (d : ℝ) / Real.sqrt (d : ℝ) = Real.sqrt (d : ℝ) := by
        rw [div_eq_iff (ne_of_gt hsd_pos), Real.mul_self_sqrt (le_of_lt hd_pos)]
      have h3 : 4 * L / Real.sqrt (d : ℝ) = Real.sqrt (d : ℝ) / 256 := by
        dsimp [L]
        calc 4 * ((d : ℝ) / 1024) / Real.sqrt (d : ℝ)
            = ((d : ℝ) / Real.sqrt (d : ℝ)) / 256 := by ring
          _ = Real.sqrt (d : ℝ) / 256 := by rw [hds]
      have h4 : 4 * L / Real.sqrt (d : ℝ) + 2 - Real.sqrt (d : ℝ) / 2 ≤ -Real.sqrt (d : ℝ) / 3 := by
        rw [h3]; linarith [hsd_ge14]
      have h5 : (L + h) * M - h * S ≤ (-Real.sqrt (d : ℝ) / 3) * S := by
        calc (L + h) * M - h * S
            ≤ (L + h) * (4 * S / Real.sqrt (d : ℝ)) - h * S := by linarith
          _ = (4 * L / Real.sqrt (d : ℝ) + 2 - Real.sqrt (d : ℝ) / 2) * S := h2
          _ ≤ (-Real.sqrt (d : ℝ) / 3) * S := mul_le_mul_of_nonneg_right h4 hS
      calc ((L + h) * M - h * S) / V
          ≤ ((-Real.sqrt (d : ℝ) / 3) * S) / V := div_le_div_of_nonneg_right h5 (le_of_lt hV)
        _ = -F / 3 := by dsimp [F]; ring
    have hrew : 1 + ((L + h) * M - h * S) / ((d : ℝ) * V) =
        1 + (((L + h) * M - h * S) / V) / (d : ℝ) := by ring
    rw [hrew]
    exact le_trans (one_add_div_pow_le_exp (by omega) (by linarith)) (Real.exp_le_exp.mpr hnum)

/-- Elementary exponential bound `1 - exp(-F/3) ≥ F/9` for `0 ≤ F ≤ 8` (§6 end of proof). -/
theorem one_sub_exp_ge_div_nine {F : ℝ} (hF0 : 0 ≤ F) (hF8 : F ≤ 8) :
    F / 9 ≤ 1 - Real.exp (-F / 3) := by
  have hexp83 : (9 : ℝ) ≤ Real.exp (8 / 3 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 3) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h
    norm_num at h; linarith
  have hneg83 : Real.exp (-(8 / 3 : ℝ)) ≤ 1 / 9 := by
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by norm_num; linarith)
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(8 / 3 : ℝ)))
    (sub_nonneg.mpr ((div_le_one (by norm_num : (0 : ℝ) < 8)).mpr hF8))
    (div_nonneg hF0 (by norm_num : (0 : ℝ) ≤ 8)) (sub_add_cancel 1 _)
  have harg : (1 - F / 8) * (0 : ℝ) + (F / 8) * (-(8 / 3 : ℝ)) = -F / 3 := by ring
  simp only [smul_eq_mul, harg, Real.exp_zero, mul_one] at hconv
  nlinarith

/-- Scaling of `surfaceArea` under positive dilation `dilateSet r U` for bounded open convex `U`:
`surfaceArea (dilateSet r U) = r^{d-1} * surfaceArea U`. -/
private theorem surfaceArea_dilateSet {d : ℕ} (hd : 1 ≤ d) {U : Set (Euc d)}
    (hU : IsBoundedPosOpen U) {r : ℝ} (hr : 0 < r) :
    surfaceArea (dilateSet r U) = r ^ (d - 1) * surfaceArea U := by
  have hset_eq : ∀ ε : ℝ, 0 < ε →
      dilateSet r U + ε • Metric.ball (0 : Euc d) 1 =
        dilateSet r (U + (ε / r) • Metric.ball (0 : Euc d) 1) := by
    intro ε hε; ext x; constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rcases hb with ⟨y, hy, rfl⟩
      show r⁻¹ • (a + ε • y) ∈ U + (ε / r) • Metric.ball (0 : Euc d) 1
      refine ⟨r⁻¹ • a, ha, (ε / r) • y, ⟨y, hy, rfl⟩, ?_⟩
      rw [smul_add, smul_smul]; congr 2; ring
    · intro hx
      rcases hx with ⟨a, ha, b, hb, hab⟩
      rcases hb with ⟨y, hy, rfl⟩
      refine ⟨r • a, ?_, ε • y, ⟨y, hy, rfl⟩, ?_⟩
      · show r⁻¹ • (r • a) ∈ U; rwa [inv_smul_smul₀ (ne_of_gt hr)]
      · have h1 := congr_arg (r • ·) hab
        simp only [smul_inv_smul₀ (ne_of_gt hr), smul_add, smul_smul] at h1
        rw [← h1]; congr 2; field_simp [ne_of_gt hr]
  have hf_eq : ∀ ε : ℝ, 0 < ε →
      (vol (dilateSet r U + ε • Metric.ball (0 : Euc d) 1) - vol (dilateSet r U)) / ε =
        r ^ (d - 1) * ((vol (U + (ε / r) • Metric.ball (0 : Euc d) 1) - vol U) / (ε / r)) := by
    intro ε hε
    rw [hset_eq ε hε, vol_dilateSet hr, vol_dilateSet hr]
    have hpow : r ^ d = r * r ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hpow]; field_simp [ne_of_gt hr, ne_of_gt hε]
  -- Show `g(δ) = (vol (U + δ B_1) - vol U) / δ` is bounded in `[0, M]` near `0⁺`:
  have hg_nn : ∀ δ : ℝ, 0 < δ → 0 ≤ (vol (U + δ • Metric.ball (0 : Euc d) 1) - vol U) / δ := by
    intro δ hδ
    have hsub : U ⊆ U + δ • Metric.ball (0 : Euc d) 1 := fun x hx =>
      ⟨x, hx, 0, ⟨0, Metric.mem_ball_self zero_lt_one, smul_zero δ⟩, add_zero x⟩
    obtain ⟨R0, hR0⟩ := hU.2.1.subset_closedBall (0 : Euc d)
    have hbdd : volume (U + δ • Metric.ball (0 : Euc d) 1) < ⊤ := by
      have hsubB : U + δ • Metric.ball (0 : Euc d) 1 ⊆ Metric.closedBall (0 : Euc d) (max R0 0 + δ) := by
        rintro _ ⟨a, ha, _, ⟨y, hy, rfl⟩, rfl⟩
        have ha' : ‖a‖ ≤ R0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hR0 ha
        have hy' : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
        simp only [Metric.mem_closedBall, dist_zero_right]
        calc ‖a + δ • y‖ ≤ ‖a‖ + ‖δ • y‖ := norm_add_le _ _
          _ = ‖a‖ + δ * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
          _ ≤ max R0 0 + δ := by nlinarith [le_max_left R0 0]
      exact lt_of_le_of_lt (measure_mono hsubB) measure_closedBall_lt_top
    have hle : vol U ≤ vol (U + δ • Metric.ball (0 : Euc d) 1) :=
      ENNReal.toReal_mono (ne_of_lt hbdd) (measure_mono hsub)
    exact div_nonneg (sub_nonneg.mpr hle) (le_of_lt hδ)
  -- Scaling `Filter.liminf` under positive multiplication and `ε ↦ ε / r` fixing `𝓝[>] 0`:
  let g : ℝ → ℝ := fun δ => (vol (U + δ • Metric.ball (0 : Euc d) 1) - vol U) / δ
  have hcongr : (fun ε : ℝ => (vol (dilateSet r U + ε • Metric.ball (0 : Euc d) 1) - vol (dilateSet r U)) / ε) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε => r ^ (d - 1) * g (ε / r) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hf_eq ε hε
  unfold surfaceArea
  rw [Filter.liminf_congr hcongr]
  have hliminf_mul : ∀ {l : Filter ℝ} (c : ℝ) (hc : 0 < c) (f : ℝ → ℝ),
      Filter.liminf (fun x => c * f x) l = c * Filter.liminf f l := by
    intro l c hc f
    rw [Filter.liminf_eq, Filter.liminf_eq]
    have hset : {a : ℝ | ∀ᶠ x in l, a ≤ c * f x} = (c * ·) '' {b : ℝ | ∀ᶠ x in l, b ≤ f x} := by
      ext a; constructor
      · intro ha
        refine ⟨c⁻¹ * a, ?_, mul_inv_cancel_left₀ (ne_of_gt hc) a⟩
        filter_upwards [ha] with x hx
        exact (inv_mul_le_iff₀ hc).mpr hx
      · rintro ⟨b, hb, rfl⟩
        filter_upwards [hb] with x hx
        exact mul_le_mul_of_nonneg_left hx (le_of_lt hc)
    rw [hset]
    exact Real.sSup_smul_of_nonneg (le_of_lt hc) _
  rw [hliminf_mul (r ^ (d - 1)) (pow_pos hr _)]
  congr 1
  rw [Filter.liminf_eq, Filter.liminf_eq]
  congr 1; ext a
  simp only [Set.mem_setOf_eq, Filter.Eventually, Metric.mem_nhdsWithin_iff, Set.subset_def,
    Set.mem_inter_iff, Metric.mem_ball, Real.dist_eq, sub_zero, Set.mem_Ioi, Set.mem_setOf_eq]
  constructor
  · rintro ⟨η, hη, hP⟩
    refine ⟨η / r, div_pos hη hr, fun δ ⟨hδ, hδ0⟩ => ?_⟩
    have h1 : |δ * r| < η := by
      rw [abs_of_pos (mul_pos hδ0 hr)]
      rw [abs_of_pos hδ0] at hδ
      exact (lt_div_iff₀ hr).mp hδ
    have h2 := hP (δ * r) ⟨h1, mul_pos hδ0 hr⟩
    rwa [mul_div_cancel_right₀ δ (ne_of_gt hr)] at h2
  · rintro ⟨η, hη, hP⟩
    refine ⟨η * r, mul_pos hη hr, fun ε ⟨hε, hε0⟩ => ?_⟩
    have h1 : |ε / r| < η := by
      rw [abs_of_pos (div_pos hε0 hr)]
      rw [abs_of_pos hε0] at hε
      exact (div_lt_iff₀ hr).mpr hε
    exact hP (ε / r) ⟨h1, div_pos hε0 hr⟩

/-- Low-order Riesz bounds for `i = 0, 1, 2, 3` (§6, "The cube count"):
there exists an absolute `C1 > 0` such that for every `p ≥ 2` and bounded open `G ⊂ ℝ^p`:
- `(dirichletCount G 1 : ℝ) ≤ C1 * L_{0, p} * |G|`
- `rieszMean (1/2) G 1 ≤ C1 * L_{1/2, p} * |G|`
- `rieszMean 1 G 1 ≤ L_{1, p} * |G|`
- `rieszMean (3/2) G 1 ≤ L_{3/2, p} * |G|`. -/
private theorem riesz_low_order_bounds (hBLY : BerezinLiYau) {p : ℕ} (hp : 2 ≤ p)
    {G : Set (Euc p)} (hG : IsBoundedPosOpen G) :
    (dirichletCount G 1 : ℝ) ≤ Real.exp 1 * 2 * weylConst 0 p * vol G ∧
    rieszMean (1 / 2) G 1 ≤ Real.exp 1 * 2 * weylConst (1 / 2) p * vol G ∧
    rieszMean 1 G 1 ≤ weylConst 1 p * vol G ∧
    rieszMean (3 / 2) G 1 ≤ weylConst (3 / 2) p * vol G := by
  have hG_fvo : IsFiniteVolOpen G := hG.isFiniteVolOpen
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hV_pos : 0 < vol G := hG_fvo.vol_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `i = 0`: `N_G(1) ≤ (p/2) R_1(G, 1 + 2/p) ≤ (p/2) L_{1,p} |G| (1 + 2/p)^{1 + p/2}`:
    set T := 1 + 2 / (p : ℝ)
    have hT_gt : (1 : ℝ) < T := by dsimp [T]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hp_pos]
    have h1 := dirichletCount_le_rieszMean_one hBLY hp1 hG_fvo hT_gt
    have hTE : (T - 1)⁻¹ = (p : ℝ) / 2 := by dsimp [T]; field_simp [ne_of_gt hp_pos]; ring
    rw [hTE] at h1
    have h2 := hBLY hp1 (le_refl 1) hG_fvo (by linarith : (0 : ℝ) < T)
    -- Compare `(p/2) * L_{1,p}` with `L_{0,p}`:
    -- `L_{1,p} / L_{0,p} = Γ(2)/Γ(1) * Γ(1 + p/2) / Γ(2 + p/2) = 1 / (1 + p/2)`:
    have hL_ratio : ((p : ℝ) / 2) * weylConst 1 p ≤ weylConst 0 p := by
      unfold weylConst
      have hG2_val : Real.Gamma (1 + 1 : ℝ) = 1 := by
        rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
      rw [hG2_val, add_zero, Real.Gamma_one]
      have hG2 : Real.Gamma (1 + 1 + (p : ℝ) / 2) = (1 + (p : ℝ) / 2) * Real.Gamma (1 + (p : ℝ) / 2) := by
        rw [show (1 + 1 + (p : ℝ) / 2 : ℝ) = (1 + (p : ℝ) / 2) + 1 by ring, Real.Gamma_add_one (by positivity)]
      rw [hG2]
      have h4p : 0 < (4 * Real.pi) ^ ((p : ℝ) / 2) := by positivity
      have hG1 : 0 < Real.Gamma (1 + (p : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
      have hden : 0 < 1 + (p : ℝ) / 2 := by positivity
      calc ((p : ℝ) / 2) * (1 / ((4 * Real.pi) ^ ((p : ℝ) / 2) * ((1 + (p : ℝ) / 2) * Real.Gamma (1 + (p : ℝ) / 2))))
          = (((p : ℝ) / 2) / (1 + (p : ℝ) / 2)) * (1 / ((4 * Real.pi) ^ ((p : ℝ) / 2) * Real.Gamma (1 + (p : ℝ) / 2))) := by
            field_simp [ne_of_gt h4p, ne_of_gt hG1, ne_of_gt hden]
        _ ≤ 1 * (1 / ((4 * Real.pi) ^ ((p : ℝ) / 2) * Real.Gamma (1 + (p : ℝ) / 2))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [div_le_one hden]; linarith
        _ = 1 / ((4 * Real.pi) ^ ((p : ℝ) / 2) * Real.Gamma (1 + (p : ℝ) / 2)) := one_mul _
    -- Bound `T^{1 + p/2} = T * (1 + 2/p)^{p/2} ≤ 2 * exp 1` (since `p ≥ 2 ⇒ T ≤ 2` and `(1 + 2/p)^p ≤ e² ⇒ (1+2/p)^{p/2} ≤ e`):
    have hT0 : 0 < T := by dsimp [T]; positivity
    have hT_pow : T ^ ((1 : ℝ) + (p : ℝ) / 2) ≤ Real.exp 1 * 2 := by
      have hT_le2 : T ≤ 2 := by
        dsimp [T]; have : (2 : ℝ) / (p : ℝ) ≤ 1 := by rw [div_le_one hp_pos]; exact_mod_cast hp
        linarith
      have hT_half : T ^ ((p : ℝ) / 2) ≤ Real.exp 1 := by
        have hsq : (T ^ ((p : ℝ) / 2)) ^ 2 ≤ (Real.exp 1) ^ 2 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hT0),
              show ((p : ℝ) / 2) * (2 : ℕ) = (p : ℝ) by push_cast; ring, Real.rpow_natCast,
              ← Real.exp_natCast_mul 2 1, show ((2 : ℕ) : ℝ) * 1 = 2 by norm_num]
          exact one_add_div_pow_le_exp hp1 (by positivity)
        have hnn1 : 0 ≤ T ^ ((p : ℝ) / 2) := Real.rpow_nonneg (le_of_lt hT0) _
        have hnn2 : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
        nlinarith
      rw [Real.rpow_add hT0, Real.rpow_one]
      have hmul := mul_le_mul hT_le2 hT_half (Real.rpow_nonneg (le_of_lt hT0) _) (by norm_num)
      linarith
    calc (dirichletCount G 1 : ℝ) ≤ ((p : ℝ) / 2) * rieszMean 1 G T := h1
      _ ≤ ((p : ℝ) / 2) * (weylConst 1 p * vol G * T ^ ((1 : ℝ) + (p : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (((p : ℝ) / 2) * weylConst 1 p) * vol G * T ^ ((1 : ℝ) + (p : ℝ) / 2) := by ring
      _ ≤ weylConst 0 p * vol G * (Real.exp 1 * 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hL_ratio (le_of_lt hV_pos)) hT_pow
            (Real.rpow_nonneg (by dsimp [T]; positivity) _) (by unfold weylConst; positivity)
      _ = Real.exp 1 * 2 * weylConst 0 p * vol G := by ring
  · -- `i = 1`: scalar tangent `√u ≤ (1/2) √p (u + 1/p)` gives `R_{1/2}(G, 1) ≤ (√p / 2) R_1(G, 1 + 1/p)`:
    set T := 1 + 1 / (p : ℝ)
    have hG_ne : G ≠ ∅ := by intro h; have := hG.2.2; rw [h, measure_empty] at this; exact lt_irrefl 0 this
    have hdiv := dirichletEig0_tendsto_atTop hBLY hp1 hG_fvo
    obtain ⟨K, hK⟩ := (hdiv.eventually_gt_atTop T).exists_forall_of_atTop
    have hR12_le : rieszMean (1 / 2) G 1 ≤ (Real.sqrt (p : ℝ) / 2) * rieszMean 1 G T := by
      have hs1 : rieszMean (1 / 2) G 1 = ∑ k ∈ Finset.range K, (max (1 - dirichletEig0 G k) 0) ^ ((1 : ℝ) / 2) := by
        unfold rieszMean; rw [if_neg hG_ne]; apply tsum_eq_sum; intro k hk
        rw [Finset.mem_range, not_lt] at hk
        have hgt : 1 < dirichletEig0 G k := lt_trans (by dsimp [T]; linarith [one_div_pos.mpr hp_pos]) (hK k hk)
        rw [max_eq_right (by linarith), Real.zero_rpow (by norm_num)]
      have hs2 : rieszMean 1 G T = ∑ k ∈ Finset.range K, max (T - dirichletEig0 G k) 0 := by
        unfold rieszMean; rw [if_neg hG_ne]; simp_rw [Real.rpow_one]; apply tsum_eq_sum; intro k hk
        rw [Finset.mem_range, not_lt] at hk
        have hgt : T < dirichletEig0 G k := hK k hk
        rw [max_eq_right (by linarith)]
      rw [hs1, hs2, Finset.mul_sum]
      apply Finset.sum_le_sum; intro k _
      set u := max (1 - dirichletEig0 G k) 0
      have hu0 : 0 ≤ u := le_max_right _ _
      by_cases hu_zero : u = 0
      · rw [hu_zero, Real.zero_rpow (by norm_num)]
        exact mul_nonneg (by positivity) (le_max_right _ _)
      · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_zero)
        have h1 : 1 - dirichletEig0 G k > 0 := by
          by_contra hle; push Not at hle; exact hu_zero (max_eq_right hle)
        have hu_eq : u = 1 - dirichletEig0 G k := max_eq_left (le_of_lt h1)
        have hT_ge : u + 1 / (p : ℝ) ≤ max (T - dirichletEig0 G k) 0 := by
          rw [hu_eq]; exact le_trans (by dsimp [T]; linarith) (le_max_left _ _)
        have hamgm : u ^ ((1 : ℝ) / 2) ≤ (Real.sqrt (p : ℝ) / 2) * (u + 1 / (p : ℝ)) := by
          rw [← Real.sqrt_eq_rpow]
          have hsq : 0 ≤ (Real.sqrt (p : ℝ) * Real.sqrt u - 1) ^ 2 := sq_nonneg _
          have hsp : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (le_of_lt hp_pos)
          have hsu : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0
          have hmul : 2 * Real.sqrt (p : ℝ) * Real.sqrt u ≤ (p : ℝ) * u + 1 := by nlinarith
          have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (p : ℝ))
          have hl : 2 * Real.sqrt (p : ℝ) * Real.sqrt u / (2 * Real.sqrt (p : ℝ)) = Real.sqrt u := by
            field_simp [ne_of_gt (Real.sqrt_pos.mpr hp_pos)]
          have hr : ((p : ℝ) * u + 1) / (2 * Real.sqrt (p : ℝ)) = (Real.sqrt (p : ℝ) / 2) * (u + 1 / (p : ℝ)) := by
            have hps : (p : ℝ) / Real.sqrt (p : ℝ) = Real.sqrt (p : ℝ) := by
              rw [div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr hp_pos)), Real.mul_self_sqrt (le_of_lt hp_pos)]
            have hsp_ne : Real.sqrt (p : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp_pos)
            have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
            have h1p : 1 / Real.sqrt (p : ℝ) = Real.sqrt (p : ℝ) / (p : ℝ) := by
              rw [div_eq_div_iff hsp_ne hp_ne, one_mul, Real.mul_self_sqrt (le_of_lt hp_pos)]
            calc ((p : ℝ) * u + 1) / (2 * Real.sqrt (p : ℝ))
                = ((p : ℝ) / Real.sqrt (p : ℝ)) * u / 2 + (1 / Real.sqrt (p : ℝ)) / 2 := by ring
              _ = Real.sqrt (p : ℝ) * u / 2 + (Real.sqrt (p : ℝ) / (p : ℝ)) / 2 := by rw [hps, h1p]
              _ = (Real.sqrt (p : ℝ) / 2) * (u + 1 / (p : ℝ)) := by ring
          linarith
        exact le_trans hamgm (mul_le_mul_of_nonneg_left hT_ge (by positivity))
    have hT0' : 0 < T := by dsimp [T]; positivity
    have h2 := hBLY hp1 (le_refl 1) hG_fvo hT0'
    -- Compare `(√p / 2) * L_{1,p}` with `L_{1/2, p}`:
    -- `L_{1,p} / L_{1/2, p} = (Γ(2)/Γ(3/2)) * (Γ(3/2 + p/2) / Γ(2 + p/2))`
    -- Since `Γ(2) = 1`, `Γ(3/2) = √π / 2`, and `Γ(3/2 + p/2) / Γ(2 + p/2) ≤ 1 / √(p/2)` (from log-convexity / `Γ(x+1/2) ≤ √x Γ(x)` or induction!),
    -- wait: we can bound `Γ(3/2 + p/2) / Γ(2 + p/2) ≤ 2 / √p` directly by our elementary `factorial_le_gamma_half_le`!
    -- CHECK: `Γ(3/2 + p/2) / Γ(2 + p/2)`:
    -- If `p = 2k`: `Γ(k + 3/2) / (k+1)! ≤ (k+1)! / (k+1)! = 1`? Too loose, need `O(1/√k)`!
    -- Wait: by Cauchy–Schwarz on `Γ(x + 1/2) = ∫ t^{x-1/2} e^{-t} dt ≤ (∫ t^{x-1} e^{-t})^{1/2} (∫ t^x e^{-t})^{1/2} = √(Γ(x) Γ(x+1)) = √x Γ(x)`!!
    -- AND `Γ(x + 1/2) * Γ(x + 1) ≤ √(x + 1/2) * Γ(x + 1/2)^2`... Wait: `Γ(x + 1/2) ≤ √x Γ(x)` gives
    -- `Γ(3/2 + p/2) = Γ((1 + p/2) + 1/2) ≤ √(1 + p/2) * Γ(1 + p/2) = √(1 + p/2) * Γ(2 + p/2) / (1 + p/2) = Γ(2 + p/2) / √(1 + p/2)`!!
    -- **WHOA!! THAT GIVES `Γ(3/2 + p/2) / Γ(2 + p/2) ≤ 1 / √(1 + p/2) ≤ √2 / √p`!!**
    -- And `(√p / 2) * (2 / √π) * (√2 / √p) = √(2/π) < 1`!!
    have hG_cs : Real.Gamma (3 / 2 + (p : ℝ) / 2) ≤ Real.Gamma (2 + (p : ℝ) / 2) / Real.sqrt (1 + (p : ℝ) / 2) := by
      -- Prove `Γ(x + 1/2) ≤ √x Γ(x)` for `x = 1 + p/2 > 0` via Cauchy–Schwarz on `Real.Gamma_eq_integral`!
      set x := 1 + (p : ℝ) / 2
      have hx : 0 < x := by dsimp [x]; positivity
      have hG2 : Real.Gamma (2 + (p : ℝ) / 2) = x * Real.Gamma x := by
        rw [show (2 : ℝ) + (p : ℝ) / 2 = x + 1 by dsimp [x]; ring, Real.Gamma_add_one (ne_of_gt hx)]
      rw [hG2, show (3 / 2 : ℝ) + (p : ℝ) / 2 = x + 1 / 2 by dsimp [x]; ring, le_div_iff₀ (Real.sqrt_pos.mpr hx)]
      -- Need `Γ(x + 1/2) * √x ≤ x * Γ(x)`, i.e., `Γ(x + 1/2)^2 ≤ x * Γ(x)^2 = Γ(x) * Γ(x + 1)`:
      have hsq : Real.Gamma (x + 1 / 2) ^ 2 ≤ Real.Gamma x * Real.Gamma (x + 1) := by
        rw [Real.Gamma_eq_integral (by linarith), Real.Gamma_eq_integral hx, Real.Gamma_eq_integral (by linarith)]
        -- By Cauchy–Schwarz (integrating `(a*t - b)^2 ≥ 0`):
        -- Look how 3-line `∫ (c * f - g)^2 ≥ 0` gives Cauchy–Schwarz with ZERO Lp machinery!!
        let A := ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (x - 1)
        let B := ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (x + 1 - 1)
        let C := ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (x + 1 / 2 - 1)
        have hA_pos : 0 < A := by dsimp only [A]; rw [← Real.Gamma_eq_integral hx]; exact Real.Gamma_pos_of_pos hx
        have hI1 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (x - 1)) (Set.Ioi 0) volume :=
          Real.GammaIntegral_convergent hx
        have hI2 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (x + 1 - 1)) (Set.Ioi 0) volume :=
          Real.GammaIntegral_convergent (by linarith)
        have hI3 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (x + 1 / 2 - 1)) (Set.Ioi 0) volume :=
          Real.GammaIntegral_convergent (by linarith)
        -- For every `λ : ℝ`, `∫ (λ² e^{-t} t^{x-1} - 2 λ e^{-t} t^{x-1/2} + e^{-t} t^x) ≥ 0`:
        have hquad : ∀ lam : ℝ, 0 ≤ lam ^ 2 * A - 2 * lam * C + B := by
          intro lam
          have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
              0 ≤ lam ^ 2 * (Real.exp (-t) * t ^ (x - 1)) -
                  2 * lam * (Real.exp (-t) * t ^ (x + 1 / 2 - 1)) +
                  (Real.exp (-t) * t ^ (x + 1 - 1)) := by
            intro t ht
            have ht_pos : 0 < t := ht
            have heq : lam ^ 2 * (Real.exp (-t) * t ^ (x - 1)) -
                2 * lam * (Real.exp (-t) * t ^ (x + 1 / 2 - 1)) +
                (Real.exp (-t) * t ^ (x + 1 - 1)) =
                Real.exp (-t) * t ^ (x - 1) * (lam - Real.sqrt t) ^ 2 := by
              have h1 : t ^ (x + 1 / 2 - 1) = t ^ (x - 1) * Real.sqrt t := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht_pos]; congr 1; ring
              have h2 : t ^ (x + 1 - 1) = t ^ (x - 1) * (Real.sqrt t) ^ 2 := by
                rw [Real.sq_sqrt (le_of_lt ht_pos), ← Real.rpow_add_one (ne_of_gt ht_pos)]; congr 1; ring
              rw [h1, h2]; ring
            rw [heq]; positivity
          have hint := ((hI1.const_mul (lam ^ 2)).sub (hI3.const_mul (2 * lam))).add hI2
          have hnn := setIntegral_nonneg (μ := volume) measurableSet_Ioi hpt
          have hadd := integral_add
            (f := fun t : ℝ => lam ^ 2 * (Real.exp (-t) * t ^ (x - 1)) -
              2 * lam * (Real.exp (-t) * t ^ (x + 1 / 2 - 1)))
            (g := fun t : ℝ => Real.exp (-t) * t ^ (x + 1 - 1))
            ((hI1.const_mul _).sub (hI3.const_mul _)) hI2
          have hsub := integral_sub
            (f := fun t : ℝ => lam ^ 2 * (Real.exp (-t) * t ^ (x - 1)))
            (g := fun t : ℝ => 2 * lam * (Real.exp (-t) * t ^ (x + 1 / 2 - 1)))
            (hI1.const_mul _) (hI3.const_mul _)
          change 0 ≤ ∫ t in Set.Ioi (0 : ℝ),
            ((fun t : ℝ => lam ^ 2 * (Real.exp (-t) * t ^ (x - 1)) -
              2 * lam * (Real.exp (-t) * t ^ (x + 1 / 2 - 1))) t +
              (fun t : ℝ => Real.exp (-t) * t ^ (x + 1 - 1)) t) at hnn
          rw [hadd, hsub, integral_const_mul, integral_const_mul] at hnn
          exact hnn
        have hspec := hquad (C / A)
        have hAne : A ≠ 0 := ne_of_gt hA_pos
        have hsimp : (C / A) ^ 2 * A - 2 * (C / A) * C + B = (A * B - C ^ 2) / A := by
          field_simp [hAne]; ring
        rw [hsimp, div_nonneg_iff] at hspec
        rcases hspec with ⟨h1, _⟩ | ⟨_, h2⟩
        · linarith
        · linarith
      rw [Real.Gamma_add_one (ne_of_gt hx)] at hsq
      have hG_nn : 0 ≤ Real.Gamma (x + 1 / 2) := le_of_lt (Real.Gamma_pos_of_pos (by linarith))
      have hGx_nn : 0 ≤ Real.Gamma x := le_of_lt (Real.Gamma_pos_of_pos hx)
      have hsq2 : (Real.Gamma (x + 1 / 2) * Real.sqrt x) ^ 2 ≤ (x * Real.Gamma x) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hx), mul_pow]
        nlinarith [hsq]
      have h1 : 0 ≤ Real.Gamma (x + 1 / 2) * Real.sqrt x := mul_nonneg hG_nn (Real.sqrt_nonneg x)
      have h2 : 0 ≤ x * Real.Gamma x := mul_nonneg (le_of_lt hx) hGx_nn
      nlinarith
    have hL_ratio : (Real.sqrt (p : ℝ) / 2) * weylConst 1 p ≤ weylConst (1 / 2) p := by
      unfold weylConst
      have hG2_val : Real.Gamma (1 + 1 : ℝ) = 1 := by
        rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
      rw [hG2_val, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
      have hG32 : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
        rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
            Real.Gamma_one_half_eq]; ring
      rw [hG32, show (1 : ℝ) + 1 + (p : ℝ) / 2 = 2 + (p : ℝ) / 2 by ring]
      have h4p : 0 < (4 * Real.pi) ^ ((p : ℝ) / 2) := by positivity
      have hG2 : 0 < Real.Gamma (2 + (p : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
      have hG3 : 0 < Real.Gamma (3 / 2 + (p : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
      have hsqrt_le : Real.sqrt (p : ℝ) / Real.sqrt (1 + (p : ℝ) / 2) ≤ Real.sqrt 2 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity)), ← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hpi_ge : Real.sqrt 2 ≤ Real.sqrt Real.pi := Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
      have hcomb : (Real.sqrt (p : ℝ) / 2) * Real.Gamma (3 / 2 + (p : ℝ) / 2) ≤
          (Real.sqrt Real.pi / 2) * Real.Gamma (2 + (p : ℝ) / 2) := by
        calc (Real.sqrt (p : ℝ) / 2) * Real.Gamma (3 / 2 + (p : ℝ) / 2)
            ≤ (Real.sqrt (p : ℝ) / 2) * (Real.Gamma (2 + (p : ℝ) / 2) / Real.sqrt (1 + (p : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left hG_cs (by positivity)
          _ = ((Real.sqrt (p : ℝ) / Real.sqrt (1 + (p : ℝ) / 2)) / 2) * Real.Gamma (2 + (p : ℝ) / 2) := by ring
          _ ≤ (Real.sqrt Real.pi / 2) * Real.Gamma (2 + (p : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_trans hsqrt_le hpi_ge) (by norm_num)) (le_of_lt hG2)
      have hlhs : (Real.sqrt (p : ℝ) / 2) * (1 / ((4 * Real.pi) ^ ((p : ℝ) / 2) * Real.Gamma (2 + (p : ℝ) / 2))) =
          (Real.sqrt (p : ℝ) / 2) / ((4 * Real.pi) ^ ((p : ℝ) / 2) * Real.Gamma (2 + (p : ℝ) / 2)) := by ring
      rw [hlhs, div_le_div_iff₀ (by positivity) (by positivity)]
      calc (Real.sqrt (p : ℝ) / 2) * ((4 * Real.pi) ^ ((p : ℝ) / 2) * Real.Gamma (3 / 2 + (p : ℝ) / 2))
          = (4 * Real.pi) ^ ((p : ℝ) / 2) * ((Real.sqrt (p : ℝ) / 2) * Real.Gamma (3 / 2 + (p : ℝ) / 2)) := by ring
        _ ≤ (4 * Real.pi) ^ ((p : ℝ) / 2) * ((Real.sqrt Real.pi / 2) * Real.Gamma (2 + (p : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hcomb (le_of_lt h4p)
        _ = (Real.sqrt Real.pi / 2) * ((4 * Real.pi) ^ ((p : ℝ) / 2) * Real.Gamma (2 + (p : ℝ) / 2)) := by ring
    have hT_pow : T ^ ((1 : ℝ) + (p : ℝ) / 2) ≤ Real.exp 1 * 2 := by
      have hT_le2 : T ≤ 2 := by
        have h1 : (1 : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hp_pos).mpr (by exact_mod_cast hp1)
        dsimp only [T]; linarith
      have hT_half : T ^ ((p : ℝ) / 2) ≤ Real.exp 1 := by
        have hsq : (T ^ ((p : ℝ) / 2)) ^ 2 ≤ (Real.exp 1) ^ 2 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hT0'),
              show ((p : ℝ) / 2) * (2 : ℕ) = (p : ℝ) by push_cast; ring, Real.rpow_natCast,
              ← Real.exp_natCast_mul 2 1, show ((2 : ℕ) : ℝ) * 1 = 2 by norm_num]
          exact le_trans (one_add_div_pow_le_exp hp1 (by positivity)) (Real.exp_le_exp.mpr (by norm_num))
        have hnn1 : 0 ≤ T ^ ((p : ℝ) / 2) := Real.rpow_nonneg (le_of_lt hT0') _
        have hnn2 : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
        nlinarith
      rw [Real.rpow_add hT0', Real.rpow_one]
      have hmul := mul_le_mul hT_le2 hT_half (Real.rpow_nonneg (le_of_lt hT0') _) (by norm_num)
      linarith
    calc rieszMean (1 / 2) G 1 ≤ (Real.sqrt (p : ℝ) / 2) * rieszMean 1 G T := hR12_le
      _ ≤ (Real.sqrt (p : ℝ) / 2) * (weylConst 1 p * vol G * T ^ ((1 : ℝ) + (p : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((Real.sqrt (p : ℝ) / 2) * weylConst 1 p) * vol G * T ^ ((1 : ℝ) + (p : ℝ) / 2) := by ring
      _ ≤ weylConst (1 / 2) p * vol G * (Real.exp 1 * 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hL_ratio (le_of_lt hV_pos)) hT_pow
            (Real.rpow_nonneg (le_of_lt hT0') _) (by unfold weylConst; positivity)
      _ = Real.exp 1 * 2 * weylConst (1 / 2) p * vol G := by ring
  · simpa using hBLY hp1 (le_refl 1) hG_fvo one_pos
  · simpa using hBLY hp1 (by norm_num : (1 : ℝ) ≤ 3 / 2) hG_fvo one_pos

/-- Ratio bound `L_{0, d - k} / L_{0, d} ≤ (4 π d)^{k / 2}` (for `k ∈ {1, 2, 3, 4}`, `d ≥ 10`). -/
private theorem weylConst_zero_ratio_le {d k : ℕ} (hd : 10 ≤ d) (hk : k ≤ 4) :
    weylConst 0 (d - k) / weylConst 0 d ≤ (4 * Real.pi * (d : ℝ)) ^ ((k : ℝ) / 2) := by
  unfold weylConst
  simp only [add_zero, Real.Gamma_one]
  have h4p_pos : (0 : ℝ) < 4 * Real.pi := by positivity
  have hsub : ((d - k : ℕ) : ℝ) = (d : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
  rw [hsub]
  have h4ratio : (4 * Real.pi) ^ ((d : ℝ) / 2) / (4 * Real.pi) ^ (((d : ℝ) - (k : ℝ)) / 2) =
      (4 * Real.pi) ^ ((k : ℝ) / 2) := by
    rw [← Real.rpow_sub h4p_pos]; congr 1; ring
  have hG_ratio : Real.Gamma (1 + (d : ℝ) / 2) / Real.Gamma (1 + ((d : ℝ) - (k : ℝ)) / 2) ≤
      (d : ℝ) ^ ((k : ℝ) / 2) := by
    -- Check `k = 0, 1, 2, 3, 4` by repeated `Γ(x + 1) = x Γ(x)` and `Γ(x + 1/2) ≤ √x Γ(x)`:
    have hstep1 : ∀ x : ℝ, 0 < x → x ≤ (d : ℝ) → Real.Gamma (x + 1) ≤ (d : ℝ) * Real.Gamma x := by
      intro x hx hxd; rw [Real.Gamma_add_one (ne_of_gt hx)]
      exact mul_le_mul_of_nonneg_right hxd (le_of_lt (Real.Gamma_pos_of_pos hx))
    have hstep_half : ∀ x : ℝ, 0 < x → x ≤ (d : ℝ) →
        Real.Gamma (x + 1 / 2) ≤ Real.sqrt (d : ℝ) * Real.Gamma x := by
      intro x hx hxd
      -- Same 5-line Cauchy–Schwarz `Γ(x+1/2)² ≤ Γ(x) Γ(x+1) = x Γ(x)² ≤ d Γ(x)²`:
      have hsq : Real.Gamma (x + 1 / 2) ^ 2 ≤ x * Real.Gamma x ^ 2 := by
        rw [show x * Real.Gamma x ^ 2 = Real.Gamma x * Real.Gamma (x + 1) by
          rw [Real.Gamma_add_one (ne_of_gt hx)]; ring]
        rw [Real.Gamma_eq_integral (by linarith), Real.Gamma_eq_integral hx, Real.Gamma_eq_integral (by linarith)]
        let A := ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (x - 1)
        let B := ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (x + 1 - 1)
        let C := ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (x + 1 / 2 - 1)
        have hA_pos : 0 < A := by dsimp only [A]; rw [← Real.Gamma_eq_integral hx]; exact Real.Gamma_pos_of_pos hx
        have hI1 := Real.GammaIntegral_convergent hx
        have hI2 := Real.GammaIntegral_convergent (by linarith : 0 < x + 1)
        have hI3 := Real.GammaIntegral_convergent (by linarith : 0 < x + 1 / 2)
        have hquad : ∀ lam : ℝ, 0 ≤ lam ^ 2 * A - 2 * lam * C + B := by
          intro lam
          have hnn := setIntegral_nonneg (μ := volume) measurableSet_Ioi (f := fun t : ℝ =>
            lam ^ 2 * (Real.exp (-t) * t ^ (x - 1)) -
            2 * lam * (Real.exp (-t) * t ^ (x + 1 / 2 - 1)) +
            (Real.exp (-t) * t ^ (x + 1 - 1))) (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) => by
            have ht' : 0 < t := ht
            have heq : lam ^ 2 * (Real.exp (-t) * t ^ (x - 1)) -
                2 * lam * (Real.exp (-t) * t ^ (x + 1 / 2 - 1)) +
                (Real.exp (-t) * t ^ (x + 1 - 1)) =
                Real.exp (-t) * t ^ (x - 1) * (lam - Real.sqrt t) ^ 2 := by
              have h1 : t ^ (x + 1 / 2 - 1) = t ^ (x - 1) * Real.sqrt t := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht']; congr 1; ring
              have h2 : t ^ (x + 1 - 1) = t ^ (x - 1) * (Real.sqrt t) ^ 2 := by
                rw [Real.sq_sqrt (le_of_lt ht'), ← Real.rpow_add_one (ne_of_gt ht')]; congr 1; ring
              rw [h1, h2]; ring
            change 0 ≤ lam ^ 2 * (Real.exp (-t) * t ^ (x - 1)) -
              2 * lam * (Real.exp (-t) * t ^ (x + 1 / 2 - 1)) +
              (Real.exp (-t) * t ^ (x + 1 - 1))
            rw [heq]; positivity)
          have hadd := integral_add
            (f := fun t : ℝ => lam ^ 2 * (Real.exp (-t) * t ^ (x - 1)) -
              2 * lam * (Real.exp (-t) * t ^ (x + 1 / 2 - 1)))
            (g := fun t : ℝ => Real.exp (-t) * t ^ (x + 1 - 1))
            ((hI1.const_mul _).sub (hI3.const_mul _)) hI2
          have hsub := integral_sub
            (f := fun t : ℝ => lam ^ 2 * (Real.exp (-t) * t ^ (x - 1)))
            (g := fun t : ℝ => 2 * lam * (Real.exp (-t) * t ^ (x + 1 / 2 - 1)))
            (hI1.const_mul _) (hI3.const_mul _)
          change 0 ≤ ∫ t in Set.Ioi (0 : ℝ),
            ((fun t : ℝ => lam ^ 2 * (Real.exp (-t) * t ^ (x - 1)) -
              2 * lam * (Real.exp (-t) * t ^ (x + 1 / 2 - 1))) t +
              (fun t : ℝ => Real.exp (-t) * t ^ (x + 1 - 1)) t) at hnn
          rw [hadd, hsub, integral_const_mul, integral_const_mul] at hnn
          exact hnn
        have hspec := hquad (C / A)
        have hsimp : (C / A) ^ 2 * A - 2 * (C / A) * C + B = (A * B - C ^ 2) / A := by
          field_simp [ne_of_gt hA_pos]; ring
        rw [hsimp, div_nonneg_iff] at hspec
        rcases hspec with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
      have hG1 : 0 ≤ Real.Gamma (x + 1 / 2) := le_of_lt (Real.Gamma_pos_of_pos (by linarith))
      have hG2 : 0 ≤ Real.Gamma x := le_of_lt (Real.Gamma_pos_of_pos hx)
      have hsq2 : Real.Gamma (x + 1 / 2) ^ 2 ≤ (Real.sqrt (d : ℝ) * Real.Gamma x) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have : x * Real.Gamma x ^ 2 ≤ (d : ℝ) * Real.Gamma x ^ 2 :=
          mul_le_mul_of_nonneg_right hxd (sq_nonneg _)
        linarith
      have hR : 0 ≤ Real.sqrt (d : ℝ) * Real.Gamma x := mul_nonneg (Real.sqrt_nonneg _) hG2
      nlinarith
    rw [div_le_iff₀ (Real.Gamma_pos_of_pos (by
      have : (k : ℝ) ≤ 4 := by exact_mod_cast hk
      have : (10 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith))]
    have hd10 : (10 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hsd_sq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt (by positivity)
    interval_cases k
    · simp
    · simp only [Nat.cast_one]
      rw [show (1 : ℝ) + (d : ℝ) / 2 = (1 + ((d : ℝ) - 1) / 2) + 1 / 2 by ring, ← Real.sqrt_eq_rpow]
      exact hstep_half _ (by linarith) (by linarith)
    · simp only [Nat.cast_ofNat]
      rw [div_self (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_one]
      rw [show (1 : ℝ) + (d : ℝ) / 2 = (1 + ((d : ℝ) - 2) / 2) + 1 by ring]
      exact hstep1 _ (by linarith) (by linarith)
    · simp only [Nat.cast_ofNat]
      have hd_pos_r : (0 : ℝ) < (d : ℝ) := by linarith
      have h1 := hstep1 (1 + ((d : ℝ) - 3) / 2) (by linarith) (by linarith)
      have h2 := hstep_half ((1 + ((d : ℝ) - 3) / 2) + 1) (by linarith) (by linarith)
      rw [show (1 : ℝ) + (d : ℝ) / 2 = ((1 + ((d : ℝ) - 3) / 2) + 1) + 1 / 2 by ring]
      have hd32 : (d : ℝ) ^ ((3 : ℝ) / 2) = Real.sqrt (d : ℝ) * (d : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one (ne_of_gt hd_pos_r)]; congr 1; norm_num
      rw [hd32]; exact le_trans h2 (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))
    · simp only [Nat.cast_ofNat]
      have h42 : (4 : ℝ) / 2 = ((2 : ℕ) : ℝ) := by norm_num
      rw [h42, Real.rpow_natCast]
      have h1 := hstep1 (1 + ((d : ℝ) - 4) / 2) (by linarith) (by linarith)
      have h2 := hstep1 ((1 + ((d : ℝ) - 4) / 2) + 1) (by linarith) (by linarith)
      rw [show (1 : ℝ) + (d : ℝ) / 2 = ((1 + ((d : ℝ) - 4) / 2) + 1) + 1 by ring, sq]
      exact le_trans h2 (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by positivity))
  have hrew : (1 / ((4 * Real.pi) ^ (((d : ℝ) - (k : ℝ)) / 2) * Real.Gamma (1 + ((d : ℝ) - (k : ℝ)) / 2))) /
      (1 / ((4 * Real.pi) ^ ((d : ℝ) / 2) * Real.Gamma (1 + (d : ℝ) / 2))) =
      ((4 * Real.pi) ^ ((d : ℝ) / 2) / (4 * Real.pi) ^ (((d : ℝ) - (k : ℝ)) / 2)) *
      (Real.Gamma (1 + (d : ℝ) / 2) / Real.Gamma (1 + ((d : ℝ) - (k : ℝ)) / 2)) := by
    have : (4 * Real.pi) ^ (((d : ℝ) - (k : ℝ)) / 2) ≠ 0 := by positivity
    have : Real.Gamma (1 + ((d : ℝ) - (k : ℝ)) / 2) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by
      have : (k : ℝ) ≤ 4 := by exact_mod_cast hk
      have : (10 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith))
    have : (4 * Real.pi) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
    have : Real.Gamma (1 + (d : ℝ) / 2) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
    field_simp
  rw [hrew, h4ratio, Real.mul_rpow (le_of_lt h4p_pos) (by positivity)]
  exact mul_le_mul_of_nonneg_left hG_ratio (by positivity)

private lemma pow_rpow_inv_cancel {x : ℝ} {d : ℕ} (hx : 0 ≤ x) (hd : 1 ≤ d) :
    (x ^ ((1 : ℝ) / (d : ℝ))) ^ d = x := by
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / (d : ℝ))) d, ← Real.rpow_mul hx,
    show (1 : ℝ) / (d : ℝ) * (d : ℝ) = 1 by field_simp [hd_ne], Real.rpow_one]

set_option maxHeartbeats 800000 in
/-- **Proof of Theorem 6.1 (`th:convex`):**
Complete proof of both the surface-area count criterion `S / (V √E) ≥ C / d → N_U(E) < L_{0,d} V E^{d/2}`
and the `(c d)^d` initial rank range for bounded open convex domains in sufficiently high dimension `d`. -/
theorem theorem_6_1_proof
    (hBLY : BerezinLiYau)
    (hHH : HarrellHermiThm21)
    (hHeat : ConvexHeatKernelStandard)
    (hConv : ConvexGeometryStandard) :
    ∃ (C c : ℝ) (d0 : ℕ), 0 < C ∧ 0 < c ∧ 5 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ (U : Set (Euc d)), IsBoundedPosOpen U → Convex ℝ U →
        (∀ E : ℝ, 0 < E →
          C / (d : ℝ) ≤ surfaceArea U / (vol U * Real.sqrt E) →
          (dirichletCount U E : ℝ) < weylConst 0 d * vol U * E ^ ((d : ℝ) / 2)) ∧
        (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (c * (d : ℝ)) ^ d →
          polyaWeylEnergy d (vol U) n < dirichletEig U n) := by
  obtain ⟨c0, d0_gam, hc0, hd0_gam, hGam⟩ := gammaLowerTail_exp_small_convex
  -- Pick `d0_exp` so that `Real.exp (-c0 * d) ≤ 1 / 100` for `d ≥ d0_exp`, and `(1 + 4/d)^2 ≤ 1.01`:
  set d0_exp : ℕ := max (Nat.ceil (5 / c0) + 1) 1000
  -- Upper constant for the `i = 0..3` cube error: `≤ C2 / √d` with explicit `C2 = 10^15` (generous absolute constant):
  set C2 : ℝ := 1000000000000
  set C : ℝ := 100 * C2 with hC_def
  set c : ℝ := Real.exp 1 / (2 * C) with hc_def
  have hC_pos : 0 < C := by dsimp [C, C2]; norm_num
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_lt : c < Real.exp 1 / C := by
    dsimp [c]; have : 0 < Real.exp 1 / C := by positivity
    linarith [show Real.exp 1 / (2 * C) = (Real.exp 1 / C) / 2 by ring]
  obtain ⟨d0_st, hd0_st, hStirl⟩ := weyl_radius_energy_le_linear hC_pos hc_pos hc_lt
  -- Ensure `d0` is large enough that `2 * exp(-c0 d) ≤ C2 / √d` (in fact `exp(-c0 d) ≤ 1 / (200 * d)`):
  set d0 : ℕ := max (max (max d0_gam d0_exp) d0_st) (Nat.ceil ((100 / c0) ^ 2) + 10000)
  -- Helper: prove the `E = 1` case first (`C / d ≤ surfaceArea U / vol U → N_U(1) < L_{0,d} * vol U`):
  have hE1 : ∀ d : ℕ, d0 ≤ d → ∀ (U : Set (Euc d)), IsBoundedPosOpen U → Convex ℝ U →
      C / (d : ℝ) ≤ surfaceArea U / vol U →
      (dirichletCount U 1 : ℝ) < weylConst 0 d * vol U := by
    intro d hd U hU hconv hs_ge
    have hd_gam : d0_gam ≤ d := by omega
    have hd1000 : 1000 ≤ d := by omega
    have hd10 : 10 ≤ d := by omega
    have hd5 : 5 ≤ d := by omega
    have hd2 : 2 ≤ d := by omega
    have hd1 : 1 ≤ d := by omega
    have hU_fvo : IsFiniteVolOpen U := hU.isFiniteVolOpen
    have hV_pos : 0 < vol U := hU_fvo.vol_pos
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hL0_pos : 0 < weylConst 0 d := by
      rw [weylConst_zero_eq hd1]; exact mul_pos (by positivity) (unitBallVol_pos hd1)
    set s := surfaceArea U / vol U
    set F := Real.sqrt (d : ℝ) * s
    have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_ge
    have hS_pos : 0 < surfaceArea U := (div_pos_iff_of_pos_right hV_pos).mp hs_pos
    have hF_pos : 0 < F := mul_pos (Real.sqrt_pos.mpr hd_pos) hs_pos
    -- Tail bound: `exp(-c0 d) ≤ 1 / 100` (since `c0 * d ≥ 5`):
    have hc0d_ge5 : (5 : ℝ) ≤ c0 * (d : ℝ) := by
      have h1 : 5 / c0 ≤ (Nat.ceil (5 / c0) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (5 / c0) : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (show Nat.ceil (5 / c0) + 1 ≤ d by omega)
      have h3 : 5 / c0 < (d : ℝ) := by linarith
      linarith [(div_lt_iff₀ hc0).mp h3]
    have hexp_c0_le : Real.exp (-c0 * (d : ℝ)) ≤ 1 / 100 := by
      have h1 : (100 : ℝ) ≤ Real.exp 5 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 7
        simp [Finset.sum_range_succ, Nat.factorial] at h; norm_num at h; linarith
      have h2 : Real.exp 5 ≤ Real.exp (c0 * (d : ℝ)) := Real.exp_le_exp.mpr hc0d_ge5
      rw [show -c0 * (d : ℝ) = -(c0 * (d : ℝ)) by ring, Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by norm_num; linarith)
    set t : ℝ := (d : ℝ) / 4
    have ht_pos : 0 < t := by dsimp [t]; positivity
    by_cases hF8 : 8 ≤ F
    · -- **Case 1: Large surface area `F ≥ 8`:**
      set T : ℝ := 1 + 4 / (d : ℝ)
      have hT_gt : (1 : ℝ) < T := by dsimp [T]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) hd_pos]
      have hcnt_R2 := dirichletCount_le_rieszMean_two hBLY hd1 hU_fvo hT_gt
      have hTE : ((T - 1) ^ 2)⁻¹ = (d : ℝ) ^ 2 / 16 := by dsimp [T]; field_simp [ne_of_gt hd_pos]; ring
      rw [hTE] at hcnt_R2
      have hgam_le := normRieszMean_mul_gammaTail_le_normHeatTrace hBLY hHH hd1 (le_refl 2) hU (by linarith : 0 < T) ht_pos
      have htail := hGam d hd_gam d (Or.inl rfl) T (Or.inr rfl)
      have htail_pos : (99 / 100 : ℝ) ≤ gammaUpperTail (3 + (d : ℝ) / 2) (t * T) := by
        have ht_eq : gammaUpperTail (3 + (d : ℝ) / 2) (((d : ℝ) / 4) * T) =
            gammaUpperTail (3 + (d : ℝ) / 2) (t * T) := rfl
        rw [← ht_eq]; linarith
      have htail_gt0 : 0 < gammaUpperTail (2 + (d : ℝ) / 2 + 1) (t * T) := by
        rw [show (2 : ℝ) + (d : ℝ) / 2 + 1 = 3 + (d : ℝ) / 2 by ring]; linarith
      -- Bound `Z_U(t) ≤ 8 / F²`:
      have hZU_le : normHeatTrace U t ≤ 8 / F ^ 2 := by
        have hw := wall_heat_bound hHeat hd1 hU hconv ht_pos
        have h1me : ∀ x ∈ U, 1 - Metric.infDist x (frontier U) ^ 2 / t ≤
            Real.exp (-(Metric.infDist x (frontier U) ^ 2) / t) := by
          intro x _
          rw [neg_div]
          have := Real.add_one_le_exp (-(Metric.infDist x (frontier U) ^ 2 / t)); linarith
        have : IsFiniteMeasure (volume.restrict U) := ⟨by simp [hU_fvo.2.2]⟩
        have hint_exp : IntegrableOn (fun x => Real.exp (-(Metric.infDist x (frontier U) ^ 2) / t)) U volume := by
          refine Integrable.mono' (integrable_const (1 : ℝ))
            (Real.continuous_exp.comp (((Metric.continuous_infDist_pt (frontier U)).pow 2).neg.div_const t)).aestronglyMeasurable
            (Eventually.of_forall fun x => by
              rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _)), Real.exp_le_one_iff]
              exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (le_of_lt ht_pos))
        obtain ⟨R0, hR0⟩ := hU.2.1.subset_closedBall (0 : Euc d)
        have hint_d2 : IntegrableOn (fun x => Metric.infDist x (frontier U) ^ 2) U volume := by
          by_cases hf : (frontier U).Nonempty
          · obtain ⟨y0, hy0⟩ := hf
            refine Integrable.mono' (integrable_const ((max R0 0 + ‖y0‖) ^ 2))
              ((Metric.continuous_infDist_pt (frontier U)).pow 2).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem hU.1.measurableSet] with x hx
            have hx_norm : ‖x‖ ≤ R0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hR0 hx
            have hd_le : Metric.infDist x (frontier U) ≤ max R0 0 + ‖y0‖ := by
              calc Metric.infDist x (frontier U) ≤ dist x y0 := Metric.infDist_le_dist_of_mem hy0
                _ ≤ ‖x‖ + ‖y0‖ := dist_le_norm_add_norm x y0
                _ ≤ max R0 0 + ‖y0‖ := by linarith [le_max_left R0 0]
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ Metric.infDist_nonneg hd_le 2
          · simp [Set.not_nonempty_iff_eq_empty.mp hf]
        have hint_1me : ∫ x in U, (1 - Metric.infDist x (frontier U) ^ 2 / t) ≤
            ∫ x in U, Real.exp (-(Metric.infDist x (frontier U) ^ 2) / t) :=
          setIntegral_mono_on ((integrableOn_const (hs := ne_of_lt hU_fvo.2.2)).sub (hint_d2.div_const t))
            hint_exp hU.1.measurableSet h1me
        rw [integral_sub (integrableOn_const (hs := ne_of_lt hU_fvo.2.2)) (hint_d2.div_const t),
            integral_div] at hint_1me
        have hvol_1 : ∫ _x in U, (1 : ℝ) = vol U := by simp [vol, Measure.real]
        rw [hvol_1] at hint_1me
        have hmsq := mean_sq_dist_le hConv hd2 hU hconv hS_pos
        have hVZ : vol U * normHeatTrace U t ≤ (2 * vol U / s ^ 2) / t := by
          have h1 : vol U * normHeatTrace U t ≤ (∫ x in U, Metric.infDist x (frontier U) ^ 2) / t := by linarith
          exact le_trans h1 (div_le_div_of_nonneg_right hmsq (le_of_lt ht_pos))
        have hrhs_eq : (2 * vol U / s ^ 2) / t = vol U * (8 / F ^ 2) := by
          dsimp [t, F]; rw [mul_pow, Real.sq_sqrt (le_of_lt hd_pos)]
          field_simp [ne_of_gt hs_pos, ne_of_gt hd_pos]; ring
        rw [hrhs_eq] at hVZ
        exact (mul_le_mul_iff_right₀ hV_pos).mp hVZ
      -- Combine `hcnt_R2`, `hgam_le`, `htail_pos`, and `hZU_le`:
      have hL2_L0 : weylConst 2 d / weylConst 0 d = 8 / (((d : ℝ) + 4) * ((d : ℝ) + 2)) := by
        unfold weylConst
        have hG3_val : Real.Gamma (1 + 2 : ℝ) = 2 := by
          rw [show (1 + 2 : ℝ) = 2 + 1 by ring, Real.Gamma_add_one two_ne_zero,
            show (2 : ℝ) = 1 + 1 by ring, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]; ring
        rw [add_zero, Real.Gamma_one, hG3_val]
        have hG3 : Real.Gamma (1 + 2 + (d : ℝ) / 2) = (2 + (d : ℝ) / 2) * (1 + (d : ℝ) / 2) * Real.Gamma (1 + (d : ℝ) / 2) := by
          rw [show (1 + 2 + (d : ℝ) / 2 : ℝ) = (2 + (d : ℝ) / 2) + 1 by ring, Real.Gamma_add_one (by positivity),
              show (2 : ℝ) + (d : ℝ) / 2 = (1 + (d : ℝ) / 2) + 1 by ring, Real.Gamma_add_one (by positivity)]
          ring
        rw [hG3]
        have h4p : (4 * Real.pi) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
        have hG1 : Real.Gamma (1 + (d : ℝ) / 2) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
        field_simp [h4p, hG1]; ring
      have hT0 : 0 < T := by dsimp [T]; positivity
      have hT_pow : T ^ ((2 : ℝ) + (d : ℝ) / 2) ≤ Real.exp 2 * (101 / 100) := by
        have hT_half : T ^ ((d : ℝ) / 2) ≤ Real.exp 2 := by
          have hsq : (T ^ ((d : ℝ) / 2)) ^ 2 ≤ (Real.exp 2) ^ 2 := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hT0),
                show ((d : ℝ) / 2) * (2 : ℕ) = (d : ℝ) by push_cast; ring, Real.rpow_natCast,
                ← Real.exp_natCast_mul 2 2, show ((2 : ℕ) : ℝ) * 2 = 4 by norm_num]
            exact one_add_div_pow_le_exp hd1 (by positivity)
          nlinarith [Real.rpow_nonneg (le_of_lt hT0) ((d : ℝ) / 2), Real.exp_pos 2]
        have hT2 : T ^ (2 : ℝ) ≤ 101 / 100 := by
          rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
          have hd1000_r : (1000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1000
          have h4d : 4 / (d : ℝ) ≤ 4 / 1000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd1000_r
          dsimp [T]; nlinarith
        rw [Real.rpow_add hT0]
        have := mul_le_mul hT2 hT_half (Real.rpow_nonneg (le_of_lt hT0) _) (by norm_num)
        linarith
      have he2_lt : Real.exp 2 < 74 / 10 := by
        have he_lt : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
        have : 0 < Real.exp 1 := Real.exp_pos 1
        nlinarith
      have hR2_le : rieszMean 2 U T ≤ weylConst 2 d * vol U * T ^ ((2 : ℝ) + (d : ℝ) / 2) *
          (normHeatTrace U t / (99 / 100 : ℝ)) := by
        have h1 : normRieszMean 2 U T * (99 / 100 : ℝ) ≤ normHeatTrace U t := by
          have h2 : normRieszMean 2 U T ≥ 0 := by
            unfold normRieszMean rieszMean; split_ifs
            · simp
            · exact div_nonneg (tsum_nonneg fun _ => Real.rpow_nonneg (le_max_right _ _) _)
                (mul_nonneg (mul_nonneg (by unfold weylConst; positivity) (le_of_lt hV_pos))
                  (Real.rpow_nonneg (by dsimp [T]; positivity) _))
          have h3 : (99 / 100 : ℝ) ≤ gammaUpperTail (2 + (d : ℝ) / 2 + 1) (t * T) := by
            rw [show (2 : ℝ) + (d : ℝ) / 2 + 1 = 3 + (d : ℝ) / 2 by ring]; exact htail_pos
          exact le_trans (mul_le_mul_of_nonneg_left h3 h2) hgam_le
        have h2 : normRieszMean 2 U T ≤ normHeatTrace U t / (99 / 100 : ℝ) :=
          (le_div_iff₀ (by norm_num : (0 : ℝ) < 99 / 100)).mpr h1
        unfold normRieszMean at h2
        have hden : 0 < weylConst 2 d * vol U * T ^ ((2 : ℝ) + (d : ℝ) / 2) := by
          have : 0 < weylConst 2 d := by unfold weylConst; positivity
          exact mul_pos (mul_pos this hV_pos) (Real.rpow_pos_of_pos (by dsimp [T]; positivity) _)
        have h3 := (div_le_iff₀ hden).mp h2
        linarith
      have hZU_8 : normHeatTrace U t ≤ 1 / 8 := by
        calc normHeatTrace U t ≤ 8 / F ^ 2 := hZU_le
          _ ≤ 8 / 8 ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
          _ = 1 / 8 := by norm_num
      have hcoeff_le : ((d : ℝ) ^ 2 / 16) * (weylConst 2 d / weylConst 0 d) ≤ 1 / 2 := by
        rw [hL2_L0]
        have hden : 0 < ((d : ℝ) + 4) * ((d : ℝ) + 2) := by positivity
        have h1 : (d : ℝ) ^ 2 / 16 * (8 / (((d : ℝ) + 4) * ((d : ℝ) + 2))) =
            (d : ℝ) ^ 2 / (2 * (((d : ℝ) + 4) * ((d : ℝ) + 2))) := by
          field_simp [ne_of_gt hden]; ring
        rw [h1, div_le_iff₀ (by positivity)]
        nlinarith
      calc (dirichletCount U 1 : ℝ)
          ≤ ((d : ℝ) ^ 2 / 16) * rieszMean 2 U T := hcnt_R2
        _ ≤ ((d : ℝ) ^ 2 / 16) * (weylConst 2 d * vol U * T ^ ((2 : ℝ) + (d : ℝ) / 2) *
              (normHeatTrace U t / (99 / 100 : ℝ))) := mul_le_mul_of_nonneg_left hR2_le (by positivity)
        _ = (((d : ℝ) ^ 2 / 16) * (weylConst 2 d / weylConst 0 d)) *
              (T ^ ((2 : ℝ) + (d : ℝ) / 2) * (normHeatTrace U t / (99 / 100 : ℝ))) *
              (weylConst 0 d * vol U) := by field_simp [ne_of_gt hL0_pos]
        _ ≤ (1 / 2) * ((Real.exp 2 * (101 / 100)) * ((1 / 8) / (99 / 100 : ℝ))) *
              (weylConst 0 d * vol U) := by
            have hZnn : 0 ≤ normHeatTrace U t := by
              unfold normHeatTrace heatTrace; split_ifs
              · simp
              · exact div_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun _ => le_of_lt (Real.exp_pos _)))
                  (le_of_lt hV_pos)
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg (le_of_lt hL0_pos) (le_of_lt hV_pos))
            exact mul_le_mul hcoeff_le
              (mul_le_mul hT_pow (div_le_div_of_nonneg_right hZU_8 (by norm_num)) (by positivity) (by positivity))
              (by positivity) (by norm_num)
        _ < 1 * (weylConst 0 d * vol U) := by
            apply mul_lt_mul_of_pos_right _ (mul_pos hL0_pos hV_pos)
            nlinarith
        _ = weylConst 0 d * vol U := one_mul _
    · -- **Case 2: Small surface area `F < 8`:**
      push Not at hF8
      obtain ⟨O, hO_M⟩ := exists_good_four_frame hConv hd5 hU hconv
      set M := ∑ i : Fin 4, hConv.projArea U (actOrth O (EuclideanSpace.single ⟨i.1, by omega⟩ 1))
      have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => hConv.projArea_nonneg U _
      set L : ℝ := (d : ℝ) / 1024
      set h : ℝ := Real.sqrt (d : ℝ) / 2
      have hL_pos : 0 < L := by dsimp [L]; positivity
      have hh_nn : 0 ≤ h := by dsimp [h]; positivity
      -- Outer volume bound `vol W ≤ vol U * (1 + F / 240)` and `vol W ≤ 2 * vol U`:
      have hW_root := hConv.outer_cube_root_tangent hd5 hU hconv O (le_of_lt hL_pos)
      have hW_outer := outer_four_bound hd5 hV_pos (le_of_lt hS_pos) hM0 hO_M (le_of_lt hF8)
      set Q := {v : Euc d | (∀ i : Fin 4, |v ⟨i.1, by omega⟩| ≤ L) ∧ (∀ i : Fin d, 4 ≤ i.1 → v i = 0)}
      set W := closure U + (actOrth O '' Q)
      have hW_vol : vol W ≤ vol U * (1 + F / 240) := by
        have hWnn : 0 ≤ vol W := ENNReal.toReal_nonneg
        have hr : (vol W ^ ((1 : ℝ) / (d : ℝ))) ^ d ≤
            (vol U ^ ((1 : ℝ) / (d : ℝ)) * (1 + L * M / ((d : ℝ) * vol U))) ^ d :=
          pow_le_pow_left₀ (Real.rpow_nonneg hWnn _) hW_root d
        rw [pow_rpow_inv_cancel hWnn hd1, mul_pow,
          pow_rpow_inv_cancel (le_of_lt hV_pos) hd1] at hr
        exact le_trans hr (mul_le_mul_of_nonneg_left (le_trans hW_outer.1 hW_outer.2) (le_of_lt hV_pos))
      have hW_le2V : vol W ≤ 2 * vol U := by nlinarith
      -- Inner depth bound `vol Kh ≤ vol U * exp (-F / 3)`:
      set Pball := {v : Euc d | (∀ i : Fin 4, v ⟨i.1, by omega⟩ = 0) ∧ ‖v‖ ≤ h}
      set Kh := {x : Euc d | ∀ v ∈ Pball, x + actOrth O v ∈ W}
      have hKh_vol : vol Kh ≤ vol U * Real.exp (-F / 3) := by
        have hKh_nn : 0 ≤ vol Kh := ENNReal.toReal_nonneg
        have hKh_root := hConv.inner_depth_root_tangent hd5 hU hconv O (le_of_lt hL_pos) hh_nn
        have hKh_in := inner_four_bound (by omega) hV_pos (le_of_lt hS_pos) hM0 hO_M
        have hr : (vol Kh ^ ((1 : ℝ) / (d : ℝ))) ^ d ≤
            (vol U ^ ((1 : ℝ) / (d : ℝ)) * max (1 + ((L + h) * M - h * surfaceArea U) / ((d : ℝ) * vol U)) 0) ^ d :=
          pow_le_pow_left₀ (Real.rpow_nonneg hKh_nn _) hKh_root d
        rw [pow_rpow_inv_cancel hKh_nn hd1, mul_pow,
          pow_rpow_inv_cancel (le_of_lt hV_pos) hd1] at hr
        exact le_trans hr (mul_le_mul_of_nonneg_left hKh_in (le_of_lt hV_pos))
      -- Apply Neumann-cube × Dirichlet-base decomposition:
      obtain ⟨nC, G, hG_prop, hSumW, hSumKh, hCubeCnt⟩ :=
        hConv.neumann_cube_dirichlet_base hd5 hU hconv O hL_pos hh_nn
      have hp2 : 2 ≤ d - 4 := by omega
      have hp1 : 1 ≤ d - 4 := by omega
      -- Bound lower terms `i = 0, 1, 2, 3` summed over `j : Fin nC`:
      have hlow_term : ∀ j : Fin nC,
          (dirichletCount (G j) 1 : ℝ) +
          4 * L * weylConst 0 1 * rieszMean (1 / 2) (G j) 1 +
          6 * L ^ 2 * weylConst 0 2 * rieszMean 1 (G j) 1 +
          4 * L ^ 3 * weylConst 0 3 * rieszMean (3 / 2) (G j) 1 ≤
          (C2 / (4 * Real.sqrt (d : ℝ))) * weylConst 0 d * (L ^ 4 * vol (G j)) := by
        intro j
        obtain ⟨h0, h1, h2, h3⟩ := riesz_low_order_bounds hBLY hp2 (hG_prop j).1
        have hG_vol_nn : 0 ≤ vol (G j) := ENNReal.toReal_nonneg
        have hL01_nn : 0 ≤ weylConst 0 1 := by unfold weylConst; positivity
        have hL02_nn : 0 ≤ weylConst 0 2 := by unfold weylConst; positivity
        have hL03_nn : 0 ≤ weylConst 0 3 := by unfold weylConst; positivity
        have hmul0 : (dirichletCount (G j) 1 : ℝ) ≤ (Real.exp 1 * 2) * weylConst 0 (d - 4) * vol (G j) := h0
        have hmul1 : 4 * L * weylConst 0 1 * rieszMean (1 / 2) (G j) 1 ≤
            4 * L * (Real.exp 1 * 2) * weylConst 0 (d - 3) * vol (G j) := by
          have hw := weylConst_zero_half 1 (d - 4)
          rw [show 1 + (d - 4) = d - 3 by omega] at hw
          calc 4 * L * weylConst 0 1 * rieszMean (1 / 2) (G j) 1
              ≤ 4 * L * weylConst 0 1 * (Real.exp 1 * 2 * weylConst (1 / 2) (d - 4) * vol (G j)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 4 * L * (Real.exp 1 * 2) * (weylConst 0 1 * weylConst (1 / 2) (d - 4)) * vol (G j) := by ring
            _ = 4 * L * (Real.exp 1 * 2) * weylConst 0 (d - 3) * vol (G j) := by rw [show ((1 : ℕ) : ℝ) / 2 = 1 / 2 by norm_num] at hw; rw [hw]
        have hmul2 : 6 * L ^ 2 * weylConst 0 2 * rieszMean 1 (G j) 1 ≤
            6 * L ^ 2 * weylConst 0 (d - 2) * vol (G j) := by
          have hw := weylConst_zero_half 2 (d - 4)
          rw [show 2 + (d - 4) = d - 2 by omega, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num] at hw
          calc 6 * L ^ 2 * weylConst 0 2 * rieszMean 1 (G j) 1
              ≤ 6 * L ^ 2 * weylConst 0 2 * (weylConst 1 (d - 4) * vol (G j)) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = 6 * L ^ 2 * (weylConst 0 2 * weylConst 1 (d - 4)) * vol (G j) := by ring
            _ = 6 * L ^ 2 * weylConst 0 (d - 2) * vol (G j) := by rw [hw]
        have hmul3 : 4 * L ^ 3 * weylConst 0 3 * rieszMean (3 / 2) (G j) 1 ≤
            4 * L ^ 3 * weylConst 0 (d - 1) * vol (G j) := by
          have hw := weylConst_zero_half 3 (d - 4)
          rw [show 3 + (d - 4) = d - 1 by omega, show ((3 : ℕ) : ℝ) / 2 = 3 / 2 by norm_num] at hw
          calc 4 * L ^ 3 * weylConst 0 3 * rieszMean (3 / 2) (G j) 1
              ≤ 4 * L ^ 3 * weylConst 0 3 * (weylConst (3 / 2) (d - 4) * vol (G j)) :=
                mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = 4 * L ^ 3 * (weylConst 0 3 * weylConst (3 / 2) (d - 4)) * vol (G j) := by ring
            _ = 4 * L ^ 3 * weylConst 0 (d - 1) * vol (G j) := by rw [hw]
        have h4pi_le : 4 * Real.pi ≤ 13 := by linarith [Real.pi_lt_d2]
        have he_le3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have hsd_ge100 : (100 : ℝ) ≤ Real.sqrt (d : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          exact_mod_cast (show 10000 ≤ d by omega)
        have hb_sharp : ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
            weylConst 0 (d - k) ≤ (300000000 / Real.sqrt (d : ℝ)) * weylConst 0 d * L ^ k := by
          intro k hk1 hk4
          have hrk := weylConst_zero_ratio_le hd10 hk4
          have h1 : (4 * Real.pi * (d : ℝ)) ^ ((k : ℝ) / 2) = (Real.sqrt (4 * Real.pi * (d : ℝ))) ^ k := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ k, ← Real.rpow_mul (by positivity)]; congr 1; ring
          have hbase : Real.sqrt (4 * Real.pi * (d : ℝ)) / L ≤ 4096 / Real.sqrt (d : ℝ) := by
            have hs4p : Real.sqrt (4 * Real.pi) ≤ 4 := by rw [Real.sqrt_le_iff]; constructor <;> linarith
            rw [Real.sqrt_mul (by positivity), div_le_iff₀ hL_pos]
            have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
            have hds : (d : ℝ) / Real.sqrt (d : ℝ) = Real.sqrt (d : ℝ) := by
              rw [div_eq_iff (ne_of_gt hsd_pos), Real.mul_self_sqrt (le_of_lt hd_pos)]
            have heq_rhs : (4096 / Real.sqrt (d : ℝ)) * L = 4 * Real.sqrt (d : ℝ) := by
              dsimp only [L]
              calc (4096 / Real.sqrt (d : ℝ)) * ((d : ℝ) / 1024)
                  = 4 * ((d : ℝ) / Real.sqrt (d : ℝ)) := by ring
                _ = 4 * Real.sqrt (d : ℝ) := by rw [hds]
            rw [heq_rhs]
            exact mul_le_mul_of_nonneg_right hs4p (le_of_lt hsd_pos)
          have h41 : 4096 / Real.sqrt (d : ℝ) ≤ 41 := by
            rw [div_le_iff₀ (Real.sqrt_pos.mpr hd_pos)]; linarith
          have hpow_le : (4096 / Real.sqrt (d : ℝ)) ^ k ≤ 300000000 / Real.sqrt (d : ℝ) := by
            have hsplit : (4096 / Real.sqrt (d : ℝ)) ^ k =
                (4096 / Real.sqrt (d : ℝ)) ^ (k - 1) * (4096 / Real.sqrt (d : ℝ)) := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
            rw [hsplit]
            have hkm1 : (4096 / Real.sqrt (d : ℝ)) ^ (k - 1) ≤ (41 : ℝ) ^ 3 := by
              calc (4096 / Real.sqrt (d : ℝ)) ^ (k - 1) ≤ (41 : ℝ) ^ (k - 1) :=
                    pow_le_pow_left₀ (by positivity) h41 (k - 1)
                _ ≤ (41 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
            calc (4096 / Real.sqrt (d : ℝ)) ^ (k - 1) * (4096 / Real.sqrt (d : ℝ))
                ≤ (41 : ℝ) ^ 3 * (4096 / Real.sqrt (d : ℝ)) :=
                  mul_le_mul_of_nonneg_right hkm1 (by positivity)
              _ = ((41 : ℝ) ^ 3 * 4096) / Real.sqrt (d : ℝ) := by ring
              _ ≤ 300000000 / Real.sqrt (d : ℝ) :=
                  div_le_div_of_nonneg_right (by norm_num) (by positivity)
          have hdiv_le : (4 * Real.pi * (d : ℝ)) ^ ((k : ℝ) / 2) / L ^ k ≤ 300000000 / Real.sqrt (d : ℝ) := by
            rw [h1, ← div_pow]
            exact le_trans (pow_le_pow_left₀ (by positivity) hbase k) hpow_le
          have hrat := le_trans hrk ((div_le_iff₀ (pow_pos hL_pos k)).mp hdiv_le)
          have hres := (div_le_iff₀ hL0_pos).mp hrat
          linarith
        have hs4 := hb_sharp 4 (by omega) (by omega)
        have hs3 := hb_sharp 3 (by omega) (by omega)
        have hs2 := hb_sharp 2 (by omega) (by omega)
        have hs1 := hb_sharp 1 (by omega) (by omega)
        have hcommon : 0 ≤ (300000000 / Real.sqrt (d : ℝ)) * weylConst 0 d * (L ^ 4 * vol (G j)) := by positivity
        have ha0 : (Real.exp 1 * 2) * weylConst 0 (d - 4) * vol (G j) ≤
            6 * ((300000000 / Real.sqrt (d : ℝ)) * weylConst 0 d * (L ^ 4 * vol (G j))) := by
          have : Real.exp 1 * 2 ≤ 6 := by linarith
          calc (Real.exp 1 * 2) * weylConst 0 (d - 4) * vol (G j)
              ≤ 6 * ((300000000 / Real.sqrt (d : ℝ)) * weylConst 0 d * L ^ 4) * vol (G j) := by
                apply mul_le_mul_of_nonneg_right _ hG_vol_nn
                exact mul_le_mul this hs4 (by unfold weylConst; positivity) (by norm_num)
            _ = 6 * ((300000000 / Real.sqrt (d : ℝ)) * weylConst 0 d * (L ^ 4 * vol (G j))) := by ring
        have ha1 : 4 * L * (Real.exp 1 * 2) * weylConst 0 (d - 3) * vol (G j) ≤
            24 * ((300000000 / Real.sqrt (d : ℝ)) * weylConst 0 d * (L ^ 4 * vol (G j))) := by
          have : 4 * (Real.exp 1 * 2) ≤ 24 := by linarith
          calc 4 * L * (Real.exp 1 * 2) * weylConst 0 (d - 3) * vol (G j)
              = (4 * (Real.exp 1 * 2)) * weylConst 0 (d - 3) * (L * vol (G j)) := by ring
            _ ≤ 24 * ((300000000 / Real.sqrt (d : ℝ)) * weylConst 0 d * L ^ 3) * (L * vol (G j)) := by
                apply mul_le_mul_of_nonneg_right _ (mul_nonneg (le_of_lt hL_pos) hG_vol_nn)
                exact mul_le_mul this hs3 (by unfold weylConst; positivity) (by norm_num)
            _ = 24 * ((300000000 / Real.sqrt (d : ℝ)) * weylConst 0 d * (L ^ 4 * vol (G j))) := by ring
        have ha2 : 6 * L ^ 2 * weylConst 0 (d - 2) * vol (G j) ≤
            6 * ((300000000 / Real.sqrt (d : ℝ)) * weylConst 0 d * (L ^ 4 * vol (G j))) := by
          calc 6 * L ^ 2 * weylConst 0 (d - 2) * vol (G j)
              ≤ 6 * L ^ 2 * ((300000000 / Real.sqrt (d : ℝ)) * weylConst 0 d * L ^ 2) * vol (G j) := by
                apply mul_le_mul_of_nonneg_right _ hG_vol_nn
                exact mul_le_mul_of_nonneg_left hs2 (by positivity)
            _ = 6 * ((300000000 / Real.sqrt (d : ℝ)) * weylConst 0 d * (L ^ 4 * vol (G j))) := by ring
        have ha3 : 4 * L ^ 3 * weylConst 0 (d - 1) * vol (G j) ≤
            4 * ((300000000 / Real.sqrt (d : ℝ)) * weylConst 0 d * (L ^ 4 * vol (G j))) := by
          calc 4 * L ^ 3 * weylConst 0 (d - 1) * vol (G j)
              ≤ 4 * L ^ 3 * ((300000000 / Real.sqrt (d : ℝ)) * weylConst 0 d * L ^ 1) * vol (G j) := by
                apply mul_le_mul_of_nonneg_right _ hG_vol_nn
                exact mul_le_mul_of_nonneg_left hs1 (by positivity)
            _ = 4 * ((300000000 / Real.sqrt (d : ℝ)) * weylConst 0 d * (L ^ 4 * vol (G j))) := by ring
        have htot40 : 40 * (300000000 / Real.sqrt (d : ℝ)) ≤ C2 / (4 * Real.sqrt (d : ℝ)) := by
          dsimp [C2]; rw [show 40 * (300000000 / Real.sqrt (d : ℝ)) = 12000000000 / Real.sqrt (d : ℝ) by ring,
            show (1000000000000 : ℝ) / (4 * Real.sqrt (d : ℝ)) = 250000000000 / Real.sqrt (d : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        have hsum_all : (dirichletCount (G j) 1 : ℝ) +
            4 * L * weylConst 0 1 * rieszMean (1 / 2) (G j) 1 +
            6 * L ^ 2 * weylConst 0 2 * rieszMean 1 (G j) 1 +
            4 * L ^ 3 * weylConst 0 3 * rieszMean (3 / 2) (G j) 1 ≤
            (40 * (300000000 / Real.sqrt (d : ℝ))) * weylConst 0 d * (L ^ 4 * vol (G j)) := by linarith
        exact le_trans hsum_all (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htot40 (le_of_lt hL0_pos)) (by positivity))
      -- Bound leading `i = 4` term using `wall_heat_bound` + `e^{-1} > 1/4`:
      have hgam_p := hGam d hd_gam (d - 4) (Or.inr rfl) 1 (Or.inl rfl)
      have htail_p : 1 - Real.exp (-c0 * (d : ℝ)) ≤ gammaUpperTail (2 + ((d - 4 : ℕ) : ℝ) / 2 + 1) (t * 1) := by
        have ht_eq : gammaUpperTail (2 + ((d - 4 : ℕ) : ℝ) / 2 + 1) (t * 1) =
            gammaUpperTail (3 + ((d - 4 : ℕ) : ℝ) / 2) (((d : ℝ) / 4) * 1) := by congr 1; ring
        rw [ht_eq]; exact hgam_p
      have htail_p_pos : 0 < 1 - Real.exp (-c0 * (d : ℝ)) := by linarith
      have hi4_term : ∀ j : Fin nC,
          L ^ 4 * weylConst 0 4 * rieszMean 2 (G j) 1 ≤
          (1 - Real.exp (-c0 * (d : ℝ)))⁻¹ * weylConst 0 d *
            ((3 / 4 : ℝ) * (L ^ 4 * vol (G j)) +
             (1 / 4 : ℝ) * (L ^ 4 * vol {x ∈ G j | h ≤ Metric.infDist x (frontier (G j))})) := by
        intro j
        have hGj_bpo := (hG_prop j).1
        have hGj_conv := (hG_prop j).2
        have hGj_fvo := hGj_bpo.isFiniteVolOpen
        have hGj_Vpos : 0 < vol (G j) := hGj_fvo.vol_pos
        have h1 := normRieszMean_mul_gammaTail_le_normHeatTrace hBLY hHH hp1 (le_refl 2) hGj_bpo one_pos ht_pos
        have hR2_Z : rieszMean 2 (G j) 1 ≤ (1 - Real.exp (-c0 * (d : ℝ)))⁻¹ * weylConst 2 (d - 4) * (vol (G j) * normHeatTrace (G j) t) := by
          have hM_nn : 0 ≤ normRieszMean 2 (G j) 1 := by
            unfold normRieszMean rieszMean; split_ifs
            · simp
            · exact div_nonneg (tsum_nonneg fun _ => Real.rpow_nonneg (le_max_right _ _) _)
                (mul_nonneg (mul_nonneg (by unfold weylConst; positivity) (le_of_lt hGj_Vpos)) (by norm_num))
          have hle1 : normRieszMean 2 (G j) 1 * (1 - Real.exp (-c0 * (d : ℝ))) ≤ normHeatTrace (G j) t :=
            le_trans (mul_le_mul_of_nonneg_left htail_p hM_nn) h1
          have hle2 : normRieszMean 2 (G j) 1 ≤ (1 - Real.exp (-c0 * (d : ℝ)))⁻¹ * normHeatTrace (G j) t := by
            rw [inv_mul_eq_div, le_div_iff₀ htail_p_pos]; exact hle1
          unfold normRieszMean at hle2
          rw [Real.one_rpow, mul_one] at hle2
          have hden : 0 < weylConst 2 (d - 4) * vol (G j) := mul_pos (by unfold weylConst; positivity) hGj_Vpos
          have h3 := (div_le_iff₀ hden).mp hle2
          linarith
        -- Wall-heat on `G j`: on `{x ∈ G j | dist < h}`, `exp(-dist²/t) ≥ exp(-h²/t) = exp(-1) > 1/4`:
        have hGZ_le : vol (G j) * normHeatTrace (G j) t ≤
            (3 / 4 : ℝ) * vol (G j) + (1 / 4 : ℝ) * vol {x ∈ G j | h ≤ Metric.infDist x (frontier (G j))} := by
          have hw := wall_heat_bound hHeat hp1 hGj_bpo hGj_conv ht_pos
          set Shallow := {x ∈ G j | Metric.infDist x (frontier (G j)) < h}
          set Deep := {x ∈ G j | h ≤ Metric.infDist x (frontier (G j))}
          have hmeas_S : MeasurableSet Shallow :=
            hGj_bpo.1.measurableSet.inter (measurableSet_lt (Metric.continuous_infDist_pt _).measurable measurable_const)
          have hmeas_D : MeasurableSet Deep :=
            hGj_bpo.1.measurableSet.inter (measurableSet_le measurable_const (Metric.continuous_infDist_pt _).measurable)
          have hdisj : Disjoint Shallow Deep := Set.disjoint_left.mpr fun x hx1 hx2 => not_lt.mpr hx2.2 hx1.2
          have hunion : Shallow ∪ Deep = G j := by
            ext x; simp only [Shallow, Deep, Set.mem_union, Set.mem_setOf_eq]
            constructor
            · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
            · intro hx; rcases lt_or_ge (Metric.infDist x (frontier (G j))) h with hlt | hge
              · exact Or.inl ⟨hx, hlt⟩
              · exact Or.inr ⟨hx, hge⟩
          have hvol_split : vol Shallow + vol Deep = vol (G j) := by
            have hadd : volume Shallow + volume Deep = volume (G j) := by
              rw [← measure_union hdisj hmeas_D, hunion]
            have hf1 : volume Shallow ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono (show Shallow ⊆ G j from fun _ hx => hx.1)) hGj_fvo.2.2)
            have hf2 : volume Deep ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (measure_mono (show Deep ⊆ G j from fun _ hx => hx.1)) hGj_fvo.2.2)
            unfold vol; rw [← ENNReal.toReal_add hf1 hf2, hadd]
          have : IsFiniteMeasure (volume.restrict (G j)) := ⟨by simp [hGj_fvo.2.2]⟩
          have hint_exp : IntegrableOn (fun x => Real.exp (-(Metric.infDist x (frontier (G j)) ^ 2) / t)) (G j) volume :=
            Integrable.mono' (integrable_const (1 : ℝ))
              (Real.continuous_exp.comp (((Metric.continuous_infDist_pt _).pow 2).neg.div_const t)).aestronglyMeasurable
              (Eventually.of_forall fun x => by
                rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _)), Real.exp_le_one_iff]
                exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (le_of_lt ht_pos))
          have hge_q : (1 / 4 : ℝ) * vol Shallow ≤
              ∫ x in G j, Real.exp (-(Metric.infDist x (frontier (G j)) ^ 2) / t) := by
            have h1 : ∫ x in Shallow, (1 / 4 : ℝ) ≤
                ∫ x in Shallow, Real.exp (-(Metric.infDist x (frontier (G j)) ^ 2) / t) := by
              apply setIntegral_mono_on (integrableOn_const (hs := ne_of_lt (lt_of_le_of_lt (measure_mono (show Shallow ⊆ G j from fun _ hx => hx.1)) hGj_fvo.2.2)))
                (hint_exp.mono_set (show Shallow ⊆ G j from fun _ hx => hx.1)) hmeas_S
              intro x hx
              have hsq_le : Metric.infDist x (frontier (G j)) ^ 2 / t ≤ 1 := by
                have h2 : Metric.infDist x (frontier (G j)) ^ 2 ≤ h ^ 2 :=
                  pow_le_pow_left₀ Metric.infDist_nonneg (le_of_lt hx.2) 2
                have hh2 : h ^ 2 = t := by
                  dsimp [h, t]; rw [div_pow, Real.sq_sqrt (le_of_lt hd_pos)]; norm_num
                rw [hh2] at h2
                exact (div_le_one ht_pos).mpr h2
              have he1 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
                rw [Real.exp_neg]; exact (le_inv_comm₀ (by norm_num) (Real.exp_pos 1)).mpr (by linarith [Real.exp_one_lt_d9])
              calc (1 / 4 : ℝ) ≤ Real.exp (-1) := he1
                _ ≤ Real.exp (-(Metric.infDist x (frontier (G j)) ^ 2) / t) :=
                    Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
            have h2 : ∫ x in Shallow, Real.exp (-(Metric.infDist x (frontier (G j)) ^ 2) / t) ≤
                ∫ x in G j, Real.exp (-(Metric.infDist x (frontier (G j)) ^ 2) / t) :=
              setIntegral_mono_set hint_exp (Eventually.of_forall fun _ => le_of_lt (Real.exp_pos _))
                (Eventually.of_forall fun _ hx => hx.1)
            have h3 : ∫ _x in Shallow, (1 / 4 : ℝ) = (1 / 4 : ℝ) * vol Shallow := by
              rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]; rfl
            linarith
          linarith
        have hw4 := weylConst_zero_half 4 (d - 4)
        rw [show 4 + (d - 4) = d by omega, show ((4 : ℕ) : ℝ) / 2 = 2 by norm_num] at hw4
        calc L ^ 4 * weylConst 0 4 * rieszMean 2 (G j) 1
            ≤ L ^ 4 * weylConst 0 4 * ((1 - Real.exp (-c0 * (d : ℝ)))⁻¹ * weylConst 2 (d - 4) *
                (vol (G j) * normHeatTrace (G j) t)) :=
              mul_le_mul_of_nonneg_left hR2_Z (by unfold weylConst; positivity)
          _ = (1 - Real.exp (-c0 * (d : ℝ)))⁻¹ * (weylConst 0 4 * weylConst 2 (d - 4)) *
                (L ^ 4 * (vol (G j) * normHeatTrace (G j) t)) := by ring
          _ = (1 - Real.exp (-c0 * (d : ℝ)))⁻¹ * weylConst 0 d *
                (L ^ 4 * (vol (G j) * normHeatTrace (G j) t)) := by rw [hw4]
          _ ≤ (1 - Real.exp (-c0 * (d : ℝ)))⁻¹ * weylConst 0 d *
                ((3 / 4 : ℝ) * (L ^ 4 * vol (G j)) +
                 (1 / 4 : ℝ) * (L ^ 4 * vol {x ∈ G j | h ≤ Metric.infDist x (frontier (G j))})) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have := mul_le_mul_of_nonneg_left hGZ_le (pow_nonneg (le_of_lt hL_pos) 4)
              linarith
      -- Sum `hlow_term` and `hi4_term` over `j : Fin nC`:
      have hsum_low : (∑ j : Fin nC,
          ((dirichletCount (G j) 1 : ℝ) +
           4 * L * weylConst 0 1 * rieszMean (1 / 2) (G j) 1 +
           6 * L ^ 2 * weylConst 0 2 * rieszMean 1 (G j) 1 +
           4 * L ^ 3 * weylConst 0 3 * rieszMean (3 / 2) (G j) 1)) ≤
          (C2 / (2 * Real.sqrt (d : ℝ))) * weylConst 0 d * vol U := by
        calc _ ≤ ∑ j : Fin nC, (C2 / (4 * Real.sqrt (d : ℝ))) * weylConst 0 d * (L ^ 4 * vol (G j)) :=
              Finset.sum_le_sum fun j _ => hlow_term j
          _ = (C2 / (4 * Real.sqrt (d : ℝ))) * weylConst 0 d * (∑ j : Fin nC, L ^ 4 * vol (G j)) := by
              rw [← Finset.mul_sum]
          _ ≤ (C2 / (4 * Real.sqrt (d : ℝ))) * weylConst 0 d * (2 * vol U) :=
              mul_le_mul_of_nonneg_left (le_trans hSumW hW_le2V) (by dsimp [C2]; positivity)
          _ = (C2 / (2 * Real.sqrt (d : ℝ))) * weylConst 0 d * vol U := by ring
      have hsum_i4 : (∑ j : Fin nC, L ^ 4 * weylConst 0 4 * rieszMean 2 (G j) 1) ≤
          (1 - Real.exp (-c0 * (d : ℝ)))⁻¹ * weylConst 0 d * vol U * (1 - F / 50) := by
        have hF_gain : (3 / 4 : ℝ) * (1 + F / 240) + (1 / 4 : ℝ) * Real.exp (-F / 3) ≤ 1 - F / 50 := by
          have h1 := one_sub_exp_ge_div_nine (le_of_lt hF_pos) (le_of_lt hF8)
          linarith
        calc _ ≤ ∑ j : Fin nC, (1 - Real.exp (-c0 * (d : ℝ)))⁻¹ * weylConst 0 d *
                ((3 / 4 : ℝ) * (L ^ 4 * vol (G j)) +
                 (1 / 4 : ℝ) * (L ^ 4 * vol {x ∈ G j | h ≤ Metric.infDist x (frontier (G j))})) :=
              Finset.sum_le_sum fun j _ => hi4_term j
          _ = (1 - Real.exp (-c0 * (d : ℝ)))⁻¹ * weylConst 0 d *
                ((3 / 4 : ℝ) * (∑ j : Fin nC, L ^ 4 * vol (G j)) +
                 (1 / 4 : ℝ) * (∑ j : Fin nC, L ^ 4 * vol {x ∈ G j | h ≤ Metric.infDist x (frontier (G j))})) := by
              rw [← Finset.mul_sum]; congr 1
              rw [Finset.sum_add_distrib]
              congr 1 <;> rw [← Finset.mul_sum]
          _ ≤ (1 - Real.exp (-c0 * (d : ℝ)))⁻¹ * weylConst 0 d *
                ((3 / 4 : ℝ) * (vol U * (1 + F / 240)) + (1 / 4 : ℝ) * (vol U * Real.exp (-F / 3))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have hSumW' : (∑ j : Fin nC, L ^ 4 * vol (G j)) ≤ vol W := hSumW
              have hSumKh' : (∑ j : Fin nC, L ^ 4 * vol {x ∈ G j | h ≤ Metric.infDist x (frontier (G j))}) ≤ vol Kh := hSumKh
              have hW' := le_trans hSumW' hW_vol
              have hK' := le_trans hSumKh' hKh_vol
              linarith
          _ = (1 - Real.exp (-c0 * (d : ℝ)))⁻¹ * weylConst 0 d * vol U *
                ((3 / 4 : ℝ) * (1 + F / 240) + (1 / 4 : ℝ) * Real.exp (-F / 3)) := by ring
          _ ≤ (1 - Real.exp (-c0 * (d : ℝ)))⁻¹ * weylConst 0 d * vol U * (1 - F / 50) :=
              mul_le_mul_of_nonneg_left hF_gain (by positivity)
      have hF_ge : 100 * C2 / Real.sqrt (d : ℝ) ≤ F := by
        have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
        have hds : (d : ℝ) / Real.sqrt (d : ℝ) = Real.sqrt (d : ℝ) := by
          rw [div_eq_iff (ne_of_gt hsd_pos), Real.mul_self_sqrt (le_of_lt hd_pos)]
        have h1 : 100 * C2 / Real.sqrt (d : ℝ) = Real.sqrt (d : ℝ) * (C / (d : ℝ)) := by
          rw [hC_def]
          calc 100 * C2 / Real.sqrt (d : ℝ)
              = (100 * C2) / ((d : ℝ) / Real.sqrt (d : ℝ)) := by rw [hds]
            _ = Real.sqrt (d : ℝ) * (100 * C2 / (d : ℝ)) := by
                field_simp [ne_of_gt hsd_pos, ne_of_gt hd_pos]
        rw [h1]
        exact mul_le_mul_of_nonneg_left hs_ge (Real.sqrt_nonneg _)
      have hexp_tiny : Real.exp (-c0 * (d : ℝ)) ≤ 1 / (4 * Real.sqrt (d : ℝ)) := by
        have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
        have hc0d_gt : 4 * Real.sqrt (d : ℝ) ≤ c0 * (d : ℝ) := by
          have h1 : (100 / c0) ^ 2 ≤ (d : ℝ) := by
            have : Nat.ceil ((100 / c0) ^ 2) ≤ d := by omega
            exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
          have h2 : 100 / c0 ≤ Real.sqrt (d : ℝ) := by
            rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 100 / c0)]
            exact Real.sqrt_le_sqrt h1
          have h3 : 100 ≤ Real.sqrt (d : ℝ) * c0 := (div_le_iff₀ hc0).mp h2
          have hd_eq : (d : ℝ) = Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) := (Real.mul_self_sqrt (le_of_lt hd_pos)).symm
          have h4 : 100 * Real.sqrt (d : ℝ) ≤ c0 * (d : ℝ) := by
            calc 100 * Real.sqrt (d : ℝ) ≤ (Real.sqrt (d : ℝ) * c0) * Real.sqrt (d : ℝ) :=
                  mul_le_mul_of_nonneg_right h3 (le_of_lt hsd_pos)
              _ = c0 * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) := by ring
              _ = c0 * (d : ℝ) := by rw [← hd_eq]
          linarith
        have h4sd : 4 * Real.sqrt (d : ℝ) ≤ Real.exp (c0 * (d : ℝ)) := by
          have := Real.add_one_le_exp (c0 * (d : ℝ)); linarith
        rw [show -c0 * (d : ℝ) = -(c0 * (d : ℝ)) by ring, Real.exp_neg]
        exact (inv_le_comm₀ (Real.exp_pos _) (by positivity)).mpr (by rw [one_div, inv_inv]; exact h4sd)
      have hinv_le : (1 - Real.exp (-c0 * (d : ℝ)))⁻¹ ≤ 1 + 1 / (2 * Real.sqrt (d : ℝ)) := by
        rw [inv_le_comm₀ htail_p_pos (by positivity), inv_le_iff_one_le_mul₀ (by positivity)]
        have hsd_ge1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
          rw [Real.le_sqrt zero_le_one (by positivity)]; exact_mod_cast hd1
        have hprod_le : Real.exp (-c0 * (d : ℝ)) * (1 / (2 * Real.sqrt (d : ℝ))) ≤
            (1 / (4 * Real.sqrt (d : ℝ))) * (1 / 2) := by
          apply mul_le_mul hexp_tiny
            (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
            (by positivity) (by positivity)
        have hexpand : (1 - Real.exp (-c0 * (d : ℝ))) * (1 + 1 / (2 * Real.sqrt (d : ℝ))) =
            1 + 1 / (2 * Real.sqrt (d : ℝ)) - Real.exp (-c0 * (d : ℝ)) -
              Real.exp (-c0 * (d : ℝ)) * (1 / (2 * Real.sqrt (d : ℝ))) := by ring
        have h14 : (1 / (4 * Real.sqrt (d : ℝ))) * (1 / 2) = 1 / (8 * Real.sqrt (d : ℝ)) := by ring
        have h12 : 1 / (2 * Real.sqrt (d : ℝ)) - 1 / (4 * Real.sqrt (d : ℝ)) - 1 / (8 * Real.sqrt (d : ℝ)) =
            1 / (8 * Real.sqrt (d : ℝ)) := by ring
        have h8nn : 0 ≤ 1 / (8 * Real.sqrt (d : ℝ)) := by positivity
        linarith
      have hfinal_lt : (1 - Real.exp (-c0 * (d : ℝ)))⁻¹ * (1 - F / 50) + C2 / (2 * Real.sqrt (d : ℝ)) < 1 := by
        have h1mF_nn : 0 ≤ 1 - F / 50 := by linarith
        have h1 : (1 - Real.exp (-c0 * (d : ℝ)))⁻¹ * (1 - F / 50) ≤
            (1 + 1 / (2 * Real.sqrt (d : ℝ))) * (1 - F / 50) :=
          mul_le_mul_of_nonneg_right hinv_le h1mF_nn
        have h2 : (1 + 1 / (2 * Real.sqrt (d : ℝ))) * (1 - F / 50) ≤ 1 - F / 50 + 1 / (2 * Real.sqrt (d : ℝ)) := by
          have hprod : 0 ≤ (1 / (2 * Real.sqrt (d : ℝ))) * (F / 50) := by positivity
          nlinarith
        have h3 : (1 : ℝ) < C2 := by dsimp [C2]; norm_num
        have h4 : 1 / (2 * Real.sqrt (d : ℝ)) < C2 / (2 * Real.sqrt (d : ℝ)) :=
          div_lt_div_of_pos_right h3 (by positivity)
        have h5 : 2 * C2 / Real.sqrt (d : ℝ) ≤ F / 50 := by
          have : (100 * C2 / Real.sqrt (d : ℝ)) / 50 = 2 * C2 / Real.sqrt (d : ℝ) := by ring
          linarith [div_le_div_of_nonneg_right hF_ge (by norm_num : (0 : ℝ) ≤ 50)]
        have h6 : C2 / (2 * Real.sqrt (d : ℝ)) + C2 / (2 * Real.sqrt (d : ℝ)) ≤ 2 * C2 / Real.sqrt (d : ℝ) := by
          have hsum : C2 / (2 * Real.sqrt (d : ℝ)) + C2 / (2 * Real.sqrt (d : ℝ)) = C2 / Real.sqrt (d : ℝ) := by ring
          have h2eq : 2 * C2 / Real.sqrt (d : ℝ) = 2 * (C2 / Real.sqrt (d : ℝ)) := by ring
          have hnn : 0 ≤ C2 / Real.sqrt (d : ℝ) := by dsimp [C2]; positivity
          linarith
        linarith
      have hCube_split : (dirichletCount U 1 : ℝ) ≤
          (∑ j : Fin nC,
            ((dirichletCount (G j) 1 : ℝ) +
             4 * L * weylConst 0 1 * rieszMean (1 / 2) (G j) 1 +
             6 * L ^ 2 * weylConst 0 2 * rieszMean 1 (G j) 1 +
             4 * L ^ 3 * weylConst 0 3 * rieszMean (3 / 2) (G j) 1)) +
          (∑ j : Fin nC, L ^ 4 * weylConst 0 4 * rieszMean 2 (G j) 1) := by
        rw [← Finset.sum_add_distrib]; exact hCubeCnt
      calc (dirichletCount U 1 : ℝ)
          ≤ (C2 / (2 * Real.sqrt (d : ℝ))) * weylConst 0 d * vol U +
            (1 - Real.exp (-c0 * (d : ℝ)))⁻¹ * weylConst 0 d * vol U * (1 - F / 50) := by linarith
        _ = ((1 - Real.exp (-c0 * (d : ℝ)))⁻¹ * (1 - F / 50) + C2 / (2 * Real.sqrt (d : ℝ))) *
            (weylConst 0 d * vol U) := by ring
        _ < 1 * (weylConst 0 d * vol U) := mul_lt_mul_of_pos_right hfinal_lt (mul_pos hL0_pos hV_pos)
        _ = weylConst 0 d * vol U := one_mul _
  refine ⟨C, c, d0, hC_pos, hc_pos, by omega, fun d hd U hU hconv => ⟨?_, ?_⟩⟩
  · intro E hE hS_ge
    set r_sc : ℝ := Real.sqrt E
    have hr_pos : 0 < r_sc := Real.sqrt_pos.mpr hE
    set Us := dilateSet r_sc U
    have hUs_open : IsOpen Us := hU.1.preimage (continuous_const_smul r_sc⁻¹)
    have hUs_bdd : Bornology.IsBounded Us := by
      obtain ⟨R0, hR0⟩ := hU.2.1.subset_closedBall (0 : Euc d)
      refine (Metric.isBounded_closedBall (x := (0 : Euc d)) (r := r_sc * max R0 0)).subset fun x hx => ?_
      have hmem := hR0 hx
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
                 abs_of_pos (inv_pos.mpr hr_pos)] at hmem ⊢
      have : ‖x‖ ≤ r_sc * R0 := (inv_mul_le_iff₀ hr_pos).mp hmem
      nlinarith [le_max_left R0 0]
    have hUs_vol : vol Us = r_sc ^ d * vol U := vol_dilateSet hr_pos U
    have hUs_vpos : 0 < vol Us := by rw [hUs_vol]; exact mul_pos (pow_pos hr_pos d) hU.isFiniteVolOpen.vol_pos
    have hUs_bpo : IsBoundedPosOpen Us :=
      ⟨hUs_open, hUs_bdd, (ENNReal.toReal_pos_iff.mp hUs_vpos).1⟩
    have hUs_conv : Convex ℝ Us := by
      have himg : Us = (LinearMap.lsmul ℝ (Euc d) r_sc) '' U := by
        ext x; constructor
        · intro hx; exact ⟨r_sc⁻¹ • x, hx, smul_inv_smul₀ (ne_of_gt hr_pos) x⟩
        · rintro ⟨y, hy, rfl⟩; show r_sc⁻¹ • (r_sc • y) ∈ U; rwa [inv_smul_smul₀ (ne_of_gt hr_pos)]
      rw [himg]; exact hconv.linear_image _
    have hUs_S : surfaceArea Us / vol Us = surfaceArea U / (vol U * Real.sqrt E) := by
      rw [surfaceArea_dilateSet (by omega) hU hr_pos, hUs_vol]
      have hpow : r_sc ^ d = r_sc ^ (d - 1) * r_sc := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      rw [hpow]
      change r_sc ^ (d - 1) * surfaceArea U / (r_sc ^ (d - 1) * r_sc * vol U) = surfaceArea U / (vol U * r_sc)
      field_simp [ne_of_gt hr_pos, ne_of_gt hU.isFiniteVolOpen.vol_pos]
    have h1 := hE1 d hd Us hUs_bpo hUs_conv (by rwa [hUs_S])
    have hcnt : dirichletCount Us 1 = dirichletCount U E := by
      rw [dirichletCount_dilateSet hr_pos U 1, mul_one, Real.sq_sqrt (le_of_lt hE)]
    have hr_pow : r_sc ^ d = E ^ ((d : ℝ) / 2) := by
      dsimp only [r_sc]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (E ^ _) d, ← Real.rpow_mul (le_of_lt hE)]
      congr 1; ring
    rw [hcnt, hUs_vol, hr_pow] at h1
    linarith
  · intro n hn hnb
    have hd1 : 1 ≤ d := by omega
    have hU_fvo : IsFiniteVolOpen U := hU.isFiniteVolOpen
    have hV_pos : 0 < vol U := hU_fvo.vol_pos
    set En := polyaWeylEnergy d (vol U) n
    have hEn_pos : 0 < En := by
      dsimp only [En]; unfold polyaWeylEnergy
      have hω := unitBallVol_pos hd1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity
    have hR_le : volRadius U * Real.sqrt En ≤ (d : ℝ) ^ 2 / C :=
      hStirl d (by omega) U hU_fvo n hn hnb
    have hR_pos : 0 < volRadius U := Real.rpow_pos_of_pos (div_pos hV_pos (unitBallVol_pos hd1)) _
    have hiso := hConv.isoperimetric (by omega) hU hconv
    have hS_ge : C / (d : ℝ) ≤ surfaceArea U / (vol U * Real.sqrt En) := by
      have h1 : (d : ℝ) / (volRadius U * Real.sqrt En) ≤ surfaceArea U / (vol U * Real.sqrt En) := by
        rw [← div_div, ← div_div]
        exact div_le_div_of_nonneg_right hiso (Real.sqrt_nonneg _)
      have h2 : C / (d : ℝ) ≤ (d : ℝ) / (volRadius U * Real.sqrt En) := by
        rw [div_le_div_iff₀ (by positivity) (mul_pos hR_pos (Real.sqrt_pos.mpr hEn_pos))]
        have := (le_div_iff₀ hC_pos).mp hR_le
        nlinarith
      exact le_trans h2 h1
    set r_sc : ℝ := Real.sqrt En
    have hr_pos : 0 < r_sc := Real.sqrt_pos.mpr hEn_pos
    set Us := dilateSet r_sc U
    have hUs_open : IsOpen Us := hU.1.preimage (continuous_const_smul r_sc⁻¹)
    have hUs_bdd : Bornology.IsBounded Us := by
      obtain ⟨R0, hR0⟩ := hU.2.1.subset_closedBall (0 : Euc d)
      refine (Metric.isBounded_closedBall (x := (0 : Euc d)) (r := r_sc * max R0 0)).subset fun x hx => ?_
      have hmem := hR0 hx
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
                 abs_of_pos (inv_pos.mpr hr_pos)] at hmem ⊢
      have : ‖x‖ ≤ r_sc * R0 := (inv_mul_le_iff₀ hr_pos).mp hmem
      nlinarith [le_max_left R0 0]
    have hUs_vol : vol Us = r_sc ^ d * vol U := vol_dilateSet hr_pos U
    have hUs_vpos : 0 < vol Us := by rw [hUs_vol]; exact mul_pos (pow_pos hr_pos d) hV_pos
    have hUs_bpo : IsBoundedPosOpen Us :=
      ⟨hUs_open, hUs_bdd, (ENNReal.toReal_pos_iff.mp hUs_vpos).1⟩
    have hUs_conv : Convex ℝ Us := by
      have himg : Us = (LinearMap.lsmul ℝ (Euc d) r_sc) '' U := by
        ext x; constructor
        · intro hx; exact ⟨r_sc⁻¹ • x, hx, smul_inv_smul₀ (ne_of_gt hr_pos) x⟩
        · rintro ⟨y, hy, rfl⟩; show r_sc⁻¹ • (r_sc • y) ∈ U; rwa [inv_smul_smul₀ (ne_of_gt hr_pos)]
      rw [himg]; exact hconv.linear_image _
    have hUs_S : surfaceArea Us / vol Us = surfaceArea U / (vol U * Real.sqrt En) := by
      rw [surfaceArea_dilateSet hd1 hU hr_pos, hUs_vol]
      have hpow : r_sc ^ d = r_sc ^ (d - 1) * r_sc := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      rw [hpow]
      change r_sc ^ (d - 1) * surfaceArea U / (r_sc ^ (d - 1) * r_sc * vol U) = surfaceArea U / (vol U * r_sc)
      field_simp [ne_of_gt hr_pos, ne_of_gt hV_pos]
    have h1 := hE1 d hd Us hUs_bpo hUs_conv (by rwa [hUs_S])
    have hcnt : dirichletCount Us 1 = dirichletCount U En := by
      rw [dirichletCount_dilateSet hr_pos U 1, mul_one, Real.sq_sqrt (le_of_lt hEn_pos)]
    have hr_pow : r_sc ^ d = En ^ ((d : ℝ) / 2) := by
      dsimp only [r_sc]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (En ^ _) d, ← Real.rpow_mul (le_of_lt hEn_pos)]
      congr 1; ring
    rw [hcnt, hUs_vol, hr_pow] at h1
    have hweyl := weyl_count_at_polyaWeylEnergy hd1 hV_pos hn
    have hlt_n : (dirichletCount U En : ℝ) < (n : ℝ) := by linarith
    exact (dirichletCount_lt_iff_lt_eig hBLY hd1 hU_fvo hn).mp (by exact_mod_cast hlt_n)

end PolyaHighDim
