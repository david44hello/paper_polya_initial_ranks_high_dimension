-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeatDomain.Flat
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Algebra.Order.Ring.PosPart.Sq
import TauCeti.MeasureTheory.Integral.DominatedConvergence

@[expose] public noncomputable section

open Bornology Filter MeasureTheory Set TauCeti
open scoped Topology ENNReal

namespace HeatDomain

theorem hasDerivAt_posPart_sq (a : ℝ) :
    HasDerivAt (fun r : ℝ => (max r 0) ^ 2)
      (2 * max a 0) a := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO ?_
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound 1
    (Eventually.of_forall fun h => ?_)
  obtain ⟨hlo, hhi⟩ := TauCeti.max_add_sq_sub_bounds a h
  rw [smul_eq_mul, mul_comm h (2 * max a 0),
    Real.norm_of_nonneg hlo, one_mul, norm_pow,
    norm_norm, Real.norm_eq_abs, sq_abs]
  exact hhi

theorem hasDerivAt_posPart_sq_zero :
    HasDerivAt (fun r : ℝ => (max r 0) ^ 2) 0 0 := by
  simpa only [max_self, mul_zero] using hasDerivAt_posPart_sq 0

theorem hasDerivAt_posPart_sq_comp
    {f : ℝ → ℝ} {s df : ℝ} (hf : HasDerivAt f df s) :
    HasDerivAt (fun t => (max (f t) 0) ^ 2)
      (2 * max (f s) 0 * df) s :=
  (hasDerivAt_posPart_sq (f s)).comp s hf

theorem hasDerivAt_mul_posPart_sq
    {w f : ℝ → ℝ} {s dw df : ℝ}
    (hw : HasDerivAt w dw s) (hf : HasDerivAt f df s) :
    HasDerivAt (fun t => w t * (max (f t) 0) ^ 2)
      (dw * (max (f s) 0) ^ 2 +
        w s * (2 * max (f s) 0 * df)) s :=
  hw.mul (hasDerivAt_posPart_sq_comp hf)

variable {d : ℕ} {U : Set (Space d)} {s : ℝ}

theorem hasDerivAt_setIntegral_mul_posPart_sq
    {w dw u du : ℝ → Space d → ℝ}
    {I : Set ℝ} {A B : ℝ}
    (hU : MeasurableSet U)
    (hvol : volume U ≠ ⊤)
    (hI : I ∈ 𝓝 s)
    (hw : ∀ t ∈ I, ContinuousOn (w t) U)
    (hu : ∀ t ∈ I, ContinuousOn (u t) U)
    (hdw : ∀ t ∈ I, ∀ x ∈ U,
      HasDerivAt (fun r => w r x) (dw t x) t)
    (hdu : ∀ t ∈ I, ∀ x ∈ U,
      HasDerivAt (fun r => u r x) (du t x) t)
    (hwB : ∀ t ∈ I, ∀ x ∈ U,
      |w t x| ≤ A ∧ |dw t x| ≤ A)
    (huB : ∀ t ∈ I, ∀ x ∈ U,
      |u t x| ≤ B ∧ |du t x| ≤ B) :
    HasDerivAt
      (fun t => ∫ x in U, w t x * (max (u t x) 0) ^ 2)
      (∫ x in U, dw s x * (max (u s x) 0) ^ 2 +
        w s x * (2 * max (u s x) 0 * du s x)) s := by
  let F : ℝ → Space d → ℝ :=
    fun t x => w t x * (max (u t x) 0) ^ 2
  let D : ℝ → Space d → ℝ :=
    fun t x => dw t x * (max (u t x) 0) ^ 2 +
      w t x * (2 * max (u t x) 0 * du t x)

  have hsI : s ∈ I := mem_of_mem_nhds hI

  have hd (t : ℝ) (ht : t ∈ I) (x : Space d) (hx : x ∈ U) :
      HasDerivAt (fun r => F r x) (D t x) t :=
    hasDerivAt_mul_posPart_sq (hdw t ht x hx) (hdu t ht x hx)

  have hm : ∀ᶠ t in 𝓝 s,
      AEStronglyMeasurable (F t) (volume.restrict U) := by
    filter_upwards [hI] with t ht
    have hv : ContinuousOn (fun x => max (u t x) 0) U :=
      ContinuousOn.sup (hu t ht) continuousOn_const
    exact ((hw t ht).mul (hv.pow 2)).aestronglyMeasurable hU

  -- The derivative is an a.e. limit of measurable slopes.
  have hDm : AEStronglyMeasurable (D s) (volume.restrict U) := by
    refine TauCeti.aestronglyMeasurable_of_tendsto_ae_of_eventually
      (𝓝[≠] s)
      (f := fun t x => slope (fun r => F r x) s t) ?_ ?_
    · filter_upwards [hm.filter_mono nhdsWithin_le_nhds] with t ht
      simp only [slope_def_module]
      exact (ht.sub hm.self_of_nhds).const_smul (t - s)⁻¹
    · filter_upwards [ae_restrict_mem hU] with x hx
      exact (hd s hsI x hx).tendsto_slope

  -- Uniform bounds for both the integrand and its derivative.
  have hbd (t : ℝ) (ht : t ∈ I) (x : Space d) (hx : x ∈ U) :
      ‖F t x‖ ≤ A * B ^ 2 ∧
      ‖D t x‖ ≤ A * B ^ 2 + A * (2 * B * B) := by
    obtain ⟨ha, ha'⟩ := hwB t ht x hx
    obtain ⟨hb, hb'⟩ := huB t ht x hx
    have hA : 0 ≤ A := (abs_nonneg _).trans ha
    have hB : 0 ≤ B := (abs_nonneg _).trans hb
    have hv : |max (u t x) 0| ≤ B := by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans hb) hB
    have hv2 := pow_le_pow_left₀ (abs_nonneg _) hv 2
    have hvd : 2 * |max (u t x) 0| * |du t x| ≤ 2 * B * B :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left hv (by norm_num))
        hb' (abs_nonneg _) (by positivity)
    constructor
    · simp only [F, Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul ha hv2 (sq_nonneg _) hA
    · simp only [D, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul, abs_pow,
        abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      exact add_le_add
        (mul_le_mul ha' hv2 (sq_nonneg _) hA)
        (mul_le_mul ha hvd (by positivity) hA)

  have hi : Integrable (F s) (volume.restrict U) := by
    refine (integrableOn_const (C := A * B ^ 2) hvol).mono'
      hm.self_of_nhds ?_
    filter_upwards [ae_restrict_mem hU] with x hx
    exact (hbd s hsI x hx).1

  have hdom : Integrable
      (fun _ : Space d => A * B ^ 2 + A * (2 * B * B))
      (volume.restrict U) :=
    integrableOn_const (C := A * B ^ 2 + A * (2 * B * B)) hvol

  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) hI hm hi hDm ?_ hdom ?_).2
  · filter_upwards [ae_restrict_mem hU] with x hx t ht
    exact (hbd t ht x hx).2
  · filter_upwards [ae_restrict_mem hU] with x hx t ht
    exact hd t ht x hx

def heatKernelDt (t : ℝ) (z : Space d) : ℝ :=
  (‖z‖ ^ 2 / (4 * t ^ 2) - (d : ℝ) / (2 * t)) *
    heatKernel t z

theorem hasDerivAt_heatKernel_explicit
    (hs : 0 < s) (z : Space d) :
    HasDerivAt (fun t => heatKernel t z) (heatKernelDt s z) s := by
  simpa only [heatKernelDt, laplacian_heatKernel,
    Space, finrank_euclideanSpace_fin] using
      hasDerivAt_heatKernel hs z

theorem heatKernel_local_bounds
    (hb : IsBounded U) (hs : 0 < s) (p : Space d) :
    ∃ A : ℝ, ∀ t ∈ Icc (s / 2) (s + 1), ∀ x ∈ U,
      |heatKernel t (x - p)| ≤ A ∧
      |heatKernelDt t (x - p)| ≤ A := by
  let G : ℝ × Space d → ℝ × ℝ :=
    fun q => (heatKernel q.1 (q.2 - p),
      heatKernelDt q.1 (q.2 - p))

  have hK : IsCompact (Icc (s / 2) (s + 1) ×ˢ closure U) :=
    isCompact_Icc.prod hb.isCompact_closure

  have hc : ContinuousOn G (Icc (s / 2) (s + 1) ×ˢ closure U) := by
    rintro ⟨t, x⟩ htx
    have ht : 0 < t := lt_of_lt_of_le (half_pos hs) htx.1.1

    let f : ℝ × Space d → ℝ × Space d :=
      fun q => (q.1, q.2 - p)
    have hf : Continuous f :=
      continuous_fst.prodMk (continuous_snd.sub continuous_const)

    have hw : ContinuousAt
        (fun q : ℝ × Space d => heatKernel q.1 (q.2 - p)) (t, x) :=
      (differentiableAt_heatKernel_uncurry
        (p := f (t, x)) ht).continuousAt.comp
          (f := f) (x := (t, x)) hf.continuousAt

    have hcoeff : ContinuousAt
        (fun q : ℝ × Space d =>
          ‖q.2 - p‖ ^ 2 / (4 * q.1 ^ 2) -
            (d : ℝ) / (2 * q.1)) (t, x) := by
      fun_prop (disch := norm_num [ht.ne'])

    exact (hw.prodMk (hcoeff.mul hw)).continuousWithinAt

  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨A, ?_⟩
  intro t ht x hx
  simpa only [G, Prod.norm_mk, Real.norm_eq_abs, max_le_iff] using
    hA (t, x) ⟨ht, subset_closure hx⟩

theorem hasDerivAt_gaussian_posPart_mass
    {u du : ℝ → Space d → ℝ}
    {I : Set ℝ} {B : ℝ}
    (ho : IsOpen U) (hb : IsBounded U)
    (hs : 0 < s) (p : Space d)
    (hI : I ∈ 𝓝 s)
    (hu : ∀ t ∈ I, ContinuousOn (u t) U)
    (hdu : ∀ t ∈ I, ∀ x ∈ U,
      HasDerivAt (fun r => u r x) (du t x) t)
    (huB : ∀ t ∈ I, ∀ x ∈ U,
      |u t x| ≤ B ∧ |du t x| ≤ B) :
    HasDerivAt
      (fun t => ∫ x in U,
        heatKernel t (x - p) * (max (u t x) 0) ^ 2)
      (∫ x in U,
        heatKernelDt s (x - p) * (max (u s x) 0) ^ 2 +
        heatKernel s (x - p) *
          (2 * max (u s x) 0 * du s x)) s := by
  obtain ⟨A, hA⟩ := heatKernel_local_bounds hb hs p

  have hJ : I ∩ Icc (s / 2) (s + 1) ∈ 𝓝 s :=
    inter_mem hI (Icc_mem_nhds (half_lt_self hs) (lt_add_one s))

  refine hasDerivAt_setIntegral_mul_posPart_sq
    (w := fun t x => heatKernel t (x - p))
    (dw := fun t x => heatKernelDt t (x - p))
    (u := u) (du := du) (A := A) (B := B)
    ho.measurableSet hb.measure_lt_top.ne hJ
    ?_
    (fun t ht => hu t ht.1)
    ?_
    (fun t ht => hdu t ht.1)
    (fun t ht => hA t ht.2)
    (fun t ht => huB t ht.1)
  · intro t _
    have hc : Continuous (fun x : Space d => heatKernel t (x - p)) :=
      (contDiff_heatKernel (E := Space d) (k := 0) t).continuous.comp
        (continuous_id.sub continuous_const)
    exact hc.continuousOn
  · intro t ht x _
    have htpos : 0 < t := lt_of_lt_of_le (half_pos hs) ht.2.1
    exact hasDerivAt_heatKernel_explicit htpos (x - p)

end HeatDomain
