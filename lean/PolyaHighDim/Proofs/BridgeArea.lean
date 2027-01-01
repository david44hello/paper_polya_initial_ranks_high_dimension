-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Measure.LevyConvergence

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace PolyaHighDim

namespace BridgeArea

/- Approximate the time variable itself. The same finite set of nodes and weights
then works for every sample path and for both arguments of the covariance. -/

private def node (n : ℕ) : SimpleFunc ℝ ℝ :=
  SimpleFunc.approxOn id measurable_id (Icc 0 1) 0 ⟨le_rfl, zero_le_one⟩ n

private lemma node_mem (n : ℕ) (x : ℝ) : node n x ∈ Icc (0 : ℝ) 1 :=
  SimpleFunc.approxOn_mem measurable_id (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩) n x

private lemma node_tendsto {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => node n x) atTop (𝓝 x) :=
  SimpleFunc.tendsto_approxOn measurable_id (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    (x := x) (subset_closure hx)

private def avg (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in Icc (0 : ℝ) 1, f (node n x)

private lemma avg_grid (n : ℕ) :
    ∃ (m : ℕ) (u d : Fin m → ℝ), (∀ i, u i ∈ Icc (0 : ℝ) 1) ∧
      ∀ f : ℝ → ℝ, avg n f = ∑ i, d i * f (u i) := by
  classical
  let q := node n
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  let w (x : ℝ) := μ.real (q ⁻¹' {x})
  let e := q.range.equivFin.symm
  refine ⟨q.range.card, fun i => e i, fun i => w (e i), ?_, ?_⟩
  · intro i
    obtain ⟨x, hx⟩ := SimpleFunc.mem_range.mp (e i).property
    change (e i : ℝ) ∈ Icc (0 : ℝ) 1
    rw [← hx]
    exact node_mem n x
  intro f
  let F (y : ℝ) := (q ⁻¹' {y}).indicator (fun _ => f y)
  have hF (x : ℝ) : f (q x) = ∑ y ∈ q.range, F y x := by
    rw [Finset.sum_eq_single_of_mem (q x) (q.mem_range_self x)]
    · simp [F]
    · intro y _ hy
      exact indicator_of_notMem (by simpa using hy.symm) _
  calc
    avg n f = ∫ x, ∑ y ∈ q.range, F y x ∂μ := integral_congr_ae (.of_forall hF)
    _ = ∑ y ∈ q.range, w y * f y := by
      rw [integral_finsetSum _ (fun y _ =>
        (integrable_const (f y)).indicator (q.measurableSet_fiber y))]
      exact Finset.sum_congr rfl fun y _ => by
        simp only [integral_indicator (q.measurableSet_fiber y), setIntegral_const,
          smul_eq_mul, w]
    _ = ∑ i, w (e i) * f (e i) := by
      rw [← Finset.sum_attach]
      exact (e.sum_comp fun y => w y * f y).symm

private lemma avg_tendsto_of_bound (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (C : ℝ)
    (hb : ∀ n x, x ∈ Icc (0 : ℝ) 1 → ‖f n x‖ ≤ C)
    (hl : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n => f n (node n x)) atTop (𝓝 (g x))) :
    Tendsto (fun n => avg n (f n)) atTop (𝓝 (∫ x in Icc (0 : ℝ) 1, g x)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => ((node n).map (f n)).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · exact fun n => .of_forall fun x => hb n _ (node_mem n x)
  · exact (ae_restrict_mem measurableSet_Icc).mono hl

private lemma avg_tendsto {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    Tendsto (fun n => avg n f) atTop (𝓝 (∫ x in Icc (0 : ℝ) 1, f x)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine avg_tendsto_of_bound (fun _ => f) f C (fun _ => hC) fun x hx => ?_
  exact (hf x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨node_tendsto hx, .of_forall fun n => node_mem n x⟩)

/- The bridge covariance integrated in one and then both variables. -/

private def K (x y : ℝ) := min x y - x * y

private lemma K_symm (x y : ℝ) : K x y = K y x := by
  rw [K, K, min_comm, mul_comm]

private lemma K_continuous (x : ℝ) : Continuous (K x) := by
  unfold K
  fun_prop

private lemma integral_K {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ x in Icc (0 : ℝ) 1, K s x) = s * (1 - s) / 2 := by
  have hm : Continuous (fun x : ℝ => min s x) := continuous_const.min continuous_id
  have h₁ : (∫ x in (0 : ℝ)..s, min s x) = ∫ x in (0 : ℝ)..s, x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.1]
    exact fun _ hx => min_eq_right hx.2
  have h₂ : (∫ x in s..(1 : ℝ), min s x) = ∫ _x in s..(1 : ℝ), s := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.2]
    exact fun _ hx => min_eq_left hx.1
  unfold K
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub (g := fun x => s * x) (hm.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => s * x) by fun_prop).intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hm.intervalIntegrable 0 s)
      (hm.intervalIntegrable s 1), h₁, h₂, integral_id, intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_const_mul, integral_id]
  ring

private lemma integral_area_cov :
    (∫ s in Icc (0 : ℝ) 1, s * (1 - s) / 2) = 1 / 12 := by
  have he : (fun s : ℝ => s * (1 - s) / 2) = fun s => (s - s ^ 2) / 2 := by
    ext s
    ring
  rw [he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_div, intervalIntegral.integral_sub (f := fun x => x)
      (g := fun x => x ^ 2) (continuous_id.intervalIntegrable _ _)
      ((continuous_id.pow 2).intervalIntegrable _ _),
    integral_id, integral_pow]
  norm_num

private lemma avg_K_tendsto {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => avg n (K s)) atTop (𝓝 (s * (1 - s) / 2)) := by
  rw [← integral_K hs]
  exact avg_tendsto (K_continuous s).continuousOn

private lemma avg_avg_K_tendsto :
    Tendsto (fun n => avg n (fun s => avg n (K s))) atTop (𝓝 (1 / 12)) := by
  have hb (s x : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) : ‖K s x‖ ≤ 1 := by
    rw [K, Real.norm_eq_abs, abs_le]
    have hm : s * x ≤ 1 := (mul_le_of_le_one_left hx.1 hs.2).trans hx.2
    constructor
    · linarith [le_min hs.1 hx.1]
    · linarith [min_le_left s x, hs.2, mul_nonneg hs.1 hx.1]
  rw [← integral_area_cov]
  refine avg_tendsto_of_bound (fun n s => avg n (K s)) _ 1 ?_ ?_
  · intro n s hs
    unfold avg
    apply (norm_integral_le_of_norm_le_const (C := 1)
      (.of_forall fun x => hb s _ hs (node_mem n x))).trans
    simp [measureReal_def, Real.volume_Icc]
  · intro s hs
    rw [← integral_K hs]
    refine avg_tendsto_of_bound (fun n => K (node n s)) (K s) 1
      (fun n x hx => hb _ _ (node_mem n s) hx) fun x hx => ?_
    exact ((node_tendsto hs).min (node_tendsto hx)).sub
      ((node_tendsto hs).mul (node_tendsto hx))

/- Block expansion for the original projection and the appended time samples. -/

private def varGrid {r : ℕ} (s c : Fin r → ℝ) : ℝ :=
  ∑ i, ∑ j, c i * c j * K (s i) (s j)

private lemma varGrid_append {r m : ℕ} (s c : Fin r → ℝ) (u d : Fin m → ℝ) (t : ℝ) :
    varGrid (Fin.append s u) (Fin.append c (fun j => t * d j)) =
      varGrid s c + 2 * t * (∑ i, c i * ∑ j, d j * K (s i) (u j)) +
        t ^ 2 * (∑ i, d i * ∑ j, d j * K (u i) (u j)) := by
  have hcross :
      (∑ i, ∑ j, c i * (t * d j) * K (s i) (u j)) =
        t * ∑ i, c i * ∑ j, d j * K (s i) (u j) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsymm :
      (∑ j, ∑ i, t * d j * c i * K (u j) (s i)) =
        ∑ i, ∑ j, c i * (t * d j) * K (s i) (u j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [K_symm, mul_comm (t * d j)]
  have harea :
      (∑ i, ∑ j, t * d i * (t * d j) * K (u i) (u j)) =
        t ^ 2 * (∑ i, d i * ∑ j, d j * K (u i) (u j)) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [varGrid, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Finset.sum_add_distrib]
  rw [hsymm, hcross, harea]
  ring

private def varApprox {r : ℕ} (s c : Fin r → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  varGrid s c + 2 * t * (∑ i, c i * avg n (K (s i))) +
    t ^ 2 * avg n (fun x => avg n (K x))

private lemma varApprox_tendsto {r : ℕ} (s c : Fin r → ℝ) (t : ℝ)
    (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1) :
    Tendsto (varApprox s c t) atTop
      (𝓝 (varGrid s c + 2 * t * (∑ i, c i * (s i * (1 - s i) / 2)) + t ^ 2 / 12)) := by
  have hc : Tendsto (fun n => ∑ i, c i * avg n (K (s i))) atTop
      (𝓝 (∑ i, c i * (s i * (1 - s i) / 2))) :=
    tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (avg_K_tendsto (hs i))
  rw [show t ^ 2 / 12 = t ^ 2 * (1 / 12) by ring]
  exact (tendsto_const_nhds.add (tendsto_const_nhds.mul hc)).add
    (tendsto_const_nhds.mul avg_avg_K_tendsto)

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma approx_law (P : Measure Ω) (B : Ω → ℝ → ℝ)
    (hlaw : ∀ (r : ℕ) (s : Fin r → ℝ), (∀ i, s i ∈ Icc (0 : ℝ) 1) → ∀ c : Fin r → ℝ,
      ∃ σ : NNReal, (σ : ℝ) = varGrid s c ∧
        HasLaw (fun w => ∑ i, c i * B w (s i)) (gaussianReal 0 σ) P)
    {r : ℕ} (s c : Fin r → ℝ) (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1) (t : ℝ) (n : ℕ) :
    ∃ σ : NNReal, (σ : ℝ) = varApprox s c t n ∧
      HasLaw (fun w => (∑ i, c i * B w (s i)) + t * avg n (B w)) (gaussianReal 0 σ) P := by
  obtain ⟨m, u, d, hu, hd⟩ := avg_grid n
  have hsu : ∀ i, Fin.append s u i ∈ Icc (0 : ℝ) 1 := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      exact hs j
    · intro j
      rw [Fin.append_right]
      exact hu j
  obtain ⟨σ, hσ, h⟩ := hlaw (r + m) (Fin.append s u) hsu (Fin.append c (fun j => t * d j))
  refine ⟨σ, ?_, h.congr (.of_forall fun w => ?_)⟩
  · rw [hσ, varGrid_append]
    simp only [varApprox, hd]
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, hd, Finset.mul_sum, mul_assoc]

private lemma gaussian_limit (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) (hZ : Measurable Z)
    (hlim : ∀ w, Tendsto (fun n => X n w) atTop (𝓝 (Z w)))
    (v : ℕ → ℝ) (a : ℝ) (hv : Tendsto v atTop (𝓝 a))
    (hlaw : ∀ n, ∃ σ : NNReal, (σ : ℝ) = v n ∧ HasLaw (X n) (gaussianReal 0 σ) P) :
    ∃ σ : NNReal, (σ : ℝ) = a ∧ HasLaw Z (gaussianReal 0 σ) P := by
  choose σ hσ h using hlaw
  have hv' : Tendsto (fun n => (σ n : ℝ)) atTop (𝓝 a) := by simpa only [hσ] using hv
  have ha : 0 ≤ a := le_of_tendsto_of_tendsto tendsto_const_nhds hv'
    (.of_forall fun n => (σ n).coe_nonneg)
  let τ : NNReal := ⟨a, ha⟩
  refine ⟨τ, rfl, hZ.aemeasurable, ?_⟩
  apply Measure.ext_of_charFun
  have hd := tendstoInDistribution_of_ae_tendsto (fun n => (h n).aemeasurable)
    hZ.aemeasurable (.of_forall hlim)
  funext z
  apply tendsto_nhds_unique (hd.tendsto_charFun z)
  simp only [fun n => (h n).map_eq, charFun_gaussianReal]
  exact (tendsto_const_nhds.sub ((hv'.ofReal.mul tendsto_const_nhds).div_const _)).cexp

end BridgeArea

open BridgeArea in
theorem measurable_bridge_area {Ω : Type*} [MeasurableSpace Ω] (B : Ω → ℝ → ℝ)
    (hcont : ∀ w, ContinuousOn (B w) (Icc 0 1))
    (hmeas : ∀ s, Measurable (fun w => B w s)) :
    Measurable (fun w => ∫ s in Icc (0:ℝ) 1, B w s) := by
  refine measurable_of_tendsto_metrizable (f := fun n w => avg n (B w)) ?_
    (tendsto_pi_nhds.mpr (fun w => avg_tendsto (hcont w)))
  intro n
  obtain ⟨m, u, d, _, hd⟩ := avg_grid n
  simp only [hd]
  fun_prop

open BridgeArea in
/-- Every linear combination of finitely many bridge values and the area is
centered Gaussian, with the area covariance and variance evaluated explicitly. -/
theorem bridge_area_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → ℝ → ℝ) (Y : Ω → ℝ)
    (hcont : ∀ w, ContinuousOn (B w) (Icc 0 1))
    (hmeas : ∀ s, Measurable (fun w => B w s))
    (hY : ∀ w, Y w = ∫ s in Icc (0 : ℝ) 1, B w s)
    (hlaw : ∀ (r : ℕ) (s : Fin r → ℝ), (∀ i, 0 ≤ s i ∧ s i ≤ 1) → ∀ c : Fin r → ℝ,
      ∃ σ : NNReal, (σ : ℝ) = (∑ i, ∑ j, c i * c j * (min (s i) (s j) - s i * s j)) ∧
        HasLaw (fun w => ∑ i, c i * B w (s i)) (gaussianReal 0 σ) P) :
    ∀ (r : ℕ) (s : Fin r → ℝ), (∀ i, 0 ≤ s i ∧ s i ≤ 1) → ∀ c : Fin r → ℝ,
      ∃ v : ℝ, ∀ t : ℝ, ∃ σ : NNReal,
        (σ : ℝ) = v + 2 * t * (∑ i, c i * (s i * (1 - s i) / 2)) + t ^ 2 / 12 ∧
        HasLaw (fun w => (∑ i, c i * B w (s i)) + t * Y w) (gaussianReal 0 σ) P := by
  have hlim (w : Ω) : Tendsto (fun n => avg n (B w)) atTop (𝓝 (Y w)) := by
    rw [hY w]
    exact avg_tendsto (hcont w)
  have hYm : Measurable Y := by
    rw [funext hY]
    exact measurable_bridge_area B hcont hmeas
  intro r s hs c
  refine ⟨varGrid s c, fun t => ?_⟩
  refine gaussian_limit P (fun n w => (∑ i, c i * B w (s i)) + t * avg n (B w))
    _ ?_ ?_ _ _ (varApprox_tendsto s c t hs) (approx_law P B hlaw s c hs t)
  · fun_prop
  · exact fun w => tendsto_const_nhds.add (tendsto_const_nhds.mul (hlim w))

end PolyaHighDim
