-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import Mathlib.MeasureTheory.Measure.Tilted

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace PolyaHighDim

/-- Joint centered Gaussian projections of a bridge and its area. The variance
of the bridge projection alone is allowed to depend on the grid and coefficients. -/
def BridgeAreaGaussianLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : Ω → ℝ → ℝ) (Y : Ω → ℝ) : Prop :=
  ∀ (r : ℕ) (s : Fin r → ℝ), (∀ i, 0 ≤ s i ∧ s i ≤ 1) → ∀ c : Fin r → ℝ,
    ∃ v : ℝ, ∀ t : ℝ, ∃ σ : NNReal,
      (σ : ℝ) = v + 2 * t * (∑ i, c i * (s i * (1 - s i) / 2)) + t ^ 2 / 12 ∧
      HasLaw (fun w => (∑ i, c i * B w (s i)) + t * Y w) (gaussianReal 0 σ) P

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B : Ω → ℝ → ℝ} {Y : Ω → ℝ}

/-- Evaluate the joint exponential transform at a fixed bridge projection. -/
private theorem joint_exp (hlaw : BridgeAreaGaussianLaw P B Y)
    {r : ℕ} (s : Fin r → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (c : Fin r → ℝ) :
    ∃ v : ℝ, ∀ t : ℝ,
      (∫ w, Real.exp ((∑ i, c i * B w (s i)) + t * Y w) ∂P) =
        Real.exp ((v + 2 * t * (∑ i, c i * (s i * (1 - s i) / 2)) + t ^ 2 / 12) / 2) := by
  obtain ⟨v, hv⟩ := hlaw r s hs c
  refine ⟨v, fun t => ?_⟩
  obtain ⟨σ, hσ, h⟩ := hv t
  simpa [mgf, hσ] using mgf_gaussianReal h 1

/-- The empty grid isolates the area. Evaluating at zero also fixes the
otherwise unspecified variance of the empty projection. -/
private theorem area_exp [IsProbabilityMeasure P] (hlaw : BridgeAreaGaussianLaw P B Y)
    (a : ℝ) : (∫ w, Real.exp (a * Y w) ∂P) = Real.exp (a ^ 2 / 24) := by
  obtain ⟨v, hv⟩ := joint_exp hlaw (r := 0) 0 (fun i => Fin.elim0 i) 0
  have h0 : 1 = Real.exp (v / 2) := by simpa using hv 0
  have hv0 : v = 0 := by linarith [Real.exp_injective (h0.symm.trans Real.exp_zero.symm)]
  simpa [hv0, show a ^ 2 / 12 / 2 = a ^ 2 / 24 by ring] using hv a

/-- Tilting by the area adds the deterministic bridge-area covariance shift
to each coordinate. The term involving the original variance is unchanged. -/
private theorem projection_exp [IsProbabilityMeasure P] (hlaw : BridgeAreaGaussianLaw P B Y)
    (a : ℝ) {r : ℕ} (s : Fin r → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (c : Fin r → ℝ) :
    let I := ∫ w, Real.exp (∑ i, c i * (B w (s i) + a * (s i * (1 - s i) / 2))) ∂P
    0 < I ∧ I = ∫ w, Real.exp (∑ i, c i * B w (s i)) ∂P.tilted (fun w => a * Y w) := by
  obtain ⟨v, hv⟩ := joint_exp hlaw s hs c
  have h0 : (∫ w, Real.exp (∑ i, c i * B w (s i)) ∂P) = Real.exp (v / 2) := by
    simpa using hv 0
  have hshift :
      (∫ w, Real.exp (∑ i, c i * (B w (s i) + a * (s i * (1 - s i) / 2))) ∂P) =
        Real.exp (a * (∑ i, c i * (s i * (1 - s i) / 2))) * Real.exp (v / 2) := by
    rw [← h0, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only
    rw [← Real.exp_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact congrArg Real.exp (Finset.sum_congr rfl fun i _ => by ring)
  dsimp only
  rw [hshift, integral_exp_tilted, area_exp hlaw,
    show ((fun w => a * Y w) + fun w => ∑ i, c i * B w (s i)) =
      (fun w => (∑ i, c i * B w (s i)) + a * Y w) by funext w; exact add_comm _ _,
    hv a, ← Real.exp_sub, ← Real.exp_add]
  exact ⟨Real.exp_pos _, congrArg Real.exp (by ring)⟩

/-- Positive, equal real exponential transforms determine the law on a
finite grid. Positivity rules out the zero value of a nonintegrable integral. -/
private theorem map_eq_of_exp [IsProbabilityMeasure P] {Q : Measure Ω} [IsFiniteMeasure Q]
    {r : ℕ} {X Z : Ω → Fin r → ℝ} (hX : Measurable X) (hZ : Measurable Z)
    (h : ∀ c : Fin r → ℝ,
      let I := ∫ w, Real.exp (∑ i, c i * X w i) ∂P
      0 < I ∧ I = ∫ w, Real.exp (∑ i, c i * Z w i) ∂Q) :
    P.map X = Q.map Z := by
  apply Measure.ext_of_charFunDual
  funext L
  let l : Fin r → ℝ →L[ℝ] ℝ := fun i => L.comp (.single ℝ (fun _ : Fin r => ℝ) i)
  have hL (t : ℝ) (x : Fin r → ℝ) : t * L x = ∑ i, t * l i 1 * x i := by
    rw [← L.sum_comp_single, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change t * l i (x i) = t * l i 1 * x i
    have hi : l i (x i) = x i * l i 1 := by
      simpa using (l i).map_smul (x i) (1 : ℝ)
    rw [hi]
    ring
  have ht (t : ℝ) :
      0 < mgf (L ∘ X) P t ∧ mgf (L ∘ X) P t = mgf (L ∘ Z) Q t := by
    simp_rw [mgf, Function.comp_apply, hL]
    exact h (fun i => t * l i 1)
  have hall : integrableExpSet (L ∘ X) P = univ :=
    eq_univ_of_forall fun t => mgf_pos_iff.mp (ht t).1
  have heq := eqOn_complexMGF_of_mgf (funext fun t => (ht t).2)
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    Measure.map_map L.continuous.measurable hX, Measure.map_map L.continuous.measurable hZ]
  have he : P.map (L ∘ X) = Q.map (L ∘ Z) := by
    refine Measure.ext_of_complexMGF_eq (L.continuous.measurable.comp hX).aemeasurable
      (L.continuous.measurable.comp hZ).aemeasurable (funext fun z => heq ?_)
    simp [hall]
  rw [he]

/-- On every finite grid the area tilt has exactly the law of the original
bridge translated by the covariance with the area times the tilt parameter. -/
theorem BridgeAreaGaussianLaw.map_tilted [IsProbabilityMeasure P]
    (hlaw : BridgeAreaGaussianLaw P B Y) (hmeas : ∀ s, Measurable (fun w => B w s))
    (a : ℝ) {r : ℕ} (s : Fin r → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) :
    (P.tilted (fun w => a * Y w)).map (fun w i => B w (s i)) =
      P.map (fun w i => B w (s i) + a * (s i * (1 - s i) / 2)) := by
  symm
  exact map_eq_of_exp (Measurable.of_eval fun i => (hmeas (s i)).add measurable_const)
    (Measurable.of_eval fun i => hmeas (s i)) (projection_exp hlaw a s hs)

/-- Bounded test function for a finite vector of path evaluations. The
extra zero is the value at the left endpoint, including for an empty grid. -/
private def gridExp {r : ℕ} (x : Fin r → ℝ) : ℝ :=
  Real.exp (-(Finset.univ.fold max 0 x))

private theorem measurable_gridExp {r : ℕ} : Measurable (gridExp (r := r)) := by
  have hfold (S : Finset (Fin r)) : Measurable (fun x : Fin r → ℝ => S.fold max 0 x) := by
    induction S using Finset.induction_on with
    | empty => simp [measurable_const]
    | insert i S hi ih =>
      simp only [Finset.fold_insert hi]
      exact (measurable_pi_apply i).max ih
  exact Real.measurable_exp.comp (hfold Finset.univ).neg

private theorem gridExp_le_one {r : ℕ} (x : Fin r → ℝ) : ‖gridExp x‖ ≤ 1 := by
  unfold gridExp
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
  rw [Finset.le_fold_max]
  exact Or.inl le_rfl

/-- A grid consists of the first `n` points of one dense sequence in the
closed interval. A strict lower bound on the supremum is exceeded on an
open set, so it is exceeded on every sufficiently large grid. -/
private theorem gridExp_tendsto (d : ℕ → Icc (0 : ℝ) 1) (hd : DenseRange d)
    (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 1)) (hg0 : g 0 = 0) :
    Tendsto (fun n : ℕ => gridExp (fun i : Fin n => g (d i)))
      atTop (𝓝 (Real.exp (-(sSup (g '' Icc 0 1))))) := by
  apply Real.continuous_exp.continuousAt.tendsto.comp
  apply Tendsto.neg
  have hb := (isCompact_Icc.image_of_continuousOn hg).bddAbove
  have hz : (0 : ℝ) ∈ g '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, hg0⟩
  refine tendsto_order.2 ⟨fun b hb' => ?_, fun b hb' => ?_⟩
  · obtain ⟨_, ⟨t, ht, rfl⟩, hbt⟩ := exists_lt_of_lt_csSup ⟨0, hz⟩ hb'
    have hU : {x : Icc (0 : ℝ) 1 | b < g x} ∈ 𝓝 (⟨t, ht⟩ : Icc (0 : ℝ) 1) :=
      hg.domRestrict.continuousAt (Ioi_mem_nhds hbt)
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hd.inter_nhds_nonempty hU
    filter_upwards [eventually_gt_atTop j] with n hn
    rw [Finset.lt_fold_max]
    exact .inr ⟨⟨j, hn⟩, Finset.mem_univ _, hj⟩
  · filter_upwards with n
    refine lt_of_le_of_lt ?_ hb'
    rw [Finset.fold_max_le]
    exact ⟨le_csSup hb hz, fun i _ => le_csSup hb ⟨d i, (d i).property, rfl⟩⟩

theorem measurable_bridge_max {Ω : Type*} [MeasurableSpace Ω] (B : Ω → ℝ → ℝ)
    (hc : ∀ w, ContinuousOn (B w) (Icc 0 1)) (hz : ∀ w, B w 0 = 0)
    (hm : ∀ s, Measurable (fun w => B w s)) :
    Measurable (fun w => sSup ((B w) '' Icc 0 1)) := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Icc (0 : ℝ) 1)
  have he : Measurable (fun w => Real.exp (-(sSup ((B w) '' Icc 0 1)))) := by
    refine measurable_of_tendsto_metrizable (f := fun n w => gridExp (fun i : Fin n => B w (d i)))
      (fun n => measurable_gridExp.comp (Measurable.of_eval fun i : Fin n => hm (d i))) ?_
    exact tendsto_pi_nhds.mpr fun w => gridExp_tendsto d hd (B w) (hc w) (hz w)
  have h : Measurable (fun w => -Real.log (Real.exp (-(sSup ((B w) '' Icc 0 1))))) :=
    (Real.measurable_log.comp he).neg
  simpa only [Real.log_exp, neg_neg] using h

private theorem grid_integral_tendsto (Q : Measure Ω) [IsFiniteMeasure Q]
    (d : ℕ → Icc (0 : ℝ) 1) (hd : DenseRange d)
    (g : Ω → ℝ → ℝ) (hg : ∀ w, ContinuousOn (g w) (Icc 0 1))
    (hg0 : ∀ w, g w 0 = 0) (hm : ∀ s, Measurable (fun w => g w s)) :
    Tendsto (fun n : ℕ => ∫ w, gridExp (fun i : Fin n => g w (d i)) ∂Q)
      atTop (𝓝 (∫ w, Real.exp (-(sSup (g w '' Icc 0 1))) ∂Q)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_
    (integrable_const 1) (fun n => ae_of_all _ fun w => gridExp_le_one _)
    (ae_of_all _ fun w => gridExp_tendsto d hd (g w) (hg w) (hg0 w))
  intro n
  exact (measurable_gridExp.comp (Measurable.of_eval fun i : Fin n => hm (d i))).aestronglyMeasurable

/-- Apply the finite-dimensional change of measure to the maximum of the
scaled path on a grid. -/
private theorem grid_tilt [IsProbabilityMeasure P] (hlaw : BridgeAreaGaussianLaw P B Y)
    (hmeas : ∀ s, Measurable (fun w => B w s)) (a : ℝ)
    {r : ℕ} (s : Fin r → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) :
    (∫ w, gridExp (fun i => a * B w (s i) + a ^ 2 / 2 * s i * (1 - s i)) ∂P) =
      ∫ w, gridExp (fun i => a * B w (s i)) ∂P.tilted (fun w => a * Y w) := by
  let F (x : Fin r → ℝ) := gridExp (fun i => a * x i)
  have hF : Measurable F :=
    measurable_gridExp.comp (Measurable.of_eval fun i => measurable_const.mul (measurable_pi_apply i))
  have h := congrArg (fun μ => ∫ x, F x ∂μ) (hlaw.map_tilted hmeas a s hs).symm
  have hX : Measurable (fun w i => B w (s i) + a * (s i * (1 - s i) / 2)) :=
    Measurable.of_eval fun i => (hmeas (s i)).add measurable_const
  have hZ : Measurable (fun w i => B w (s i)) := Measurable.of_eval fun i => hmeas (s i)
  rw [integral_map hX.aemeasurable hF.aestronglyMeasurable,
    integral_map hZ.aemeasurable hF.aestronglyMeasurable] at h
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun w => ?_)) h
  exact congrArg gridExp (funext fun i => by dsimp only; ring)

/-- The density of the tilted measure is explicitly normalized by the area transform. -/
private theorem area_tilt_integral [IsProbabilityMeasure P] (hlaw : BridgeAreaGaussianLaw P B Y)
    (hY : Measurable Y) (M : Ω → ℝ) (a : ℝ) :
    (∫ w, Real.exp (-(a * M w)) ∂P.tilted (fun w => a * Y w)) =
      Real.exp (-(a ^ 2) / 24) * ∫ w, Real.exp (a * Y w - a * M w) ∂P := by
  unfold Measure.tilted
  simp_rw [area_exp hlaw, ← Real.exp_sub]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add, ← Real.exp_add]
  exact congrArg Real.exp (by ring)

/-- B6. The bridge tilt identity for continuous paths with the joint
Gaussian bridge-area law. The area enters only through this law. -/
theorem bridge_tilt_eq_of_gaussian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → ℝ → ℝ) (Y M : Ω → ℝ)
    (hcont : ∀ w, ContinuousOn (B w) (Icc 0 1)) (hzero : ∀ w, B w 0 = 0)
    (hmeas : ∀ s, Measurable (fun w => B w s)) (hY : Measurable Y)
    (hM : ∀ w, M w = sSup (B w '' Icc 0 1))
    (hlaw : BridgeAreaGaussianLaw P B Y) (a : ℝ) (ha : 0 < a) :
    (∫ w, Real.exp (-(sSup ((fun s => a * B w s + a ^ 2 / 2 * s * (1 - s)) ''
      Icc 0 1))) ∂P) =
      Real.exp (-(a ^ 2) / 24) * ∫ w, Real.exp (a * Y w - a * M w) ∂P := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Icc (0 : ℝ) 1)
  have hleft := grid_integral_tendsto P d hd
    (fun w s => a * B w s + a ^ 2 / 2 * s * (1 - s))
    (fun w => (continuousOn_const.mul (hcont w)).add
      ((continuousOn_const.mul continuousOn_id).mul (continuousOn_const.sub continuousOn_id)))
    (fun w => by simp [hzero w])
    (fun s => (measurable_const.mul (hmeas s)).add measurable_const)
  have hright := grid_integral_tendsto (P.tilted (fun w => a * Y w)) d hd
    (fun w s => a * B w s)
    (fun w => continuousOn_const.mul (hcont w)) (fun w => by simp [hzero w])
    (fun s => measurable_const.mul (hmeas s))
  have hlim := tendsto_nhds_unique hleft (hright.congr fun n =>
    (grid_tilt hlaw hmeas a (fun i : Fin n => (d i).val) (fun i => (d i).property)).symm)
  rw [hlim, ← area_tilt_integral hlaw hY M a]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only
  rw [hM w]
  have hsup := (OrderIso.mulLeft₀ a ha).map_csSup'
    ((nonempty_Icc.mpr zero_le_one).image (B w))
    (isCompact_Icc.image_of_continuousOn (hcont w)).bddAbove
  rw [image_image] at hsup
  exact congrArg (fun m => Real.exp (-m)) hsup.symm

end PolyaHighDim
