-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# The spherical limit of the Gaussian mass and energy

Use initial segments of one infinite Gaussian sequence to couple all the
spheres. The strong law controls the radial normalization. The tangential
energy is a difference of two compactly supported tests after projection.
-/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff Matrix Topology

namespace PolyaHighDim

namespace SphereLimit

variable {n N : ℕ}

/-! ### Orthogonal invariance and the law of a Gaussian direction -/

private lemma act_mul (A B : OrthGroup N) (x : Euc N) :
    actOrth (A * B) x = actOrth A (actOrth B x) := by
  ext i
  simp [actOrth, Matrix.mulVec_mulVec]

private lemma act_norm (A : OrthGroup N) (x : Euc N) : ‖actOrth A x‖ = ‖x‖ := by
  have hA := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp A.2
  have h : (A.1.mulVec x.ofLp) ⬝ᵥ (A.1.mulVec x.ofLp) = x.ofLp ⬝ᵥ x.ofLp := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hA,
      Matrix.one_mulVec]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simpa [dotProduct, actOrth, sq] using h

private def rotation (A : OrthGroup N) : Euc N ≃ₗᵢ[ℝ] Euc N where
  toFun := actOrth A
  invFun := actOrth A⁻¹
  map_add' x y := by ext i; simp [actOrth, Matrix.mulVec_add]
  map_smul' c x := by ext i; simp [actOrth, Matrix.mulVec_smul]
  left_inv x := by rw [← act_mul, inv_mul_cancel]; ext i; simp [actOrth]
  right_inv x := by rw [← act_mul, mul_inv_cancel]; ext i; simp [actOrth]
  norm_map' := act_norm A

private lemma act_transitive {u v : Euc N} (h : ‖u‖ = ‖v‖) :
    ∃ A : OrthGroup N, actOrth A u = v := by
  let R := Submodule.reflection (ℝ ∙ (u - v))ᗮ
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  refine ⟨⟨_, R.toMatrix_mem_unitaryGroup b b⟩, ?_⟩
  have hu : R u = v := Submodule.reflection_sub h
  rw [← hu]
  exact congrArg (WithLp.toLp 2)
    (LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis R.toLinearEquiv.toLinearMap u)

private lemma haar_right (N : ℕ) : (haarProbOd N).IsMulRightInvariant := by
  have : IsProbabilityMeasure (haarProbOd N) := haarProbOd_isProb N
  have : (haarProbOd N).IsHaarMeasure := by
    apply Measure.IsHaarMeasure.smul
    · exact ENNReal.inv_ne_zero.mpr isCompact_univ.measure_lt_top.ne
    · exact ENNReal.inv_ne_top.mpr
        (isOpen_univ.measure_ne_zero Measure.haar ⟨1, Set.mem_univ _⟩)
  constructor
  intro A
  have : IsProbabilityMeasure ((haarProbOd N).map (· * A)) :=
    ⟨by rw [Measure.map_apply (measurable_mul_const A) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

private lemma sphereAvg_at (hN : 1 ≤ N) (F : Euc N → ℝ) {v : Euc N} (hv : ‖v‖ = 1) :
    (∫ A, F (actOrth A v) ∂haarProbOd N) = sphereAvg hN F := by
  let e : Euc N := EuclideanSpace.single ⟨0, hN⟩ 1
  obtain ⟨B, hB⟩ := act_transitive (u := e) (v := v) (by simp [e, hv])
  have := haar_right N
  rw [← hB]
  simp_rw [← act_mul]
  exact integral_mul_right_eq_self (fun A => F (actOrth A e)) B

private def direction (x : Euc N) : Euc N := ‖x‖⁻¹ • x

private lemma measurable_direction : Measurable (direction (N := N)) := by
  unfold direction
  fun_prop

private lemma act_continuous :
    Continuous (fun p : OrthGroup N × Euc N => actOrth p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin N => ℝ)).comp ?_
  apply continuous_pi
  intro i
  change Continuous (fun p : OrthGroup N × Euc N => ∑ j, p.1.1 i j * p.2 j)
  apply continuous_finsetSum
  intro j _
  have h : Continuous (fun A : OrthGroup N => A.1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtypeVal)
  exact (h.comp continuous_fst).mul ((PiLp.continuous_apply 2 _ j).comp continuous_snd)

private lemma gaussian_ne_zero (hN : 1 ≤ N) :
    ∀ᵐ x ∂stdGaussian (Euc N), x ≠ 0 := by
  rw [← map_pi_eq_stdGaussian]
  refine (ae_map_iff (p := fun x : Euc N => x ≠ 0) ?_ (measurableSet_singleton _).compl).mpr ?_
  · exact (PiLp.volume_preserving_toLp _).measurable.aemeasurable
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h : ∀ᵐ t ∂gaussianReal 0 1, t ≠ 0 := by
    simp [ae_iff]
  let i : Fin N := ⟨0, hN⟩
  filter_upwards [(measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) i
    ).quasiMeasurePreserving.ae h] with x hx
  exact fun he => hx (congrArg (fun y : Euc N => y i) he)

/-- Average the same bounded random variable first over rotations and then over
the standard Gaussian. The exceptional zero vector has probability zero. -/
private lemma sphereAvg_direction (hN : 1 ≤ N) {F : Euc N → ℝ} (hF : Continuous F)
    {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) :
    sphereAvg hN F = ∫ x, F (direction x) ∂stdGaussian (Euc N) := by
  have := haarProbOd_isProb N
  have hi : Integrable (Function.uncurry (fun x A => F (actOrth A (direction x))))
      ((stdGaussian (Euc N)).prod (haarProbOd N)) := by
    refine (integrable_const C).mono' ?_ (ae_of_all _ fun _ => hC _)
    exact (hF.measurable.comp (act_continuous.measurable.comp
      (measurable_snd.prodMk (measurable_direction.comp measurable_fst)))).aestronglyMeasurable
  calc
    _ = ∫ x, ∫ A, F (actOrth A (direction x)) ∂haarProbOd N ∂stdGaussian (Euc N) := by
      have he : sphereAvg hN F = ∫ _ : Euc N, sphereAvg hN F ∂stdGaussian (Euc N) := by simp
      rw [he]
      apply integral_congr_ae
      filter_upwards [gaussian_ne_zero hN] with x hx
      exact (sphereAvg_at hN F (v := direction x) (by
        simp [direction, norm_smul, norm_ne_zero_iff.mpr hx])).symm
    _ = ∫ A, ∫ x, F (actOrth A (direction x)) ∂stdGaussian (Euc N) ∂haarProbOd N :=
      integral_integral_swap hi
    _ = _ := by
      have h (A : OrthGroup N) :
          (∫ x, F (actOrth A (direction x)) ∂stdGaussian (Euc N)) =
            ∫ x, F (direction x) ∂stdGaussian (Euc N) := by
        have he (x : Euc N) : actOrth A (direction x) = direction (rotation A x) := by
          change rotation A (‖x‖⁻¹ • x) = ‖rotation A x‖⁻¹ • rotation A x
          rw [map_smul, LinearIsometryEquiv.norm_map]
        simp_rw [he]
        exact (MeasurePreserving.mk (rotation A).continuous.measurable
          (stdGaussian_map (rotation A))).integral_comp
            (rotation A).toHomeomorph.measurableEmbedding (fun x => F (direction x))
      simp_rw [h]
      simp

/-! ### Matching the normalization of `gaussDensity` -/

private lemma product_density (n : ℕ) :
    Measure.pi (fun _ : Fin n => gaussianReal 0 1) =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  refine Measure.pi_eq fun s hs => ?_
  have hint : Integrable (fun x : Fin n → ℝ => ∏ i, gaussianPDFReal 0 1 (x i)) :=
    Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
      (f := fun _ => gaussianPDFReal 0 1) fun _ => integrable_gaussianPDFReal _ _
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hint.restrict
      (ae_of_all _ fun _ => Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)]
  rw [show (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ => volume) from rfl,
    Measure.restrict_pi_pi, integral_fintype_prod_eq_prod (fun _ => gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ =>
      integral_nonneg (gaussianPDFReal_nonneg _ _))]
  exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral 0 one_ne_zero (s i)).symm

private lemma density_eq (x : Fin n → ℝ) :
    (∏ i, gaussianPDFReal 0 1 (x i)) = gaussDensity (WithLp.toLp 2 x) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
    ← Finset.sum_div, Finset.sum_neg_distrib, gaussDensity, EuclideanSpace.real_norm_sq_eq]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity),
    ← Real.rpow_mul_natCast (by positivity)]
  congr 2
  ring

private lemma integral_density {F : Euc n → ℝ} (hF : Continuous F) :
    (∫ x, F x ∂stdGaussian (Euc n)) = ∫ x, F x * gaussDensity x := by
  have hvol := PiLp.volume_preserving_toLp (Fin n)
  have hmeas : Measurable (fun x : Fin n → ℝ =>
      ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) :=
    (Finset.measurable_prod _ fun i _ =>
      (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply i)).ennreal_ofReal
  rw [← map_pi_eq_stdGaussian, integral_map hvol.measurable.aemeasurable
      hF.aestronglyMeasurable, product_density,
    integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← hvol.integral_comp (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
      (fun x => F x * gaussDensity x)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (x i)),
      density_eq, smul_eq_mul, mul_comm])

/-! ### Coupling all the projected spheres -/

private abbrev sequenceLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

private def block (N : ℕ) (z : ℕ → ℝ) : Euc N :=
  WithLp.toLp 2 (fun i : Fin N => z i.val)

private lemma block_law (N : ℕ) :
    MeasurePreserving (block N) sequenceLaw (stdGaussian (Euc N)) := by
  have hm : Measurable (fun z : ℕ → ℝ => fun i : Fin N => z i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  have ht := (PiLp.volume_preserving_toLp (Fin N)).measurable
  refine ⟨ht.comp hm, ?_⟩
  change sequenceLaw.map (WithLp.toLp 2 ∘ (fun z : ℕ → ℝ => fun i : Fin N => z i.val)) = _
  rw [← Measure.map_map ht hm, sequenceLaw,
    Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi,
    map_pi_eq_stdGaussian]

private lemma integral_block (N : ℕ) {F : Euc N → ℝ} (hF : Measurable F) :
    (∫ z, F (block N z) ∂sequenceLaw) = ∫ x, F x ∂stdGaussian (Euc N) := by
  rw [← (block_law N).map_eq, integral_map (block_law N).measurable.aemeasurable
    hF.aestronglyMeasurable]

private lemma radius_limit :
    ∀ᵐ z ∂sequenceLaw, Tendsto (fun N : ℕ => Real.sqrt N / ‖block N z‖) atTop (𝓝 1) := by
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i z => z i ^ 2
  have he (i : ℕ) : MeasurePreserving (Function.eval i) sequenceLaw (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi _ _
  have hs : Integrable (X 0) sequenceLaw :=
    ((memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving (he 0)).integrable_sq
  have hi : iIndepFun X sequenceLaw :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) => x ^ 2) (by fun_prop)
  have hd (i : ℕ) : IdentDistrib (X i) (X 0) sequenceLaw sequenceLaw := by
    have h : IdentDistrib (Function.eval i) (Function.eval 0) sequenceLaw sequenceLaw :=
      ⟨(he i).measurable.aemeasurable, (he 0).measurable.aemeasurable,
        (he i).map_eq.trans (he 0).map_eq.symm⟩
    exact h.comp (u := fun x : ℝ => x ^ 2) (by fun_prop)
  have hm : (∫ z, X 0 z ∂sequenceLaw) = 1 := by
    calc
      _ = ∫ t, t ^ 2 ∂gaussianReal 0 1 := by
        rw [← (he 0).map_eq, integral_map (he 0).measurable.aemeasurable (by fun_prop)]
      _ = 1 := by
        rw [← variance_of_integral_eq_zero (X := fun t : ℝ => t) measurable_id.aemeasurable
          (integral_id_gaussianReal (μ := 0) (v := 1)), variance_fun_id_gaussianReal]
        simp
  have h := strong_law_ae_real X hs (fun _ _ hij => hi.indepFun hij) hd
  rw [hm] at h
  filter_upwards [h] with z hz
  have hsq : Tendsto (fun N : ℕ => ‖block N z‖ ^ 2 / N) atTop (𝓝 1) := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [block, X, Fin.sum_univ_eq_sum_range (fun i => z i ^ 2)] using hz
  have hr := hsq.sqrt.inv₀ (by simp)
  simpa only [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), inv_div,
    Real.sqrt_one, inv_one] using hr

/-- Restriction to the first coordinates with the spherical scaling. The
zero extension permits one definition for all dimensions. -/
private def proj (n N : ℕ) : Euc N →L[ℝ] Euc n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 (fun i : Fin n =>
        Real.sqrt (N : ℝ) * (if h : i.1 < N then w ⟨i.1, h⟩ else 0))
      map_add' := by
        intro x y
        ext i
        by_cases h : i.val < N <;> simp [h, mul_add]
      map_smul' := by
        intro c x
        ext i
        by_cases h : i.val < N <;> simp [h, mul_left_comm] }

private lemma proj_apply (w : Euc N) (i : Fin n) :
    proj n N w i = Real.sqrt (N : ℝ) * (if h : i.val < N then w ⟨i.val, h⟩ else 0) :=
  rfl

private lemma proj_limit (n : ℕ) :
    ∀ᵐ z ∂sequenceLaw, Tendsto (fun N => proj n N (direction (block N z)))
      atTop (𝓝 (block n z)) := by
  filter_upwards [radius_limit] with z hz
  have h := hz.smul (tendsto_const_nhds (x := block n z))
  rw [one_smul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop n] with N hn
  ext i
  rw [proj_apply, dite_eq_left (i.isLt.trans_le hn)]
  simp [block, direction, div_eq_mul_inv, mul_assoc]

private def avg (F : Euc n → ℝ) (N : ℕ) : ℝ :=
  if hN : 1 ≤ N then sphereAvg hN (fun w => F (proj n N w)) else 0

private lemma avg_limit {F : Euc n → ℝ} (hF : Continuous F) (hc : HasCompactSupport F) :
    Tendsto (avg F) atTop (𝓝 (∫ x, F x * gaussDensity x)) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hF
  let Y := fun N z => F (proj n N (direction (block N z)))
  have hm (N : ℕ) : Measurable (fun x => F (proj n N (direction x))) :=
    (hF.comp (proj n N).continuous).measurable.comp measurable_direction
  rw [← integral_density hF, ← integral_block n hF.measurable]
  have hlim : Tendsto (fun N => ∫ z, Y N z ∂sequenceLaw) atTop
      (𝓝 (∫ z, F (block n z) ∂sequenceLaw)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun N => ((hm N).comp (block_law N).measurable).aestronglyMeasurable)
      (integrable_const C) (fun _ => ae_of_all _ fun _ => hC _) ?_
    filter_upwards [proj_limit n] with z hz
    exact (hF.tendsto _).comp hz
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [avg, dite_eq_left hN]
  exact (integral_block N (hm N)).trans
    (sphereAvg_direction hN (hF.comp (proj n N).continuous) (fun _ => hC _)).symm

/-! ### Scaling of partial derivatives and the tangential correction -/

private lemma proj_basis (h : n ≤ N) (j : Fin n) :
    proj n N (EuclideanSpace.single (Fin.castLE h j) 1) =
      Real.sqrt (N : ℝ) • EuclideanSpace.single j 1 := by
  ext i
  rw [proj_apply, dite_eq_left (i.isLt.trans_le h)]
  simp [PiLp.single_apply, Fin.ext_iff]

private lemma proj_basis_zero (h : n ≤ N) {j : Fin N} (hj : j ∉ Set.range (Fin.castLE h)) :
    proj n N (EuclideanSpace.single j 1) = 0 := by
  ext i
  rw [proj_apply, dite_eq_left (i.isLt.trans_le h)]
  have hij : (⟨i.val, i.isLt.trans_le h⟩ : Fin N) ≠ j := fun he => hj ⟨i, he⟩
  simp [hij]

private def radialSq (g : Euc n → ℝ) (x : Euc n) : ℝ :=
  (∑ i, x i * pd i g x) ^ 2

private lemma sphereGradSq_proj (h : n ≤ N) {g : Euc n → ℝ} (hg : Differentiable ℝ g)
    (w : Euc N) :
    sphereGradSq (g ∘ proj n N) w =
      (N : ℝ) * gradSq g (proj n N w) - radialSq g (proj n N w) := by
  have hp (i : Fin N) : pd i (g ∘ proj n N) w =
      fderiv ℝ g (proj n N w) (proj n N (EuclideanSpace.single i 1)) := by
    unfold pd
    rw [((hg _).hasFDerivAt.comp w (proj n N).hasFDerivAt).fderiv]
    rfl
  have h0 (j : Fin N) (hj : j ∉ Set.range (Fin.castLE h)) :
      pd j (g ∘ proj n N) w = 0 := by
    rw [hp, proj_basis_zero h hj, map_zero]
  have h1 (i : Fin n) : pd (Fin.castLE h i) (g ∘ proj n N) w =
      Real.sqrt (N : ℝ) * pd i g (proj n N w) := by
    rw [hp, proj_basis h, map_smul, smul_eq_mul]
    rfl
  unfold sphereGradSq gradSq radialSq
  rw [Finset.mul_sum]
  congr 1
  · symm
    refine Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _
      (fun j hj => by rw [h0 j hj]; simp) fun i => ?_
    rw [h1, mul_pow, Real.sq_sqrt (by positivity)]
  · congr 1
    symm
    refine Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _
      (fun j hj => by rw [h0 j hj, mul_zero]) fun i => ?_
    rw [h1, proj_apply, dite_eq_left (i.isLt.trans_le h)]
    change Real.sqrt (N : ℝ) * w (Fin.castLE h i) * _ = _
    ring

private lemma sphereAvg_sub (hN : 1 ≤ N) {F G : Euc N → ℝ} (hF : Continuous F)
    (hG : Continuous G) (c : ℝ) :
    sphereAvg hN (fun w => c * F w - G w) = c * sphereAvg hN F - sphereAvg hN G := by
  have := haarProbOd_isProb N
  let e : Euc N := EuclideanSpace.single ⟨0, hN⟩ 1
  have he : Continuous (fun A : OrthGroup N => actOrth A e) :=
    act_continuous.comp (continuous_id.prodMk continuous_const)
  have hi {H : Euc N → ℝ} (hH : Continuous H) :
      Integrable (fun A => H (actOrth A e)) (haarProbOd N) :=
    (hH.comp he).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold sphereAvg
  rw [integral_sub ((hi hF).const_mul c) (hi hG), integral_const_mul]

private lemma energy_limit {g : Euc n → ℝ} (hg : IsSmoothGaussTest g) :
    Tendsto (fun N : ℕ => if hN : 1 ≤ N then
      sphereAvg hN (sphereGradSq (g ∘ proj n N)) / (N : ℝ) else 0)
      atTop (𝓝 (gaussEnergy g)) := by
  have hp (i : Fin n) : Continuous (pd i g) :=
    (hg.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hgrad : Continuous (gradSq g) :=
    continuous_finsetSum _ fun i _ => (hp i).pow 2
  have hrad : Continuous (radialSq g) :=
    (continuous_finsetSum _ fun i _ =>
      (PiLp.continuous_apply 2 _ i).mul (hp i)).pow 2
  have hs : HasCompactSupport (gradSq g) :=
    HasCompactSupport.intro hg.2.1.isCompact fun x hx => by
      simp [gradSq, pd, fderiv_of_notMem_tsupport ℝ hx]
  have hr : HasCompactSupport (radialSq g) :=
    HasCompactSupport.intro hg.2.1.isCompact fun x hx => by
      simp [radialSq, pd, fderiv_of_notMem_tsupport ℝ hx]
  have hlim := (avg_limit hgrad hs).sub
    ((avg_limit hrad hr).div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop 1] with N hn hN
  have hne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hid : sphereGradSq (g ∘ proj n N) =
      fun w => (N : ℝ) * gradSq g (proj n N w) - radialSq g (proj n N w) :=
    funext (sphereGradSq_proj hn (hg.1.differentiable (by simp)))
  simp only [avg, dite_eq_left hN, hid]
  rw [sphereAvg_sub hN (F := fun w => gradSq g (proj n N w))
    (G := fun w => radialSq g (proj n N w))
    (hgrad.comp (proj n N).continuous) (hrad.comp (proj n N).continuous),
    sub_div, mul_div_cancel_left₀ _ hne]

end SphereLimit

/-- Convergence of the scaled first coordinates of the Haar-uniform sphere
against a continuous compactly supported test. -/
theorem sphere_to_gauss_limit_continuous {n : ℕ} {F : Euc n → ℝ} (hF : Continuous F)
    (hc : HasCompactSupport F) :
    Tendsto (fun N : ℕ => if hN : 1 ≤ N then
      sphereAvg hN (fun w => F (WithLp.toLp 2 (fun i : Fin n =>
        Real.sqrt (N : ℝ) * (if h : i.1 < N then w ⟨i.1, h⟩ else 0)))) else 0)
      atTop (𝓝 (∫ x, F x * gaussDensity x)) :=
  SphereLimit.avg_limit hF hc

/-- The spherical scaling limit for both Gaussian mass and Dirichlet energy. -/
theorem sphere_to_gauss_limit : ∀ {n : ℕ}, 1 ≤ n → ∀ (g : Euc n → ℝ),
    IsSmoothGaussTest g →
    let f : ∀ N, Euc N → ℝ := fun N w =>
      g (WithLp.toLp 2 (fun i : Fin n =>
        Real.sqrt (N : ℝ) * (if h : i.1 < N then w ⟨i.1, h⟩ else 0)))
    Tendsto (fun N : ℕ =>
      if hN : 1 ≤ N then sphereAvg hN (fun w => (f N w) ^ 2) else 0)
      atTop (nhds (gaussMass g)) ∧
    Tendsto (fun N : ℕ =>
      if hN : 1 ≤ N then sphereAvg hN (sphereGradSq (f N)) / (N : ℝ) else 0)
      atTop (nhds (gaussEnergy g)) := by
  intro n _ g hg
  refine ⟨?_, SphereLimit.energy_limit hg⟩
  exact sphere_to_gauss_limit_continuous (F := fun x => g x ^ 2)
    (hg.1.continuous.pow 2) (HasCompactSupport.intro hg.2.1.isCompact fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx])

end PolyaHighDim
