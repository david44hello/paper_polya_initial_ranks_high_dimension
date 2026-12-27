-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Inputs.Published

/-!
# Section 3: Proof of Theorem 3.1 (Finite-Sample Gaussian Overlap Rearrangement)

Proves Theorem 3.1 (`th:rearrange`) completely from `BrascampLiebLuttingerThm34`:
1. `rank Q ≤ d` (forward direction for `1 ≤ p < d`): factor `Q = A Aᵀ` with `A : ℝ^{r × d}`
   via spectral decomposition; prove the key matrix law identity `P G =_law G P` for Haar-random
   orthogonal projection `P` and i.i.d. standard Gaussian `G ∈ ℝ^{d × d}` by left/right Haar
   invariance and transposition; condition on `P` and apply Brascamp–Lieb–Luttinger Thm 3.4.
2. `p = d`: apply Brascamp–Lieb–Luttinger Thm 3.4 directly to `Q^{1/2}` (with `r` columns).
3. `1 ≤ p < d` and `rank Q > d` (converse): select `h = rank Q` orthogonal spectral columns,
   bound `σ^{p h} J_{p, σ² Q}(B_1)` above uniformly in `σ`, construct the equal-volume long
   ellipsoid with `p` semiaxes `L ≥ 1` and `k = d - p` semiaxes `b = L^{-p/k}`, lower bound
   `σ^{p h} J_{p, σ² Q}(E)` by `c L^{p (h - d)}` via a Grassmann `ε`-net Haar bound,
   choose `L` and `σ` large, and rescale by `σ⁻¹`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Matrix

noncomputable section

namespace PolyaHighDim

/-! ## 1. Basic geometry, volumes, and coordinate helpers -/

private lemma vol_pos_of_isFiniteVolOpen {d : ℕ} {U : Set (Euc d)} (hU : IsFiniteVolOpen U) :
    0 < vol U :=
  ENNReal.toReal_pos (ne_of_gt hU.2.1) (ne_of_lt hU.2.2)

private lemma volume_equalVolBall {d : ℕ} (hd : 1 ≤ d) {U : Set (Euc d)}
    (hU : IsFiniteVolOpen U) :
    volume (equalVolBall U) = volume U := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hvol_pos : 0 < vol U := vol_pos_of_isFiniteVolOpen hU
  have hω_pos : 0 < unitBallVol d := unitBallVol_pos hd
  have hdiv_nonneg : 0 ≤ vol U / unitBallVol d :=
    div_nonneg (le_of_lt hvol_pos) (le_of_lt hω_pos)
  have hR_nonneg : 0 ≤ volRadius U := Real.rpow_nonneg hdiv_nonneg _
  have hR_pow : (volRadius U) ^ d = vol U / unitBallVol d := by
    unfold volRadius
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdiv_nonneg]
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp : 1 / (d : ℝ) * (d : ℝ) = 1 := by field_simp [hd0]
    rw [hexp, Real.rpow_one]
  have h1 : volume (Metric.ball (0 : Euc d) 1) =
      ENNReal.ofReal (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) := by
    rw [EuclideanSpace.volume_ball]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
  have hω_eq : ENNReal.ofReal (unitBallVol d) = volume (Metric.ball (0 : Euc d) 1) :=
    ENNReal.ofReal_toReal (ne_of_lt measure_ball_lt_top)
  unfold equalVolBall
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, ← h1, ← hω_eq,
      ← ENNReal.ofReal_pow hR_nonneg, hR_pow,
      ← ENNReal.ofReal_mul hdiv_nonneg, div_mul_cancel₀ _ (ne_of_gt hω_pos)]
  exact ENNReal.ofReal_toReal (ne_of_lt hU.2.2)

private lemma vol_equalVolBall {d : ℕ} (hd : 1 ≤ d) {U : Set (Euc d)}
    (hU : IsFiniteVolOpen U) :
    vol (equalVolBall U) = vol U := by
  simp [vol, volume_equalVolBall hd hU]

private lemma isFiniteVolOpen_equalVolBall {d : ℕ} (hd : 1 ≤ d) {U : Set (Euc d)}
    (hU : IsFiniteVolOpen U) :
    IsFiniteVolOpen (equalVolBall U) := by
  refine ⟨Metric.isOpen_ball, ?_, ?_⟩
  · rw [volume_equalVolBall hd hU]; exact hU.2.1
  · rw [volume_equalVolBall hd hU]; exact hU.2.2

private lemma embedFirst_self (d : ℕ) (v : Euc d) :
    embedFirst d d le_rfl v = v := by
  ext i
  simp [embedFirst, i.isLt]

private lemma embedFirst_smul {d p : ℕ} (hp : p ≤ d) (c : ℝ) (v : Euc p) :
    embedFirst d p hp (c • v) = c • embedFirst d p hp v := by
  ext i
  simp only [embedFirst]
  by_cases hi : i.1 < p <;> simp [hi]

private lemma embedFirst_add {d p : ℕ} (hp : p ≤ d) (u v : Euc p) :
    embedFirst d p hp (u + v) = embedFirst d p hp u + embedFirst d p hp v := by
  ext i
  simp only [embedFirst, PiLp.add_apply]
  by_cases hi : i.1 < p <;> simp [hi]

private lemma actOrth_smul {d : ℕ} (O : OrthGroup d) (c : ℝ) (v : Euc d) :
    actOrth O (c • v) = c • actOrth O v := by
  ext i
  simp [actOrth, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma actOrth_add {d : ℕ} (O : OrthGroup d) (u v : Euc d) :
    actOrth O (u + v) = actOrth O u + actOrth O v := by
  ext i
  simp [actOrth, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

private lemma actOrth_matVecApply
    {d r : ℕ} (O : OrthGroup d) (A : Matrix (Fin r) (Fin r) ℝ)
    (W : Fin r → Fin d → ℝ) (j : Fin r) :
    actOrth O (embedFirst d d le_rfl (matVecApply A W j)) =
      WithLp.toLp 2 (fun c : Fin d => ∑ k : Fin r, A j k * (O.1.mulVec (W k)) c) := by
  rw [embedFirst_self]
  ext c
  simp [actOrth, matVecApply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring

private lemma orthGroup_mul_transpose {d : ℕ} (O : OrthGroup d) :
    O.1 * O.1ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp O.2

private lemma orthGroup_inv_val {d : ℕ} (O : OrthGroup d) :
    (O⁻¹).1 = O.1ᵀ := by
  have h1 : (O⁻¹).1 * O.1 = 1 := by
    simpa using congrArg Subtype.val (inv_mul_cancel O)
  calc (O⁻¹).1 = (O⁻¹).1 * 1 := (Matrix.mul_one _).symm
    _ = (O⁻¹).1 * (O.1 * O.1ᵀ) := by rw [orthGroup_mul_transpose O]
    _ = ((O⁻¹).1 * O.1) * O.1ᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * O.1ᵀ := by rw [h1]
    _ = O.1ᵀ := Matrix.one_mul _

private lemma orthGroup_transpose_mul {d : ℕ} (O : OrthGroup d) :
    O.1ᵀ * O.1 = 1 := by
  rw [← orthGroup_inv_val O]
  simpa using congrArg Subtype.val (inv_mul_cancel O)

private lemma real_matrix_star_eq_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    star A = Aᵀ := by
  change Aᴴ = Aᵀ
  ext i j
  simp [Matrix.conjTranspose_apply]

private lemma orthGroup_star_val {d : ℕ} (O : OrthGroup d) :
    star O.1 = O.1ᵀ :=
  real_matrix_star_eq_transpose O.1

/-- Diagonal projection matrix `Π_p` onto the first `p` coordinates of `ℝ^d`. -/
private def projMat (d p : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun i : Fin d => if i.1 < p then (1 : ℝ) else 0)

private lemma projMat_transpose (d p : ℕ) : (projMat d p)ᵀ = projMat d p := by
  simp [projMat]

private lemma projMat_mul_self (d p : ℕ) : projMat d p * projMat d p = projMat d p := by
  simp only [projMat, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> ring

/-- Coordinatewise diagonal scaling on `ℝ^d`. -/
private def diagScale {d : ℕ} (a : Fin d → ℝ) (x : Euc d) : Euc d :=
  WithLp.toLp 2 (fun i : Fin d => a i * x i)

private def diagScaleLinear {d : ℕ} (a : Fin d → ℝ) : Euc d →ₗ[ℝ] Euc d where
  toFun := diagScale a
  map_add' x y := by
    ext i
    simp [diagScale, mul_add]
  map_smul' c x := by
    ext i
    simp [diagScale]
    ring

private lemma volume_diagScale_preimage {d : ℕ} (a : Fin d → ℝ) (ha : ∀ i, 0 < a i)
    (U : Set (Euc d)) :
    volume (diagScale a ⁻¹' U) = ENNReal.ofReal (∏ i : Fin d, a i)⁻¹ * volume U := by
  have hdet : LinearMap.det (diagScaleLinear a) = ∏ i : Fin d, a i := by
    let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b]
    have hmat : LinearMap.toMatrix b b (diagScaleLinear a) = Matrix.diagonal a := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      by_cases hij : i = j
      · subst hij
        simp [b, diagScaleLinear, diagScale, Matrix.diagonal_apply]
      · simp [b, diagScaleLinear, diagScale, Matrix.diagonal_apply, hij, Ne.symm hij]
    rw [hmat, Matrix.det_diagonal]
  have hprod_pos : 0 < ∏ i : Fin d, a i := Finset.prod_pos fun i _ => ha i
  have hdet_ne : LinearMap.det (diagScaleLinear a) ≠ 0 := by
    rw [hdet]
    exact ne_of_gt hprod_pos
  have h := Measure.addHaar_preimage_linearMap (volume : Measure (Euc d)) hdet_ne U
  rw [hdet, abs_of_pos (inv_pos.mpr hprod_pos)] at h
  exact h

private lemma volume_dilateSet {d : ℕ} {t : ℝ} (ht : 0 < t) (U : Set (Euc d)) :
    volume (dilateSet t U) = ENNReal.ofReal (t ^ d) * volume U := by
  have hpre : dilateSet t U = diagScale (fun _ : Fin d => t⁻¹) ⁻¹' U := by
    ext x
    have hsmul : diagScale (fun _ : Fin d => t⁻¹) x = t⁻¹ • x := by
      ext i; simp [diagScale]
    simp [dilateSet, hsmul]
  rw [hpre, volume_diagScale_preimage (fun _ => t⁻¹) (fun _ => inv_pos.mpr ht) U]
  simp [Finset.prod_const, inv_pow]

private lemma vol_dilateSet {d : ℕ} {t : ℝ} (ht : 0 < t) (U : Set (Euc d)) :
    vol (dilateSet t U) = t ^ d * vol U := by
  unfold vol
  rw [volume_dilateSet ht U, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (le_of_lt ht) d)]

private lemma setIntegral_dilateSet {d : ℕ} {t : ℝ} (ht : 0 < t)
    (U : Set (Euc d)) (f : Euc d → ℝ) :
    (∫ x in dilateSet t U, f x ∂volume) = t ^ d * ∫ y in U, f (t • y) ∂volume := by
  let e : Euc d ≃ᵐ Euc d := (Homeomorph.smul (Units.mk0 t (ne_of_gt ht))).toMeasurableEquiv
  have he : ∀ y : Euc d, e y = t • y := fun y => by simp [e, Units.smul_def]
  have hmap : Measure.map e (volume.restrict U) =
      ENNReal.ofReal ((t ^ d)⁻¹) • volume.restrict (dilateSet t U) := by
    ext s hs
    rw [e.map_apply, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply (hs.preimage e.measurable), Measure.restrict_apply hs]
    have hset : e ⁻¹' s ∩ U = diagScale (fun _ : Fin d => t) ⁻¹' (s ∩ dilateSet t U) := by
      ext y
      have hdiag : diagScale (fun _ : Fin d => t) y = t • y := by
        ext i; simp [diagScale]
      simp only [Set.mem_inter_iff, Set.mem_preimage, hdiag, he, dilateSet, Set.mem_setOf_eq,
        smul_smul, inv_mul_cancel₀ (ne_of_gt ht), one_smul]
    rw [hset, volume_diagScale_preimage (fun _ => t) (fun _ => ht)]
    simp [Finset.prod_const]
  have hint : (∫ y in U, f (t • y) ∂volume) = (t ^ d)⁻¹ * ∫ x in dilateSet t U, f x ∂volume := by
    calc (∫ y in U, f (t • y) ∂volume)
        = ∫ y, f (e y) ∂(volume.restrict U) := by simp_rw [he]
      _ = ∫ x, f x ∂(Measure.map e (volume.restrict U)) := (integral_map_equiv e f).symm
      _ = ∫ x, f x ∂(ENNReal.ofReal ((t ^ d)⁻¹) • volume.restrict (dilateSet t U)) := by rw [hmap]
      _ = (t ^ d)⁻¹ * ∫ x in dilateSet t U, f x ∂volume := by
          rw [integral_smul_measure,
              ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg (le_of_lt ht) d)), smul_eq_mul]
  rw [hint, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d (ne_of_gt ht)), one_mul]

/-! ## 2. Orthogonal invariance of standard Gaussian matrices and `p = d` case -/

private def rightOrthEquiv {d m : ℕ} (O : OrthGroup d) :
    (Fin m → Fin d → ℝ) ≃ᵐ (Fin m → Fin d → ℝ) where
  toFun W k := O.1.mulVec (W k)
  invFun W k := O.1ᵀ.mulVec (W k)
  left_inv W := by
    funext k
    simp [Matrix.mulVec_mulVec, orthGroup_transpose_mul O]
  right_inv W := by
    funext k
    simp [Matrix.mulVec_mulVec, orthGroup_mul_transpose O]
  measurable_toFun := by
    rw [measurable_pi_iff]
    intro k
    rw [measurable_pi_iff]
    intro i
    show Measurable (fun W : Fin m → Fin d → ℝ => (O.1.mulVec (W k)) i)
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ =>
      measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply k))
  measurable_invFun := by
    rw [measurable_pi_iff]
    intro k
    rw [measurable_pi_iff]
    intro i
    show Measurable (fun W : Fin m → Fin d → ℝ => (O.1ᵀ.mulVec (W k)) i)
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ =>
      measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply k))

private def transposeEquiv (r p : ℕ) :
    (Fin r → Fin p → ℝ) ≃ᵐ (Fin p → Fin r → ℝ) where
  toFun W c k := W k c
  invFun W k c := W c k
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    rw [measurable_pi_iff]
    intro c
    rw [measurable_pi_iff]
    intro k
    exact (measurable_pi_apply c).comp (measurable_pi_apply k)
  measurable_invFun := by
    rw [measurable_pi_iff]
    intro k
    rw [measurable_pi_iff]
    intro c
    exact (measurable_pi_apply k).comp (measurable_pi_apply c)

private def flattenEquiv (r p : ℕ) :
    (Fin r → Fin p → ℝ) ≃ᵐ (Fin r × Fin p → ℝ) where
  toFun W kc := W kc.1 kc.2
  invFun f k c := f (k, c)
  left_inv _ := rfl
  right_inv f := by funext ⟨k, c⟩; rfl
  measurable_toFun := by
    rw [measurable_pi_iff]
    intro kc
    exact (measurable_pi_apply kc.2).comp (measurable_pi_apply kc.1)
  measurable_invFun := by
    rw [measurable_pi_iff]
    intro k
    rw [measurable_pi_iff]
    intro c
    exact measurable_pi_apply (k, c)

private lemma stdGaussMat_isProb (r p : ℕ) : IsProbabilityMeasure (stdGaussMat r p) := by
  unfold stdGaussMat
  infer_instance

private lemma measurePreserving_flattenEquiv (r p : ℕ) :
    MeasurePreserving (flattenEquiv r p) (stdGaussMat r p)
      (Measure.pi (fun _ : Fin r × Fin p => ProbabilityTheory.gaussianReal 0 1)) := by
  refine ⟨(flattenEquiv r p).measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  have hcalc : (Measure.map (flattenEquiv r p) (stdGaussMat r p)) (Set.univ.pi s) =
      ∏ kc : Fin r × Fin p, ProbabilityTheory.gaussianReal 0 1 (s kc) := by
    rw [Measure.map_apply (flattenEquiv r p).measurable (MeasurableSet.univ_pi hs)]
    have hpre : (flattenEquiv r p) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun k : Fin r => Set.univ.pi (fun c : Fin p => s (k, c))) := by
      ext W
      simp [flattenEquiv, Set.mem_univ_pi, Prod.forall]
    rw [hpre]
    unfold stdGaussMat
    rw [Measure.pi_pi]
    have hinner : ∀ k : Fin r,
        (Measure.pi (fun _ : Fin p => ProbabilityTheory.gaussianReal 0 1))
          (Set.univ.pi (fun c : Fin p => s (k, c))) =
        ∏ c : Fin p, ProbabilityTheory.gaussianReal 0 1 (s (k, c)) := fun k => Measure.pi_pi _ _
    simp_rw [hinner]
    exact (Fintype.prod_prod_type (fun kc : Fin r × Fin p =>
      ProbabilityTheory.gaussianReal 0 1 (s kc))).symm
  rw [hcalc]

private lemma measurePreserving_pi_comp_injective
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    (f : ι₂ → ι₁) (hf : Function.Injective f) :
    MeasurePreserving (fun (x : ι₁ → ℝ) (j : ι₂) => x (f j))
      (Measure.pi (fun _ : ι₁ => ProbabilityTheory.gaussianReal 0 1))
      (Measure.pi (fun _ : ι₂ => ProbabilityTheory.gaussianReal 0 1)) := by
  have hmeas : Measurable (fun (x : ι₁ → ℝ) (j : ι₂) => x (f j)) := by
    rw [measurable_pi_iff]
    intro j
    exact measurable_pi_apply (f j)
  refine ⟨hmeas, (Measure.pi_eq fun s hs => ?_).symm⟩
  have hcalc : (Measure.map (fun (x : ι₁ → ℝ) (j : ι₂) => x (f j))
      (Measure.pi (fun _ : ι₁ => ProbabilityTheory.gaussianReal 0 1))) (Set.univ.pi s) =
      ∏ j : ι₂, ProbabilityTheory.gaussianReal 0 1 (s j) := by
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
    classical
    let t : ι₁ → Set ℝ := fun i =>
      if h : ∃ j : ι₂, f j = i then s (Classical.choose h) else Set.univ
    have hpre :
        (fun (x : ι₁ → ℝ) (j : ι₂) => x (f j)) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi, t]
      constructor
      · intro hx i
        split_ifs with h
        · have hmem := hx (Classical.choose h)
          rw [Classical.choose_spec h] at hmem
          exact hmem
        · trivial
      · intro hx j
        have hj := hx (f j)
        have hex : ∃ j' : ι₂, f j' = f j := ⟨j, rfl⟩
        rw [dif_pos hex] at hj
        rwa [hf (Classical.choose_spec hex)] at hj
    rw [hpre, Measure.pi_pi]
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.prod_image (fun a _ b _ h => hf h)]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hex : ∃ j' : ι₂, f j' = f j := ⟨j, rfl⟩
      simp only [t, dif_pos hex, hf (Classical.choose_spec hex)]
    · intro i _ hi
      have hni : ¬ ∃ j : ι₂, f j = i := by
        simpa [Finset.mem_image] using hi
      simp [t, hni]
  rw [hcalc]

private def leftOrthEquiv {r p : ℕ} (U : OrthGroup r) :
    (Fin r → Fin p → ℝ) ≃ᵐ (Fin r → Fin p → ℝ) :=
  ((transposeEquiv r p).trans (rightOrthEquiv U)).trans (transposeEquiv p r)

private def orthVecEquiv {d : ℕ} (O : OrthGroup d) : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) where
  toFun v := O.1.mulVec v
  invFun v := O.1ᵀ.mulVec v
  left_inv v := by simp [Matrix.mulVec_mulVec, orthGroup_transpose_mul O]
  right_inv v := by simp [Matrix.mulVec_mulVec, orthGroup_mul_transpose O]
  measurable_toFun := by
    rw [measurable_pi_iff]
    intro i
    show Measurable (fun v : Fin d → ℝ => (O.1.mulVec v) i)
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ =>
      measurable_const.mul (measurable_pi_apply j)
  measurable_invFun := by
    rw [measurable_pi_iff]
    intro i
    show Measurable (fun v : Fin d → ℝ => (O.1ᵀ.mulVec v) i)
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ =>
      measurable_const.mul (measurable_pi_apply j)

private lemma orth_mulVec_sum_sq {d : ℕ} (O : OrthGroup d) (y : Fin d → ℝ) :
    (∑ i : Fin d, (O.1.mulVec y i) ^ 2) = ∑ i : Fin d, (y i) ^ 2 := by
  calc (∑ i : Fin d, (O.1.mulVec y i) ^ 2)
      = ∑ i : Fin d, (∑ a : Fin d, O.1 i a * y a) * (∑ b : Fin d, O.1 i b * y b) := by
          simp [Matrix.mulVec, dotProduct, sq]
    _ = ∑ a : Fin d, ∑ b : Fin d, (∑ i : Fin d, O.1ᵀ a i * O.1 i b) * (y a * y b) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun i _ => by simp [Matrix.transpose_apply]; ring
    _ = ∑ a : Fin d, ∑ b : Fin d, (if a = b then (1 : ℝ) else 0) * (y a * y b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          have hab : (∑ i : Fin d, O.1ᵀ a i * O.1 i b) = (1 : Matrix (Fin d) (Fin d) ℝ) a b := by
            rw [← Matrix.mul_apply, orthGroup_transpose_mul O]
          rw [hab, Matrix.one_apply]
    _ = ∑ a : Fin d, (y a) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp [sq]

private lemma setLIntegral_pi_prod (d : ℕ) (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (s : Fin d → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) :
    (∫⁻ x in Set.univ.pi s, (∏ i : Fin d, f (x i)) ∂(volume : Measure (Fin d → ℝ))) =
      ∏ i : Fin d, ∫⁻ t in s i, f t ∂volume := by
  induction d with
  | zero =>
    have hset : Set.univ.pi s = Set.univ := by ext x; simp
    rw [hset, Measure.restrict_univ]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
    have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by
      ext x; simp
    rw [huniv]
    change (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)))
      (Set.univ.pi fun _ => Set.univ) = 1
    rw [Measure.pi_pi]
    simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp : MeasurePreserving e (volume : Measure (Fin (n + 1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
    let s' : Fin n → Set ℝ := fun j => s ((0 : Fin (n + 1)).succAbove j)
    have hs' : ∀ j : Fin n, MeasurableSet (s' j) := fun j => hs _
    let g₁ : ℝ → ℝ≥0∞ := (s 0).indicator f
    let g₂ : (Fin n → ℝ) → ℝ≥0∞ :=
      (Set.univ.pi s').indicator (fun y => ∏ j : Fin n, f (y j))
    have hg₁ : Measurable g₁ := hf.indicator (hs 0)
    have hg₂ : Measurable g₂ :=
      (Finset.measurable_prod Finset.univ fun j _ =>
        hf.comp (measurable_pi_apply j)).indicator (MeasurableSet.univ_pi hs')
    have hind :
        (Set.univ.pi s).indicator (fun x : Fin (n + 1) → ℝ => ∏ i : Fin (n + 1), f (x i)) =
        fun x => (fun p : ℝ × (Fin n → ℝ) => g₁ p.1 * g₂ p.2) (e x) := by
      ext x
      have he1 : (e x).1 = x 0 := rfl
      have he2 : (e x).2 = fun j : Fin n => x ((0 : Fin (n + 1)).succAbove j) := rfl
      have hmem : x ∈ Set.univ.pi s ↔ x 0 ∈ s 0 ∧ (e x).2 ∈ Set.univ.pi s' := by
        simp only [Set.mem_univ_pi, he2, s']
        exact (0 : Fin (n + 1)).forall_iff_succAbove
      by_cases h0 : x 0 ∈ s 0
      · by_cases htail : (e x).2 ∈ Set.univ.pi s'
        · have hx : x ∈ Set.univ.pi s := hmem.mpr ⟨h0, htail⟩
          simp only [g₁, g₂, he1, Set.indicator_of_mem hx, Set.indicator_of_mem h0,
            Set.indicator_of_mem htail]
          simp only [he2]
          exact (0 : Fin (n + 1)).prod_univ_succAbove (fun i => f (x i))
        · have hx : x ∉ Set.univ.pi s := fun h => htail (hmem.mp h).2
          simp [Set.indicator, hx, htail, g₂]
      · have hx : x ∉ Set.univ.pi s := fun h => h0 (hmem.mp h).1
        simp [Set.indicator, hx, h0, g₁, he1]
    have hprod_meas : Measurable (fun p : ℝ × (Fin n → ℝ) => g₁ p.1 * g₂ p.2) :=
      (hg₁.comp measurable_fst).mul (hg₂.comp measurable_snd)
    rw [hind]
    have hmap_eq :
        (∫⁻ x : Fin (n + 1) → ℝ, g₁ (e x).1 * g₂ (e x).2 ∂volume) =
          ∫⁻ p : ℝ × (Fin n → ℝ), g₁ p.1 * g₂ p.2 ∂(Measure.map e volume) :=
      (lintegral_map hprod_meas hmp.measurable).symm
    dsimp only
    rw [hmap_eq, hmp.map_eq, lintegral_prod_mul hg₁.aemeasurable hg₂.aemeasurable]
    simp only [g₁, g₂]
    rw [lintegral_indicator (hs 0), lintegral_indicator (MeasurableSet.univ_pi hs'), ih s' hs']
    exact ((0 : Fin (n + 1)).prod_univ_succAbove (fun i => ∫⁻ t in s i, f t ∂volume)).symm

private lemma pi_gaussianReal_eq_withDensity (d : ℕ) :
    Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1) =
      (volume : Measure (Fin d → ℝ)).withDensity
        (fun x => ∏ i : Fin d, ProbabilityTheory.gaussianPDF 0 1 (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hcalc :
      ((volume : Measure (Fin d → ℝ)).withDensity
        (fun x => ∏ i : Fin d, ProbabilityTheory.gaussianPDF 0 1 (x i))) (Set.univ.pi s) =
      ∏ i : Fin d, ProbabilityTheory.gaussianReal 0 1 (s i) := by
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
        setLIntegral_pi_prod d (ProbabilityTheory.gaussianPDF 0 1)
          (ProbabilityTheory.measurable_gaussianPDF 0 1) s hs]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ (hs i)]
  rw [hcalc]

private lemma measurePreserving_orthVecEquiv {d : ℕ} (O : OrthGroup d) :
    MeasurePreserving (orthVecEquiv O)
      (Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1))
      (Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1)) := by
  rw [pi_gaussianReal_eq_withDensity d]
  let g : (Fin d → ℝ) → ℝ≥0∞ := fun x => ∏ i : Fin d, ProbabilityTheory.gaussianPDF 0 1 (x i)
  have hg_meas : Measurable g :=
    Finset.measurable_prod Finset.univ fun i _ =>
      (ProbabilityTheory.measurable_gaussianPDF 0 1).comp (measurable_pi_apply i)
  have hvol : MeasurePreserving (orthVecEquiv O) (volume : Measure (Fin d → ℝ)) volume := by
    refine ⟨(orthVecEquiv O).measurable, ?_⟩
    ext s hs
    rw [(orthVecEquiv O).map_apply]
    let L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.mulVecLin O.1
    have hdetL : LinearMap.det L = O.1.det := by
      let b := Pi.basisFun ℝ (Fin d)
      rw [← LinearMap.det_toMatrix b]
      have hmat : LinearMap.toMatrix b b L = O.1 := by
        ext i j
        rw [LinearMap.toMatrix_apply]
        simp [b, L, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hmat]
    have hdet_sq : (LinearMap.det L) ^ 2 = 1 := by
      rw [hdetL]
      calc O.1.det ^ 2 = O.1.det * O.1ᵀ.det := by rw [Matrix.det_transpose, sq]
        _ = (O.1 * O.1ᵀ).det := (Matrix.det_mul O.1 O.1ᵀ).symm
        _ = (1 : Matrix (Fin d) (Fin d) ℝ).det := by rw [orthGroup_mul_transpose O]
        _ = 1 := Matrix.det_one
    have hdet_abs : |LinearMap.det L| = 1 := by
      have h1 : |LinearMap.det L| ^ 2 = 1 := by simpa [sq_abs] using hdet_sq
      nlinarith [abs_nonneg (LinearMap.det L)]
    have hdet_ne : LinearMap.det L ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hdet_abs
      exact zero_ne_one hdet_abs
    have hpre := Measure.addHaar_preimage_linearMap (volume : Measure (Fin d → ℝ)) hdet_ne s
    rw [abs_inv, hdet_abs, inv_one, ENNReal.ofReal_one, one_mul] at hpre
    exact hpre
  have hdens : ∀ y : Fin d → ℝ, g (orthVecEquiv O y) = g y := by
    intro y
    dsimp only [g, orthVecEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    simp only [ProbabilityTheory.gaussianPDF]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _),
        ← ENNReal.ofReal_prod_of_nonneg (fun i _ => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _)]
    congr 1
    simp only [ProbabilityTheory.gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, one_mul,
      div_eq_mul_inv, neg_mul, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib,
      ← Finset.sum_mul]
    rw [orth_mulVec_sum_sq O y]
  refine ⟨(orthVecEquiv O).measurable, ?_⟩
  ext s hs
  rw [(orthVecEquiv O).map_apply, withDensity_apply _ (hs.preimage (orthVecEquiv O).measurable),
      withDensity_apply _ hs, ← lintegral_indicator (hs.preimage (orthVecEquiv O).measurable),
      ← lintegral_indicator hs]
  have hind : (orthVecEquiv O ⁻¹' s).indicator g =
      fun y => (s.indicator g) (orthVecEquiv O y) := by
    ext y
    by_cases hy : orthVecEquiv O y ∈ s
    · simp [Set.indicator, hy, hdens y]
    · simp [Set.indicator, hy]
  rw [hind, ← lintegral_map (hg_meas.indicator hs) (orthVecEquiv O).measurable, hvol.map_eq]

private lemma measurePreserving_rightOrthEquiv {d m : ℕ} (O : OrthGroup d) :
    MeasurePreserving (rightOrthEquiv (m := m) O) (stdGaussMat m d) (stdGaussMat m d) := by
  refine ⟨(rightOrthEquiv O).measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  have hcalc : (Measure.map (rightOrthEquiv (m := m) O) (stdGaussMat m d)) (Set.univ.pi s) =
      ∏ k : Fin m, (Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1)) (s k) := by
    rw [Measure.map_apply (rightOrthEquiv O).measurable (MeasurableSet.univ_pi hs)]
    have hpre : (rightOrthEquiv (m := m) O) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun k : Fin m => orthVecEquiv O ⁻¹' s k) := by
      ext W
      simp [rightOrthEquiv, orthVecEquiv, Set.mem_univ_pi]
    rw [hpre]
    unfold stdGaussMat
    rw [Measure.pi_pi]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← (orthVecEquiv O).map_apply, (measurePreserving_orthVecEquiv O).map_eq]
  rw [hcalc]

private lemma measurePreserving_transposeEquiv (r p : ℕ) :
    MeasurePreserving (transposeEquiv r p) (stdGaussMat r p) (stdGaussMat p r) := by
  have h1 := measurePreserving_flattenEquiv r p
  have h2 := measurePreserving_pi_comp_injective
    (Equiv.prodComm (Fin p) (Fin r)) (Equiv.prodComm (Fin p) (Fin r)).injective
  have h3 := (measurePreserving_flattenEquiv p r).symm
  exact h3.comp (h2.comp h1)

private lemma measurePreserving_leftOrthEquiv {r p : ℕ} (U : OrthGroup r) :
    MeasurePreserving (leftOrthEquiv (p := p) U) (stdGaussMat r p) (stdGaussMat r p) :=
  ((measurePreserving_transposeEquiv p r).comp
    (measurePreserving_rightOrthEquiv U)).comp
    (measurePreserving_transposeEquiv r p)

private lemma integral_rightOrth_stdGaussMat
    {d m : ℕ} (O : OrthGroup d) (f : (Fin m → Fin d → ℝ) → ℝ) :
    (∫ W : Fin m → Fin d → ℝ, f (fun k => O.1.mulVec (W k)) ∂(stdGaussMat m d)) =
      ∫ W : Fin m → Fin d → ℝ, f W ∂(stdGaussMat m d) :=
  (measurePreserving_rightOrthEquiv O).integral_comp' f

private lemma integral_leftOrth_stdGaussMat
    {r p : ℕ} (U : OrthGroup r) (f : (Fin r → Fin p → ℝ) → ℝ) :
    (∫ W : Fin r → Fin p → ℝ, f (fun k c => ∑ j : Fin r, U.1 k j * W j c) ∂(stdGaussMat r p)) =
      ∫ W : Fin r → Fin p → ℝ, f W ∂(stdGaussMat r p) := by
  have heq : ∀ W : Fin r → Fin p → ℝ,
      (fun k c => ∑ j : Fin r, U.1 k j * W j c) = leftOrthEquiv (p := p) U W := by
    intro W
    funext k c
    simp [leftOrthEquiv, transposeEquiv, rightOrthEquiv, Matrix.mulVec, dotProduct]
  simp_rw [heq]
  exact (measurePreserving_leftOrthEquiv U).integral_comp' f

open Classical in
private lemma gaussOverlapProb_eq_dim_eq
    {d r : ℕ} (Q : Matrix (Fin r) (Fin r) ℝ) (U : Set (Euc d)) :
    gaussOverlapProb d le_rfl Q U =
      (vol U)⁻¹ *
        ∫ x in U,
          ∫ W : Fin r → Fin d → ℝ,
            (if ∀ j : Fin r,
                x + WithLp.toLp 2 (fun c : Fin d => ∑ k : Fin r, psdSqrt Q j k * W k c) ∈ U
              then (1 : ℝ) else 0)
          ∂(stdGaussMat r d)
        ∂volume := by
  haveI : IsProbabilityMeasure (haarProbOd d) := haarProbOd_isProb d
  unfold gaussOverlapProb
  congr 1
  have hO : ∀ O : OrthGroup d,
      (∫ x in U,
        ∫ W : Fin r → Fin d → ℝ,
          (if ∀ j : Fin r,
              x + actOrth O (embedFirst d d le_rfl (matVecApply (psdSqrt Q) W j)) ∈ U
            then (1 : ℝ) else 0)
        ∂(stdGaussMat r d)
      ∂volume) =
      (∫ x in U,
        ∫ W : Fin r → Fin d → ℝ,
          (if ∀ j : Fin r,
              x + WithLp.toLp 2 (fun c : Fin d => ∑ k : Fin r, psdSqrt Q j k * W k c) ∈ U
            then (1 : ℝ) else 0)
        ∂(stdGaussMat r d)
      ∂volume) := by
    intro O
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp_rw [actOrth_matVecApply]
    exact integral_rightOrth_stdGaussMat O
      (fun W => if ∀ j : Fin r,
        x + WithLp.toLp 2 (fun c : Fin d => ∑ k : Fin r, psdSqrt Q j k * W k c) ∈ U
        then (1 : ℝ) else 0)
  simp_rw [hO]
  simp [integral_const]

private theorem theorem_3_1_eq_dim
    (hBLL : BrascampLiebLuttingerThm34)
    {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (Q : Matrix (Fin r) (Fin r) ℝ)
    (U : Set (Euc d)) (hU : IsFiniteVolOpen U) :
    gaussOverlapProb d le_rfl Q U ≤ gaussOverlapProb d le_rfl Q (equalVolBall U) := by
  rw [gaussOverlapProb_eq_dim_eq, gaussOverlapProb_eq_dim_eq, vol_equalVolBall hd hU]
  exact mul_le_mul_of_nonneg_left (hBLL d r r hd hr U hU (psdSqrt Q))
    (inv_nonneg.mpr (le_of_lt (vol_pos_of_isFiniteVolOpen hU)))

/-! ## 3. Forward direction (`1 ≤ p ≤ d`, `Q.rank ≤ d`) -/

private def orthMulLeftEquiv {d : ℕ} (U : OrthGroup d) : OrthGroup d ≃ᵐ OrthGroup d where
  toFun O := U * O
  invFun O := U⁻¹ * O
  left_inv O := inv_mul_cancel_left U O
  right_inv O := mul_inv_cancel_left U O
  measurable_toFun := (continuous_const.mul continuous_id).measurable
  measurable_invFun := (continuous_const.mul continuous_id).measurable

private lemma integral_haarProbOd_mul_left {d : ℕ} (U : OrthGroup d) (f : OrthGroup d → ℝ) :
    (∫ O : OrthGroup d, f (U * O) ∂(haarProbOd d)) =
      ∫ O : OrthGroup d, f O ∂(haarProbOd d) := by
  have hmp : MeasurePreserving (orthMulLeftEquiv U) (haarProbOd d) (haarProbOd d) := by
    unfold haarProbOd
    exact measurePreserving_mul_left _ U
  exact hmp.integral_comp' f

private def orthMulRightEquiv {d : ℕ} (U : OrthGroup d) : OrthGroup d ≃ᵐ OrthGroup d where
  toFun O := O * U
  invFun O := O * U⁻¹
  left_inv O := mul_inv_cancel_right O U
  right_inv O := inv_mul_cancel_right O U
  measurable_toFun := (continuous_id.mul continuous_const).measurable
  measurable_invFun := (continuous_id.mul continuous_const).measurable

private lemma continuous_orthGroup_entry {d : ℕ} (i j : Fin d) :
    Continuous (fun O : OrthGroup d => O.1 i j) := by
  have hι : Continuous (fun O : OrthGroup d => fun a b : Fin d => O.1 a b) :=
    continuous_pi fun a => continuous_pi fun b =>
      (continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val)
  exact (continuous_apply j).comp ((continuous_apply i).comp hι)

open Measure in
private lemma haarProbOd_map_mul_right {d : ℕ} (U : OrthGroup d) :
    Measure.map (· * U) (haarProbOd d) = haarProbOd d := by
  haveI : IsProbabilityMeasure (haarProbOd d) := haarProbOd_isProb d
  set μ : Measure (OrthGroup d) := haarProbOd d
  set ν : Measure (OrthGroup d) := Measure.haar (G := OrthGroup d)
  have hcont : Continuous (fun O : OrthGroup d => O * U) := continuous_id.mul continuous_const
  set μ' : Measure (OrthGroup d) := Measure.map (· * U) μ
  haveI : IsProbabilityMeasure μ' :=
    ⟨by rw [Measure.map_apply hcont.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  haveI : IsMulLeftInvariant μ' := ⟨fun g => by
    dsimp only [μ']
    have hg : Continuous (fun O : OrthGroup d => g * O) := continuous_const.mul continuous_id
    rw [Measure.map_map hg.measurable hcont.measurable]
    have hcomp : ((fun O : OrthGroup d => g * O) ∘ (fun O : OrthGroup d => O * U)) =
        ((fun O : OrthGroup d => O * U) ∘ (fun O : OrthGroup d => g * O)) := by
      funext O
      exact (mul_assoc g O U).symm
    rw [hcomp, ← Measure.map_map hcont.measurable hg.measurable]
    have hmp : MeasurePreserving (orthMulLeftEquiv g) μ μ := by
      dsimp only [μ]
      unfold haarProbOd
      exact measurePreserving_mul_left _ g
    rw [show (fun O : OrthGroup d => g * O) = orthMulLeftEquiv g from rfl, hmp.map_eq]⟩
  have hν_ne_zero : ν Set.univ ≠ 0 := by
    intro h0
    have h1 : μ Set.univ = 1 := measure_univ
    dsimp only [ν] at h0
    simp only [μ, haarProbOd, Measure.smul_apply, smul_eq_mul, h0, mul_zero] at h1
    exact zero_ne_one h1
  have hν_ne_top : ν Set.univ ≠ ⊤ := by
    intro htop
    have h1 : μ Set.univ = 1 := measure_univ
    dsimp only [ν] at htop
    simp only [μ, haarProbOd, Measure.smul_apply, smul_eq_mul, htop, ENNReal.inv_top, zero_mul] at h1
    exact zero_ne_one h1
  let c : ℝ≥0∞ := haarScalarFactor μ' ν • (1 : ℝ≥0∞)
  have hsmul_eq : ∀ x : ℝ≥0∞, haarScalarFactor μ' ν • x = c * x := fun x => by
    dsimp only [c]
    rw [smul_mul_assoc, one_mul]
  have hpre_eq : ∀ (f : OrthGroup d → ℝ), Continuous f →
      μ' (f ⁻¹' {1}) = c * ν (f ⁻¹' {1}) := fun f hf => by
    rw [← hsmul_eq]
    exact measure_preimage_isMulLeftInvariant_eq_smul_of_hasCompactSupport μ' ν hf
      (isClosed_tsupport f).isCompact
  have hscal : c = (ν Set.univ)⁻¹ := by
    have huniv := hpre_eq (fun _ => (1 : ℝ)) continuous_const
    have hset : ((fun _ : OrthGroup d => (1 : ℝ)) ⁻¹' {1}) = Set.univ := by ext; simp
    rw [hset, measure_univ] at huniv
    calc c = c * (ν Set.univ * (ν Set.univ)⁻¹) := by
            rw [ENNReal.mul_inv_cancel hν_ne_zero hν_ne_top, mul_one]
      _ = (c * ν Set.univ) * (ν Set.univ)⁻¹ := (mul_assoc _ _ _).symm
      _ = 1 * (ν Set.univ)⁻¹ := by rw [← huniv]
      _ = (ν Set.univ)⁻¹ := one_mul _
  let ι : OrthGroup d → (Fin d → Fin d → ℝ) := fun O i j => O.1 i j
  have hι_cont : Continuous ι :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  have hι_inj : Function.Injective ι := by
    intro O₁ O₂ h
    apply Subtype.ext
    ext i j
    exact congrFun (congrFun h i) j
  have hclosed_eq : ∀ K : Set (OrthGroup d), IsClosed K → μ' K = μ K := by
    intro K hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp
    · have hιK_closed : IsClosed (ι '' K) := (hK.isCompact.image hι_cont).isClosed
      let f : OrthGroup d → ℝ := fun O => Real.exp (-Metric.infDist (ι O) (ι '' K))
      have hf_cont : Continuous f :=
        Real.continuous_exp.comp ((Metric.continuous_infDist_pt (ι '' K)).comp hι_cont).neg
      have hf_pre : f ⁻¹' {1} = K := by
        ext O
        simp only [Set.mem_preimage, Set.mem_singleton_iff, f, Real.exp_eq_one_iff, neg_eq_zero]
        rw [← Metric.mem_closure_iff_infDist_zero (hKne.image ι), hιK_closed.closure_eq]
        exact ⟨fun ⟨O', hO', heq⟩ => hι_inj heq ▸ hO', fun hO => ⟨O, hO, rfl⟩⟩
      have h := hpre_eq f hf_cont
      rw [hf_pre, hscal] at h
      simpa [μ, haarProbOd, Measure.smul_apply, smul_eq_mul] using h
  have hgen : (instMeasurableSpaceOrthGroup d) =
      MeasurableSpace.generateFrom {K : Set (OrthGroup d) | IsClosed K} := by
    change MeasurableSpace.generateFrom {U : Set (OrthGroup d) | IsOpen U} =
      MeasurableSpace.generateFrom {K : Set (OrthGroup d) | IsClosed K}
    apply le_antisymm
    · refine MeasurableSpace.generateFrom_le fun V hV => ?_
      have hc : MeasurableSet[MeasurableSpace.generateFrom {K : Set (OrthGroup d) | IsClosed K}] Vᶜ :=
        MeasurableSpace.measurableSet_generateFrom hV.isClosed_compl
      simpa [compl_compl] using hc.compl
    · refine MeasurableSpace.generateFrom_le fun K hK => ?_
      have hc : MeasurableSet[MeasurableSpace.generateFrom {V : Set (OrthGroup d) | IsOpen V}] Kᶜ :=
        MeasurableSpace.measurableSet_generateFrom hK.isOpen_compl
      simpa [compl_compl] using hc.compl
  have hpi : IsPiSystem {K : Set (OrthGroup d) | IsClosed K} := fun s hs t ht _ => hs.inter ht
  ext s hs
  exact MeasurableSpace.induction_on_inter
    (C := fun t _ => μ' t = μ t) hgen hpi
    (by simp)
    (fun K hK => hclosed_eq K hK)
    (fun t ht ih => by
      rw [measure_compl ht (measure_ne_top μ' t), measure_compl ht (measure_ne_top μ t),
          measure_univ, measure_univ, ih])
    (fun g hdisj hmeas ih => by
      rw [measure_iUnion hdisj hmeas, measure_iUnion hdisj hmeas]
      exact tsum_congr ih)
    s hs

private lemma integral_haarProbOd_mul_right {d : ℕ} (U : OrthGroup d) (f : OrthGroup d → ℝ) :
    (∫ O : OrthGroup d, f (O * U) ∂(haarProbOd d)) =
      ∫ O : OrthGroup d, f O ∂(haarProbOd d) := by
  have hmp : MeasurePreserving (orthMulRightEquiv U) (haarProbOd d) (haarProbOd d) :=
    ⟨(orthMulRightEquiv U).measurable, haarProbOd_map_mul_right U⟩
  exact hmp.integral_comp' f

private lemma svd_decomp {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ∃ (U V : OrthGroup d) (s : Fin d → ℝ),
      M = U.1 * Matrix.diagonal s * V.1ᵀ := by
  set S : Matrix (Fin d) (Fin d) ℝ := Mᵀ * M
  have hS : S.IsHermitian := by
    ext i j
    simp [S, Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  let v := hS.eigenvectorBasis
  let lam := hS.eigenvalues
  have hinner_eq : ∀ x y : Euc d, inner ℝ x y = ∑ k : Fin d, x k * y k := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  let w : Fin d → Euc d := fun i => WithLp.toLp 2 (M *ᵥ ⇑(v i))
  have hw_inner : ∀ i j : Fin d, inner ℝ (w i) (w j) = if i = j then lam i else 0 := by
    intro i j
    have h1 : inner ℝ (w i) (w j) = dotProduct ⇑(v i) (S *ᵥ ⇑(v j)) := by
      rw [hinner_eq]
      simp only [w, S, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun k _ => by ring
    rw [h1, hS.mulVec_eigenvectorBasis j]
    have h2 : dotProduct ⇑(v i) ((lam j : ℝ) • ⇑(v j)) = lam j * inner ℝ (v i) (v j) := by
      rw [dotProduct_smul, smul_eq_mul, hinner_eq]
      rfl
    rw [h2]
    by_cases hij : i = j
    · subst hij
      have hsq : inner ℝ (v i) (v i) = ‖v i‖ ^ 2 := by
        simpa using inner_self_eq_norm_sq_to_K (𝕜 := ℝ) (v i)
      rw [hsq, v.orthonormal.1 i]
      simp
    · rw [if_neg hij, v.orthonormal.2 hij, mul_zero]
  have hlam_nonneg : ∀ i : Fin d, 0 ≤ lam i := by
    intro i
    have h := hw_inner i i
    simp only [↓reduceIte] at h
    rw [← h]
    have hsq : inner ℝ (w i) (w i) = ‖w i‖ ^ 2 := by
      simpa using inner_self_eq_norm_sq_to_K (𝕜 := ℝ) (w i)
    rw [hsq]
    exact sq_nonneg _
  let s : Fin d → ℝ := fun i => Real.sqrt (lam i)
  have hs_nonneg : ∀ i, 0 ≤ s i := fun i => Real.sqrt_nonneg _
  have hs_sq : ∀ i, s i ^ 2 = lam i := fun i => Real.sq_sqrt (hlam_nonneg i)
  have hw_norm : ∀ i, ‖w i‖ = s i := by
    intro i
    have hsq : ‖w i‖ ^ 2 = s i ^ 2 := by
      rw [hs_sq]
      have h := hw_inner i i
      simp only [↓reduceIte] at h
      rw [← h]
      symm
      simpa using inner_self_eq_norm_sq_to_K (𝕜 := ℝ) (w i)
    nlinarith [norm_nonneg (w i), hs_nonneg i]
  let Spos : Set (Fin d) := {i : Fin d | s i ≠ 0}
  let upart : Fin d → Euc d := fun i => (s i)⁻¹ • w i
  have hupart_orth : Orthonormal ℝ (Spos.domRestrict upart) := by
    refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij => ?_⟩
    · have hsi : s i ≠ 0 := hi
      simp only [Set.domRestrict_apply, upart, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_nonneg (hs_nonneg i), hw_norm i]
      exact inv_mul_cancel₀ hsi
    · have hij' : i ≠ j := fun h => hij (Subtype.ext h)
      simp only [Set.domRestrict_apply, upart, inner_smul_left, inner_smul_right,
        hw_inner i j, if_neg hij', mul_zero]
  have hcard : Module.finrank ℝ (Euc d) = Fintype.card (Fin d) :=
    Module.finrank_eq_card_basis v.toBasis
  obtain ⟨u, hu⟩ := hupart_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  have hw_eq : ∀ i : Fin d, w i = s i • u i := by
    intro i
    by_cases hsi : s i = 0
    · have hw0 : w i = 0 := norm_eq_zero.mp (by rw [hw_norm i, hsi])
      rw [hw0, hsi, zero_smul]
    · rw [hu i hsi]
      simp [upart, smul_smul, mul_inv_cancel₀ hsi]
  let Umat : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun k i => u i k
  let Vmat : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun k i => v i k
  have hU_orth : Umatᵀ * Umat = 1 := by
    ext i j
    simp only [Umat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [← hinner_eq (u i) (u j)]
    by_cases hij : i = j
    · subst hij
      have hsq : inner ℝ (u i) (u i) = ‖u i‖ ^ 2 := by
        simpa using inner_self_eq_norm_sq_to_K (𝕜 := ℝ) (u i)
      rw [hsq, u.orthonormal.1 i]
      simp
    · rw [if_neg hij, u.orthonormal.2 hij]
  have hV_orth : Vmatᵀ * Vmat = 1 := by
    ext i j
    simp only [Vmat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [← hinner_eq (v i) (v j)]
    by_cases hij : i = j
    · subst hij
      have hsq : inner ℝ (v i) (v i) = ‖v i‖ ^ 2 := by
        simpa using inner_self_eq_norm_sq_to_K (𝕜 := ℝ) (v i)
      rw [hsq, v.orthonormal.1 i]
      simp
    · rw [if_neg hij, v.orthonormal.2 hij]
  let Ut : OrthGroup d :=
    ⟨Umatᵀ, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mpr (by simpa using hU_orth)⟩
  let Vt : OrthGroup d :=
    ⟨Vmatᵀ, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mpr (by simpa using hV_orth)⟩
  let U : OrthGroup d := Ut⁻¹
  let V : OrthGroup d := Vt⁻¹
  have hUval : U.1 = Umat := by
    dsimp only [U]
    rw [orthGroup_inv_val]
    simp [Ut]
  have hVval : V.1 = Vmat := by
    dsimp only [V]
    rw [orthGroup_inv_val]
    simp [Vt]
  refine ⟨U, V, s, ?_⟩
  have hMV : M * V.1 = U.1 * Matrix.diagonal s := by
    ext k i
    rw [hUval, hVval]
    simp only [Umat, Vmat, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hki : (w i) k = s i * (u i) k := by
      have h := congrArg (fun z : Euc d => z k) (hw_eq i)
      simpa using h
    rw [mul_comm (u i k) (s i)]
    simpa [w, Matrix.mulVec, dotProduct] using hki
  calc M = M * 1 := (Matrix.mul_one M).symm
    _ = M * (V.1 * V.1ᵀ) := by rw [orthGroup_mul_transpose V]
    _ = (M * V.1) * V.1ᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = U.1 * Matrix.diagonal s * V.1ᵀ := by rw [hMV]

private lemma integral_haar_biOrth_transpose {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (f : Matrix (Fin d) (Fin d) ℝ → ℝ) :
    (∫ U : OrthGroup d, ∫ V : OrthGroup d, f (U.1 * M * V.1) ∂(haarProbOd d) ∂(haarProbOd d)) =
      ∫ U : OrthGroup d, ∫ V : OrthGroup d, f (U.1 * Mᵀ * V.1) ∂(haarProbOd d) ∂(haarProbOd d) := by
  obtain ⟨U₀, V₀, s, hM⟩ := svd_decomp M
  have h1 :
      (∫ U : OrthGroup d, ∫ V : OrthGroup d, f (U.1 * M * V.1) ∂(haarProbOd d) ∂(haarProbOd d)) =
      (∫ U : OrthGroup d, ∫ V : OrthGroup d,
        f (U.1 * Matrix.diagonal s * V.1) ∂(haarProbOd d) ∂(haarProbOd d)) := by
    have hinner : ∀ U : OrthGroup d,
        (∫ V : OrthGroup d, f (U.1 * M * V.1) ∂(haarProbOd d)) =
          ∫ V : OrthGroup d, f ((U * U₀).1 * Matrix.diagonal s * V.1) ∂(haarProbOd d) := by
      intro U
      have hV : ∀ V : OrthGroup d,
          f (U.1 * M * V.1) = f ((U * U₀).1 * Matrix.diagonal s * (V₀⁻¹ * V).1) := by
        intro V
        congr 1
        rw [hM]
        simp [orthGroup_star_val, Matrix.mul_assoc]
      simp_rw [hV]
      exact integral_haarProbOd_mul_left V₀⁻¹ (fun V => f ((U * U₀).1 * Matrix.diagonal s * V.1))
    simp_rw [hinner]
    exact integral_haarProbOd_mul_right U₀
      (fun U => ∫ V : OrthGroup d, f (U.1 * Matrix.diagonal s * V.1) ∂(haarProbOd d))
  have h2 :
      (∫ U : OrthGroup d, ∫ V : OrthGroup d, f (U.1 * Mᵀ * V.1) ∂(haarProbOd d) ∂(haarProbOd d)) =
      (∫ U : OrthGroup d, ∫ V : OrthGroup d,
        f (U.1 * Matrix.diagonal s * V.1) ∂(haarProbOd d) ∂(haarProbOd d)) := by
    have hMt : Mᵀ = V₀.1 * Matrix.diagonal s * U₀.1ᵀ := by
      rw [hM]
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    have hinner : ∀ U : OrthGroup d,
        (∫ V : OrthGroup d, f (U.1 * Mᵀ * V.1) ∂(haarProbOd d)) =
          ∫ V : OrthGroup d, f ((U * V₀).1 * Matrix.diagonal s * V.1) ∂(haarProbOd d) := by
      intro U
      have hV : ∀ V : OrthGroup d,
          f (U.1 * Mᵀ * V.1) = f ((U * V₀).1 * Matrix.diagonal s * (U₀⁻¹ * V).1) := by
        intro V
        congr 1
        rw [hMt]
        simp [orthGroup_star_val, Matrix.mul_assoc]
      simp_rw [hV]
      exact integral_haarProbOd_mul_left U₀⁻¹ (fun V => f ((U * V₀).1 * Matrix.diagonal s * V.1))
    simp_rw [hinner]
    exact integral_haarProbOd_mul_right V₀
      (fun U => ∫ V : OrthGroup d, f (U.1 * Matrix.diagonal s * V.1) ∂(haarProbOd d))
  rw [h1, h2]

open Classical in
private lemma exists_lowRank_factor
    {d r : ℕ} (Q : Matrix (Fin r) (Fin r) ℝ) (hQ : Q.PosSemidef) (hrank : Q.rank ≤ d) :
    ∃ A : Matrix (Fin r) (Fin d) ℝ,
      ∀ (p : ℕ) (hp : p ≤ d) (U : Set (Euc d)), IsFiniteVolOpen U →
        gaussOverlapProb p hp Q U =
          (vol U)⁻¹ *
            ∫ O : OrthGroup d,
              ∫ x in U,
                ∫ G : Fin d → Fin d → ℝ,
                  (if ∀ j : Fin r,
                      x + WithLp.toLp 2
                        (fun i : Fin d => ((O.1 * projMat d p * Matrix.of G) * Aᵀ) i j) ∈ U
                    then (1 : ℝ) else 0)
                ∂(stdGaussMat d d)
              ∂volume
            ∂(haarProbOd d) := by
  let UQ_mat : Matrix (Fin r) (Fin r) ℝ :=
    (hQ.isHermitian.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  let D : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.diagonal (fun i : Fin r => Real.sqrt (hQ.isHermitian.eigenvalues i))
  have hpsd : psdSqrt Q = UQ_mat * D * UQ_matᵀ := by
    unfold psdSqrt
    rw [dif_pos hQ]
  have hUQ_mul : UQ_mat * UQ_matᵀ = 1 := by
    have h := (Unitary.mem_iff.mp hQ.isHermitian.eigenvectorUnitary.2).2
    rwa [real_matrix_star_eq_transpose] at h
  have hUQ_tmul : UQ_matᵀ * UQ_mat = 1 := by
    have h := (Unitary.mem_iff.mp hQ.isHermitian.eigenvectorUnitary.2).1
    rwa [real_matrix_star_eq_transpose] at h
  let UQ_orth : OrthGroup r :=
    ⟨UQ_mat, (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mpr hUQ_mul⟩
  have hpsd_mul : psdSqrt Q * UQ_mat = UQ_mat * D := by
    calc psdSqrt Q * UQ_mat = UQ_mat * D * UQ_matᵀ * UQ_mat := by rw [hpsd]
      _ = UQ_mat * D * (UQ_matᵀ * UQ_mat) := by simp [Matrix.mul_assoc]
      _ = UQ_mat * D := by rw [hUQ_tmul, Matrix.mul_one]
  let e : {i : Fin r // hQ.isHermitian.eigenvalues i ≠ 0} ≃ Fin Q.rank :=
    Fintype.equivFinOfCardEq hQ.isHermitian.rank_eq_card_non_zero_eigs.symm
  let A : Matrix (Fin r) (Fin d) ℝ := Matrix.of fun j l =>
    if hl : l.1 < Q.rank then
      UQ_mat j (e.symm ⟨l.1, hl⟩).1 *
        Real.sqrt (hQ.isHermitian.eigenvalues (e.symm ⟨l.1, hl⟩).1)
    else 0
  refine ⟨A, fun p hp U hU => ?_⟩
  unfold gaussOverlapProb
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun O => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  let L : Fin r → (Fin Q.rank → Fin p → ℝ) →ₗ[ℝ] Euc d := fun j =>
    { toFun := fun Z => WithLp.toLp 2 (fun i : Fin d =>
        ∑ c : Fin p, O.1 i ⟨c.1, lt_of_lt_of_le c.2 hp⟩ *
          ∑ l : Fin Q.rank, A j ⟨l.1, lt_of_lt_of_le l.2 hrank⟩ * Z l c)
      map_add' := fun Z₁ Z₂ => by
        ext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun t Z => by
        ext i
        simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun l _ => by ring }
  let S_set : Set (Fin Q.rank → Fin p → ℝ) :=
    ⋂ j : Fin r, (fun Z => x + L j Z) ⁻¹' U
  have hS_open : IsOpen S_set :=
    isOpen_iInter_of_finite fun j =>
      hU.1.preimage (continuous_const.add (L j).continuous_of_finiteDimensional)
  let h_red : (Fin Q.rank → Fin p → ℝ) → ℝ :=
    fun Z => if ∀ j : Fin r, x + L j Z ∈ U then (1 : ℝ) else 0
  have hred_eq_ind : h_red = S_set.indicator (fun _ => (1 : ℝ)) := by
    ext Z
    by_cases h : ∀ j : Fin r, x + L j Z ∈ U
    · have hmem : Z ∈ S_set := by simpa [S_set] using h
      simp [h_red, h, hmem]
    · have hmem : Z ∉ S_set := by simpa [S_set] using h
      simp [h_red, h, hmem]
  have hred_meas : Measurable h_red := by
    rw [hred_eq_ind]
    exact measurable_const.indicator hS_open.measurableSet
  let π₁ : (Fin r → Fin p → ℝ) → (Fin Q.rank → Fin p → ℝ) :=
    fun W l c => W (e.symm l).1 c
  let π₂ : (Fin d → Fin d → ℝ) → (Fin Q.rank → Fin p → ℝ) :=
    fun G l c => G ⟨c.1, lt_of_lt_of_le c.2 hp⟩ ⟨l.1, lt_of_lt_of_le l.2 hrank⟩
  have hmp1 : MeasurePreserving π₁ (stdGaussMat r p) (stdGaussMat Q.rank p) := by
    have hinj : Function.Injective (fun lc : Fin Q.rank × Fin p => ((e.symm lc.1).1, lc.2)) := by
      intro ⟨l₁, c₁⟩ ⟨l₂, c₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (e.symm.injective (Subtype.ext h.1)) h.2
    exact (measurePreserving_flattenEquiv Q.rank p).symm.comp
      ((measurePreserving_pi_comp_injective _ hinj).comp (measurePreserving_flattenEquiv r p))
  have hmp2 : MeasurePreserving π₂ (stdGaussMat d d) (stdGaussMat Q.rank p) := by
    have hinj : Function.Injective
        (fun lc : Fin Q.rank × Fin p =>
          ((⟨lc.2.1, lt_of_lt_of_le lc.2.2 hp⟩ : Fin d),
           (⟨lc.1.1, lt_of_lt_of_le lc.1.2 hrank⟩ : Fin d))) := by
      intro ⟨l₁, c₁⟩ ⟨l₂, c₂⟩ h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Prod.ext (Fin.ext h.2) (Fin.ext h.1)
    exact (measurePreserving_flattenEquiv Q.rank p).symm.comp
      ((measurePreserving_pi_comp_injective _ hinj).comp (measurePreserving_flattenEquiv d d))
  have hred_eq1 : (∫ z, h_red z ∂(stdGaussMat Q.rank p)) =
      ∫ W, h_red (π₁ W) ∂(stdGaussMat r p) := by
    rw [← hmp1.map_eq]
    exact integral_map hmp1.measurable.aemeasurable
      (by rw [hmp1.map_eq]; exact hred_meas.aestronglyMeasurable)
  have hred_eq2 : (∫ z, h_red z ∂(stdGaussMat Q.rank p)) =
      ∫ G, h_red (π₂ G) ∂(stdGaussMat d d) := by
    rw [← hmp2.map_eq]
    exact integral_map hmp2.measurable.aemeasurable
      (by rw [hmp2.map_eq]; exact hred_meas.aestronglyMeasurable)
  have hW_step :
      (∫ W : Fin r → Fin p → ℝ,
        (if ∀ j : Fin r, x + actOrth O (embedFirst d p hp (matVecApply (psdSqrt Q) W j)) ∈ U
          then (1 : ℝ) else 0) ∂(stdGaussMat r p)) =
      ∫ W : Fin r → Fin p → ℝ, h_red (π₁ W) ∂(stdGaussMat r p) := by
    rw [← integral_leftOrth_stdGaussMat UQ_orth]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    have hvec : ∀ j : Fin r,
        actOrth O (embedFirst d p hp
          (matVecApply (psdSqrt Q) (fun k c => ∑ m : Fin r, UQ_orth.1 k m * W m c) j)) =
        L j (π₁ W) := by
      intro j
      ext i
      simp only [actOrth, embedFirst, matVecApply, L, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mulVec, dotProduct]
      have hinner_c : ∀ c : Fin p,
          (∑ k : Fin r, psdSqrt Q j k * ∑ m : Fin r, UQ_mat k m * W m c) =
          ∑ l : Fin Q.rank, A j ⟨l.1, lt_of_lt_of_le l.2 hrank⟩ * π₁ W l c := by
        intro c
        have hmul : (∑ k : Fin r, psdSqrt Q j k * ∑ m : Fin r, UQ_mat k m * W m c) =
            ∑ m : Fin r, (UQ_mat * D) j m * W m c := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          have hjm : (psdSqrt Q * UQ_mat) j m = (UQ_mat * D) j m :=
            congrFun (congrFun hpsd_mul j) m
          rw [← hjm, Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hmul]
        let f_nz : Fin Q.rank → Fin r := fun l => (e.symm l).1
        have hf_nz_inj : Function.Injective f_nz := fun l₁ l₂ h =>
          e.symm.injective (Subtype.ext h)
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f_nz))]
        · rw [Finset.sum_image (fun a _ b _ h => hf_nz_inj h)]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [D, A, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
            mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            l.2, dif_pos, f_nz, π₁]
        · intro m _ hm
          have heig0 : hQ.isHermitian.eigenvalues m = 0 := by
            by_contra hne
            apply hm
            rw [Finset.mem_image]
            refine ⟨e ⟨m, hne⟩, Finset.mem_univ _, ?_⟩
            simp [f_nz]
          simp [D, Matrix.mul_apply, Matrix.diagonal_apply, heig0]
      let f_p : Fin p → Fin d := fun c => ⟨c.1, lt_of_lt_of_le c.2 hp⟩
      have hf_p_inj : Function.Injective f_p := fun c₁ c₂ h =>
        Fin.ext (by simpa [f_p] using congrArg Fin.val h)
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f_p))]
      · rw [Finset.sum_image (fun a _ b _ h => hf_p_inj h)]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [f_p, c.2, ↓reduceDIte, UQ_orth]
        rw [hinner_c c]
      · intro a _ ha
        have hna : ¬ a.1 < p := by
          intro hlt
          apply ha
          rw [Finset.mem_image]
          exact ⟨⟨a.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simp [hna]
    simp only [h_red, hvec]
  have hG_step :
      (∫ G : Fin d → Fin d → ℝ, h_red (π₂ G) ∂(stdGaussMat d d)) =
      ∫ G : Fin d → Fin d → ℝ,
        (if ∀ j : Fin r,
            x + WithLp.toLp 2
              (fun i : Fin d => ((O.1 * projMat d p * Matrix.of G) * Aᵀ) i j) ∈ U
          then (1 : ℝ) else 0) ∂(stdGaussMat d d) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun G => ?_)
    have hvec : ∀ j : Fin r,
        L j (π₂ G) =
          WithLp.toLp 2 (fun i : Fin d => ((O.1 * projMat d p * Matrix.of G) * Aᵀ) i j) := by
      intro j
      ext i
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, π₂]
      let f_p : Fin p → Fin d := fun c => ⟨c.1, lt_of_lt_of_le c.2 hp⟩
      have hf_p_inj : Function.Injective f_p := fun c₁ c₂ h =>
        Fin.ext (by simpa [f_p] using congrArg Fin.val h)
      let f_r : Fin Q.rank → Fin d := fun l => ⟨l.1, lt_of_lt_of_le l.2 hrank⟩
      have hf_r_inj : Function.Injective f_r := fun l₁ l₂ h =>
        Fin.ext (by simpa [f_r] using congrArg Fin.val h)
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f_r))]
      · rw [Finset.sum_image (fun a _ b _ h => hf_r_inj h)]
        have hinner : ∀ l : Fin Q.rank,
            (∑ a : Fin d, (∑ b : Fin d, O.1 i b * projMat d p b a) * G a (f_r l)) =
            ∑ c : Fin p, O.1 i (f_p c) * G (f_p c) (f_r l) := by
          intro l
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f_p))]
          · rw [Finset.sum_image (fun a _ b _ h => hf_p_inj h)]
            refine Finset.sum_congr rfl fun c _ => ?_
            simp [projMat, Matrix.diagonal_apply, f_p, c.2]
          · intro a _ ha
            have hna : ¬ a.1 < p := by
              intro hlt
              apply ha
              rw [Finset.mem_image]
              exact ⟨⟨a.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
            simp [projMat, Matrix.diagonal_apply, hna]
        simp_rw [hinner, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      · intro l _ hl
        have hnl : ¬ l.1 < Q.rank := by
          intro hlt
          apply hl
          rw [Finset.mem_image]
          exact ⟨⟨l.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simp [A, hnl]
    simp only [h_red, hvec]
  exact hW_step.trans (hred_eq1.symm.trans (hred_eq2.trans hG_step))

private def toLpLin (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] Euc d where
  toFun := WithLp.toLp 2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma continuous_toLp (d : ℕ) : Continuous (WithLp.toLp 2 : (Fin d → ℝ) → Euc d) :=
  (toLpLin d).continuous_of_finiteDimensional

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hEq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_orth_gauss_proj_transpose
    {d : ℕ} (p : ℕ) (f : Matrix (Fin d) (Fin d) ℝ → ℝ)
    (hf_meas : Measurable (fun M : Fin d → Fin d → ℝ => f (Matrix.of M)))
    (hf_bound : ∀ M, ‖f M‖ ≤ 1) :
    (∫ O : OrthGroup d, ∫ G : Fin d → Fin d → ℝ,
      f (O.1 * projMat d p * Matrix.of G) ∂(stdGaussMat d d) ∂(haarProbOd d)) =
    (∫ O : OrthGroup d, ∫ G : Fin d → Fin d → ℝ,
      f (O.1 * projMat d p * Matrix.of G)ᵀ ∂(stdGaussMat d d) ∂(haarProbOd d)) := by
  haveI : IsProbabilityMeasure (haarProbOd d) := haarProbOd_isProb d
  haveI : IsProbabilityMeasure (stdGaussMat d d) := stdGaussMat_isProb d d
  have hbi : ∀ (g : Matrix (Fin d) (Fin d) ℝ → ℝ) (U₀ V₀ : OrthGroup d),
      (∫ O : OrthGroup d, ∫ G : Fin d → Fin d → ℝ,
        g (U₀.1 * (O.1 * projMat d p * Matrix.of G) * V₀.1) ∂(stdGaussMat d d) ∂(haarProbOd d)) =
      (∫ O : OrthGroup d, ∫ G : Fin d → Fin d → ℝ,
        g (O.1 * projMat d p * Matrix.of G) ∂(stdGaussMat d d) ∂(haarProbOd d)) := by
    intro g U₀ V₀
    have hinner : ∀ O : OrthGroup d,
        (∫ G : Fin d → Fin d → ℝ,
          g (U₀.1 * (O.1 * projMat d p * Matrix.of G) * V₀.1) ∂(stdGaussMat d d)) =
        (∫ G : Fin d → Fin d → ℝ,
          g ((U₀ * O).1 * projMat d p * Matrix.of G) ∂(stdGaussMat d d)) := by
      intro O
      have hG : ∀ G : Fin d → Fin d → ℝ,
          U₀.1 * (O.1 * projMat d p * Matrix.of G) * V₀.1 =
            (U₀ * O).1 * projMat d p * Matrix.of (fun k => (V₀⁻¹).1.mulVec (G k)) := by
        intro G
        have hmulG : Matrix.of G * V₀.1 = Matrix.of (fun k => (V₀⁻¹).1.mulVec (G k)) := by
          ext a b
          simp only [Matrix.mul_apply, Matrix.of_apply, orthGroup_inv_val, Matrix.mulVec,
            dotProduct, Matrix.transpose_apply]
          refine Finset.sum_congr rfl fun k _ => mul_comm _ _
        calc U₀.1 * (O.1 * projMat d p * Matrix.of G) * V₀.1
            = (U₀ * O).1 * projMat d p * (Matrix.of G * V₀.1) := by
                simp [Matrix.mul_assoc]
          _ = (U₀ * O).1 * projMat d p * Matrix.of (fun k => (V₀⁻¹).1.mulVec (G k)) := by
                rw [hmulG]
      simp_rw [hG]
      exact integral_rightOrth_stdGaussMat V₀⁻¹
        (fun G => g ((U₀ * O).1 * projMat d p * Matrix.of G))
    simp_rw [hinner]
    exact integral_haarProbOd_mul_left U₀
      (fun O => ∫ G : Fin d → Fin d → ℝ,
        g (O.1 * projMat d p * Matrix.of G) ∂(stdGaussMat d d))
  let μUV : Measure (OrthGroup d × OrthGroup d) := (haarProbOd d).prod (haarProbOd d)
  let μOG : Measure (OrthGroup d × (Fin d → Fin d → ℝ)) := (haarProbOd d).prod (stdGaussMat d d)
  let H₁ : (OrthGroup d × OrthGroup d) × (OrthGroup d × (Fin d → Fin d → ℝ)) → ℝ :=
    fun z => f (z.1.1.1 * (z.2.1.1 * projMat d p * Matrix.of z.2.2) * z.1.2.1)
  let H₂ : (OrthGroup d × OrthGroup d) × (OrthGroup d × (Fin d → Fin d → ℝ)) → ℝ :=
    fun z => f (z.1.1.1 * (z.2.1.1 * projMat d p * Matrix.of z.2.2)ᵀ * z.1.2.1)
  have hmul_meas :
      ∀ (A B : (OrthGroup d × OrthGroup d) × (OrthGroup d × (Fin d → Fin d → ℝ)) →
        Matrix (Fin d) (Fin d) ℝ),
      (∀ i j : Fin d, Measurable (fun z => A z i j)) →
      (∀ i j : Fin d, Measurable (fun z => B z i j)) →
      ∀ i j : Fin d, Measurable (fun z => (A z * B z) i j) := by
    intro A B hA hB i j
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun l _ => (hA i l).mul (hB l j)
  have hO1_meas : ∀ i j : Fin d,
      Measurable (fun z : (OrthGroup d × OrthGroup d) × (OrthGroup d × (Fin d → Fin d → ℝ)) =>
        z.1.1.1 i j) := fun i j =>
    (continuous_orthGroup_entry i j).measurable.comp (measurable_fst.comp measurable_fst)
  have hO2_meas : ∀ i j : Fin d,
      Measurable (fun z : (OrthGroup d × OrthGroup d) × (OrthGroup d × (Fin d → Fin d → ℝ)) =>
        z.1.2.1 i j) := fun i j =>
    (continuous_orthGroup_entry i j).measurable.comp (measurable_snd.comp measurable_fst)
  have hO3_meas : ∀ i j : Fin d,
      Measurable (fun z : (OrthGroup d × OrthGroup d) × (OrthGroup d × (Fin d → Fin d → ℝ)) =>
        z.2.1.1 i j) := fun i j =>
    (continuous_orthGroup_entry i j).measurable.comp (measurable_fst.comp measurable_snd)
  have hP_meas : ∀ i j : Fin d,
      Measurable (fun _ : (OrthGroup d × OrthGroup d) × (OrthGroup d × (Fin d → Fin d → ℝ)) =>
        projMat d p i j) := fun _ _ => measurable_const
  have hG_meas : ∀ i j : Fin d,
      Measurable (fun z : (OrthGroup d × OrthGroup d) × (OrthGroup d × (Fin d → Fin d → ℝ)) =>
        (Matrix.of z.2.2) i j) := fun i j => by
    simp only [Matrix.of_apply]
    exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  have hM_meas : ∀ i j : Fin d,
      Measurable (fun z : (OrthGroup d × OrthGroup d) × (OrthGroup d × (Fin d → Fin d → ℝ)) =>
        (z.2.1.1 * projMat d p * Matrix.of z.2.2) i j) :=
    hmul_meas (fun z => z.2.1.1 * projMat d p) (fun z => Matrix.of z.2.2)
      (hmul_meas (fun z => z.2.1.1) (fun _ => projMat d p) hO3_meas hP_meas)
      hG_meas
  have hMt_meas : ∀ i j : Fin d,
      Measurable (fun z : (OrthGroup d × OrthGroup d) × (OrthGroup d × (Fin d → Fin d → ℝ)) =>
        (z.2.1.1 * projMat d p * Matrix.of z.2.2)ᵀ i j) := fun i j => by
    simp only [Matrix.transpose_apply]
    exact hM_meas j i
  have hP1_entry_meas : ∀ i j : Fin d,
      Measurable (fun z : (OrthGroup d × OrthGroup d) × (OrthGroup d × (Fin d → Fin d → ℝ)) =>
        (z.1.1.1 * (z.2.1.1 * projMat d p * Matrix.of z.2.2) * z.1.2.1) i j) :=
    hmul_meas (fun z => z.1.1.1 * (z.2.1.1 * projMat d p * Matrix.of z.2.2)) (fun z => z.1.2.1)
      (hmul_meas (fun z => z.1.1.1) (fun z => z.2.1.1 * projMat d p * Matrix.of z.2.2)
        hO1_meas hM_meas)
      hO2_meas
  have hP2_entry_meas : ∀ i j : Fin d,
      Measurable (fun z : (OrthGroup d × OrthGroup d) × (OrthGroup d × (Fin d → Fin d → ℝ)) =>
        (z.1.1.1 * (z.2.1.1 * projMat d p * Matrix.of z.2.2)ᵀ * z.1.2.1) i j) :=
    hmul_meas (fun z => z.1.1.1 * (z.2.1.1 * projMat d p * Matrix.of z.2.2)ᵀ) (fun z => z.1.2.1)
      (hmul_meas (fun z => z.1.1.1) (fun z => (z.2.1.1 * projMat d p * Matrix.of z.2.2)ᵀ)
        hO1_meas hMt_meas)
      hO2_meas
  have hP1_meas :
      Measurable (fun z : (OrthGroup d × OrthGroup d) × (OrthGroup d × (Fin d → Fin d → ℝ)) =>
        (fun i j : Fin d => (z.1.1.1 * (z.2.1.1 * projMat d p * Matrix.of z.2.2) * z.1.2.1) i j)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => hP1_entry_meas i j
  have hP2_meas :
      Measurable (fun z : (OrthGroup d × OrthGroup d) × (OrthGroup d × (Fin d → Fin d → ℝ)) =>
        (fun i j : Fin d => (z.1.1.1 * (z.2.1.1 * projMat d p * Matrix.of z.2.2)ᵀ * z.1.2.1) i j)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => hP2_entry_meas i j
  have hH₁_meas : Measurable H₁ := hf_meas.comp hP1_meas
  have hH₂_meas : Measurable H₂ := hf_meas.comp hP2_meas
  have hH₁_int : Integrable H₁ (μUV.prod μOG) :=
    Integrable.of_bound hH₁_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun _ => hf_bound _)
  have hH₂_int : Integrable H₂ (μUV.prod μOG) :=
    Integrable.of_bound hH₂_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun _ => hf_bound _)
  have h1 : (∫ z, H₁ z ∂(μUV.prod μOG)) =
      ∫ O : OrthGroup d, ∫ G : Fin d → Fin d → ℝ,
        f (O.1 * projMat d p * Matrix.of G) ∂(stdGaussMat d d) ∂(haarProbOd d) := by
    rw [integral_prod H₁ hH₁_int]
    have huv : ∀ uv : OrthGroup d × OrthGroup d,
        (∫ og, H₁ (uv, og) ∂μOG) =
          ∫ O : OrthGroup d, ∫ G : Fin d → Fin d → ℝ,
            f (O.1 * projMat d p * Matrix.of G) ∂(stdGaussMat d d) ∂(haarProbOd d) := by
      intro uv
      have h_int_uv : Integrable (fun og => H₁ (uv, og)) μOG :=
        Integrable.of_bound
          (hH₁_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun _ => hf_bound _)
      rw [integral_prod _ h_int_uv]
      exact hbi f uv.1 uv.2
    simp_rw [huv]
    simp [integral_const, μUV]
  have h2 : (∫ z, H₁ z ∂(μUV.prod μOG)) = ∫ z, H₂ z ∂(μUV.prod μOG) := by
    rw [integral_prod_symm H₁ hH₁_int, integral_prod_symm H₂ hH₂_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun og => ?_)
    have h_int1 : Integrable (fun uv => H₁ (uv, og)) μUV :=
      Integrable.of_bound
        (hH₁_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun _ => hf_bound _)
    have h_int2 : Integrable (fun uv => H₂ (uv, og)) μUV :=
      Integrable.of_bound
        (hH₂_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun _ => hf_bound _)
    dsimp only [μUV]
    rw [integral_prod _ h_int1, integral_prod _ h_int2]
    exact integral_haar_biOrth_transpose (og.1.1 * projMat d p * Matrix.of og.2) f
  have h3 : (∫ z, H₂ z ∂(μUV.prod μOG)) =
      ∫ O : OrthGroup d, ∫ G : Fin d → Fin d → ℝ,
        f (O.1 * projMat d p * Matrix.of G)ᵀ ∂(stdGaussMat d d) ∂(haarProbOd d) := by
    rw [integral_prod H₂ hH₂_int]
    have huv : ∀ uv : OrthGroup d × OrthGroup d,
        (∫ og, H₂ (uv, og) ∂μOG) =
          ∫ O : OrthGroup d, ∫ G : Fin d → Fin d → ℝ,
            f (O.1 * projMat d p * Matrix.of G)ᵀ ∂(stdGaussMat d d) ∂(haarProbOd d) := by
      intro uv
      have h_int_uv : Integrable (fun og => H₂ (uv, og)) μOG :=
        Integrable.of_bound
          (hH₂_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun _ => hf_bound _)
      rw [integral_prod _ h_int_uv]
      have htr : ∀ (O : OrthGroup d) (G : Fin d → Fin d → ℝ),
          H₂ (uv, (O, G)) =
            f ((uv.2⁻¹).1 * (O.1 * projMat d p * Matrix.of G) * (uv.1⁻¹).1)ᵀ := by
        intro O G
        dsimp only [H₂]
        congr 1
        simp only [Matrix.transpose_mul, orthGroup_inv_val, Matrix.transpose_transpose,
          Matrix.mul_assoc]
      simp_rw [htr]
      exact hbi (fun M => f Mᵀ) uv.2⁻¹ uv.1⁻¹
    simp_rw [huv]
    simp [integral_const, μUV]
  exact h1.symm.trans (h2.trans h3)

private lemma integral_orth_setIntegral_swap
    {d : ℕ} {U : Set (Euc d)} (hU : IsFiniteVolOpen U)
    (F : OrthGroup d → Euc d → (Fin d → Fin d → ℝ) → ℝ)
    (hF_meas : Measurable (fun z : (OrthGroup d × Euc d) × (Fin d → Fin d → ℝ) => F z.1.1 z.1.2 z.2))
    (hF_bound : ∀ O x G, ‖F O x G‖ ≤ 1) :
    (∫ O : OrthGroup d, ∫ x in U, ∫ G : Fin d → Fin d → ℝ,
      F O x G ∂(stdGaussMat d d) ∂volume ∂(haarProbOd d)) =
    (∫ x in U, ∫ O : OrthGroup d, ∫ G : Fin d → Fin d → ℝ,
      F O x G ∂(stdGaussMat d d) ∂(haarProbOd d) ∂volume) := by
  haveI : IsProbabilityMeasure (haarProbOd d) := haarProbOd_isProb d
  haveI : IsProbabilityMeasure (stdGaussMat d d) := stdGaussMat_isProb d d
  haveI : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hU.2.2⟩
  have hF_int : Integrable (fun z : (OrthGroup d × Euc d) × (Fin d → Fin d → ℝ) => F z.1.1 z.1.2 z.2)
      (((haarProbOd d).prod (volume.restrict U)).prod (stdGaussMat d d)) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => hF_bound z.1.1 z.1.2 z.2)
  exact integral_integral_swap hF_int.integral_prod_left

open Classical in
private lemma matrix_law_proj_gauss_swap
    {d r : ℕ} (p : ℕ) (A : Matrix (Fin r) (Fin d) ℝ)
    (U : Set (Euc d)) (hU : IsFiniteVolOpen U) :
    (∫ O : OrthGroup d,
      ∫ x in U,
        ∫ G : Fin d → Fin d → ℝ,
          (if ∀ j : Fin r,
              x + WithLp.toLp 2
                (fun i : Fin d => ((O.1 * projMat d p * Matrix.of G) * Aᵀ) i j) ∈ U
            then (1 : ℝ) else 0)
        ∂(stdGaussMat d d)
      ∂volume
    ∂(haarProbOd d)) =
    (∫ O : OrthGroup d,
      ∫ x in U,
        ∫ G : Fin d → Fin d → ℝ,
          (if ∀ j : Fin r,
              x + WithLp.toLp 2 (fun c : Fin d =>
                ∑ l : Fin d, (A * O.1 * projMat d p) j l * G l c) ∈ U
            then (1 : ℝ) else 0)
        ∂(stdGaussMat d d)
      ∂volume
    ∂(haarProbOd d)) := by
  let φ : Euc d → Matrix (Fin d) (Fin d) ℝ → ℝ := fun x M =>
    if ∀ j : Fin r, x + WithLp.toLp 2 (fun i : Fin d => (M * Aᵀ) i j) ∈ U then (1 : ℝ) else 0
  have hφ_meas : ∀ x : Euc d, Measurable (fun M : Fin d → Fin d → ℝ => φ x (Matrix.of M)) := by
    intro x
    let S_x : Set (Fin d → Fin d → ℝ) :=
      ⋂ j : Fin r, (fun M : Fin d → Fin d → ℝ =>
        x + WithLp.toLp 2 (fun i : Fin d => (Matrix.of M * Aᵀ) i j)) ⁻¹' U
    have hS_open : IsOpen S_x := by
      refine isOpen_iInter_of_finite fun j => hU.1.preimage ?_
      have hM_of : Continuous (fun M : Fin d → Fin d → ℝ => Matrix.of M) :=
        continuous_pi fun i => continuous_pi fun k =>
          (continuous_apply k).comp (continuous_apply i)
      refine continuous_const.add ((continuous_toLp d).comp (continuous_pi fun i => ?_))
      exact (continuous_apply j).comp ((continuous_apply i).comp (hM_of.matrix_mul continuous_const))
    have hφ_eq : (fun M : Fin d → Fin d → ℝ => φ x (Matrix.of M)) = S_x.indicator (fun _ => (1 : ℝ)) := by
      ext M
      by_cases h : ∀ j : Fin r, x + WithLp.toLp 2 (fun i : Fin d => (Matrix.of M * Aᵀ) i j) ∈ U
      · have hmem : M ∈ S_x := Set.mem_iInter.mpr h
        simp only [φ, Set.indicator, if_pos h, if_pos hmem]
      · have hmem : M ∉ S_x := fun hm => h (Set.mem_iInter.mp hm)
        simp only [φ, Set.indicator, if_neg h, if_neg hmem]
    rw [hφ_eq]
    exact measurable_const.indicator hS_open.measurableSet
  have hφ_bound : ∀ x M, ‖φ x M‖ ≤ 1 := fun x M => by
    dsimp only [φ]
    split_ifs <;> norm_num
  have hφ_joint_meas : Measurable (fun xm : Euc d × (Fin d → Fin d → ℝ) => φ xm.1 (Matrix.of xm.2)) := by
    let S : Set (Euc d × (Fin d → Fin d → ℝ)) :=
      ⋂ j : Fin r, (fun xm : Euc d × (Fin d → Fin d → ℝ) =>
        xm.1 + WithLp.toLp 2 (fun i : Fin d => (Matrix.of xm.2 * Aᵀ) i j)) ⁻¹' U
    have hS_open : IsOpen S := by
      refine isOpen_iInter_of_finite fun j => hU.1.preimage ?_
      have hM_of : Continuous (fun xm : Euc d × (Fin d → Fin d → ℝ) => Matrix.of xm.2) :=
        continuous_pi fun i => continuous_pi fun k =>
          (continuous_apply k).comp ((continuous_apply i).comp continuous_snd)
      refine continuous_fst.add ((continuous_toLp d).comp (continuous_pi fun i => ?_))
      exact (continuous_apply j).comp ((continuous_apply i).comp (hM_of.matrix_mul continuous_const))
    have hφ_eq : (fun xm : Euc d × (Fin d → Fin d → ℝ) => φ xm.1 (Matrix.of xm.2)) =
        S.indicator (fun _ => (1 : ℝ)) := by
      ext ⟨x, M⟩
      by_cases h : ∀ j : Fin r, x + WithLp.toLp 2 (fun i : Fin d => (Matrix.of M * Aᵀ) i j) ∈ U
      · have hmem : (x, M) ∈ S := Set.mem_iInter.mpr h
        simp only [φ, Set.indicator, if_pos h, if_pos hmem]
      · have hmem : (x, M) ∉ S := fun hm => h (Set.mem_iInter.mp hm)
        simp only [φ, Set.indicator, if_neg h, if_neg hmem]
    rw [hφ_eq]
    exact measurable_const.indicator hS_open.measurableSet
  have hO_cont : Continuous (fun z : (OrthGroup d × Euc d) × (Fin d → Fin d → ℝ) => z.1.1.1) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hG_cont : Continuous (fun z : (OrthGroup d × Euc d) × (Fin d → Fin d → ℝ) => Matrix.of z.2) :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
  have hM_cont : Continuous (fun z : (OrthGroup d × Euc d) × (Fin d → Fin d → ℝ) =>
      z.1.1.1 * projMat d p * Matrix.of z.2) :=
    (hO_cont.matrix_mul continuous_const).matrix_mul hG_cont
  have hx_cont : Continuous (fun z : (OrthGroup d × Euc d) × (Fin d → Fin d → ℝ) => z.1.2) :=
    continuous_snd.comp continuous_fst
  have hrhs_eq : ∀ (O : OrthGroup d) (x : Euc d) (G : Fin d → Fin d → ℝ),
      (if ∀ j : Fin r,
          x + WithLp.toLp 2 (fun c : Fin d =>
            ∑ l : Fin d, (A * O.1 * projMat d p) j l * G l c) ∈ U
        then (1 : ℝ) else 0) =
      φ x (O.1 * projMat d p * Matrix.of G)ᵀ := by
    intro O x G
    dsimp only [φ]
    congr 1
    refine propext (forall_congr' fun j => ?_)
    have hvec :
        WithLp.toLp 2 (fun c : Fin d => ∑ l : Fin d, (A * O.1 * projMat d p) j l * G l c) =
        WithLp.toLp 2 (fun i : Fin d => ((O.1 * projMat d p * Matrix.of G)ᵀ * Aᵀ) i j) := by
      ext c
      have hmat : (O.1 * projMat d p * Matrix.of G)ᵀ * Aᵀ =
          (A * O.1 * projMat d p * Matrix.of G)ᵀ := by
        rw [← Matrix.transpose_mul]
        congr 1
        simp [Matrix.mul_assoc]
      change (∑ l : Fin d, (A * O.1 * projMat d p) j l * G l c) =
        ((O.1 * projMat d p * Matrix.of G)ᵀ * Aᵀ) c j
      rw [hmat, Matrix.transpose_apply, Matrix.mul_apply]
      rfl
    rw [hvec]
  simp_rw [hrhs_eq]
  have hM_fn_cont : Continuous (fun z : (OrthGroup d × Euc d) × (Fin d → Fin d → ℝ) =>
      (fun i j : Fin d => (z.1.1.1 * projMat d p * Matrix.of z.2) i j)) :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply j).comp ((continuous_apply i).comp hM_cont)
  have hMt_fn_cont : Continuous (fun z : (OrthGroup d × Euc d) × (Fin d → Fin d → ℝ) =>
      (fun i j : Fin d => (z.1.1.1 * projMat d p * Matrix.of z.2)ᵀ i j)) :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply j).comp ((continuous_apply i).comp hM_cont.matrix_transpose)
  rw [integral_orth_setIntegral_swap hU
        (fun O x G => φ x (O.1 * projMat d p * Matrix.of G))
        (hφ_joint_meas.comp (hx_cont.prodMk hM_fn_cont).measurable)
        (fun O x G => hφ_bound x _),
      integral_orth_setIntegral_swap hU
        (fun O x G => φ x (O.1 * projMat d p * Matrix.of G)ᵀ)
        (hφ_joint_meas.comp (hx_cont.prodMk hMt_fn_cont).measurable)
        (fun O x G => hφ_bound x _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact integral_orth_gauss_proj_transpose p (φ x) (hφ_meas x) (hφ_bound x)

open Classical in
private lemma integrable_bll_over_orth
    {d r : ℕ} (p : ℕ) (A : Matrix (Fin r) (Fin d) ℝ)
    (U : Set (Euc d)) (hU : IsFiniteVolOpen U) :
    Integrable
      (fun O : OrthGroup d =>
        ∫ x in U,
          ∫ G : Fin d → Fin d → ℝ,
            (if ∀ j : Fin r,
                x + WithLp.toLp 2 (fun c : Fin d =>
                  ∑ l : Fin d, (A * O.1 * projMat d p) j l * G l c) ∈ U
              then (1 : ℝ) else 0)
          ∂(stdGaussMat d d)
        ∂volume)
      (haarProbOd d) := by
  haveI : IsProbabilityMeasure (haarProbOd d) := haarProbOd_isProb d
  haveI : IsProbabilityMeasure (stdGaussMat d d) := stdGaussMat_isProb d d
  haveI : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hU.2.2⟩
  let F : (OrthGroup d × Euc d) × (Fin d → Fin d → ℝ) → ℝ := fun z =>
    if ∀ j : Fin r,
        z.1.2 + WithLp.toLp 2 (fun c : Fin d =>
          ∑ l : Fin d, (A * z.1.1.1 * projMat d p) j l * z.2 l c) ∈ U
      then (1 : ℝ) else 0
  let S : Set ((OrthGroup d × Euc d) × (Fin d → Fin d → ℝ)) :=
    ⋂ j : Fin r, (fun z : (OrthGroup d × Euc d) × (Fin d → Fin d → ℝ) =>
      z.1.2 + WithLp.toLp 2 (fun c : Fin d =>
        ∑ l : Fin d, (A * z.1.1.1 * projMat d p) j l * z.2 l c)) ⁻¹' U
  have hS_open : IsOpen S := by
    refine isOpen_iInter_of_finite fun j => hU.1.preimage ?_
    have hO_cont : Continuous (fun z : (OrthGroup d × Euc d) × (Fin d → Fin d → ℝ) => z.1.1.1) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    have hM_cont : Continuous (fun z : (OrthGroup d × Euc d) × (Fin d → Fin d → ℝ) =>
        A * z.1.1.1 * projMat d p) :=
      (continuous_const.matrix_mul hO_cont).matrix_mul continuous_const
    refine (continuous_snd.comp continuous_fst).add
      ((continuous_toLp d).comp (continuous_pi fun c => ?_))
    refine continuous_finset_sum' Finset.univ _ fun l _ => ?_
    exact ((continuous_apply l).comp ((continuous_apply j).comp hM_cont)).mul
      ((continuous_apply c).comp ((continuous_apply l).comp continuous_snd))
  have hF_eq : F = S.indicator (fun _ => (1 : ℝ)) := by
    ext z
    by_cases h : ∀ j : Fin r,
        z.1.2 + WithLp.toLp 2 (fun c : Fin d =>
          ∑ l : Fin d, (A * z.1.1.1 * projMat d p) j l * z.2 l c) ∈ U
    · have hmem : z ∈ S := Set.mem_iInter.mpr h
      simp only [F, Set.indicator, if_pos h, if_pos hmem]
    · have hmem : z ∉ S := fun hm => h (Set.mem_iInter.mp hm)
      simp only [F, Set.indicator, if_neg h, if_neg hmem]
  have hF_meas : Measurable F := by
    rw [hF_eq]
    exact measurable_const.indicator hS_open.measurableSet
  have hF_int : Integrable F (((haarProbOd d).prod (volume.restrict U)).prod (stdGaussMat d d)) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => by dsimp only [F]; split_ifs <;> norm_num)
  exact hF_int.integral_prod_left.integral_prod_left

private theorem theorem_3_1_forward
    (hBLL : BrascampLiebLuttingerThm34)
    {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (Q : Matrix (Fin r) (Fin r) ℝ) (hQ : Q.PosSemidef)
    (p : ℕ) (hp : p ≤ d) (hrank : Q.rank ≤ d)
    (U : Set (Euc d)) (hU : IsFiniteVolOpen U) :
    gaussOverlapProb p hp Q U ≤ gaussOverlapProb p hp Q (equalVolBall U) := by
  have hB : IsFiniteVolOpen (equalVolBall U) := isFiniteVolOpen_equalVolBall hd hU
  obtain ⟨A, hA⟩ := exists_lowRank_factor Q hQ hrank
  rw [hA p hp U hU, hA p hp (equalVolBall U) hB,
    matrix_law_proj_gauss_swap p A U hU,
    matrix_law_proj_gauss_swap p A (equalVolBall U) hB,
    vol_equalVolBall hd hU]
  refine mul_le_mul_of_nonneg_left ?_
    (inv_nonneg.mpr (le_of_lt (vol_pos_of_isFiniteVolOpen hU)))
  exact integral_mono
    (integrable_bll_over_orth p A U hU)
    (integrable_bll_over_orth p A (equalVolBall U) hB)
    (fun O => hBLL d r d hd hr U hU (A * O.1 * projMat d p))

/-! ## 4. Converse direction (`1 ≤ p < d`, `Q.rank > d`) -/

open Classical in
/-- Overlap probability with displacements scaled by `σ > 0`. -/
private def scaledOverlap {d r : ℕ} (p : ℕ) (hp : p ≤ d)
    (Q : Matrix (Fin r) (Fin r) ℝ) (σ : ℝ) (U : Set (Euc d)) : ℝ :=
  (vol U)⁻¹ *
    ∫ O : OrthGroup d,
      ∫ x in U,
        ∫ W : Fin r → Fin p → ℝ,
          (if ∀ j : Fin r,
              x + actOrth O (embedFirst d p hp (σ • matVecApply (psdSqrt Q) W j)) ∈ U
            then (1 : ℝ) else 0)
        ∂(stdGaussMat r p)
      ∂volume
    ∂(haarProbOd d)

/-- Axis-aligned ellipsoid with `p` semiaxes `L` and `d - p` semiaxes `b`. -/
private def ellipsoid (d p : ℕ) (L b : ℝ) : Set (Euc d) :=
  {x : Euc d | (∑ i : Fin d, if i.1 < p then (x i / L) ^ 2 else (x i / b) ^ 2) < 1}

private lemma isFiniteVolOpen_dilateSet
    {d : ℕ} {t : ℝ} (ht : 0 < t) {U : Set (Euc d)} (hU : IsFiniteVolOpen U) :
    IsFiniteVolOpen (dilateSet t U) := by
  refine ⟨?_, ?_, ?_⟩
  · exact hU.1.preimage (continuous_id.const_smul t⁻¹)
  · rw [volume_dilateSet ht U]
    exact ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos ht d))) (ne_of_gt hU.2.1)
  · rw [volume_dilateSet ht U]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt hU.2.2))

private lemma equalVolBall_dilateSet
    {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) {U : Set (Euc d)} (hU : IsFiniteVolOpen U) :
    equalVolBall (dilateSet t U) = dilateSet t (equalVolBall U) := by
  have hR : volRadius (dilateSet t U) = t * volRadius U := by
    have hvol_pos : 0 < vol U := vol_pos_of_isFiniteVolOpen hU
    have hω_pos : 0 < unitBallVol d := unitBallVol_pos hd
    have hdiv_nonneg : 0 ≤ vol U / unitBallVol d :=
      div_nonneg (le_of_lt hvol_pos) (le_of_lt hω_pos)
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp : (d : ℝ) * (1 / (d : ℝ)) = 1 := by field_simp [hd0]
    unfold volRadius
    rw [vol_dilateSet ht U, mul_div_assoc, Real.mul_rpow (pow_nonneg (le_of_lt ht) d) hdiv_nonneg,
        ← Real.rpow_natCast t d, ← Real.rpow_mul (le_of_lt ht), hexp, Real.rpow_one]
  ext x
  simp only [equalVolBall, hR]
  simp only [dilateSet, Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right,
    norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht]
  constructor <;> intro hx
  · calc t⁻¹ * ‖x‖ < t⁻¹ * (t * volRadius U) :=
        mul_lt_mul_of_pos_left hx (inv_pos.mpr ht)
      _ = volRadius U := by field_simp [ne_of_gt ht]
  · calc ‖x‖ = t * (t⁻¹ * ‖x‖) := by field_simp [ne_of_gt ht]
      _ < t * volRadius U := mul_lt_mul_of_pos_left hx ht

open Classical in
private lemma gaussOverlapProb_dilateSet
    {d r : ℕ} (p : ℕ) (hp : p ≤ d) (Q : Matrix (Fin r) (Fin r) ℝ)
    {σ : ℝ} (hσ : 0 < σ) (U : Set (Euc d)) (hU : IsFiniteVolOpen U) :
    gaussOverlapProb p hp Q (dilateSet σ⁻¹ U) = scaledOverlap p hp Q σ U := by
  have hinv : 0 < σ⁻¹ := inv_pos.mpr hσ
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have hpow_ne : (σ⁻¹) ^ d ≠ 0 := pow_ne_zero d (inv_ne_zero hσ_ne)
  unfold gaussOverlapProb scaledOverlap
  rw [vol_dilateSet hinv U, mul_inv]
  have hO : ∀ O : OrthGroup d,
      (∫ x in dilateSet σ⁻¹ U,
        ∫ W : Fin r → Fin p → ℝ,
          (if ∀ j : Fin r,
              x + actOrth O (embedFirst d p hp (matVecApply (psdSqrt Q) W j)) ∈ dilateSet σ⁻¹ U
            then (1 : ℝ) else 0)
        ∂(stdGaussMat r p)
      ∂volume) =
      (σ⁻¹) ^ d *
        ∫ y in U,
          ∫ W : Fin r → Fin p → ℝ,
            (if ∀ j : Fin r,
                y + actOrth O (embedFirst d p hp (σ • matVecApply (psdSqrt Q) W j)) ∈ U
              then (1 : ℝ) else 0)
          ∂(stdGaussMat r p)
        ∂volume := by
    intro O
    rw [setIntegral_dilateSet hinv U]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    have hiff :
        (∀ j : Fin r,
          σ⁻¹ • y + actOrth O (embedFirst d p hp (matVecApply (psdSqrt Q) W j)) ∈
            dilateSet σ⁻¹ U) ↔
        (∀ j : Fin r,
          y + actOrth O (embedFirst d p hp (σ • matVecApply (psdSqrt Q) W j)) ∈ U) := by
      refine forall_congr' fun j => ?_
      simp only [dilateSet, Set.mem_setOf_eq, inv_inv, smul_add, smul_smul,
        mul_inv_cancel₀ hσ_ne, one_smul, embedFirst_smul, actOrth_smul]
    simp only [hiff]
  simp_rw [hO]
  rw [integral_const_mul]
  field_simp [hpow_ne]

private lemma scaledOverlap_le_equalVolBall
    {d r : ℕ} (hd : 1 ≤ d) {p : ℕ} (hp : p ≤ d) {Q : Matrix (Fin r) (Fin r) ℝ}
    (h_all : ∀ U : Set (Euc d), IsFiniteVolOpen U →
      gaussOverlapProb p hp Q U ≤ gaussOverlapProb p hp Q (equalVolBall U))
    {σ : ℝ} (hσ : 0 < σ) {U : Set (Euc d)} (hU : IsFiniteVolOpen U) :
    scaledOverlap p hp Q σ U ≤ scaledOverlap p hp Q σ (equalVolBall U) := by
  have hinv : 0 < σ⁻¹ := inv_pos.mpr hσ
  have hB : IsFiniteVolOpen (equalVolBall U) := isFiniteVolOpen_equalVolBall hd hU
  rw [← gaussOverlapProb_dilateSet p hp Q hσ U hU,
      ← gaussOverlapProb_dilateSet p hp Q hσ (equalVolBall U) hB,
      ← equalVolBall_dilateSet hd hinv hU]
  exact h_all (dilateSet σ⁻¹ U) (isFiniteVolOpen_dilateSet hinv hU)

private lemma ellipsoid_isFiniteVolOpen_and_equalVolBall
    {d : ℕ} (hd : 1 ≤ d) {p : ℕ} (hp1 : 1 ≤ p) (hpd : p < d)
    {L : ℝ} (hL : 1 ≤ L) :
    IsFiniteVolOpen (ellipsoid d p L (L ^ (-(p : ℝ) / ((d - p : ℕ) : ℝ)))) ∧
      equalVolBall (ellipsoid d p L (L ^ (-(p : ℝ) / ((d - p : ℕ) : ℝ)))) =
        Metric.ball (0 : Euc d) 1 := by
  set b : ℝ := L ^ (-(p : ℝ) / ((d - p : ℕ) : ℝ))
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hL_pos _
  set a : Fin d → ℝ := fun i => if i.1 < p then L⁻¹ else b⁻¹
  have ha_pos : ∀ i : Fin d, 0 < a i := fun i => by
    dsimp [a]
    split_ifs
    · exact inv_pos.mpr hL_pos
    · exact inv_pos.mpr hb_pos
  have hpre : ellipsoid d p L b = diagScale a ⁻¹' Metric.ball (0 : Euc d) 1 := by
    ext x
    simp only [ellipsoid, Set.mem_setOf_eq, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    have hnorm : ‖diagScale a x‖ < 1 ↔ ‖diagScale a x‖ ^ 2 < 1 := by
      have h0 : 0 ≤ ‖diagScale a x‖ := norm_nonneg _
      constructor <;> intro h <;> nlinarith
    rw [hnorm, EuclideanSpace.norm_sq_eq]
    have hsum : (∑ i : Fin d, ‖diagScale a x i‖ ^ 2) =
        ∑ i : Fin d, if i.1 < p then (x i / L) ^ 2 else (x i / b) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
      by_cases hi : i.1 < p <;> simp [diagScale, a, hi] <;> ring
    rw [hsum]
  have hcard_lt : (Finset.univ.filter (fun i : Fin d => i.1 < p)).card = p := by
    have heq : Finset.univ.filter (fun i : Fin d => i.1 < p) =
        Finset.univ.image (fun j : Fin p => (⟨j.1, by omega⟩ : Fin d)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        exact ⟨⟨i.1, hi⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact j.2
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
  have hcard_ge : (Finset.univ.filter (fun i : Fin d => ¬ i.1 < p)).card = d - p := by
    have heq : Finset.univ.filter (fun i : Fin d => ¬ i.1 < p) =
        Finset.univ.image (fun j : Fin (d - p) => (⟨p + j.1, by omega⟩ : Fin d)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        exact ⟨⟨i.1 - p, by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨j, rfl⟩
        dsimp
        omega
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ h
      have hv : p + j₁.1 = p + j₂.1 := by simpa using congrArg Fin.val h
      exact Fin.ext (by omega)
  have hprod : ∏ i : Fin d, a i = 1 := by
    dsimp only [a]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hcard_lt, hcard_ge]
    have hk_ne : ((d - p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb_pow : b ^ (d - p) = (L ^ p)⁻¹ := by
      dsimp only [b]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL_pos)]
      have hexp : -(p : ℝ) / ((d - p : ℕ) : ℝ) * ((d - p : ℕ) : ℝ) = -(p : ℝ) := by
        field_simp [hk_ne]
      rw [hexp, Real.rpow_neg (le_of_lt hL_pos), Real.rpow_natCast]
    rw [inv_pow, inv_pow, hb_pow, inv_inv]
    exact inv_mul_cancel₀ (pow_ne_zero p (ne_of_gt hL_pos))
  have hvol : volume (ellipsoid d p L b) = volume (Metric.ball (0 : Euc d) 1) := by
    rw [hpre, volume_diagScale_preimage a ha_pos, hprod, inv_one, ENNReal.ofReal_one, one_mul]
  have hB := (unitBall_isBoundedPosOpen_and_nontrivial hd).2.1
  have hopen : IsOpen (ellipsoid d p L b) := by
    rw [hpre]
    exact Metric.isOpen_ball.preimage (diagScaleLinear a).continuous_of_finiteDimensional
  refine ⟨⟨hopen, ?_, ?_⟩, ?_⟩
  · rw [hvol]; exact hB.2.1
  · rw [hvol]; exact hB.2.2
  · unfold equalVolBall volRadius vol
    rw [hvol]
    change Metric.ball (0 : Euc d) ((unitBallVol d / unitBallVol d) ^ (1 / (d : ℝ))) =
      Metric.ball (0 : Euc d) 1
    rw [div_self (ne_of_gt (unitBallVol_pos hd)), Real.one_rpow]

private lemma integral_le_of_nonneg_le_const {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} {C : ℝ}
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hfC : ∀ᵐ x ∂μ, f x ≤ C) :
    (∫ x, f x ∂μ) ≤ C * (μ Set.univ).toReal := by
  have hnorm : ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
    filter_upwards [hf0, hfC] with x h0 hC
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hC
  have h := norm_integral_le_of_norm_le_const hnorm
  calc (∫ x, f x ∂μ) ≤ ‖∫ x, f x ∂μ‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ C * (μ Set.univ).toReal := by simpa [Measure.real] using h

private lemma gaussianReal_Icc_le (R : ℝ) (hR : 0 ≤ R) :
    ProbabilityTheory.gaussianReal 0 1 (Set.Icc (-R) R) ≤
      ENNReal.ofReal (2 * (Real.sqrt (2 * Real.pi))⁻¹ * R) := by
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ measurableSet_Icc]
  have hinv_nonneg : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hpdf_le : ∀ t : ℝ,
      ProbabilityTheory.gaussianPDF 0 1 t ≤ ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := by
    intro t
    rw [ProbabilityTheory.gaussianPDF]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp_le : Real.exp (-(t ^ 2 * (2 : ℝ)⁻¹)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    simp only [ProbabilityTheory.gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, one_mul,
      div_eq_mul_inv, neg_mul]
    nlinarith
  calc (∫⁻ t in Set.Icc (-R) R, ProbabilityTheory.gaussianPDF 0 1 t ∂volume)
      ≤ ∫⁻ _ in Set.Icc (-R) R, ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ ∂volume :=
        lintegral_mono hpdf_le
    _ = ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ * volume (Set.Icc (-R) R) := by simp
    _ = ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ * ENNReal.ofReal (2 * R) := by
        rw [Real.volume_Icc]
        congr 2
        ring
    _ = ENNReal.ofReal (2 * (Real.sqrt (2 * Real.pi))⁻¹ * R) := by
        rw [← ENNReal.ofReal_mul hinv_nonneg]
        congr 1
        ring

private lemma gaussianReal_Icc_ge {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    ENNReal.ofReal (2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(2 : ℝ)⁻¹)) * R) ≤
      ProbabilityTheory.gaussianReal 0 1 (Set.Icc (-R) R) := by
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ measurableSet_Icc]
  let cg : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(2 : ℝ)⁻¹)
  have hinv_nonneg : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hcg_nonneg : 0 ≤ cg := mul_nonneg hinv_nonneg (Real.exp_nonneg _)
  have hpdf_ge : ∀ t ∈ Set.Icc (-R) R,
      ENNReal.ofReal cg ≤ ProbabilityTheory.gaussianPDF 0 1 t := by
    intro t ht
    rw [ProbabilityTheory.gaussianPDF]
    refine ENNReal.ofReal_le_ofReal ?_
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have hexp_ge : Real.exp (-(2 : ℝ)⁻¹) ≤ Real.exp (-(t ^ 2 * (2 : ℝ)⁻¹)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    simp only [ProbabilityTheory.gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, one_mul,
      div_eq_mul_inv, neg_mul, cg]
    exact mul_le_mul_of_nonneg_left hexp_ge hinv_nonneg
  calc ENNReal.ofReal (2 * cg * R)
      = ENNReal.ofReal cg * ENNReal.ofReal (2 * R) := by
          rw [← ENNReal.ofReal_mul hcg_nonneg]
          congr 1
          ring
    _ = ENNReal.ofReal cg * volume (Set.Icc (-R) R) := by
          rw [Real.volume_Icc]
          congr 2
          ring
    _ = ∫⁻ _ in Set.Icc (-R) R, ENNReal.ofReal cg ∂volume := by simp
    _ ≤ ∫⁻ t in Set.Icc (-R) R, ProbabilityTheory.gaussianPDF 0 1 t ∂volume :=
          lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hpdf_ge t ht)

private lemma norm_actOrth {d : ℕ} (O : OrthGroup d) (v : Euc d) :
    ‖actOrth O v‖ = ‖v‖ := by
  have hsq : ‖actOrth O v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    exact orth_mulVec_sum_sq O v.ofLp
  nlinarith [norm_nonneg (actOrth O v), norm_nonneg v]

private lemma norm_embedFirst {d p : ℕ} (hp : p ≤ d) (v : Euc p) :
    ‖embedFirst d p hp v‖ = ‖v‖ := by
  have hsq : ‖embedFirst d p hp v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, embedFirst]
    let f_p : Fin p → Fin d := fun c => ⟨c.1, lt_of_lt_of_le c.2 hp⟩
    have hf_p_inj : Function.Injective f_p := fun c₁ c₂ h =>
      Fin.ext (by simpa [f_p] using congrArg Fin.val h)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f_p))]
    · rw [Finset.sum_image (fun a _ b _ h => hf_p_inj h)]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [f_p, c.2]
    · intro a _ ha
      have hna : ¬ a.1 < p := by
        intro hlt
        apply ha
        rw [Finset.mem_image]
        exact ⟨⟨a.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [hna]
  nlinarith [norm_nonneg (embedFirst d p hp v), norm_nonneg v]

open Classical in
private lemma scaledOverlap_unitBall_upper
    {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (Q : Matrix (Fin r) (Fin r) ℝ) (hQ : Q.PosSemidef)
    (p : ℕ) (hp : p ≤ d) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ σ : ℝ, 0 < σ →
        σ ^ (p * Q.rank) * scaledOverlap p hp Q σ (Metric.ball (0 : Euc d) 1) ≤ C₁ := by
  haveI : IsProbabilityMeasure (haarProbOd d) := haarProbOd_isProb d
  haveI : IsProbabilityMeasure (stdGaussMat r p) := stdGaussMat_isProb r p
  have hB : IsFiniteVolOpen (Metric.ball (0 : Euc d) 1) :=
    (unitBall_isBoundedPosOpen_and_nontrivial hd).2.1
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Euc d) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hB.2.2⟩
  have hvol_pos : 0 < vol (Metric.ball (0 : Euc d) 1) := vol_pos_of_isFiniteVolOpen hB
  by_cases hrank0 : Q.rank = 0
  · refine ⟨1, zero_lt_one, fun σ _ => ?_⟩
    rw [hrank0, mul_zero, pow_zero, one_mul]
    unfold scaledOverlap
    have hO_le : ∀ O : OrthGroup d,
        (∫ x in Metric.ball (0 : Euc d) 1,
          ∫ W : Fin r → Fin p → ℝ,
            (if ∀ j : Fin r,
                x + actOrth O (embedFirst d p hp (σ • matVecApply (psdSqrt Q) W j)) ∈
                  Metric.ball (0 : Euc d) 1
              then (1 : ℝ) else 0)
          ∂(stdGaussMat r p)
        ∂volume) ≤ vol (Metric.ball (0 : Euc d) 1) := by
      intro O
      have h1 :
          (∫ x in Metric.ball (0 : Euc d) 1,
            ∫ W : Fin r → Fin p → ℝ,
              (if ∀ j : Fin r,
                  x + actOrth O (embedFirst d p hp (σ • matVecApply (psdSqrt Q) W j)) ∈
                    Metric.ball (0 : Euc d) 1
                then (1 : ℝ) else 0)
            ∂(stdGaussMat r p)
          ∂volume) ≤ 1 * ((volume.restrict (Metric.ball (0 : Euc d) 1)) Set.univ).toReal :=
        integral_le_of_nonneg_le_const
          (Filter.Eventually.of_forall fun x => integral_nonneg fun W => by split_ifs <;> norm_num)
          (Filter.Eventually.of_forall fun x => by
            have hW :
                (∫ W : Fin r → Fin p → ℝ,
                  (if ∀ j : Fin r,
                      x + actOrth O (embedFirst d p hp (σ • matVecApply (psdSqrt Q) W j)) ∈
                        Metric.ball (0 : Euc d) 1
                    then (1 : ℝ) else 0)
                ∂(stdGaussMat r p)) ≤ 1 * ((stdGaussMat r p) Set.univ).toReal :=
              integral_le_of_nonneg_le_const
                (Filter.Eventually.of_forall fun W => by split_ifs <;> norm_num)
                (Filter.Eventually.of_forall fun W => by split_ifs <;> norm_num)
            simpa using hW)
      simpa [vol, Measure.restrict_apply_univ] using h1
    have hO_nonneg : ∀ O : OrthGroup d,
        0 ≤ ∫ x in Metric.ball (0 : Euc d) 1,
          ∫ W : Fin r → Fin p → ℝ,
            (if ∀ j : Fin r,
                x + actOrth O (embedFirst d p hp (σ • matVecApply (psdSqrt Q) W j)) ∈
                  Metric.ball (0 : Euc d) 1
              then (1 : ℝ) else 0)
          ∂(stdGaussMat r p)
        ∂volume := fun O =>
      integral_nonneg fun x => integral_nonneg fun W => by split_ifs <;> norm_num
    have htot := integral_le_of_nonneg_le_const (μ := haarProbOd d)
      (C := vol (Metric.ball (0 : Euc d) 1))
      (Filter.Eventually.of_forall hO_nonneg) (Filter.Eventually.of_forall hO_le)
    simp only [measure_univ, ENNReal.toReal_one, mul_one] at htot
    calc (vol (Metric.ball (0 : Euc d) 1))⁻¹ * _
        ≤ (vol (Metric.ball (0 : Euc d) 1))⁻¹ * vol (Metric.ball (0 : Euc d) 1) :=
          mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr (le_of_lt hvol_pos))
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hvol_pos)
  · have hrank_pos : 0 < Q.rank := Nat.pos_of_ne_zero hrank0
    let UQ_mat : Matrix (Fin r) (Fin r) ℝ :=
      (hQ.isHermitian.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
    let D : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.diagonal (fun i : Fin r => Real.sqrt (hQ.isHermitian.eigenvalues i))
    have hpsd : psdSqrt Q = UQ_mat * D * UQ_matᵀ := by
      unfold psdSqrt; rw [dif_pos hQ]
    have hUQ_mul : UQ_mat * UQ_matᵀ = 1 := by
      have h := (Unitary.mem_iff.mp hQ.isHermitian.eigenvectorUnitary.2).2
      rwa [real_matrix_star_eq_transpose] at h
    have hUQ_tmul : UQ_matᵀ * UQ_mat = 1 := by
      have h := (Unitary.mem_iff.mp hQ.isHermitian.eigenvectorUnitary.2).1
      rwa [real_matrix_star_eq_transpose] at h
    let UQ_orth : OrthGroup r :=
      ⟨UQ_mat, (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mpr hUQ_mul⟩
    have hpsd_mul : psdSqrt Q * UQ_mat = UQ_mat * D := by
      calc psdSqrt Q * UQ_mat = UQ_mat * D * UQ_matᵀ * UQ_mat := by rw [hpsd]
        _ = UQ_mat * D * (UQ_matᵀ * UQ_mat) := by simp [Matrix.mul_assoc]
        _ = UQ_mat * D := by rw [hUQ_tmul, Matrix.mul_one]
    have heig_nonneg : ∀ i : Fin r, 0 ≤ hQ.isHermitian.eigenvalues i := fun i =>
      hQ.eigenvalues_nonneg i
    let e : {i : Fin r // hQ.isHermitian.eigenvalues i ≠ 0} ≃ Fin Q.rank :=
      Fintype.equivFinOfCardEq hQ.isHermitian.rank_eq_card_non_zero_eigs.symm
    have hne_rank : (Finset.univ : Finset (Fin Q.rank)).Nonempty :=
      ⟨⟨0, hrank_pos⟩, Finset.mem_univ _⟩
    let lamMin : ℝ :=
      Finset.univ.inf' hne_rank
        (fun l : Fin Q.rank => hQ.isHermitian.eigenvalues (e.symm l).1)
    have hlamMin_pos : 0 < lamMin := by
      dsimp only [lamMin]
      rw [Finset.lt_inf'_iff]
      intro l _
      exact lt_of_le_of_ne (heig_nonneg _) (Ne.symm (e.symm l).2)
    have hlamMin_le : ∀ m : Fin r, hQ.isHermitian.eigenvalues m ≠ 0 →
        lamMin ≤ hQ.isHermitian.eigenvalues m := by
      intro m hm
      have hmem : e ⟨m, hm⟩ ∈ (Finset.univ : Finset (Fin Q.rank)) := Finset.mem_univ _
      have hle := Finset.inf'_le
        (f := fun l : Fin Q.rank => hQ.isHermitian.eigenvalues (e.symm l).1) hmem
      simpa using hle
    let M : ℝ := 2 * Real.sqrt (r : ℝ) / Real.sqrt lamMin
    let Cg : ℝ := 2 * (Real.sqrt (2 * Real.pi))⁻¹
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    have hM_pos : 0 < M :=
      div_pos (mul_pos two_pos (Real.sqrt_pos.mpr hr_pos)) (Real.sqrt_pos.mpr hlamMin_pos)
    have hCg_pos : 0 < Cg :=
      mul_pos two_pos (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)))
    refine ⟨(Cg * M) ^ (p * Q.rank), pow_pos (mul_pos hCg_pos hM_pos) _, fun σ hσ => ?_⟩
    have hR_pos : 0 < M / σ := div_pos hM_pos hσ
    let Bbox : Set (Fin r → Fin p → ℝ) :=
      Set.univ.pi fun m : Fin r => Set.univ.pi fun _ : Fin p =>
        if hQ.isHermitian.eigenvalues m ≠ 0 then Set.Icc (-(M / σ)) (M / σ) else Set.univ
    have hBbox_meas : MeasurableSet Bbox :=
      MeasurableSet.univ_pi fun m => MeasurableSet.univ_pi fun _ => by
        split_ifs
        · exact measurableSet_Icc
        · exact MeasurableSet.univ
    have hBbox_bound : ((stdGaussMat r p) Bbox).toReal ≤ (Cg * M / σ) ^ (p * Q.rank) := by
      have hmeas_le : (stdGaussMat r p) Bbox ≤ ENNReal.ofReal ((Cg * M / σ) ^ (p * Q.rank)) := by
        unfold stdGaussMat
        dsimp only [Bbox]
        rw [Measure.pi_pi]
        have hrow : ∀ m : Fin r,
            (Measure.pi fun _ : Fin p => ProbabilityTheory.gaussianReal 0 1)
              (Set.univ.pi fun _ : Fin p =>
                if hQ.isHermitian.eigenvalues m ≠ 0 then Set.Icc (-(M / σ)) (M / σ) else Set.univ) ≤
            if hQ.isHermitian.eigenvalues m ≠ 0 then (ENNReal.ofReal (Cg * (M / σ))) ^ p else 1 := by
          intro m
          rw [Measure.pi_pi]
          by_cases hm : hQ.isHermitian.eigenvalues m ≠ 0
          · simp_rw [if_pos hm]
            calc (∏ _ : Fin p, ProbabilityTheory.gaussianReal 0 1 (Set.Icc (-(M / σ)) (M / σ)))
                ≤ ∏ _ : Fin p, ENNReal.ofReal (Cg * (M / σ)) :=
                  Finset.prod_le_prod' fun _ _ => gaussianReal_Icc_le (M / σ) (le_of_lt hR_pos)
              _ = (ENNReal.ofReal (Cg * (M / σ))) ^ p := by
                  simp [Finset.prod_const]
          · simp_rw [if_neg hm]
            simp
        calc (∏ m : Fin r, _)
            ≤ ∏ m : Fin r,
                (if hQ.isHermitian.eigenvalues m ≠ 0 then (ENNReal.ofReal (Cg * (M / σ))) ^ p else 1) :=
              Finset.prod_le_prod' fun m _ => hrow m
          _ = ((ENNReal.ofReal (Cg * (M / σ))) ^ p) ^ Q.rank := by
              rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
              congr 1
              rw [hQ.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
          _ = ENNReal.ofReal ((Cg * M / σ) ^ (p * Q.rank)) := by
              rw [← pow_mul, ← ENNReal.ofReal_pow (by positivity), mul_div_assoc]
      calc ((stdGaussMat r p) Bbox).toReal
          ≤ (ENNReal.ofReal ((Cg * M / σ) ^ (p * Q.rank))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
        _ = (Cg * M / σ) ^ (p * Q.rank) := ENNReal.toReal_ofReal (by positivity)
    have hW_bound : ∀ (O : OrthGroup d) (x : Euc d), x ∈ Metric.ball (0 : Euc d) 1 →
        (∫ W : Fin r → Fin p → ℝ,
          (if ∀ j : Fin r,
              x + actOrth O (embedFirst d p hp (σ • matVecApply (psdSqrt Q) W j)) ∈
                Metric.ball (0 : Euc d) 1
            then (1 : ℝ) else 0)
        ∂(stdGaussMat r p)) ≤ (Cg * M / σ) ^ (p * Q.rank) := by
      intro O x hx
      rw [← integral_leftOrth_stdGaussMat UQ_orth]
      let g_ind : (Fin r → Fin p → ℝ) → ℝ := fun W =>
        if ∀ j : Fin r,
            x + actOrth O (embedFirst d p hp
              (σ • matVecApply (psdSqrt Q) (fun k c => ∑ m : Fin r, UQ_orth.1 k m * W m c) j)) ∈
              Metric.ball (0 : Euc d) 1
          then (1 : ℝ) else 0
      have hg_le : ∀ W : Fin r → Fin p → ℝ, g_ind W ≤ Bbox.indicator (fun _ => (1 : ℝ)) W := by
        intro W
        by_cases hW : ∀ j : Fin r,
            x + actOrth O (embedFirst d p hp
              (σ • matVecApply (psdSqrt Q) (fun k c => ∑ m : Fin r, UQ_orth.1 k m * W m c) j)) ∈
              Metric.ball (0 : Euc d) 1
        · have hW_mem : W ∈ Bbox := by
            have hsum_j :
                (∑ j : Fin r,
                  ‖σ • matVecApply (psdSqrt Q)
                    (fun k c => ∑ m : Fin r, UQ_orth.1 k m * W m c) j‖ ^ 2) ≤ 4 * (r : ℝ) := by
              have hterm : ∀ j : Fin r,
                  ‖σ • matVecApply (psdSqrt Q)
                    (fun k c => ∑ m : Fin r, UQ_orth.1 k m * W m c) j‖ ^ 2 ≤ 4 := by
                intro j
                set v := σ • matVecApply (psdSqrt Q)
                  (fun k c => ∑ m : Fin r, UQ_orth.1 k m * W m c) j
                have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
                have hxj : ‖x + actOrth O (embedFirst d p hp v)‖ < 1 := by
                  simpa [Metric.mem_ball, dist_zero_right] using hW j
                have hv_lt : ‖v‖ < 2 := by
                  calc ‖v‖ = ‖actOrth O (embedFirst d p hp v)‖ := by
                          rw [norm_actOrth, norm_embedFirst]
                    _ = ‖(x + actOrth O (embedFirst d p hp v)) - x‖ := by simp
                    _ ≤ ‖x + actOrth O (embedFirst d p hp v)‖ + ‖x‖ := norm_sub_le _ _
                    _ < 1 + 1 := add_lt_add hxj hx1
                    _ = 2 := by norm_num
                nlinarith [norm_nonneg v]
              calc (∑ j : Fin r, _) ≤ ∑ _ : Fin r, (4 : ℝ) :=
                    Finset.sum_le_sum fun j _ => hterm j
                _ = 4 * (r : ℝ) := by simp [mul_comm]
            have hparseval :
                (∑ j : Fin r,
                  ‖σ • matVecApply (psdSqrt Q)
                    (fun k c => ∑ m : Fin r, UQ_orth.1 k m * W m c) j‖ ^ 2) =
                σ ^ 2 * ∑ c : Fin p, ∑ m : Fin r,
                  hQ.isHermitian.eigenvalues m * (W m c) ^ 2 := by
              have hcoord : ∀ (j : Fin r) (c : Fin p),
                  (matVecApply (psdSqrt Q)
                    (fun k c => ∑ m : Fin r, UQ_orth.1 k m * W m c) j) c =
                  (UQ_orth.1.mulVec
                    (fun m => Real.sqrt (hQ.isHermitian.eigenvalues m) * W m c)) j := by
                intro j c
                simp only [matVecApply, UQ_orth, Matrix.mulVec, dotProduct]
                have hmul : (∑ k : Fin r, psdSqrt Q j k * ∑ m : Fin r, UQ_mat k m * W m c) =
                    ∑ m : Fin r, (UQ_mat * D) j m * W m c := by
                  simp_rw [Finset.mul_sum]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun m _ => ?_
                  have hjm : (psdSqrt Q * UQ_mat) j m = (UQ_mat * D) j m :=
                    congrFun (congrFun hpsd_mul j) m
                  rw [← hjm, Matrix.mul_apply, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun k _ => by ring
                rw [hmul]
                refine Finset.sum_congr rfl fun m _ => ?_
                simp [D, Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc]
              have hstep1 : ∀ j : Fin r,
                  ‖σ • matVecApply (psdSqrt Q)
                    (fun k c => ∑ m : Fin r, UQ_orth.1 k m * W m c) j‖ ^ 2 =
                  σ ^ 2 * ∑ c : Fin p,
                    (UQ_orth.1.mulVec
                      (fun m => Real.sqrt (hQ.isHermitian.eigenvalues m) * W m c) j) ^ 2 := by
                intro j
                rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [Real.norm_eq_abs, sq_abs]
                simp only [PiLp.smul_apply, smul_eq_mul, hcoord j c, mul_pow]
              simp_rw [hstep1]
              rw [← Finset.mul_sum, Finset.sum_comm]
              congr 1
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [orth_mulVec_sum_sq UQ_orth]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [mul_pow, Real.sq_sqrt (heig_nonneg m)]
            rw [hparseval] at hsum_j
            intro m _ c _
            by_cases hm : hQ.isHermitian.eigenvalues m ≠ 0
            · rw [if_pos hm, Set.mem_Icc]
              have hsingle :
                  σ ^ 2 * (hQ.isHermitian.eigenvalues m * (W m c) ^ 2) ≤ 4 * (r : ℝ) := by
                have hinner : hQ.isHermitian.eigenvalues m * (W m c) ^ 2 ≤
                    ∑ m' : Fin r, hQ.isHermitian.eigenvalues m' * (W m' c) ^ 2 :=
                  Finset.single_le_sum
                    (fun m' _ => mul_nonneg (heig_nonneg m') (sq_nonneg (W m' c)))
                    (Finset.mem_univ m)
                have houter : (∑ m' : Fin r, hQ.isHermitian.eigenvalues m' * (W m' c) ^ 2) ≤
                    ∑ c' : Fin p, ∑ m' : Fin r, hQ.isHermitian.eigenvalues m' * (W m' c') ^ 2 :=
                  Finset.single_le_sum
                    (fun c' _ =>
                      Finset.sum_nonneg fun m' _ => mul_nonneg (heig_nonneg m') (sq_nonneg (W m' c')))
                    (Finset.mem_univ c)
                calc σ ^ 2 * (hQ.isHermitian.eigenvalues m * (W m c) ^ 2)
                    ≤ σ ^ 2 * ∑ c' : Fin p, ∑ m' : Fin r,
                        hQ.isHermitian.eigenvalues m' * (W m' c') ^ 2 :=
                      mul_le_mul_of_nonneg_left (le_trans hinner houter) (sq_nonneg σ)
                  _ ≤ 4 * (r : ℝ) := hsum_j
              have hsq_le : (W m c) ^ 2 ≤ (M / σ) ^ 2 := by
                have hlam_le := hlamMin_le m hm
                have h1 : σ ^ 2 * lamMin * (W m c) ^ 2 ≤ 4 * (r : ℝ) := by
                  calc σ ^ 2 * lamMin * (W m c) ^ 2
                      ≤ σ ^ 2 * hQ.isHermitian.eigenvalues m * (W m c) ^ 2 := by
                        have := mul_le_mul_of_nonneg_left hlam_le (sq_nonneg σ)
                        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
                    _ = σ ^ 2 * (hQ.isHermitian.eigenvalues m * (W m c) ^ 2) := by ring
                    _ ≤ 4 * (r : ℝ) := hsingle
                have hMsq : (M / σ) ^ 2 = (4 * (r : ℝ)) / (σ ^ 2 * lamMin) := by
                  dsimp only [M]
                  rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (le_of_lt hr_pos),
                      Real.sq_sqrt (le_of_lt hlamMin_pos), div_div]
                  ring
                rw [hMsq, le_div_iff₀ (mul_pos (sq_pos_of_pos hσ) hlamMin_pos)]
                linarith
              have habs : |W m c| ≤ M / σ := by
                have h1 : |W m c| ^ 2 ≤ (M / σ) ^ 2 := by simpa [sq_abs] using hsq_le
                nlinarith [abs_nonneg (W m c), hR_pos]
              exact abs_le.mp habs
            · rw [if_neg hm]
              trivial
          simp only [g_ind, if_pos hW, Set.indicator_of_mem hW_mem, le_refl]
        · simp only [g_ind, if_neg hW]
          exact Set.indicator_nonneg (fun _ _ => zero_le_one) W
      have hg_int : Integrable g_ind (stdGaussMat r p) := by
        let S_open : Set (Fin r → Fin p → ℝ) :=
          ⋂ j : Fin r,
            (fun W : Fin r → Fin p → ℝ =>
              x + actOrth O (embedFirst d p hp
                (σ • matVecApply (psdSqrt Q)
                  (fun k c => ∑ m : Fin r, UQ_orth.1 k m * W m c) j))) ⁻¹'
              Metric.ball (0 : Euc d) 1
        have hS_open : IsOpen S_open := by
          refine isOpen_iInter_of_finite fun j => Metric.isOpen_ball.preimage ?_
          let L : (Fin r → Fin p → ℝ) →ₗ[ℝ] Euc d :=
            { toFun := fun W => actOrth O (embedFirst d p hp
                (σ • matVecApply (psdSqrt Q)
                  (fun k c => ∑ m : Fin r, UQ_orth.1 k m * W m c) j))
              map_add' := fun W₁ W₂ => by
                have hmv :
                    matVecApply (psdSqrt Q)
                      (fun k c => ∑ m : Fin r, UQ_orth.1 k m * (W₁ + W₂) m c) j =
                    matVecApply (psdSqrt Q)
                      (fun k c => ∑ m : Fin r, UQ_orth.1 k m * W₁ m c) j +
                    matVecApply (psdSqrt Q)
                      (fun k c => ∑ m : Fin r, UQ_orth.1 k m * W₂ m c) j := by
                  ext c
                  simp only [matVecApply, PiLp.add_apply, Pi.add_apply, mul_add,
                    Finset.sum_add_distrib]
                rw [hmv, smul_add, embedFirst_add, actOrth_add]
              map_smul' := fun t W => by
                have hmv :
                    matVecApply (psdSqrt Q)
                      (fun k c => ∑ m : Fin r, UQ_orth.1 k m * (t • W) m c) j =
                    t • matVecApply (psdSqrt Q)
                      (fun k c => ∑ m : Fin r, UQ_orth.1 k m * W m c) j := by
                  ext c
                  simp only [matVecApply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul,
                    Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ =>
                    Finset.sum_congr rfl fun m _ => by ring
                rw [hmv, smul_comm, embedFirst_smul, actOrth_smul]
                rfl }
          exact continuous_const.add L.continuous_of_finiteDimensional
        have hg_eq : g_ind = S_open.indicator (fun _ => (1 : ℝ)) := by
          ext W
          by_cases h : ∀ j : Fin r,
              x + actOrth O (embedFirst d p hp
                (σ • matVecApply (psdSqrt Q)
                  (fun k c => ∑ m : Fin r, UQ_orth.1 k m * W m c) j)) ∈
                Metric.ball (0 : Euc d) 1
          · have hmem : W ∈ S_open := Set.mem_iInter.mpr h
            simp only [g_ind, Set.indicator, if_pos h, if_pos hmem]
          · have hmem : W ∉ S_open := fun hw => h (Set.mem_iInter.mp hw)
            simp only [g_ind, Set.indicator, if_neg h, if_neg hmem]
        have hg_meas : Measurable g_ind := by
          rw [hg_eq]
          exact measurable_const.indicator hS_open.measurableSet
        exact Integrable.of_bound hg_meas.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun W => by dsimp only [g_ind]; split_ifs <;> norm_num)
      have hBbox_int : Integrable (Bbox.indicator (fun _ => (1 : ℝ))) (stdGaussMat r p) :=
        Integrable.of_bound (measurable_const.indicator hBbox_meas).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun W => by
            by_cases h : W ∈ Bbox <;> simp [h])
      have hBbox_int_eq :
          (∫ W : Fin r → Fin p → ℝ, Bbox.indicator (fun _ => (1 : ℝ)) W ∂(stdGaussMat r p)) =
          ((stdGaussMat r p) Bbox).toReal := by
        rw [integral_indicator hBbox_meas]
        simp [Measure.real]
      calc (∫ W : Fin r → Fin p → ℝ, g_ind W ∂(stdGaussMat r p))
          ≤ ∫ W : Fin r → Fin p → ℝ, Bbox.indicator (fun _ => (1 : ℝ)) W ∂(stdGaussMat r p) :=
            integral_mono hg_int hBbox_int hg_le
        _ = ((stdGaussMat r p) Bbox).toReal := hBbox_int_eq
        _ ≤ (Cg * M / σ) ^ (p * Q.rank) := hBbox_bound
    have hO_le : ∀ O : OrthGroup d,
        (∫ x in Metric.ball (0 : Euc d) 1,
          ∫ W : Fin r → Fin p → ℝ,
            (if ∀ j : Fin r,
                x + actOrth O (embedFirst d p hp (σ • matVecApply (psdSqrt Q) W j)) ∈
                  Metric.ball (0 : Euc d) 1
              then (1 : ℝ) else 0)
          ∂(stdGaussMat r p)
        ∂volume) ≤ (Cg * M / σ) ^ (p * Q.rank) * vol (Metric.ball (0 : Euc d) 1) := by
      intro O
      have h1 := integral_le_of_nonneg_le_const
        (μ := volume.restrict (Metric.ball (0 : Euc d) 1))
        (C := (Cg * M / σ) ^ (p * Q.rank))
        (Filter.Eventually.of_forall fun x => integral_nonneg fun W => by split_ifs <;> norm_num)
        ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun x hx => hW_bound O x hx)
      simpa [vol, Measure.restrict_apply_univ] using h1
    have hO_nonneg : ∀ O : OrthGroup d,
        0 ≤ ∫ x in Metric.ball (0 : Euc d) 1,
          ∫ W : Fin r → Fin p → ℝ,
            (if ∀ j : Fin r,
                x + actOrth O (embedFirst d p hp (σ • matVecApply (psdSqrt Q) W j)) ∈
                  Metric.ball (0 : Euc d) 1
              then (1 : ℝ) else 0)
          ∂(stdGaussMat r p)
        ∂volume := fun O =>
      integral_nonneg fun x => integral_nonneg fun W => by split_ifs <;> norm_num
    have htot := integral_le_of_nonneg_le_const (μ := haarProbOd d)
      (C := (Cg * M / σ) ^ (p * Q.rank) * vol (Metric.ball (0 : Euc d) 1))
      (Filter.Eventually.of_forall hO_nonneg) (Filter.Eventually.of_forall hO_le)
    simp only [measure_univ, ENNReal.toReal_one, mul_one] at htot
    have hscaled : scaledOverlap p hp Q σ (Metric.ball (0 : Euc d) 1) ≤
        (Cg * M / σ) ^ (p * Q.rank) := by
      unfold scaledOverlap
      calc (vol (Metric.ball (0 : Euc d) 1))⁻¹ * _
          ≤ (vol (Metric.ball (0 : Euc d) 1))⁻¹ *
              ((Cg * M / σ) ^ (p * Q.rank) * vol (Metric.ball (0 : Euc d) 1)) :=
            mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr (le_of_lt hvol_pos))
        _ = (Cg * M / σ) ^ (p * Q.rank) := by
            rw [mul_comm ((Cg * M / σ) ^ (p * Q.rank)), ← mul_assoc,
                inv_mul_cancel₀ (ne_of_gt hvol_pos), one_mul]
    calc σ ^ (p * Q.rank) * scaledOverlap p hp Q σ (Metric.ball (0 : Euc d) 1)
        ≤ σ ^ (p * Q.rank) * (Cg * M / σ) ^ (p * Q.rank) :=
          mul_le_mul_of_nonneg_left hscaled (pow_nonneg (le_of_lt hσ) _)
      _ = (σ * (Cg * M / σ)) ^ (p * Q.rank) := (mul_pow _ _ _).symm
      _ = (Cg * M) ^ (p * Q.rank) := by
          rw [mul_div_cancel₀ _ (ne_of_gt hσ)]

private lemma exists_nonzero_minor
    {d p : ℕ} (X : Matrix (Fin d) (Fin p) ℝ) (hXtX : Xᵀ * X = 1) :
    ∃ f : Fin p → Fin d, (X.submatrix f id).det ≠ 0 := by
  have hind : ∀ m : ℕ, m ≤ p → ∃ f : Fin m → Fin d, LinearIndependent ℝ (fun j : Fin m => X (f j)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨Fin.elim0, Fintype.linearIndependent_iff.mpr fun _ _ j => Fin.elim0 j⟩
    | succ m ih =>
      intro hmp
      obtain ⟨f, hli⟩ := ih (Nat.le_of_succ_le hmp)
      let T : (Fin m → ℝ) →ₗ[ℝ] (Fin p → ℝ) :=
        { toFun := fun g => ∑ j : Fin m, g j • X (f j)
          map_add' := fun g₁ g₂ => by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun c g => by simp [Finset.smul_sum, mul_smul] }
      let W : Submodule ℝ (Fin p → ℝ) := LinearMap.range T
      have hex : ∃ a : Fin d, X a ∉ W := by
        by_contra hall
        push_neg at hall
        have hT_inj : Function.Injective T := by
          intro g₁ g₂ hEq
          have h0 : ∑ j : Fin m, (g₁ j - g₂ j) • X (f j) = 0 := by
            have hsub : T (g₁ - g₂) = 0 := by rw [map_sub, hEq, sub_self]
            simpa [T] using hsub
          have hzero := Fintype.linearIndependent_iff.mp hli (fun j => g₁ j - g₂ j) h0
          funext j
          exact sub_eq_zero.mp (hzero j)
        have hT_surj : Function.Surjective T := by
          intro y
          have hy_mem : y ∈ W := by
            have hy : y = ∑ a : Fin d, (X *ᵥ y) a • X a := by
              ext c
              have h1 : ((Xᵀ * X) *ᵥ y) c = y c := by rw [hXtX, Matrix.one_mulVec]
              rw [← h1, ← Matrix.mulVec_mulVec]
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
                Pi.smul_apply, smul_eq_mul]
              refine Finset.sum_congr rfl fun a _ => mul_comm _ _
            rw [hy]
            exact Submodule.sum_mem W fun a _ => Submodule.smul_mem W _ (hall a)
          exact hy_mem
        let eT : (Fin m → ℝ) ≃ₗ[ℝ] (Fin p → ℝ) := LinearEquiv.ofBijective T ⟨hT_inj, hT_surj⟩
        have hdim : Module.finrank ℝ (Fin m → ℝ) = Module.finrank ℝ (Fin p → ℝ) := eT.finrank_eq
        rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hdim
        omega
      obtain ⟨a, ha_notmem⟩ := hex
      refine ⟨Fin.cons a f, Fintype.linearIndependent_iff.mpr fun g hg => ?_⟩
      have hsplit : g 0 • X a + ∑ j : Fin m, g j.succ • X (f j) = 0 := by
        simpa [Fin.sum_univ_succ] using hg
      have hg0 : g 0 = 0 := by
        by_contra hg0_ne
        have hsum_mem : (∑ j : Fin m, g j.succ • X (f j)) ∈ W :=
          ⟨fun j => g j.succ, rfl⟩
        have hXa_eq : X a = (-(g 0)⁻¹) • ∑ j : Fin m, g j.succ • X (f j) := by
          have h1 : g 0 • X a = -(∑ j : Fin m, g j.succ • X (f j)) :=
            eq_neg_of_add_eq_zero_left hsplit
          calc X a = (g 0)⁻¹ • (g 0 • X a) := by rw [smul_smul, inv_mul_cancel₀ hg0_ne, one_smul]
            _ = (g 0)⁻¹ • (-(∑ j : Fin m, g j.succ • X (f j))) := by rw [h1]
            _ = (-(g 0)⁻¹) • ∑ j : Fin m, g j.succ • X (f j) := by rw [smul_neg, neg_smul]
        exact ha_notmem (hXa_eq ▸ Submodule.smul_mem W _ hsum_mem)
      have htail : ∑ j : Fin m, g j.succ • X (f j) = 0 := by
        simpa [hg0] using hsplit
      have hg_succ : ∀ j : Fin m, g j.succ = 0 := Fintype.linearIndependent_iff.mp hli _ htail
      intro j
      exact Fin.cases hg0 hg_succ j
  obtain ⟨f, hli⟩ := hind p le_rfl
  refine ⟨f, ?_⟩
  let M : Matrix (Fin p) (Fin p) ℝ := X.submatrix f id
  let L : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ) := Matrix.mulVecLin Mᵀ
  have hL_inj : Function.Injective L := by
    intro u v huv
    have hdiff : L (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hsum : ∑ j : Fin p, (u j - v j) • X (f j) = 0 := by
      ext c
      have h := congrFun hdiff c
      simp only [L, M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.submatrix_apply, id_eq, Pi.sub_apply, Pi.zero_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at h ⊢
      simpa [mul_comm] using h
    have h0 := Fintype.linearIndependent_iff.mp hli (fun j => u j - v j) hsum
    funext j
    exact sub_eq_zero.mp (h0 j)
  have hL_bij : Function.Bijective L :=
    ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
  let eL : (Fin p → ℝ) ≃ₗ[ℝ] (Fin p → ℝ) := LinearEquiv.ofBijective L hL_bij
  have hdetL : LinearMap.det L = M.det := by
    let b := Pi.basisFun ℝ (Fin p)
    rw [← LinearMap.det_toMatrix b]
    have hmat : LinearMap.toMatrix b b L = Mᵀ := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      simp [b, L, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hmat, Matrix.det_transpose]
  have hmul1 : M.det * LinearMap.det eL.symm.toLinearMap = 1 := by
    rw [← hdetL, ← LinearMap.det_comp]
    have hcomp : L.comp eL.symm.toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro v
      exact eL.apply_symm_apply v
    rw [hcomp, LinearMap.det_id]
  exact left_ne_zero_of_mul_eq_one hmul1

private lemma abs_sub_le_of_idx_eq {N : ℕ} (hN : 1 ≤ N) {t₁ t₂ : ℝ}
    (ht₁ : |t₁| ≤ 1) (ht₂ : |t₂| ≤ 1)
    (heq : min (N - 1) (Nat.floor ((t₁ + 1) * (N : ℝ) / 2)) =
           min (N - 1) (Nat.floor ((t₂ + 1) * (N : ℝ) / 2))) :
    |t₁ - t₂| ≤ 2 / (N : ℝ) := by
  set m := min (N - 1) (Nat.floor ((t₁ + 1) * (N : ℝ) / 2))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hcell : ∀ t : ℝ, |t| ≤ 1 →
      min (N - 1) (Nat.floor ((t + 1) * (N : ℝ) / 2)) = m →
      (m : ℝ) ≤ (t + 1) * (N : ℝ) / 2 ∧ (t + 1) * (N : ℝ) / 2 ≤ (m : ℝ) + 1 := by
    intro t ht hm
    have ht_lo : -1 ≤ t := (abs_le.mp ht).1
    have ht_hi : t ≤ 1 := (abs_le.mp ht).2
    set y : ℝ := (t + 1) * (N : ℝ) / 2
    have hy0 : 0 ≤ y := div_nonneg (mul_nonneg (by linarith) (le_of_lt hN_pos)) zero_le_two
    have hyN : y ≤ (N : ℝ) := by dsimp only [y]; nlinarith
    refine ⟨?_, ?_⟩
    · have hm_le : m ≤ Nat.floor y := by rw [← hm]; exact min_le_right _ _
      exact le_trans (Nat.cast_le.mpr hm_le) (Nat.floor_le hy0)
    · by_cases hfl : Nat.floor y < N - 1
      · have hm_eq : m = Nat.floor y := by rw [← hm]; exact min_eq_right (Nat.le_of_lt hfl)
        rw [hm_eq]
        exact le_of_lt (Nat.lt_floor_add_one y)
      · have hm_eq : m = N - 1 := by rw [← hm]; exact min_eq_left (not_lt.mp hfl)
        rw [hm_eq, Nat.cast_sub hN, Nat.cast_one]
        linarith
  have h1 := hcell t₁ ht₁ rfl
  have h2 := hcell t₂ ht₂ heq.symm
  have hdiff : |(t₁ - t₂) * ((N : ℝ) / 2)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [abs_mul, abs_of_pos (div_pos hN_pos two_pos)] at hdiff
  rw [le_div_iff₀ hN_pos]
  linarith

open Classical in
private lemma haarProbOd_offdiag_lower
    {d p : ℕ} (hp1 : 1 ≤ p) (hpd : p < d) :
    ∃ c_G : ℝ, 0 < c_G ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ENNReal.ofReal (c_G * δ ^ (p * (d - p))) ≤
          haarProbOd d {O : OrthGroup d | ∀ i j : Fin d, p ≤ i.1 → j.1 < p → |O.1 i j| < δ} := by
  haveI : IsProbabilityMeasure (haarProbOd d) := haarProbOd_isProb d
  have hd : 1 ≤ d := by omega
  have hp : p ≤ d := le_of_lt hpd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  let C_cov : ℝ := (d : ℝ) ^ p * (4 * (d : ℝ) * (p : ℝ) + 1) ^ (p * (d - p))
  have hC_cov_pos : 0 < C_cov := by positivity
  refine ⟨C_cov⁻¹, inv_pos.mpr hC_cov_pos, fun δ hδ_pos hδ_le => ?_⟩
  let S_δ : Set (OrthGroup d) :=
    {O : OrthGroup d | ∀ i j : Fin d, p ≤ i.1 → j.1 < p → |O.1 i j| < δ}
  let η : ℝ := δ / (2 * (d : ℝ) * (p : ℝ))
  have hη_pos : 0 < η := by positivity
  let N : ℕ := Nat.ceil (2 / η)
  have hN_ge : 2 / η ≤ (N : ℝ) := Nat.le_ceil (2 / η)
  have hN_pos : 1 ≤ N := by
    have h0 : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp h0)
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2N_le : 2 / (N : ℝ) ≤ η := by
    rw [div_le_iff₀ hN_real_pos]
    have h2 : 2 ≤ (N : ℝ) * η := (div_le_iff₀ hη_pos).mp hN_ge
    linarith
  have hN_le : (N : ℝ) ≤ (4 * (d : ℝ) * (p : ℝ) + 1) / δ := by
    have hlt : (N : ℝ) < 2 / η + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2η : 2 / η = 4 * (d : ℝ) * (p : ℝ) / δ := by
      dsimp only [η]
      field_simp [ne_of_gt hδ_pos, ne_of_gt hd_pos, ne_of_gt hp_pos]
      ring
    have h1δ : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ_pos).mpr hδ_le
    rw [h2η] at hlt
    have hsum : 4 * (d : ℝ) * (p : ℝ) / δ + 1 / δ = (4 * (d : ℝ) * (p : ℝ) + 1) / δ := by ring
    linarith
  let idx : ℝ → Fin N := fun t => ⟨min (N - 1) (Nat.floor ((t + 1) * (N : ℝ) / 2)), by omega⟩
  let Cell := {f : Fin p → Fin d // Function.Injective f} × (Fin (d - p) → Fin p → Fin N)
  have hcompl_card : ∀ f : {f : Fin p → Fin d // Function.Injective f},
      Fintype.card {a : Fin d // a ∉ Finset.univ.image f.1} = d - p := by
    intro f
    rw [Fintype.card_subtype]
    have hdisj : Disjoint (Finset.univ.image f.1)
        (Finset.univ.filter (fun a : Fin d => a ∉ Finset.univ.image f.1)) :=
      Finset.disjoint_left.mpr fun a ha hna => (Finset.mem_filter.mp hna).2 ha
    have hunion : Finset.univ.image f.1 ∪
        Finset.univ.filter (fun a : Fin d => a ∉ Finset.univ.image f.1) = Finset.univ := by
      ext a
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Classical.em _
    have hsum := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ f.2,
        Finset.card_fin, Finset.card_fin] at hsum
    omega
  let e_compl : ∀ f : {f : Fin p → Fin d // Function.Injective f},
      Fin (d - p) ≃ {a : Fin d // a ∉ Finset.univ.image f.1} := fun f =>
    (Fintype.equivFinOfCardEq (hcompl_card f)).symm
  have hchart : ∀ O : OrthGroup d,
      ∃ (f : {f : Fin p → Fin d // Function.Injective f}) (B : Matrix (Fin d) (Fin p) ℝ),
        let X : Matrix (Fin d) (Fin p) ℝ :=
          Matrix.of fun a c => O.1 a ⟨c.1, lt_of_lt_of_le c.2 hp⟩
        (X.submatrix f.1 id).det ≠ 0 ∧
        B = X * (X.submatrix f.1 id)⁻¹ ∧
        B * (X.submatrix f.1 id) = X ∧
        (∀ j l : Fin p, B (f.1 j) l = (1 : Matrix (Fin p) (Fin p) ℝ) j l) ∧
        (∀ a : Fin d, ∀ l : Fin p, |B a l| ≤ 1) := by
    intro O
    let X : Matrix (Fin d) (Fin p) ℝ :=
      Matrix.of fun a c => O.1 a ⟨c.1, lt_of_lt_of_le c.2 hp⟩
    have hXtX : Xᵀ * X = 1 := by
      ext c₁ c₂
      have h := congrFun (congrFun (orthGroup_transpose_mul O)
        ⟨c₁.1, lt_of_lt_of_le c₁.2 hp⟩) ⟨c₂.1, lt_of_lt_of_le c₂.2 hp⟩
      simp only [X, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
        Fin.mk.injEq] at h ⊢
      simpa [Fin.ext_iff] using h
    obtain ⟨f₀, hf₀⟩ := exists_nonzero_minor X hXtX
    have hne : (Finset.univ : Finset (Fin p → Fin d)).Nonempty := ⟨f₀, Finset.mem_univ _⟩
    obtain ⟨f, _, hf_max⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Fin p → Fin d)) (fun g => |(X.submatrix g id).det|) hne
    let M : Matrix (Fin p) (Fin p) ℝ := X.submatrix f id
    have hM_det_pos : 0 < |M.det| :=
      lt_of_lt_of_le (abs_pos.mpr hf₀) (hf_max f₀ (Finset.mem_univ _))
    have hM_det : M.det ≠ 0 := abs_pos.mp hM_det_pos
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ hfeq
      by_contra hne_j
      have hupd : M = M.updateRow j₁ (M j₂) := by
        ext j c
        by_cases hj : j = j₁
        · subst hj
          simp [M, Matrix.updateRow_apply, Matrix.submatrix_apply, hfeq]
        · simp [Matrix.updateRow_apply, hj]
      have hdet0 : M.det = 0 := by
        rw [hupd]
        exact Matrix.det_updateRow_eq_zero (by simp [hne_j, Ne.symm hne_j])
      exact hM_det hdet0
    let B : Matrix (Fin d) (Fin p) ℝ := X * M⁻¹
    have hBM : B * M = X := by
      dsimp only [B]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM_det), Matrix.mul_one]
    have hB_on_f : ∀ j l : Fin p, B (f j) l = (1 : Matrix (Fin p) (Fin p) ℝ) j l := by
      intro j l
      have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM_det)
      have h := congrFun (congrFun hMM j) l
      simpa [B, M, Matrix.mul_apply, Matrix.submatrix_apply] using h
    have hB_le : ∀ (a : Fin d) (l : Fin p), |B a l| ≤ 1 := by
      intro a l
      have hupd_eq : X.submatrix (Function.update f l a) id = M.updateRow l (X a) := by
        ext j c
        by_cases hj : j = l
        · subst hj
          simp [M, Matrix.submatrix_apply, Matrix.updateRow_apply]
        · simp [M, Matrix.submatrix_apply, Matrix.updateRow_apply, Function.update_of_ne hj, hj]
      have hrow_a : X a = ∑ l' : Fin p, B a l' • M l' := by
        ext c
        have h := congrFun (congrFun hBM a) c
        simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
        exact h.symm
      have hzero : (M.updateRow l 0).det = 0 := by
        have h0 : (0 : Fin p → ℝ) = (0 : ℝ) • (0 : Fin p → ℝ) := by simp
        rw [h0, Matrix.det_updateRow_smul, zero_mul]
      have hdet_sum : ∀ (s : Finset (Fin p)) (g : Fin p → Fin p → ℝ),
          (M.updateRow l (∑ l' ∈ s, g l')).det = ∑ l' ∈ s, (M.updateRow l (g l')).det := by
        intro s g
        induction s using Finset.cons_induction with
        | empty => simp [hzero]
        | cons b s hb ih =>
          rw [Finset.sum_cons, Matrix.det_updateRow_add, ih, Finset.sum_cons]
      have hdet_upd : (M.updateRow l (X a)).det = B a l * M.det := by
        rw [hrow_a, hdet_sum]
        have hterm : ∀ l' : Fin p,
            (M.updateRow l (B a l' • M l')).det = if l' = l then B a l * M.det else 0 := by
          intro l'
          rw [Matrix.det_updateRow_smul]
          by_cases hll : l' = l
          · subst hll
            have hself : M.updateRow l' (M l') = M := by
              ext j c
              by_cases hj : j = l' <;> simp [Matrix.updateRow_apply, hj]
            rw [hself, if_pos rfl]
          · rw [Matrix.det_updateRow_eq_zero (by simp [hll, Ne.symm hll]), mul_zero, if_neg hll]
        simp_rw [hterm]
        simp
      have hle_max : |B a l| * |M.det| ≤ |M.det| := by
        rw [← abs_mul, ← hdet_upd, ← hupd_eq]
        exact hf_max (Function.update f l a) (Finset.mem_univ _)
      nlinarith
    exact ⟨⟨f, hf_inj⟩, B, hM_det, rfl, hBM, hB_on_f, hB_le⟩
  let f_of : OrthGroup d → {f : Fin p → Fin d // Function.Injective f} := fun O =>
    Classical.choose (hchart O)
  let B_of : OrthGroup d → Matrix (Fin d) (Fin p) ℝ := fun O =>
    Classical.choose (Classical.choose_spec (hchart O))
  have hB_spec : ∀ O : OrthGroup d,
      let X : Matrix (Fin d) (Fin p) ℝ :=
        Matrix.of fun a c => O.1 a ⟨c.1, lt_of_lt_of_le c.2 hp⟩
      (X.submatrix (f_of O).1 id).det ≠ 0 ∧
      B_of O = X * (X.submatrix (f_of O).1 id)⁻¹ ∧
      B_of O * (X.submatrix (f_of O).1 id) = X ∧
      (∀ j l : Fin p, B_of O ((f_of O).1 j) l = (1 : Matrix (Fin p) (Fin p) ℝ) j l) ∧
      (∀ a : Fin d, ∀ l : Fin p, |B_of O a l| ≤ 1) := fun O =>
    Classical.choose_spec (Classical.choose_spec (hchart O))
  let cell : OrthGroup d → Cell := fun O =>
    (f_of O, fun m l => idx (B_of O (e_compl (f_of O) m).1 l))
  have hclose : ∀ O₁ O₂ : OrthGroup d, cell O₁ = cell O₂ → O₁⁻¹ * O₂ ∈ S_δ := by
    intro O₁ O₂ hceq
    have hf_eq : f_of O₁ = f_of O₂ := congrArg Prod.fst hceq
    have hB_diff : ∀ (a : Fin d) (l : Fin p), |B_of O₂ a l - B_of O₁ a l| ≤ η := by
      intro a l
      by_cases ha : a ∈ Finset.univ.image (f_of O₁).1
      · rw [Finset.mem_image] at ha
        obtain ⟨j, _, rfl⟩ := ha
        have h1 := (hB_spec O₁).2.2.2.1 j l
        have h2 : B_of O₂ ((f_of O₁).1 j) l = (1 : Matrix (Fin p) (Fin p) ℝ) j l := by
          rw [hf_eq]
          exact (hB_spec O₂).2.2.2.1 j l
        rw [h1, h2, sub_self, abs_zero]
        exact le_of_lt hη_pos
      · let m : Fin (d - p) := (e_compl (f_of O₁)).symm ⟨a, ha⟩
        have hm_val : (e_compl (f_of O₁) m).1 = a := by
          dsimp only [m]
          simp
        have hidx_eq : idx (B_of O₁ a l) = idx (B_of O₂ a l) := by
          have h2 := congrFun (congrFun (congrArg Prod.snd hceq) m) l
          dsimp only [cell] at h2
          rw [hm_val] at h2
          have h2' : (e_compl (f_of O₂) m).1 = a := by
            rw [← hf_eq]
            exact hm_val
          rw [h2'] at h2
          exact h2
        have hval_eq : min (N - 1) (Nat.floor ((B_of O₂ a l + 1) * (N : ℝ) / 2)) =
            min (N - 1) (Nat.floor ((B_of O₁ a l + 1) * (N : ℝ) / 2)) :=
          (congrArg Fin.val hidx_eq).symm
        exact le_trans
          (abs_sub_le_of_idx_eq hN_pos ((hB_spec O₂).2.2.2.2 a l) ((hB_spec O₁).2.2.2.2 a l) hval_eq)
          h2N_le
    intro i j hi hj
    let X₁ : Matrix (Fin d) (Fin p) ℝ :=
      Matrix.of fun a c => O₁.1 a ⟨c.1, lt_of_lt_of_le c.2 hp⟩
    let X₂ : Matrix (Fin d) (Fin p) ℝ :=
      Matrix.of fun a c => O₂.1 a ⟨c.1, lt_of_lt_of_le c.2 hp⟩
    let u : Fin p → ℝ := fun l => X₂ ((f_of O₂).1 l) ⟨j.1, hj⟩
    have hu_le : ∀ l : Fin p, |u l| ≤ 1 := fun l => orthGroup_entry_abs_le_one O₂ _ _
    have hO2_col : ∀ a : Fin d, O₂.1 a j = ∑ l : Fin p, B_of O₂ a l * u l := by
      intro a
      have h := congrFun (congrFun (hB_spec O₂).2.2.1 a) ⟨j.1, hj⟩
      simpa [X₂, u, Matrix.mul_apply, Matrix.submatrix_apply] using h.symm
    let z : Fin p → ℝ := (X₁.submatrix (f_of O₁).1 id)⁻¹.mulVec u
    have horth_w : (∑ a : Fin d, O₁.1 a i * ∑ l : Fin p, B_of O₁ a l * u l) = 0 := by
      have hw : ∀ a : Fin d,
          (∑ l : Fin p, B_of O₁ a l * u l) = ∑ c : Fin p, X₁ a c * z c := by
        intro a
        have hB1 : B_of O₁ = X₁ * (X₁.submatrix (f_of O₁).1 id)⁻¹ := (hB_spec O₁).2.1
        rw [hB1]
        simp only [Matrix.mul_apply, z, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l _ => by ring
      simp_rw [hw]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c _ => ?_
      have hdot : (∑ a : Fin d, O₁.1 a i * X₁ a c) = 0 := by
        have h := congrFun (congrFun (orthGroup_transpose_mul O₁) i) ⟨c.1, lt_of_lt_of_le c.2 hp⟩
        have hne : i ≠ (⟨c.1, lt_of_lt_of_le c.2 hp⟩ : Fin d) := by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp at hv
          omega
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, if_neg hne] at h
        simpa [X₁] using h
      calc (∑ a : Fin d, O₁.1 a i * (X₁ a c * z c))
          = (∑ a : Fin d, O₁.1 a i * X₁ a c) * z c := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => by ring
        _ = 0 := by rw [hdot, zero_mul]
    have hentry : (O₁⁻¹ * O₂).1 i j =
        ∑ a : Fin d, O₁.1 a i * ∑ l : Fin p, (B_of O₂ a l - B_of O₁ a l) * u l := by
      have h1 : (O₁⁻¹ * O₂).1 i j = ∑ a : Fin d, O₁.1 a i * O₂.1 a j := by
        simp [orthGroup_inv_val, Matrix.mul_apply, Matrix.transpose_apply]
      rw [h1, ← sub_zero (∑ a : Fin d, O₁.1 a i * O₂.1 a j), ← horth_w, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hO2_col a, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hentry]
    calc |∑ a : Fin d, O₁.1 a i * ∑ l : Fin p, (B_of O₂ a l - B_of O₁ a l) * u l|
        ≤ ∑ a : Fin d, |O₁.1 a i * ∑ l : Fin p, (B_of O₂ a l - B_of O₁ a l) * u l| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin d, (p : ℝ) * η := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul]
          have hinner : |∑ l : Fin p, (B_of O₂ a l - B_of O₁ a l) * u l| ≤ (p : ℝ) * η := by
            calc |∑ l : Fin p, (B_of O₂ a l - B_of O₁ a l) * u l|
                ≤ ∑ l : Fin p, |(B_of O₂ a l - B_of O₁ a l) * u l| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _ : Fin p, η := by
                  refine Finset.sum_le_sum fun l _ => ?_
                  rw [abs_mul]
                  calc |B_of O₂ a l - B_of O₁ a l| * |u l|
                      ≤ η * 1 := mul_le_mul (hB_diff a l) (hu_le l) (abs_nonneg _) (le_of_lt hη_pos)
                    _ = η := mul_one _
              _ = (p : ℝ) * η := by simp
          calc |O₁.1 a i| * |∑ l : Fin p, (B_of O₂ a l - B_of O₁ a l) * u l|
              ≤ 1 * ((p : ℝ) * η) :=
                mul_le_mul (orthGroup_entry_abs_le_one O₁ a i) hinner (abs_nonneg _) zero_le_one
            _ = (p : ℝ) * η := one_mul _
      _ = (d : ℝ) * ((p : ℝ) * η) := by simp
      _ = δ / 2 := by
          dsimp only [η]
          field_simp [ne_of_gt hd_pos, ne_of_gt hp_pos]
      _ < δ := by linarith
  let T : Cell → Set (OrthGroup d) := fun c =>
    if h : ∃ O₀ : OrthGroup d, cell O₀ = c then
      (orthMulLeftEquiv (Classical.choose h)⁻¹) ⁻¹' S_δ
    else ∅
  have huniv_sub : (Set.univ : Set (OrthGroup d)) ⊆ ⋃ c ∈ (Finset.univ : Finset Cell), T c := by
    intro O _
    rw [Set.mem_iUnion₂]
    refine ⟨cell O, Finset.mem_univ _, ?_⟩
    have hex : ∃ O₀ : OrthGroup d, cell O₀ = cell O := ⟨O, rfl⟩
    simp only [T, dif_pos hex, Set.mem_preimage, orthMulLeftEquiv, MeasurableEquiv.coe_mk,
      Equiv.coe_fn_mk]
    exact hclose (Classical.choose hex) O (Classical.choose_spec hex)
  have hT_le : ∀ c : Cell, haarProbOd d (T c) ≤ haarProbOd d S_δ := by
    intro c
    dsimp only [T]
    split_ifs with h
    · have hmp : MeasurePreserving (orthMulLeftEquiv (Classical.choose h)⁻¹)
          (haarProbOd d) (haarProbOd d) := by
        unfold haarProbOd
        exact measurePreserving_mul_left _ _
      rw [← (orthMulLeftEquiv (Classical.choose h)⁻¹).map_apply, hmp.map_eq]
    · simp
  have hcov : (1 : ℝ≥0∞) ≤ (Fintype.card Cell : ℝ≥0∞) * haarProbOd d S_δ := by
    calc (1 : ℝ≥0∞) = haarProbOd d Set.univ := measure_univ.symm
      _ ≤ haarProbOd d (⋃ c ∈ (Finset.univ : Finset Cell), T c) := measure_mono huniv_sub
      _ ≤ ∑ c ∈ (Finset.univ : Finset Cell), haarProbOd d (T c) :=
            measure_biUnion_finset_le Finset.univ T
      _ ≤ ∑ _ ∈ (Finset.univ : Finset Cell), haarProbOd d S_δ :=
            Finset.sum_le_sum fun c _ => hT_le c
      _ = (Fintype.card Cell : ℝ≥0∞) * haarProbOd d S_δ := by simp
  have hcard_nat : Fintype.card Cell ≤ d ^ p * N ^ (p * (d - p)) := by
    dsimp only [Cell]
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul]
    exact Nat.mul_le_mul_right _ (by
      calc Fintype.card {f : Fin p → Fin d // Function.Injective f}
          ≤ Fintype.card (Fin p → Fin d) := Fintype.card_subtype_le _
        _ = d ^ p := by simp)
  have hcard_real : (Fintype.card Cell : ℝ) ≤ C_cov / δ ^ (p * (d - p)) := by
    calc (Fintype.card Cell : ℝ)
        ≤ ((d ^ p * N ^ (p * (d - p)) : ℕ) : ℝ) := Nat.cast_le.mpr hcard_nat
      _ = (d : ℝ) ^ p * (N : ℝ) ^ (p * (d - p)) := by push_cast; rfl
      _ ≤ (d : ℝ) ^ p * ((4 * (d : ℝ) * (p : ℝ) + 1) / δ) ^ (p * (d - p)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact pow_le_pow_left₀ (le_of_lt hN_real_pos) hN_le _
      _ = C_cov / δ ^ (p * (d - p)) := by
          dsimp only [C_cov]
          rw [div_pow, mul_div_assoc]
  have hcard_le : (Fintype.card Cell : ℝ≥0∞) ≤ ENNReal.ofReal (C_cov / δ ^ (p * (d - p))) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hcard_real
  have hmul1 : ENNReal.ofReal (C_cov⁻¹ * δ ^ (p * (d - p))) * (Fintype.card Cell : ℝ≥0∞) ≤ 1 := by
    calc ENNReal.ofReal (C_cov⁻¹ * δ ^ (p * (d - p))) * (Fintype.card Cell : ℝ≥0∞)
        ≤ ENNReal.ofReal (C_cov⁻¹ * δ ^ (p * (d - p))) *
            ENNReal.ofReal (C_cov / δ ^ (p * (d - p))) :=
          mul_le_mul_of_nonneg_left hcard_le zero_le
      _ = ENNReal.ofReal ((C_cov⁻¹ * δ ^ (p * (d - p))) * (C_cov / δ ^ (p * (d - p)))) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal 1 := by
          congr 1
          field_simp [ne_of_gt hC_cov_pos, ne_of_gt (pow_pos hδ_pos (p * (d - p)))]
      _ = 1 := ENNReal.ofReal_one
  calc ENNReal.ofReal (C_cov⁻¹ * δ ^ (p * (d - p)))
      = ENNReal.ofReal (C_cov⁻¹ * δ ^ (p * (d - p))) * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal (C_cov⁻¹ * δ ^ (p * (d - p))) *
          ((Fintype.card Cell : ℝ≥0∞) * haarProbOd d S_δ) :=
        mul_le_mul_of_nonneg_left hcov zero_le
    _ = (ENNReal.ofReal (C_cov⁻¹ * δ ^ (p * (d - p))) * (Fintype.card Cell : ℝ≥0∞)) *
          haarProbOd d S_δ := (mul_assoc _ _ _).symm
    _ ≤ 1 * haarProbOd d S_δ := mul_le_mul_of_nonneg_right hmul1 zero_le
    _ = haarProbOd d S_δ := one_mul _

private lemma ellipsoid_half_add_mem
    {d p : ℕ} {L b : ℝ} {x y : Euc d}
    (hx : x ∈ dilateSet (1 / 2 : ℝ) (ellipsoid d p L b))
    (hy : y ∈ dilateSet (1 / 2 : ℝ) (ellipsoid d p L b)) :
    x + y ∈ ellipsoid d p L b := by
  have hx' : (∑ i : Fin d, if i.1 < p then ((2 * x i) / L) ^ 2 else ((2 * x i) / b) ^ 2) < 1 := by
    simpa [dilateSet, ellipsoid] using hx
  have hy' : (∑ i : Fin d, if i.1 < p then ((2 * y i) / L) ^ 2 else ((2 * y i) / b) ^ 2) < 1 := by
    simpa [dilateSet, ellipsoid] using hy
  change (∑ i : Fin d, if i.1 < p then ((x + y) i / L) ^ 2 else ((x + y) i / b) ^ 2) < 1
  have hterm : ∀ i : Fin d,
      (if i.1 < p then ((x + y) i / L) ^ 2 else ((x + y) i / b) ^ 2) ≤
      (if i.1 < p then ((2 * x i) / L) ^ 2 else ((2 * x i) / b) ^ 2) / 2 +
      (if i.1 < p then ((2 * y i) / L) ^ 2 else ((2 * y i) / b) ^ 2) / 2 := by
    intro i
    by_cases hi : i.1 < p
    · simp only [hi, ↓reduceIte, PiLp.add_apply]
      have hsq : 0 ≤ ((x i - y i) / L) ^ 2 := sq_nonneg _
      have hid : ((2 * x i) / L) ^ 2 / 2 + ((2 * y i) / L) ^ 2 / 2 - ((x i + y i) / L) ^ 2 =
          ((x i - y i) / L) ^ 2 := by ring
      linarith
    · simp only [hi, ↓reduceIte, PiLp.add_apply]
      have hsq : 0 ≤ ((x i - y i) / b) ^ 2 := sq_nonneg _
      have hid : ((2 * x i) / b) ^ 2 / 2 + ((2 * y i) / b) ^ 2 / 2 - ((x i + y i) / b) ^ 2 =
          ((x i - y i) / b) ^ 2 := by ring
      linarith
  calc (∑ i : Fin d, if i.1 < p then ((x + y) i / L) ^ 2 else ((x + y) i / b) ^ 2)
      ≤ ∑ i : Fin d,
          ((if i.1 < p then ((2 * x i) / L) ^ 2 else ((2 * x i) / b) ^ 2) / 2 +
           (if i.1 < p then ((2 * y i) / L) ^ 2 else ((2 * y i) / b) ^ 2) / 2) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ i : Fin d, if i.1 < p then ((2 * x i) / L) ^ 2 else ((2 * x i) / b) ^ 2) / 2 +
        (∑ i : Fin d, if i.1 < p then ((2 * y i) / L) ^ 2 else ((2 * y i) / b) ^ 2) / 2 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
    _ < 1 / 2 + 1 / 2 := add_lt_add (by linarith) (by linarith)
    _ = 1 := by norm_num

open Classical in
private lemma scaledOverlap_ellipsoid_lower
    {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (Q : Matrix (Fin r) (Fin r) ℝ) (hQ : Q.PosSemidef)
    (p : ℕ) (hp1 : 1 ≤ p) (hpd : p < d) (hrank : d < Q.rank) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ L : ℝ, 1 ≤ L →
        ∀ σ : ℝ, max 1 (c₁ * L) ≤ σ →
          c₂ * L ^ (p * (Q.rank - d)) ≤
            σ ^ (p * Q.rank) *
              scaledOverlap p (le_of_lt hpd) Q σ
                (ellipsoid d p L (L ^ (-(p : ℝ) / ((d - p : ℕ) : ℝ)))) := by
  haveI : IsProbabilityMeasure (haarProbOd d) := haarProbOd_isProb d
  haveI : IsProbabilityMeasure (stdGaussMat r p) := stdGaussMat_isProb r p
  have hp : p ≤ d := le_of_lt hpd
  obtain ⟨c_G, hc_G_pos, hhaar⟩ := haarProbOd_offdiag_lower hp1 hpd
  let UQ_mat : Matrix (Fin r) (Fin r) ℝ :=
    (hQ.isHermitian.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  let D : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.diagonal (fun i : Fin r => Real.sqrt (hQ.isHermitian.eigenvalues i))
  have hpsd : psdSqrt Q = UQ_mat * D * UQ_matᵀ := by
    unfold psdSqrt; rw [dif_pos hQ]
  have hUQ_mul : UQ_mat * UQ_matᵀ = 1 := by
    have h := (Unitary.mem_iff.mp hQ.isHermitian.eigenvectorUnitary.2).2
    rwa [real_matrix_star_eq_transpose] at h
  have hUQ_tmul : UQ_matᵀ * UQ_mat = 1 := by
    have h := (Unitary.mem_iff.mp hQ.isHermitian.eigenvectorUnitary.2).1
    rwa [real_matrix_star_eq_transpose] at h
  let UQ_orth : OrthGroup r :=
    ⟨UQ_mat, (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mpr hUQ_mul⟩
  have hpsd_mul : psdSqrt Q * UQ_mat = UQ_mat * D := by
    calc psdSqrt Q * UQ_mat = UQ_mat * D * UQ_matᵀ * UQ_mat := by rw [hpsd]
      _ = UQ_mat * D * (UQ_matᵀ * UQ_mat) := by simp [Matrix.mul_assoc]
      _ = UQ_mat * D := by rw [hUQ_tmul, Matrix.mul_one]
  let K_Q : ℝ := 1 + ∑ m : Fin r, Real.sqrt (hQ.isHermitian.eigenvalues m)
  have hKQ_ge1 : 1 ≤ K_Q := by
    have hsum0 : 0 ≤ ∑ m : Fin r, Real.sqrt (hQ.isHermitian.eigenvalues m) :=
      Finset.sum_nonneg fun m _ => Real.sqrt_nonneg _
    linarith
  have hKQ_pos : 0 < K_Q := by linarith
  let c_g : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(2 : ℝ)⁻¹)
  have hc_g_pos : 0 < c_g :=
    mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos))) (Real.exp_pos _)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let c_w : ℝ := (2 * c_g / (4 * (d : ℝ) ^ 2 * K_Q)) ^ (p * Q.rank)
  have hc_w_pos : 0 < c_w := by positivity
  let c₂ : ℝ := c_G * (1 / 2 : ℝ) ^ d * c_w
  have hc₂_pos : 0 < c₂ := by positivity
  refine ⟨1, c₂, zero_lt_one, hc₂_pos, fun L hL1 σ hσ_ge => ?_⟩
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hσ_ge)
  have hL_le_σ : L ≤ σ := by simpa using le_trans (le_max_right _ _) hσ_ge
  set b : ℝ := L ^ (-(p : ℝ) / ((d - p : ℕ) : ℝ))
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hL_pos _
  have hb_le1 : b ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hL1
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg p)) (Nat.cast_nonneg _))
  set δ : ℝ := b / L
  have hδ_pos : 0 < δ := div_pos hb_pos hL_pos
  have hδ_le1 : δ ≤ 1 := (div_le_one hL_pos).mpr (le_trans hb_le1 hL1)
  set E : Set (Euc d) := ellipsoid d p L b
  have hE : IsFiniteVolOpen E := (ellipsoid_isFiniteVolOpen_and_equalVolBall hd hp1 hpd hL1).1
  haveI : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hE.2.2⟩
  have hvolE_pos : 0 < vol E := vol_pos_of_isFiniteVolOpen hE
  set E_half : Set (Euc d) := dilateSet (1 / 2 : ℝ) E
  have hE_half_open : IsOpen E_half := (isFiniteVolOpen_dilateSet (by norm_num) hE).1
  have hE_half_sub : E_half ⊆ E := by
    intro x hx
    have hx' : (∑ i : Fin d, if i.1 < p then ((2 * x i) / L) ^ 2 else ((2 * x i) / b) ^ 2) < 1 := by
      simpa [E_half, E, dilateSet, ellipsoid] using hx
    change (∑ i : Fin d, if i.1 < p then (x i / L) ^ 2 else (x i / b) ^ 2) < 1
    have h4 : (∑ i : Fin d, if i.1 < p then (x i / L) ^ 2 else (x i / b) ^ 2) =
        (1 / 4 : ℝ) * ∑ i : Fin d, if i.1 < p then ((2 * x i) / L) ^ 2 else ((2 * x i) / b) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.1 < p <;> simp [hi] <;> ring
    rw [h4]
    linarith
  let N_δ : Set (OrthGroup d) :=
    {O : OrthGroup d | ∀ i j : Fin d, p ≤ i.1 → j.1 < p → |O.1 i j| < δ}
  have hN_open : IsOpen N_δ := by
    have hN_eq : N_δ = ⋂ i : Fin d, ⋂ j : Fin d,
        if p ≤ i.1 ∧ j.1 < p then (fun O : OrthGroup d => |O.1 i j|) ⁻¹' Set.Iio δ else Set.univ := by
      ext O
      simp only [N_δ, Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro h i j
        split_ifs with hij
        · exact h i j hij.1 hij.2
        · trivial
      · intro h i j hi hj
        have h' := h i j
        rw [if_pos ⟨hi, hj⟩] at h'
        exact h'
    rw [hN_eq]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    split_ifs
    · exact isOpen_Iio.preimage (continuous_abs.comp (continuous_orthGroup_entry i j))
    · exact isOpen_univ
  let R_W : ℝ := L / (4 * (d : ℝ) ^ 2 * K_Q * σ)
  have hRW_pos : 0 < R_W := by positivity
  have hRW_le1 : R_W ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 4 * (d : ℝ) ^ 2 * K_Q := by nlinarith
    have hdenom : L ≤ 4 * (d : ℝ) ^ 2 * K_Q * σ := by nlinarith
    exact (div_le_one (by positivity)).mpr hdenom
  let B_inner : Set (Fin r → Fin p → ℝ) :=
    Set.univ.pi fun m : Fin r => Set.univ.pi fun _ : Fin p =>
      if hQ.isHermitian.eigenvalues m ≠ 0 then Set.Icc (-R_W) R_W else Set.univ
  have hB_inner_meas : MeasurableSet B_inner :=
    MeasurableSet.univ_pi fun m => MeasurableSet.univ_pi fun _ => by
      split_ifs
      · exact measurableSet_Icc
      · exact MeasurableSet.univ
  let c_W : ℝ := (2 * c_g * R_W) ^ (p * Q.rank)
  have hcW_nonneg : 0 ≤ c_W := by positivity
  have hB_inner_ge : c_W ≤ ((stdGaussMat r p) B_inner).toReal := by
    have hmeas_ge : ENNReal.ofReal c_W ≤ (stdGaussMat r p) B_inner := by
      unfold stdGaussMat
      dsimp only [B_inner, c_W]
      rw [Measure.pi_pi]
      have hrow : ∀ m : Fin r,
          (if hQ.isHermitian.eigenvalues m ≠ 0 then (ENNReal.ofReal (2 * c_g * R_W)) ^ p else 1) ≤
          (Measure.pi fun _ : Fin p => ProbabilityTheory.gaussianReal 0 1)
            (Set.univ.pi fun _ : Fin p =>
              if hQ.isHermitian.eigenvalues m ≠ 0 then Set.Icc (-R_W) R_W else Set.univ) := by
        intro m
        rw [Measure.pi_pi]
        by_cases hm : hQ.isHermitian.eigenvalues m ≠ 0
        · simp_rw [if_pos hm]
          calc (ENNReal.ofReal (2 * c_g * R_W)) ^ p
              = ∏ _ : Fin p, ENNReal.ofReal (2 * c_g * R_W) := by simp [Finset.prod_const]
            _ ≤ ∏ _ : Fin p, ProbabilityTheory.gaussianReal 0 1 (Set.Icc (-R_W) R_W) :=
                Finset.prod_le_prod' fun _ _ => gaussianReal_Icc_ge (le_of_lt hRW_pos) hRW_le1
        · simp_rw [if_neg hm]
          simp
      calc ENNReal.ofReal ((2 * c_g * R_W) ^ (p * Q.rank))
          = ((ENNReal.ofReal (2 * c_g * R_W)) ^ p) ^ Q.rank := by
              rw [← pow_mul, ← ENNReal.ofReal_pow (by positivity)]
        _ = ∏ m : Fin r,
              (if hQ.isHermitian.eigenvalues m ≠ 0 then (ENNReal.ofReal (2 * c_g * R_W)) ^ p else 1) := by
              rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
              congr 1
              rw [hQ.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
        _ ≤ ∏ m : Fin r, _ := Finset.prod_le_prod' fun m _ => hrow m
    calc c_W = (ENNReal.ofReal c_W).toReal := (ENNReal.toReal_ofReal hcW_nonneg).symm
      _ ≤ ((stdGaussMat r p) B_inner).toReal := ENNReal.toReal_mono (measure_ne_top _ _) hmeas_ge
  let F_sc : (OrthGroup d × Euc d) × (Fin r → Fin p → ℝ) → ℝ := fun z =>
    if ∀ j : Fin r,
        z.1.2 + actOrth z.1.1 (embedFirst d p hp (σ • matVecApply (psdSqrt Q) z.2 j)) ∈ E
      then (1 : ℝ) else 0
  have hF_sc_meas : Measurable F_sc := by
    let S_sc : Set ((OrthGroup d × Euc d) × (Fin r → Fin p → ℝ)) :=
      ⋂ j : Fin r, (fun z : (OrthGroup d × Euc d) × (Fin r → Fin p → ℝ) =>
        z.1.2 + actOrth z.1.1 (embedFirst d p hp (σ • matVecApply (psdSqrt Q) z.2 j))) ⁻¹' E
    have hS_sc_open : IsOpen S_sc := by
      refine isOpen_iInter_of_finite fun j => hE.1.preimage ?_
      have hO_cont : Continuous (fun z : (OrthGroup d × Euc d) × (Fin r → Fin p → ℝ) => z.1.1.1) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
      refine (continuous_snd.comp continuous_fst).add ?_
      have hact_eq :
          (fun z : (OrthGroup d × Euc d) × (Fin r → Fin p → ℝ) =>
            actOrth z.1.1 (embedFirst d p hp (σ • matVecApply (psdSqrt Q) z.2 j))) =
          fun z => WithLp.toLp 2 (fun i : Fin d =>
            ∑ a : Fin d, z.1.1.1 i a *
              if ha : a.1 < p then σ * ∑ k : Fin r, psdSqrt Q j k * z.2 k ⟨a.1, ha⟩ else 0) := by
        funext z
        ext i
        simp only [actOrth, embedFirst, matVecApply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a.1 < p <;> simp [ha]
      rw [hact_eq]
      refine (continuous_toLp d).comp (continuous_pi fun i => ?_)
      refine continuous_finset_sum' Finset.univ _ fun a _ => ?_
      refine ((continuous_apply a).comp ((continuous_apply i).comp hO_cont)).mul ?_
      by_cases ha : a.1 < p
      · simp only [ha, ↓reduceDIte]
        refine continuous_const.mul (continuous_finset_sum' Finset.univ _ fun k _ => ?_)
        exact continuous_const.mul
          ((continuous_apply (⟨a.1, ha⟩ : Fin p)).comp ((continuous_apply k).comp continuous_snd))
      · simp only [ha, ↓reduceDIte]
        exact continuous_const
    have hF_eq : F_sc = S_sc.indicator (fun _ => (1 : ℝ)) := by
      ext z
      by_cases h : ∀ j : Fin r,
          z.1.2 + actOrth z.1.1 (embedFirst d p hp (σ • matVecApply (psdSqrt Q) z.2 j)) ∈ E
      · have hmem : z ∈ S_sc := Set.mem_iInter.mpr h
        simp only [F_sc, Set.indicator, if_pos h, if_pos hmem]
      · have hmem : z ∉ S_sc := fun hm => h (Set.mem_iInter.mp hm)
        simp only [F_sc, Set.indicator, if_neg h, if_neg hmem]
    rw [hF_eq]
    exact measurable_const.indicator hS_sc_open.measurableSet
  have hF_sc_int : Integrable F_sc (((haarProbOd d).prod (volume.restrict E)).prod (stdGaussMat r p)) :=
    Integrable.of_bound hF_sc_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => by dsimp only [F_sc]; split_ifs <;> norm_num)
  have hW_lower : ∀ O ∈ N_δ, ∀ x ∈ E_half,
      c_W ≤ ∫ W : Fin r → Fin p → ℝ, F_sc ((O, x), W) ∂(stdGaussMat r p) := by
    intro O hO x hx
    rw [← integral_leftOrth_stdGaussMat UQ_orth]
    let g_ind : (Fin r → Fin p → ℝ) → ℝ := fun W =>
      F_sc ((O, x), fun k c => ∑ m : Fin r, UQ_orth.1 k m * W m c)
    have hge : ∀ W : Fin r → Fin p → ℝ, B_inner.indicator (fun _ => (1 : ℝ)) W ≤ g_ind W := by
      intro W
      by_cases hW : W ∈ B_inner
      · have hall : ∀ j : Fin r,
            x + actOrth O (embedFirst d p hp
              (σ • matVecApply (psdSqrt Q)
                (fun k c => ∑ m : Fin r, UQ_orth.1 k m * W m c) j)) ∈ E := by
          intro j
          set v : Euc p := σ • matVecApply (psdSqrt Q)
            (fun k c => ∑ m : Fin r, UQ_orth.1 k m * W m c) j
          have hv_coord : ∀ c : Fin p, |v c| ≤ L / (4 * (d : ℝ) ^ 2) := by
            intro c
            have hvc : v c = σ * ∑ m : Fin r,
                UQ_mat j m * Real.sqrt (hQ.isHermitian.eigenvalues m) * W m c := by
              simp only [v, PiLp.smul_apply, smul_eq_mul, matVecApply, UQ_orth]
              congr 1
              have hmul : (∑ k : Fin r, psdSqrt Q j k * ∑ m : Fin r, UQ_mat k m * W m c) =
                  ∑ m : Fin r, (UQ_mat * D) j m * W m c := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun m _ => ?_
                have hjm : (psdSqrt Q * UQ_mat) j m = (UQ_mat * D) j m :=
                  congrFun (congrFun hpsd_mul j) m
                rw [← hjm, Matrix.mul_apply, Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ => by ring
              rw [hmul]
              refine Finset.sum_congr rfl fun m _ => ?_
              simp [D, Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc]
            rw [hvc, abs_mul, abs_of_pos hσ_pos]
            have hsum_le :
                |∑ m : Fin r, UQ_mat j m * Real.sqrt (hQ.isHermitian.eigenvalues m) * W m c| ≤
                  K_Q * R_W := by
              calc |∑ m : Fin r, UQ_mat j m * Real.sqrt (hQ.isHermitian.eigenvalues m) * W m c|
                  ≤ ∑ m : Fin r, |UQ_mat j m * Real.sqrt (hQ.isHermitian.eigenvalues m) * W m c| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ m : Fin r, Real.sqrt (hQ.isHermitian.eigenvalues m) * R_W := by
                    refine Finset.sum_le_sum fun m _ => ?_
                    by_cases hm : hQ.isHermitian.eigenvalues m ≠ 0
                    · have hWmc : |W m c| ≤ R_W := by
                        have hmem := hW m (Set.mem_univ m) c (Set.mem_univ c)
                        rw [if_pos hm, Set.mem_Icc] at hmem
                        exact abs_le.mpr hmem
                      have hUjm : |UQ_mat j m| ≤ 1 := orthGroup_entry_abs_le_one UQ_orth j m
                      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
                      calc |UQ_mat j m| * Real.sqrt (hQ.isHermitian.eigenvalues m) * |W m c|
                          ≤ 1 * Real.sqrt (hQ.isHermitian.eigenvalues m) * R_W :=
                            mul_le_mul
                              (mul_le_mul_of_nonneg_right hUjm
                                (Real.sqrt_nonneg (hQ.isHermitian.eigenvalues m)))
                              hWmc (abs_nonneg _)
                              (mul_nonneg zero_le_one
                                (Real.sqrt_nonneg (hQ.isHermitian.eigenvalues m)))
                        _ = Real.sqrt (hQ.isHermitian.eigenvalues m) * R_W := by ring
                    · push_neg at hm
                      simp [hm]
                _ = (∑ m : Fin r, Real.sqrt (hQ.isHermitian.eigenvalues m)) * R_W :=
                    (Finset.sum_mul _ _ _).symm
                _ ≤ K_Q * R_W := by
                    dsimp only [K_Q]
                    nlinarith
            calc σ * |∑ m : Fin r, UQ_mat j m * Real.sqrt (hQ.isHermitian.eigenvalues m) * W m c|
                ≤ σ * (K_Q * R_W) := mul_le_mul_of_nonneg_left hsum_le (le_of_lt hσ_pos)
              _ = L / (4 * (d : ℝ) ^ 2) := by
                  dsimp only [R_W]
                  rw [show σ * (K_Q * (L / (4 * (d : ℝ) ^ 2 * K_Q * σ))) =
                      (L / (4 * (d : ℝ) ^ 2)) * ((σ * K_Q) / (σ * K_Q)) by ring,
                      div_self (ne_of_gt (mul_pos hσ_pos hKQ_pos)), mul_one]
          set y : Euc d := actOrth O (embedFirst d p hp v)
          have hy_half : y ∈ E_half := by
            have hinv2 : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
            change (1 / 2 : ℝ)⁻¹ • y ∈ E
            rw [hinv2]
            change (∑ i : Fin d, if i.1 < p then (((2 : ℝ) • y) i / L) ^ 2 else (((2 : ℝ) • y) i / b) ^ 2) < 1
            have hy_coord : ∀ i : Fin d,
                y i = ∑ c : Fin p, O.1 i ⟨c.1, lt_of_lt_of_le c.2 hp⟩ * v c := by
              intro i
              simp only [y, actOrth, embedFirst, Matrix.mulVec, dotProduct]
              let f_p : Fin p → Fin d := fun c => ⟨c.1, lt_of_lt_of_le c.2 hp⟩
              have hf_p_inj : Function.Injective f_p := fun c₁ c₂ h =>
                Fin.ext (by simpa [f_p] using congrArg Fin.val h)
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f_p))]
              · rw [Finset.sum_image (fun a _ b _ h => hf_p_inj h)]
                refine Finset.sum_congr rfl fun c _ => ?_
                simp [f_p, c.2]
              · intro a _ ha
                have hna : ¬ a.1 < p := by
                  intro hlt
                  apply ha
                  rw [Finset.mem_image]
                  exact ⟨⟨a.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
                simp [hna]
            have hp_le_d : (p : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hp
            have hterm : ∀ i : Fin d,
                (if i.1 < p then (((2 : ℝ) • y) i / L) ^ 2 else (((2 : ℝ) • y) i / b) ^ 2) ≤
                  1 / (4 * (d : ℝ)) := by
              intro i
              by_cases hi : i.1 < p
              · simp only [hi, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]
                have hyi : |y i| ≤ L / (4 * (d : ℝ)) := by
                  rw [hy_coord i]
                  calc |∑ c : Fin p, O.1 i ⟨c.1, lt_of_lt_of_le c.2 hp⟩ * v c|
                      ≤ ∑ c : Fin p, |O.1 i ⟨c.1, lt_of_lt_of_le c.2 hp⟩ * v c| :=
                        Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ _ : Fin p, L / (4 * (d : ℝ) ^ 2) := by
                        refine Finset.sum_le_sum fun c _ => ?_
                        rw [abs_mul]
                        calc |O.1 i ⟨c.1, lt_of_lt_of_le c.2 hp⟩| * |v c|
                            ≤ 1 * (L / (4 * (d : ℝ) ^ 2)) :=
                              mul_le_mul (orthGroup_entry_abs_le_one O _ _) (hv_coord c)
                                (abs_nonneg _) zero_le_one
                          _ = L / (4 * (d : ℝ) ^ 2) := one_mul _
                    _ = (p : ℝ) * (L / (4 * (d : ℝ) ^ 2)) := by simp
                    _ ≤ (d : ℝ) * (L / (4 * (d : ℝ) ^ 2)) :=
                        mul_le_mul_of_nonneg_right hp_le_d (by positivity)
                    _ = L / (4 * (d : ℝ)) := by
                        rw [show (d : ℝ) * (L / (4 * (d : ℝ) ^ 2)) =
                            (L / (4 * (d : ℝ))) * ((d : ℝ) / (d : ℝ)) by ring,
                            div_self (ne_of_gt hd_pos), mul_one]
                have habs : |2 * y i / L| ≤ 1 / (2 * (d : ℝ)) := by
                  rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hL_pos]
                  rw [div_le_div_iff₀ hL_pos (by positivity)]
                  have hmul := mul_le_mul_of_nonneg_right hyi (by positivity : (0 : ℝ) ≤ 4 * (d : ℝ))
                  rw [div_mul_cancel₀ _ (by positivity)] at hmul
                  calc 2 * |y i| * (2 * (d : ℝ)) = |y i| * (4 * (d : ℝ)) := by ring
                    _ ≤ 1 * L := by linarith
                calc (2 * y i / L) ^ 2 = |2 * y i / L| ^ 2 := (sq_abs _).symm
                  _ ≤ (1 / (2 * (d : ℝ))) ^ 2 :=
                      pow_le_pow_left₀ (abs_nonneg _) habs 2
                  _ = 1 / (4 * (d : ℝ) ^ 2) := by ring
                  _ ≤ 1 / (4 * (d : ℝ)) := by
                      rw [div_le_div_iff₀ (by positivity) (by positivity)]
                      nlinarith [hd_ge1]
              · simp only [hi, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]
                have hpi : p ≤ i.1 := not_lt.mp hi
                have hyi : |y i| ≤ b / (4 * (d : ℝ)) := by
                  rw [hy_coord i]
                  calc |∑ c : Fin p, O.1 i ⟨c.1, lt_of_lt_of_le c.2 hp⟩ * v c|
                      ≤ ∑ c : Fin p, |O.1 i ⟨c.1, lt_of_lt_of_le c.2 hp⟩ * v c| :=
                        Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ _ : Fin p, δ * (L / (4 * (d : ℝ) ^ 2)) := by
                        refine Finset.sum_le_sum fun c _ => ?_
                        rw [abs_mul]
                        exact mul_le_mul (le_of_lt (hO i ⟨c.1, lt_of_lt_of_le c.2 hp⟩ hpi c.2))
                          (hv_coord c) (abs_nonneg _) (le_of_lt hδ_pos)
                    _ = (p : ℝ) * (δ * (L / (4 * (d : ℝ) ^ 2))) := by simp
                    _ ≤ (d : ℝ) * (δ * (L / (4 * (d : ℝ) ^ 2))) :=
                        mul_le_mul_of_nonneg_right hp_le_d (by positivity)
                    _ = b / (4 * (d : ℝ)) := by
                        dsimp only [δ]
                        rw [show (d : ℝ) * (b / L * (L / (4 * (d : ℝ) ^ 2))) =
                            (b / (4 * (d : ℝ))) * ((d : ℝ) * L / ((d : ℝ) * L)) by ring,
                            div_self (ne_of_gt (mul_pos hd_pos hL_pos)), mul_one]
                have habs : |2 * y i / b| ≤ 1 / (2 * (d : ℝ)) := by
                  rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hb_pos]
                  rw [div_le_div_iff₀ hb_pos (by positivity)]
                  have hmul := mul_le_mul_of_nonneg_right hyi (by positivity : (0 : ℝ) ≤ 4 * (d : ℝ))
                  rw [div_mul_cancel₀ _ (by positivity)] at hmul
                  calc 2 * |y i| * (2 * (d : ℝ)) = |y i| * (4 * (d : ℝ)) := by ring
                    _ ≤ 1 * b := by linarith
                calc (2 * y i / b) ^ 2 = |2 * y i / b| ^ 2 := (sq_abs _).symm
                  _ ≤ (1 / (2 * (d : ℝ))) ^ 2 :=
                      pow_le_pow_left₀ (abs_nonneg _) habs 2
                  _ = 1 / (4 * (d : ℝ) ^ 2) := by ring
                  _ ≤ 1 / (4 * (d : ℝ)) := by
                      rw [div_le_div_iff₀ (by positivity) (by positivity)]
                      nlinarith [hd_ge1]
            calc (∑ i : Fin d, if i.1 < p then (((2 : ℝ) • y) i / L) ^ 2 else (((2 : ℝ) • y) i / b) ^ 2)
                ≤ ∑ _ : Fin d, (1 / (4 * (d : ℝ))) := Finset.sum_le_sum fun i _ => hterm i
              _ = (d : ℝ) * (1 / (4 * (d : ℝ))) := by simp
              _ = 1 / 4 := by
                  rw [show (d : ℝ) * (1 / (4 * (d : ℝ))) = (1 / 4 : ℝ) * ((d : ℝ) / (d : ℝ)) by ring,
                      div_self (ne_of_gt hd_pos), mul_one]
              _ < 1 := by norm_num
          exact ellipsoid_half_add_mem hx hy_half
        simp only [Set.indicator_of_mem hW, g_ind, F_sc, if_pos hall, le_refl]
      · simp only [Set.indicator, if_neg hW]
        dsimp only [g_ind, F_sc]
        split_ifs <;> norm_num
    have hB_int : Integrable (B_inner.indicator (fun _ => (1 : ℝ))) (stdGaussMat r p) :=
      Integrable.of_bound (measurable_const.indicator hB_inner_meas).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun W => by by_cases h : W ∈ B_inner <;> simp [h])
    have hg_meas : Measurable g_ind := by
      have heq : g_ind = fun W => F_sc ((O, x), leftOrthEquiv (p := p) UQ_orth W) := by
        funext W
        dsimp only [g_ind]
        refine congrArg (fun M => F_sc ((O, x), M)) ?_
        funext k c
        simp [leftOrthEquiv, transposeEquiv, rightOrthEquiv, Matrix.mulVec, dotProduct]
      rw [heq]
      exact hF_sc_meas.comp
        (measurable_const.prodMk (leftOrthEquiv (p := p) UQ_orth).measurable)
    have hg_int : Integrable g_ind (stdGaussMat r p) :=
      Integrable.of_bound hg_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun W => by dsimp only [g_ind, F_sc]; split_ifs <;> norm_num)
    calc c_W ≤ ((stdGaussMat r p) B_inner).toReal := hB_inner_ge
      _ = ∫ W : Fin r → Fin p → ℝ, B_inner.indicator (fun _ => (1 : ℝ)) W ∂(stdGaussMat r p) := by
          rw [integral_indicator hB_inner_meas]
          simp [Measure.real]
      _ ≤ ∫ W : Fin r → Fin p → ℝ, g_ind W ∂(stdGaussMat r p) := integral_mono hB_int hg_int hge
  have hx_lower : ∀ O ∈ N_δ,
      c_W * ((1 / 2 : ℝ) ^ d * vol E) ≤
        ∫ x in E, ∫ W : Fin r → Fin p → ℝ, F_sc ((O, x), W) ∂(stdGaussMat r p) ∂volume := by
    intro O hO
    have hfO_int : Integrable
        (fun x : Euc d => ∫ W : Fin r → Fin p → ℝ, F_sc ((O, x), W) ∂(stdGaussMat r p))
        (volume.restrict E) := by
      have hpair : Integrable (fun xW : Euc d × (Fin r → Fin p → ℝ) => F_sc ((O, xW.1), xW.2))
          ((volume.restrict E).prod (stdGaussMat r p)) :=
        Integrable.of_bound
          (hF_sc_meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun xW => by dsimp only [F_sc]; split_ifs <;> norm_num)
      exact hpair.integral_prod_left
    have hind_int : Integrable (E_half.indicator (fun _ => c_W)) (volume.restrict E) :=
      Integrable.of_bound (measurable_const.indicator hE_half_open.measurableSet).aestronglyMeasurable c_W
        (Filter.Eventually.of_forall fun x => by
          by_cases hx : x ∈ E_half
          · simp [hx, abs_of_nonneg hcW_nonneg]
          · simp [hx, hcW_nonneg])
    have hind_le : ∀ x : Euc d,
        E_half.indicator (fun _ => c_W) x ≤
          ∫ W : Fin r → Fin p → ℝ, F_sc ((O, x), W) ∂(stdGaussMat r p) := by
      intro x
      by_cases hx : x ∈ E_half
      · rw [Set.indicator_of_mem hx]
        exact hW_lower O hO x hx
      · simp only [Set.indicator, if_neg hx]
        exact integral_nonneg fun W => by dsimp only [F_sc]; split_ifs <;> norm_num
    calc c_W * ((1 / 2 : ℝ) ^ d * vol E)
        = c_W * vol E_half := by rw [vol_dilateSet (by norm_num : (0 : ℝ) < 1 / 2) E]
      _ = ∫ x in E, E_half.indicator (fun _ => c_W) x ∂volume := by
          rw [integral_indicator hE_half_open.measurableSet,
              Measure.restrict_restrict hE_half_open.measurableSet,
              Set.inter_eq_self_of_subset_left hE_half_sub, setIntegral_const]
          simp [Measure.real, vol, mul_comm]
      _ ≤ ∫ x in E, ∫ W : Fin r → Fin p → ℝ, F_sc ((O, x), W) ∂(stdGaussMat r p) ∂volume :=
          integral_mono hind_int hfO_int hind_le
  let c_x : ℝ := c_W * ((1 / 2 : ℝ) ^ d * vol E)
  have hcx_nonneg : 0 ≤ c_x := by positivity
  have hO_int : Integrable
      (fun O : OrthGroup d =>
        ∫ x in E, ∫ W : Fin r → Fin p → ℝ, F_sc ((O, x), W) ∂(stdGaussMat r p) ∂volume)
      (haarProbOd d) :=
    hF_sc_int.integral_prod_left.integral_prod_left
  have hN_ind_int : Integrable (N_δ.indicator (fun _ => c_x)) (haarProbOd d) :=
    Integrable.of_bound (measurable_const.indicator hN_open.measurableSet).aestronglyMeasurable c_x
      (Filter.Eventually.of_forall fun O => by
        by_cases hO : O ∈ N_δ
        · simp [hO, abs_of_nonneg hcx_nonneg]
        · simp [hO, hcx_nonneg])
  have hN_ind_le : ∀ O : OrthGroup d,
      N_δ.indicator (fun _ => c_x) O ≤
        ∫ x in E, ∫ W : Fin r → Fin p → ℝ, F_sc ((O, x), W) ∂(stdGaussMat r p) ∂volume := by
    intro O
    by_cases hO : O ∈ N_δ
    · rw [Set.indicator_of_mem hO]
      exact hx_lower O hO
    · simp only [Set.indicator, if_neg hO]
      exact integral_nonneg fun x => integral_nonneg fun W => by dsimp only [F_sc]; split_ifs <;> norm_num
  have hhaar_real : c_G * δ ^ (p * (d - p)) ≤ ((haarProbOd d) N_δ).toReal := by
    calc c_G * δ ^ (p * (d - p))
        = (ENNReal.ofReal (c_G * δ ^ (p * (d - p)))).toReal :=
          (ENNReal.toReal_ofReal (by positivity)).symm
      _ ≤ ((haarProbOd d) N_δ).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (hhaar δ hδ_pos hδ_le1)
  have htot_lower :
      c_x * (c_G * δ ^ (p * (d - p))) ≤
        ∫ O : OrthGroup d,
          ∫ x in E, ∫ W : Fin r → Fin p → ℝ, F_sc ((O, x), W) ∂(stdGaussMat r p) ∂volume
        ∂(haarProbOd d) := by
    calc c_x * (c_G * δ ^ (p * (d - p)))
        ≤ c_x * ((haarProbOd d) N_δ).toReal := mul_le_mul_of_nonneg_left hhaar_real hcx_nonneg
      _ = ∫ O : OrthGroup d, N_δ.indicator (fun _ => c_x) O ∂(haarProbOd d) := by
          rw [integral_indicator hN_open.measurableSet, setIntegral_const]
          simp [Measure.real, mul_comm]
      _ ≤ _ := integral_mono hN_ind_int hO_int hN_ind_le
  have hscaled_lower :
      c_W * ((1 / 2 : ℝ) ^ d * (c_G * δ ^ (p * (d - p)))) ≤ scaledOverlap p hp Q σ E := by
    unfold scaledOverlap
    calc c_W * ((1 / 2 : ℝ) ^ d * (c_G * δ ^ (p * (d - p))))
        = (vol E)⁻¹ * (c_x * (c_G * δ ^ (p * (d - p)))) := by
            dsimp only [c_x]
            rw [show (vol E)⁻¹ * (c_W * ((1 / 2 : ℝ) ^ d * vol E) * (c_G * δ ^ (p * (d - p)))) =
                ((vol E)⁻¹ * vol E) * (c_W * ((1 / 2 : ℝ) ^ d * (c_G * δ ^ (p * (d - p))))) by ring,
                inv_mul_cancel₀ (ne_of_gt hvolE_pos), one_mul]
      _ ≤ (vol E)⁻¹ *
            ∫ O : OrthGroup d,
              ∫ x in E, ∫ W : Fin r → Fin p → ℝ, F_sc ((O, x), W) ∂(stdGaussMat r p) ∂volume
            ∂(haarProbOd d) :=
          mul_le_mul_of_nonneg_left htot_lower (inv_nonneg.mpr (le_of_lt hvolE_pos))
  have hb_pow : b ^ (d - p) = (L ^ p)⁻¹ := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL_pos)]
    have hk_ne : ((d - p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp : -(p : ℝ) / ((d - p : ℕ) : ℝ) * ((d - p : ℕ) : ℝ) = -(p : ℝ) := by
      field_simp [hk_ne]
    rw [hexp, Real.rpow_neg (le_of_lt hL_pos), Real.rpow_natCast]
  have hδ_pow : δ ^ (p * (d - p)) = (L ^ (p * d))⁻¹ := by
    have hb_pp : b ^ (p * (d - p)) = (L ^ (p * p))⁻¹ := by
      rw [mul_comm p (d - p), pow_mul, hb_pow, inv_pow, ← pow_mul]
    have hpd_eq : p * p + p * (d - p) = p * d := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hp]
    dsimp only [δ]
    rw [div_pow, hb_pp, div_eq_mul_inv, ← mul_inv, ← pow_add, hpd_eq]
  have hcW_eq : σ ^ (p * Q.rank) * c_W = c_w * L ^ (p * Q.rank) := by
    dsimp only [c_W, c_w, R_W]
    rw [← mul_pow]
    have hin : σ * (2 * c_g * (L / (4 * (d : ℝ) ^ 2 * K_Q * σ))) =
        2 * c_g / (4 * (d : ℝ) ^ 2 * K_Q) * L := by
      rw [show σ * (2 * c_g * (L / (4 * (d : ℝ) ^ 2 * K_Q * σ))) =
          (2 * c_g / (4 * (d : ℝ) ^ 2 * K_Q) * L) * (σ / σ) by ring,
          div_self (ne_of_gt hσ_pos), mul_one]
    rw [hin, mul_pow]
  have hL_cancel : L ^ (p * Q.rank) * (L ^ (p * d))⁻¹ = L ^ (p * (Q.rank - d)) := by
    have hrank_eq : p * Q.rank = p * (Q.rank - d) + p * d := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hrank)]
    rw [hrank_eq, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt hL_pos)), mul_one]
  calc c₂ * L ^ (p * (Q.rank - d))
      = c_G * (1 / 2 : ℝ) ^ d * c_w * (L ^ (p * Q.rank) * (L ^ (p * d))⁻¹) := by
          dsimp only [c₂]
          rw [hL_cancel]
    _ = (σ ^ (p * Q.rank) * c_W) * ((1 / 2 : ℝ) ^ d * (c_G * δ ^ (p * (d - p)))) := by
          rw [hcW_eq, hδ_pow]
          ring
    _ = σ ^ (p * Q.rank) * (c_W * ((1 / 2 : ℝ) ^ d * (c_G * δ ^ (p * (d - p))))) := by ring
    _ ≤ σ ^ (p * Q.rank) * scaledOverlap p hp Q σ E :=
          mul_le_mul_of_nonneg_left hscaled_lower (pow_nonneg (le_of_lt hσ_pos) _)

private theorem theorem_3_1_converse
    {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (Q : Matrix (Fin r) (Fin r) ℝ) (hQ : Q.PosSemidef)
    (p : ℕ) (hp1 : 1 ≤ p) (hpd : p < d)
    (h_all : ∀ U : Set (Euc d), IsFiniteVolOpen U →
      gaussOverlapProb p (le_of_lt hpd) Q U ≤
        gaussOverlapProb p (le_of_lt hpd) Q (equalVolBall U)) :
    Q.rank ≤ d := by
  by_contra hrank
  push_neg at hrank
  have hp : p ≤ d := le_of_lt hpd
  obtain ⟨C₁, hC₁_pos, hupper⟩ := scaledOverlap_unitBall_upper hd hr Q hQ p hp
  obtain ⟨c₁, c₂, hc₁_pos, hc₂_pos, hlower⟩ := scaledOverlap_ellipsoid_lower hd hr Q hQ p hp1 hpd hrank
  set L : ℝ := max 1 (C₁ / c₂ + 1)
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL0 : 0 ≤ L := le_trans zero_le_one hL1
  have hLgt : C₁ / c₂ < L := lt_of_lt_of_le (lt_add_one (C₁ / c₂)) (le_max_right _ _)
  set σ : ℝ := max 1 (c₁ * L)
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hσ_ge : max 1 (c₁ * L) ≤ σ := le_rfl
  have hE := ellipsoid_isFiniteVolOpen_and_equalVolBall hd hp1 hpd hL1
  have hrearr :
      scaledOverlap p hp Q σ (ellipsoid d p L (L ^ (-(p : ℝ) / ((d - p : ℕ) : ℝ)))) ≤
        scaledOverlap p hp Q σ (Metric.ball (0 : Euc d) 1) := by
    have h1 := scaledOverlap_le_equalVolBall hd hp h_all hσ_pos hE.1
    rwa [hE.2] at h1
  have hmul :
      σ ^ (p * Q.rank) *
          scaledOverlap p hp Q σ (ellipsoid d p L (L ^ (-(p : ℝ) / ((d - p : ℕ) : ℝ)))) ≤
        σ ^ (p * Q.rank) * scaledOverlap p hp Q σ (Metric.ball (0 : Euc d) 1) :=
    mul_le_mul_of_nonneg_left hrearr (pow_nonneg (le_of_lt hσ_pos) _)
  have hLpow : L ≤ L ^ (p * (Q.rank - d)) := by
    have hm : 1 ≤ p * (Q.rank - d) := Nat.mul_pos (by omega) (by omega)
    generalize p * (Q.rank - d) = m at hm ⊢
    induction m with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [pow_succ]
        calc L = 1 * L := (one_mul L).symm
          _ ≤ L ^ n * L := mul_le_mul_of_nonneg_right (le_trans hL1 (ih hn)) hL0
  have hcontra : C₁ < C₁ := by
    calc C₁ = c₂ * (C₁ / c₂) := (mul_div_cancel₀ C₁ (ne_of_gt hc₂_pos)).symm
      _ < c₂ * L := mul_lt_mul_of_pos_left hLgt hc₂_pos
      _ ≤ c₂ * L ^ (p * (Q.rank - d)) := mul_le_mul_of_nonneg_left hLpow (le_of_lt hc₂_pos)
      _ ≤ σ ^ (p * Q.rank) *
          scaledOverlap p hp Q σ (ellipsoid d p L (L ^ (-(p : ℝ) / ((d - p : ℕ) : ℝ)))) :=
        hlower L hL1 σ hσ_ge
      _ ≤ σ ^ (p * Q.rank) * scaledOverlap p hp Q σ (Metric.ball (0 : Euc d) 1) := hmul
      _ ≤ C₁ := hupper σ hσ_pos
  exact lt_irrefl C₁ hcontra

/-! ## 5. Main Theorem 3.1 -/

/-- Proof of Theorem 3.1 (`th:rearrange`) from Brascamp–Lieb–Luttinger Theorem 3.4. -/
theorem theorem_3_1_proof
    (hBLL : BrascampLiebLuttingerThm34)
    {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (Q : Matrix (Fin r) (Fin r) ℝ) (hQ : Q.PosSemidef) :
    (∀ (p : ℕ) (hp1 : 1 ≤ p) (hpd : p < d),
      (∀ (U : Set (Euc d)), IsFiniteVolOpen U →
        gaussOverlapProb p (le_of_lt hpd) Q U ≤
          gaussOverlapProb p (le_of_lt hpd) Q (equalVolBall U)) ↔
      Q.rank ≤ d) ∧
    (∀ (U : Set (Euc d)), IsFiniteVolOpen U →
      gaussOverlapProb d le_rfl Q U ≤ gaussOverlapProb d le_rfl Q (equalVolBall U)) := by
  refine ⟨fun p hp1 hpd => ⟨?_, ?_⟩, fun U hU => theorem_3_1_eq_dim hBLL hd hr Q U hU⟩
  · exact theorem_3_1_converse hd hr Q hQ p hp1 hpd
  · intro hrank U hU
    exact theorem_3_1_forward hBLL hd hr Q hQ p (le_of_lt hpd) hrank U hU

end PolyaHighDim
