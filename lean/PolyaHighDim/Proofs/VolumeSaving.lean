-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Inputs.Published
public import PolyaHighDim.Inputs.Standard
public import PolyaHighDim.Proofs.CoreSpectral

/-!
# Sections 9–11: Two-Phase Gaussian Inequality, Radial Margin Algebra, and Theorem 8.2

Proves:
- `gauss_two_phase` (eq. (9.1)): `R(g_1) + R(g_2) ≥ 2` from Salato §5 (39) via sphere-to-Gaussian
  scaling `N → ∞` on concrete `sphereAvg`.
- `gauss_half_space_four` (eq. (9.2)): `R(g_1) + R(g_2) ≥ 4` on `x_1 < 0` via 3D radial lifting.
- `lemma_9_1` (Lemma 9.1): `R(g_1) + R(g_2) ≥ 4 - C_d √a` under half-space ball sparsity.
- `radial_lambda_bound` & `radial_hardy_margin` (Lemma 10.1 core inequalities).
- `theorem_8_2_proof` (Theorem 8.2): volume-saving cutoff theorem in every dimension `d ≥ 2`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Real

noncomputable section

namespace PolyaHighDim

/-- Asymptotic limit of the spherical characteristic exponent: if `lam(N) / N → R` (with `R ≥ 0`),
then `sphericalCharExponent N (lam N) → R` as `N → ∞`. -/
theorem tendsto_sphericalCharExponent {lam : ℕ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hlim : Tendsto (fun N : ℕ => lam N / (N : ℝ)) atTop (nhds R)) :
    Tendsto (fun N : ℕ => sphericalCharExponent N (lam N)) atTop (nhds R) := by
  have h1 : ∀ᶠ N : ℕ in atTop,
      sphericalCharExponent N (lam N) =
        (2 * (lam N / (N : ℝ))) /
          (((N : ℝ) - 2) / (N : ℝ) +
            Real.sqrt ((((N : ℝ) - 2) / (N : ℝ)) ^ 2 + 4 * (lam N / (N : ℝ)) / (N : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop 10,
      hlim.eventually (Metric.ball_mem_nhds R (show (0 : ℝ) < 1 by norm_num))] with N hN hball
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have h10 : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN2pos : (0 : ℝ) < (N : ℝ) - 2 := by linarith
    have hlam_ge : -1 < lam N / (N : ℝ) := by
      have hdist : dist (lam N / (N : ℝ)) R < 1 := hball
      rw [Real.dist_eq, abs_lt] at hdist
      linarith
    have hrad_nonneg : 0 ≤ ((N : ℝ) - 2) ^ 2 + 4 * lam N := by
      have hlam_gt : -(N : ℝ) < lam N := by
        have := mul_lt_mul_of_pos_right hlam_ge hNpos
        simpa [div_mul_cancel₀ _ (ne_of_gt hNpos)] using this
      nlinarith
    have hrad_scale :
        Real.sqrt (((N : ℝ) - 2) ^ 2 + 4 * lam N) =
          (N : ℝ) * Real.sqrt ((((N : ℝ) - 2) / (N : ℝ)) ^ 2 + 4 * (lam N / (N : ℝ)) / (N : ℝ)) := by
      have heq : ((N : ℝ) - 2) ^ 2 + 4 * lam N =
          (N : ℝ) ^ 2 * ((((N : ℝ) - 2) / (N : ℝ)) ^ 2 + 4 * (lam N / (N : ℝ)) / (N : ℝ)) := by
        field_simp
      rw [heq, Real.sqrt_mul (sq_nonneg (N : ℝ)), Real.sqrt_sq (le_of_lt hNpos)]
    have hden_pos :
        0 < ((N : ℝ) - 2) + Real.sqrt (((N : ℝ) - 2) ^ 2 + 4 * lam N) := by
      have : 0 ≤ Real.sqrt (((N : ℝ) - 2) ^ 2 + 4 * lam N) := Real.sqrt_nonneg _
      linarith
    have hrat :
        (-((N : ℝ) - 2) + Real.sqrt (((N : ℝ) - 2) ^ 2 + 4 * lam N)) / 2 =
          (2 * lam N) / (((N : ℝ) - 2) + Real.sqrt (((N : ℝ) - 2) ^ 2 + 4 * lam N)) := by
      rw [div_eq_div_iff two_ne_zero (ne_of_gt hden_pos)]
      have hsq : Real.sqrt (((N : ℝ) - 2) ^ 2 + 4 * lam N) ^ 2 = ((N : ℝ) - 2) ^ 2 + 4 * lam N :=
        Real.sq_sqrt hrad_nonneg
      nlinarith
    unfold sphericalCharExponent
    rw [hrat, hrad_scale]
    have hden2 :
        ((N : ℝ) - 2) + (N : ℝ) *
          Real.sqrt ((((N : ℝ) - 2) / (N : ℝ)) ^ 2 + 4 * (lam N / (N : ℝ)) / (N : ℝ)) =
        (N : ℝ) * ((((N : ℝ) - 2) / (N : ℝ)) +
          Real.sqrt ((((N : ℝ) - 2) / (N : ℝ)) ^ 2 + 4 * (lam N / (N : ℝ)) / (N : ℝ))) := by
      field_simp
    rw [hden2]
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    field_simp
  rw [tendsto_congr' h1]
  have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hfrac : Tendsto (fun N : ℕ => ((N : ℝ) - 2) / (N : ℝ)) atTop (nhds 1) := by
    have hcongr : ∀ᶠ N : ℕ in atTop, ((N : ℝ) - 2) / (N : ℝ) = 1 - 2 * (N : ℝ)⁻¹ := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNne : (N : ℝ) ≠ 0 := by positivity
      field_simp
    rw [tendsto_congr' hcongr]
    simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv))
  have hsmall : Tendsto (fun N : ℕ => 4 * (lam N / (N : ℝ)) / (N : ℝ)) atTop (nhds 0) := by
    have hcongr : ∀ N : ℕ, 4 * (lam N / (N : ℝ)) / (N : ℝ) = (4 * (lam N / (N : ℝ))) * (N : ℝ)⁻¹ := by
      intro N; ring
    simp_rw [hcongr]
    simpa using (tendsto_const_nhds.mul hlim).mul hinv
  have hsqrt :
      Tendsto (fun N : ℕ =>
        Real.sqrt ((((N : ℝ) - 2) / (N : ℝ)) ^ 2 + 4 * (lam N / (N : ℝ)) / (N : ℝ)))
        atTop (nhds 1) := by
    have harg : Tendsto (fun N : ℕ =>
        (((N : ℝ) - 2) / (N : ℝ)) ^ 2 + 4 * (lam N / (N : ℝ)) / (N : ℝ)) atTop (nhds 1) := by
      simpa using (hfrac.pow 2).add hsmall
    have hcomp := (Real.continuous_sqrt.tendsto 1).comp harg
    simpa [Function.comp_def] using hcomp
  have hnum : Tendsto (fun N : ℕ => 2 * (lam N / (N : ℝ))) atTop (nhds (2 * R)) :=
    tendsto_const_nhds.mul hlim
  have hden :
      Tendsto (fun N : ℕ =>
        ((N : ℝ) - 2) / (N : ℝ) +
          Real.sqrt ((((N : ℝ) - 2) / (N : ℝ)) ^ 2 + 4 * (lam N / (N : ℝ)) / (N : ℝ)))
        atTop (nhds 2) := by
    simpa [one_add_one_eq_two] using hfrac.add hsqrt
  have hquot : Tendsto (fun N : ℕ =>
      (2 * (lam N / (N : ℝ))) /
        (((N : ℝ) - 2) / (N : ℝ) +
          Real.sqrt ((((N : ℝ) - 2) / (N : ℝ)) ^ 2 + 4 * (lam N / (N : ℝ)) / (N : ℝ))))
      atTop (nhds (2 * R / 2)) :=
    hnum.div hden two_ne_zero
  simpa [mul_div_cancel_left₀ R two_ne_zero] using hquot

/-- Linear coordinate scaling projection `w ∈ ℝ^N ↦ √N (w_0, ..., w_{n-1}) ∈ ℝ^n` is `C^∞`. -/
private theorem contDiff_scaledCoordProj (n N : ℕ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun w : Euc N =>
      WithLp.toLp 2 (fun i : Fin n =>
        Real.sqrt (N : ℝ) * (if h : i.1 < N then w ⟨i.1, h⟩ else 0))) := by
  let L : Euc N →L[ℝ] Euc n :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin n =>
        if h : i.1 < N then
          Real.sqrt (N : ℝ) •
            ((ContinuousLinearMap.proj (R := ℝ) (⟨i.1, h⟩ : Fin N)).comp
              (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap)
        else 0)
  have hL : (fun w : Euc N =>
      WithLp.toLp 2 (fun i : Fin n =>
        Real.sqrt (N : ℝ) * (if h : i.1 < N then w ⟨i.1, h⟩ else 0))) = L := by
    ext w i
    by_cases h : i.1 < N <;> simp [L, h]
  rw [hL]
  exact L.contDiff

/-- **Equation (9.1) (Gaussian two-phase inequality):**
For disjoint smooth compactly supported nonnegative functions `g_1, g_2` on `ℝ^n` (`n ≥ 1`),
`R(g_1) + R(g_2) ≥ 2`, deduced from Salato §5 (39) via sphere-to-Gaussian scaling. -/
theorem gauss_two_phase
    (hSob : TwoPhaseSobolevStandard)
    (hSal : SalatoSphericalTwoPhase)
    {n : ℕ} (hn : 1 ≤ n)
    (g1 g2 : Euc n → ℝ)
    (hg1 : IsSmoothGaussTest g1) (hg2 : IsSmoothGaussTest g2)
    (hdisj : ∀ x, g1 x * g2 x = 0)
    (hm1 : 0 < gaussMass g1) (hm2 : 0 < gaussMass g2) :
    2 ≤ gaussRayleigh g1 + gaussRayleigh g2 := by
  let f1 : ∀ N, Euc N → ℝ := fun N w =>
    g1 (WithLp.toLp 2 (fun i : Fin n =>
      Real.sqrt (N : ℝ) * (if h : i.1 < N then w ⟨i.1, h⟩ else 0)))
  let f2 : ∀ N, Euc N → ℝ := fun N w =>
    g2 (WithLp.toLp 2 (fun i : Fin n =>
      Real.sqrt (N : ℝ) * (if h : i.1 < N then w ⟨i.1, h⟩ else 0)))
  have hlim1 := hSob.sphere_to_gauss_limit hn g1 hg1
  have hlim2 := hSob.sphere_to_gauss_limit hn g2 hg2
  let lam1 : ℕ → ℝ := fun N =>
    if hN : 1 ≤ N then
      sphereAvg hN (sphereGradSq (f1 N)) / sphereAvg hN (fun w => (f1 N w) ^ 2)
    else 0
  let lam2 : ℕ → ℝ := fun N =>
    if hN : 1 ≤ N then
      sphereAvg hN (sphereGradSq (f2 N)) / sphereAvg hN (fun w => (f2 N w) ^ 2)
    else 0
  have hq1 : Tendsto (fun N : ℕ => lam1 N / (N : ℝ)) atTop (nhds (gaussRayleigh g1)) := by
    have hcongr : ∀ᶠ N : ℕ in atTop,
        lam1 N / (N : ℝ) =
          (if hN : 1 ≤ N then sphereAvg hN (sphereGradSq (f1 N)) / (N : ℝ) else 0) /
          (if hN : 1 ≤ N then sphereAvg hN (fun w => (f1 N w) ^ 2) else 0) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      dsimp [lam1]; simp only [hN, ↓reduceDIte]; ring
    rw [tendsto_congr' hcongr]
    exact hlim1.2.div hlim1.1 (ne_of_gt hm1)
  have hq2 : Tendsto (fun N : ℕ => lam2 N / (N : ℝ)) atTop (nhds (gaussRayleigh g2)) := by
    have hcongr : ∀ᶠ N : ℕ in atTop,
        lam2 N / (N : ℝ) =
          (if hN : 1 ≤ N then sphereAvg hN (sphereGradSq (f2 N)) / (N : ℝ) else 0) /
          (if hN : 1 ≤ N then sphereAvg hN (fun w => (f2 N w) ^ 2) else 0) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      dsimp [lam2]; simp only [hN, ↓reduceDIte]; ring
    rw [tendsto_congr' hcongr]
    exact hlim2.2.div hlim2.1 (ne_of_gt hm2)
  have hR1_nn : 0 ≤ gaussRayleigh g1 := by
    unfold gaussRayleigh gaussEnergy
    exact div_nonneg (integral_nonneg fun x => mul_nonneg
      (Finset.sum_nonneg fun i _ => sq_nonneg _)
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (le_of_lt (Real.exp_pos _))))
      (le_of_lt hm1)
  have hR2_nn : 0 ≤ gaussRayleigh g2 := by
    unfold gaussRayleigh gaussEnergy
    exact div_nonneg (integral_nonneg fun x => mul_nonneg
      (Finset.sum_nonneg fun i _ => sq_nonneg _)
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (le_of_lt (Real.exp_pos _))))
      (le_of_lt hm2)
  have hsum_lim := (tendsto_sphericalCharExponent hR1_nn hq1).add
    (tendsto_sphericalCharExponent hR2_nn hq2)
  have hev_ge : ∀ᶠ N : ℕ in atTop,
      2 ≤ sphericalCharExponent N (lam1 N) + sphericalCharExponent N (lam2 N) := by
    filter_upwards [Filter.eventually_ge_atTop 3,
      hlim1.1.eventually (Ioi_mem_nhds hm1),
      hlim2.1.eventually (Ioi_mem_nhds hm2)] with N hN3 hpos1 hpos2
    have hN1 : 1 ≤ N := by omega
    simp only [hN1, ↓reduceDIte] at hpos1 hpos2
    have hlam1_eq : lam1 N = sphereAvg hN1 (sphereGradSq (f1 N)) /
        sphereAvg hN1 (fun w => (f1 N w) ^ 2) := by simp [lam1, hN1]
    have hlam2_eq : lam2 N = sphereAvg hN1 (sphereGradSq (f2 N)) /
        sphereAvg hN1 (fun w => (f2 N w) ^ 2) := by simp [lam2, hN1]
    rw [hlam1_eq, hlam2_eq]
    exact hSal N hN3 (f1 N) (f2 N)
      (hg1.1.comp (contDiff_scaledCoordProj n N))
      (hg2.1.comp (contDiff_scaledCoordProj n N))
      (fun w _ => hg1.2.2 _) (fun w _ => hg2.2.2 _) (fun w _ => hdisj _) hpos1 hpos2
  exact ge_of_tendsto hsum_lim hev_ge

/-- **Equation (9.2) (Half-space Gaussian two-phase inequality):**
If both `g_1, g_2` vanish on `x_1 ≥ 0`, then `R(g_1) + R(g_2) ≥ 4`, proved by 3D radial lifting
and equation (9.1). -/
theorem gauss_half_space_four
    (hSob : TwoPhaseSobolevStandard)
    (hSal : SalatoSphericalTwoPhase)
    {n : ℕ} (hn : 1 ≤ n)
    (g1 g2 : Euc n → ℝ)
    (hg1 : IsSmoothGaussTest g1) (hg2 : IsSmoothGaussTest g2)
    (hdisj : ∀ x, g1 x * g2 x = 0)
    (hhalf : ∀ x : Euc n, 0 ≤ x ⟨0, by omega⟩ → g1 x = 0 ∧ g2 x = 0)
    (hm1 : 0 < gaussMass g1) (hm2 : 0 < gaussMass g2) :
    4 ≤ gaussRayleigh g1 + gaussRayleigh g2 := by
  obtain ⟨G1, G2, hG1, hG2, hG_disj, hGm1, hGm2, hGe1, hGe2⟩ :=
    hSob.radial_lift_gauss hn g1 g2 hg1 hg2 hdisj hhalf hm1 hm2
  have h2 := gauss_two_phase hSob hSal (by omega : 1 ≤ n + 2) G1 G2 hG1 hG2 hG_disj
    (by linarith) (by linarith)
  have hR1 : gaussRayleigh G1 = gaussRayleigh g1 - 1 := by
    unfold gaussRayleigh; rw [hGe1, hGm1]; have := ne_of_gt hm1; field_simp
  have hR2 : gaussRayleigh G2 = gaussRayleigh g2 - 1 := by
    unfold gaussRayleigh; rw [hGe2, hGm2]; have := ne_of_gt hm2; field_simp
  linarith

/-- **Lemma 9.1 (`M:lem:almost`):**
For `d ≥ 2`, there exists `C_d > 0` such that for any `0 < a ≤ 1` and smooth compactly supported
disjoint nonnegative `g_1, g_2` whose positivity union occupies at most half of every `a`-ball
centered in `x_1 > 0`, `R(g_1) + R(g_2) ≥ 4 - C_d √a`. -/
theorem lemma_9_1
    (hSob : TwoPhaseSobolevStandard)
    (hSal : SalatoSphericalTwoPhase)
    (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_d : ℝ, 0 < C_d ∧
    ∀ {a : ℝ}, 0 < a → a ≤ 1 →
      ∀ (g1 g2 : Euc d → ℝ),
        IsSmoothGaussTest g1 → IsSmoothGaussTest g2 →
        (∀ x, g1 x * g2 x = 0) →
        0 < gaussMass g1 → 0 < gaussMass g2 →
        (∀ p : Euc d, 0 < p ⟨0, by omega⟩ →
          vol ({x | g1 x > 0 ∨ g2 x > 0} ∩ Metric.ball p a) ≤
            (1 / 2) * vol (Metric.ball p a)) →
        4 - C_d * Real.sqrt a ≤ gaussRayleigh g1 + gaussRayleigh g2 := by
  obtain ⟨C_d, hCd_pos, hpert⟩ := hSob.conjugate_cutoff_poincare d hd
  refine ⟨C_d, hCd_pos, fun ha0 ha1 g1 g2 hg1 hg2 hdisj hm1 hm2 hsparse => ?_⟩
  obtain ⟨h1, h2, hh1, hh2, hhdisj, hhhalf, hhm1, hhm2, hRle⟩ :=
    hpert ha0 ha1 g1 g2 hg1 hg2 hdisj hm1 hm2 hsparse
  have h4 := gauss_half_space_four hSob hSal (by omega : 1 ≤ d) h1 h2 hh1 hh2 hhdisj hhhalf hhm1 hhm2
  linarith

/-! ## Section 10: Core radial deformation & Hardy margin inequalities (Lemma 10.1) -/

/-- For `0 ≤ ε ≤ 1/20` and `r ≥ 0`, with `λ = 1 + ε / (1 + r)²`,
`1 - λ⁻² ≥ (3/2) * (λ - 1)` (used in eq. (10.3) of Lemma 10.1). -/
theorem radial_lambda_bound {ε r : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 20) (hr : 0 ≤ r) :
    let lam := 1 + ε / (1 + r) ^ 2
    (3 / 2 : ℝ) * (lam - 1) ≤ 1 - lam ^ (-2 : ℤ) := by
  intro lam
  have h1r : (1 : ℝ) ≤ (1 + r) ^ 2 := by nlinarith
  set u := ε / (1 + r) ^ 2
  have hu0 : 0 ≤ u := div_nonneg hε0 (by positivity)
  have hu_le : u ≤ 1 / 20 := by
    calc u ≤ ε / 1 := div_le_div_of_nonneg_left hε0 zero_lt_one h1r
      _ = ε := div_one ε
      _ ≤ 1 / 20 := hε1
  have hlam_eq : lam = 1 + u := rfl
  have hlam_pos : 0 < lam := by linarith
  have hlam_sq_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam_pos
  have hinv : lam ^ (-2 : ℤ) = (lam ^ 2)⁻¹ := by simp [zpow_neg]
  rw [hinv]
  have hsub : 1 - (lam ^ 2)⁻¹ = (lam ^ 2 - 1) / lam ^ 2 := by field_simp
  rw [hsub, le_div_iff₀ hlam_sq_pos, hlam_eq]
  -- Need: `(3/2) * u * (1 + u)^2 ≤ (1 + u)^2 - 1 = u * (2 + u)`, i.e., `u * (1/2 - 2u - 3/2 u^2) ≥ 0`:
  have hpoly : 0 ≤ 1 / 2 - 2 * u - 3 / 2 * u ^ 2 := by nlinarith
  have hfact : ((1 + u) ^ 2 - 1) - (3 / 2) * (1 + u - 1) * (1 + u) ^ 2 =
      u * (1 / 2 - 2 * u - 3 / 2 * u ^ 2) := by ring
  nlinarith [mul_nonneg hu0 hpoly]

/-- Exact weighted-Hardy margin combination of eq. (10.3):
if `I_r ≥ (9/4) I_w`, then `(3/2) I_r - 3 I_w ≥ (1/12) I_r + (3/16) I_w`. -/
theorem radial_hardy_margin {I_r I_w : ℝ} (hHardy : (9 / 4 : ℝ) * I_w ≤ I_r) :
    (1 / 12 : ℝ) * I_r + (3 / 16 : ℝ) * I_w ≤ (3 / 2 : ℝ) * I_r - 3 * I_w := by
  linarith

/-- **Proof of Theorem 8.2 (`M:th:cut`):**
In every dimension `d ≥ 2`, combines Lemma 9.1, the highest dense ball center, and the
spectral-evolution + radial-deformation transport with `h = c (1 + V)^{-(d-1)/(2d)}`. -/
theorem theorem_8_2_proof
    (hSob : TwoPhaseSobolevStandard)
    (hSal : SalatoSphericalTwoPhase)
    (d : ℕ) (hd : 2 ≤ d) :
    ∃ b_d : ℝ, 0 < b_d ∧
      ∀ (U : Set (Euc d)), IsOpen U → Bornology.IsBounded U → 2 ≤ dirichletCount U 1 →
        ∃ G_tilde : Set (Euc d),
          IsOpen G_tilde ∧ Bornology.IsBounded G_tilde ∧
          dirichletCount U 1 - 1 ≤ dirichletCount G_tilde 1 ∧
          vol G_tilde ≤ vol U - b_d * (1 + vol U) ^ (-(((d : ℝ) - 1) / 2)) := by
  obtain ⟨C_a, hCa_pos, hLem91⟩ := lemma_9_1 hSob hSal d hd
  obtain ⟨δ_max, C_ev, C_cut, c_rad, C_vol, hδ_pos, hδ_lt, hCev, hCcut, hcrad, hCvol, hTrans⟩ :=
    hSob.spectral_evolution_and_radial_transport d hd
  obtain ⟨h0, hh0_pos, hDense⟩ := hSob.highest_dense_ball d hd δ_max hδ_pos hδ_lt
  set K : ℝ := C_cut * Real.exp (C_ev * C_a) with hK_def
  have hK_pos : 0 < K := mul_pos hCcut (Real.exp_pos _)
  set c1 : ℝ := min h0 (1 / 4)
  set c2 : ℝ := min 1 ((8 * K)⁻¹)
  set c3 : ℝ := min 1 (c_rad / (80 * K))
  set c4 : ℝ := Real.sqrt (δ_max * c_rad / (8 * C_vol * K))
  set c : ℝ := min (min c1 c2) (min c3 c4) / 2 with hc_def
  have hc1_pos : 0 < c1 := lt_min hh0_pos (by norm_num)
  have hc2_pos : 0 < c2 := lt_min one_pos (inv_pos.mpr (by positivity))
  have hc3_pos : 0 < c3 := lt_min one_pos (by positivity)
  have hc4_pos : 0 < c4 := Real.sqrt_pos.mpr (by positivity)
  have hc_pos : 0 < c := by
    have : 0 < min (min c1 c2) (min c3 c4) := lt_min (lt_min hc1_pos hc2_pos) (lt_min hc3_pos hc4_pos)
    linarith
  have hc_le1 : c ≤ 1 := by
    have : c ≤ c2 / 2 := by
      dsimp [c]; linarith [min_le_left (min c1 c2) (min c3 c4), min_le_right c1 c2]
    have : c2 ≤ 1 := min_le_left _ _
    linarith
  refine ⟨(δ_max / 2) * c ^ d, by positivity, fun U hU_open hU_bdd hU_cnt => ?_⟩
  have hU_ne : U ≠ ∅ := by
    intro hemp
    subst hemp
    simp [dirichletCount] at hU_cnt
  have hU_vol_pos : 0 < volume U :=
    hU_open.measure_pos volume (Set.nonempty_iff_ne_empty.mpr hU_ne)
  have hU_bpo : IsBoundedPosOpen U := ⟨hU_open, hU_bdd, hU_vol_pos⟩
  have hU_fvo : IsFiniteVolOpen U := hU_bpo.isFiniteVolOpen
  have hV_pos : 0 < vol U := hU_fvo.vol_pos
  have h1V_ge1 : (1 : ℝ) ≤ 1 + vol U := by linarith
  have h1V_pos : 0 < 1 + vol U := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set h : ℝ := c * (1 + vol U) ^ (-(((d : ℝ) - 1) / (2 * (d : ℝ)))) with hh_def
  have hpow_le1 : (1 + vol U) ^ (-(((d : ℝ) - 1) / (2 * (d : ℝ)))) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos h1V_ge1
    have : 0 ≤ ((d : ℝ) - 1) / (2 * (d : ℝ)) := by apply div_nonneg <;> linarith
    linarith
  have hpow_pos : 0 < (1 + vol U) ^ (-(((d : ℝ) - 1) / (2 * (d : ℝ)))) :=
    Real.rpow_pos_of_pos h1V_pos _
  have hh_pos : 0 < h := mul_pos hc_pos hpow_pos
  have hh_le_c : h ≤ c := by nlinarith
  have hh_le_h0 : h ≤ h0 := by
    have hc_le_c1 : c ≤ c1 := by
      dsimp [c]; linarith [min_le_left (min c1 c2) (min c3 c4), min_le_left c1 c2, hc1_pos]
    exact le_trans hh_le_c (le_trans hc_le_c1 (min_le_left _ _))
  have hh_le_quarter : h ≤ 1 / 4 := by
    have hc_le_c1 : c ≤ c1 := by
      dsimp [c]; linarith [min_le_left (min c1 c2) (min c3 c4), min_le_left c1 c2, hc1_pos]
    exact le_trans hh_le_c (le_trans hc_le_c1 (min_le_right _ _))
  have hh_le1 : h ≤ 1 := le_trans hh_le_c hc_le1
  have hh_pow_le : h ^ (d + 2) ≤ c := by
    calc h ^ (d + 2) = h * h ^ (d + 1) := by rw [pow_succ']
      _ ≤ h * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hh_pos) hh_le1) (le_of_lt hh_pos)
      _ = h := mul_one h
      _ ≤ c := hh_le_c
  set θ : ℝ := K * h ^ (d + 2) with hθ_def
  have hθ_pos : 0 < θ := mul_pos hK_pos (pow_pos hh_pos _)
  have hθ_le : θ ≤ 1 / 8 := by
    have hc_le_c2 : c ≤ c2 := by
      dsimp [c]; linarith [min_le_left (min c1 c2) (min c3 c4), min_le_right c1 c2, hc2_pos]
    have hc_le_inv : c ≤ (8 * K)⁻¹ := le_trans hc_le_c2 (min_le_right _ _)
    calc θ = K * h ^ (d + 2) := rfl
      _ ≤ K * c := mul_le_mul_of_nonneg_left hh_pow_le (le_of_lt hK_pos)
      _ ≤ K * (8 * K)⁻¹ := mul_le_mul_of_nonneg_left hc_le_inv (le_of_lt hK_pos)
      _ = 1 / 8 := by field_simp
  set ε : ℝ := 4 * θ / c_rad with hε_def
  have hε_pos : 0 < ε := div_pos (by linarith) hcrad
  have hε_le : ε ≤ 1 / 20 := by
    have hc_le_c3 : c ≤ c3 := by
      dsimp [c]; linarith [min_le_right (min c1 c2) (min c3 c4), min_le_left c3 c4, hc3_pos]
    have hc_le_rad : c ≤ c_rad / (80 * K) := le_trans hc_le_c3 (min_le_right _ _)
    have h4θ : 4 * θ ≤ c_rad / 20 := by
      calc 4 * θ = 4 * K * h ^ (d + 2) := by rw [hθ_def]; ring
        _ ≤ 4 * K * c := mul_le_mul_of_nonneg_left hh_pow_le (by positivity)
        _ ≤ 4 * K * (c_rad / (80 * K)) := mul_le_mul_of_nonneg_left hc_le_rad (by positivity)
        _ = c_rad / 20 := by field_simp; ring
    rw [hε_def, div_le_iff₀ hcrad]
    linarith
  have h4θ_le : 4 * θ ≤ c_rad * ε := by
    rw [hε_def]; field_simp; rfl
  obtain ⟨p, hp_dense, hp_high⟩ := hDense U hU_bpo (by omega : 1 ≤ dirichletCount U 1) hh_pos hh_le_h0
  obtain ⟨G_tilde, hGt_bpo, hGt_cnt, hGt_vol⟩ :=
    hTrans U hU_bpo hU_cnt p hh_pos hh_le_quarter hp_dense hp_high
      C_a hCa_pos (fun ha0 ha1 => hLem91 ha0 ha1) hθ_le hε_pos hε_le h4θ_le
  refine ⟨G_tilde, hGt_bpo.1, hGt_bpo.2.1, hGt_cnt, ?_⟩
  have hdiff_vol : vol (U \ Metric.closedBall p h) ≤ vol U - δ_max * h ^ d := by
    have hsub : U ∩ Metric.ball p h ⊆ U ∩ Metric.closedBall p h :=
      Set.inter_subset_inter_right U Metric.ball_subset_closedBall
    have hvol_le : vol (U ∩ Metric.ball p h) ≤ vol (U ∩ Metric.closedBall p h) :=
      ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hU_fvo.2.2))
        (measure_mono hsub)
    have hpart : volume (U \ Metric.closedBall p h) + volume (U ∩ Metric.closedBall p h) = volume U := by
      rw [add_comm]
      exact measure_inter_add_sdiff U Metric.isClosed_closedBall.measurableSet
    have hfin1 : volume (U \ Metric.closedBall p h) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hU_fvo.2.2)
    have hfin2 : volume (U ∩ Metric.closedBall p h) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hU_fvo.2.2)
    have hpart_real : vol (U \ Metric.closedBall p h) + vol (U ∩ Metric.closedBall p h) = vol U := by
      unfold vol
      rw [← ENNReal.toReal_add hfin1 hfin2, hpart]
    linarith
  have hcost_le : C_vol * ε * (vol U) ^ (1 - 1 / (d : ℝ)) ≤ (δ_max / 2) * h ^ d := by
    have hV_rpow : (vol U) ^ (1 - 1 / (d : ℝ)) ≤ (1 + vol U) ^ (1 - 1 / (d : ℝ)) := by
      apply Real.rpow_le_rpow (le_of_lt hV_pos) (by linarith)
      have : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hd_pos]; linarith
      linarith
    have hh2 : h ^ 2 = c ^ 2 * (1 + vol U) ^ (-(((d : ℝ) - 1) / (d : ℝ))) := by
      rw [hh_def, mul_pow, ← Real.rpow_natCast ((1 + vol U) ^ _) 2,
          ← Real.rpow_mul (le_of_lt h1V_pos)]
      congr 2
      push_cast; field_simp
    have hexp_cancel :
        (1 + vol U) ^ (-(((d : ℝ) - 1) / (d : ℝ))) * (1 + vol U) ^ (1 - 1 / (d : ℝ)) = 1 := by
      rw [← Real.rpow_add h1V_pos]
      have h0 : -(((d : ℝ) - 1) / (d : ℝ)) + (1 - 1 / (d : ℝ)) = 0 := by field_simp; ring
      rw [h0, Real.rpow_zero]
    have hh2_V : h ^ 2 * (vol U) ^ (1 - 1 / (d : ℝ)) ≤ c ^ 2 := by
      calc h ^ 2 * (vol U) ^ (1 - 1 / (d : ℝ))
          ≤ h ^ 2 * (1 + vol U) ^ (1 - 1 / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hV_rpow (sq_nonneg h)
        _ = c ^ 2 * ((1 + vol U) ^ (-(((d : ℝ) - 1) / (d : ℝ))) *
              (1 + vol U) ^ (1 - 1 / (d : ℝ))) := by rw [hh2]; ring
        _ = c ^ 2 := by rw [hexp_cancel, mul_one]
    have hc_le_c4 : c ≤ c4 := by
      dsimp [c]; linarith [min_le_right (min c1 c2) (min c3 c4), min_le_right c3 c4, hc4_pos]
    have hc_sq : c ^ 2 ≤ δ_max * c_rad / (8 * C_vol * K) := by
      calc c ^ 2 ≤ c4 ^ 2 := by nlinarith
        _ = δ_max * c_rad / (8 * C_vol * K) := Real.sq_sqrt (by positivity)
    have hcoeff : C_vol * (4 * K / c_rad) * c ^ 2 ≤ δ_max / 2 := by
      calc C_vol * (4 * K / c_rad) * c ^ 2
          ≤ C_vol * (4 * K / c_rad) * (δ_max * c_rad / (8 * C_vol * K)) :=
            mul_le_mul_of_nonneg_left hc_sq (by positivity)
        _ = δ_max / 2 := by field_simp; ring
    have heq_cost :
        C_vol * ε * (vol U) ^ (1 - 1 / (d : ℝ)) =
          (C_vol * (4 * K / c_rad)) * (h ^ 2 * (vol U) ^ (1 - 1 / (d : ℝ))) * h ^ d := by
      rw [hε_def, hθ_def, pow_add]; ring
    rw [heq_cost]
    calc (C_vol * (4 * K / c_rad)) * (h ^ 2 * (vol U) ^ (1 - 1 / (d : ℝ))) * h ^ d
        ≤ (C_vol * (4 * K / c_rad)) * c ^ 2 * h ^ d := by
          apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_left hh2_V (by positivity)
          · exact pow_nonneg (le_of_lt hh_pos) d
      _ ≤ (δ_max / 2) * h ^ d :=
          mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (le_of_lt hh_pos) d)
  have hhd : h ^ d = c ^ d * (1 + vol U) ^ (-(((d : ℝ) - 1) / 2)) := by
    rw [hh_def, mul_pow, ← Real.rpow_natCast ((1 + vol U) ^ _) d,
        ← Real.rpow_mul (le_of_lt h1V_pos)]
    congr 2
    field_simp
  calc vol G_tilde
      ≤ vol (U \ Metric.closedBall p h) + C_vol * ε * (vol U) ^ (1 - 1 / (d : ℝ)) := hGt_vol
    _ ≤ (vol U - δ_max * h ^ d) + (δ_max / 2) * h ^ d := add_le_add hdiff_vol hcost_le
    _ = vol U - (δ_max / 2) * h ^ d := by ring
    _ = vol U - (δ_max / 2) * c ^ d * (1 + vol U) ^ (-(((d : ℝ) - 1) / 2)) := by rw [hhd]; ring

end PolyaHighDim
