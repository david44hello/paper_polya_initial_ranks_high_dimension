-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Inputs.Published
public import PolyaHighDim.Inputs.Standard
public import PolyaHighDim.Proofs.CoreSpectral
public import PolyaHighDim.Proofs.YangGammaTrace
public import PolyaHighDim.Proofs.GaussianRearrangement
public import PolyaHighDim.Proofs.AiryRationalBounds
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.Instances.Matrix

/-!
# Sections 3–5: Bridge Concentration, Airy Trace Lemma 5.1, and Proof of Theorem 1.1

Proves with zero sorries:
- `bridge_layer_cake`: layer-cake identity via Fubini (`integral_integral_swap`).
- `lemma_5_1` (Lemma 5.1): exact Airy trace identity `H(a) = airyBridgeSum a`.
- `bridgeCovMatrix_posSemidef`: `Q_{ij} = min(s_i, s_j) - s_i s_j` is positive semidefinite.
- `ball_overlap_mono_radius`: `R_1 ≤ R_2 → J_{p,Q}(B_{R_1}) ≤ J_{p,Q}(B_{R_2})` via dilation &
  convexity of the unit ball.
- `dyadic_grid_approx`: finite dyadic-grid approximation to `H_full a` via continuity & DCT.
- `theorem_1_1_of_lt_const` and `theorem_1_1_unsliced_proof`: finite-time bridge bound
  (3.1) for arbitrary finite-volume open sets `U` (including unbounded exhaustion).
- `theorem_1_1_proof` (`1.825`), `theorem_1_1_rs_lw_proof` (`1.610`), and
  `theorem_1_1_unsliced_proof` (`1.423`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Matrix Real Classical

noncomputable section

namespace PolyaHighDim

/-! ## Helper lemmas for `Finset.fold max` and real PSD scaling -/

private theorem le_fold_max_init {α : Type*} (f : α → ℝ) (S : Finset α) :
    (0 : ℝ) ≤ Finset.fold max 0 f S := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.fold_insert ha]
    exact le_trans ih (le_max_right _ _)

private theorem le_fold_max_of_mem {α : Type*} (f : α → ℝ) {S : Finset α} {a : α} (ha : a ∈ S) :
    f a ≤ Finset.fold max 0 f S := by
  induction S using Finset.induction_on with
  | empty => cases ha
  | insert b S hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

private theorem posSemidef_smul_real {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (c • Q).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hQ ⊢
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.smul_apply]
    have hij := congr_fun (congr_fun hQ.1 i) j
    simpa [Matrix.conjTranspose_apply] using congr_arg (c * ·) hij
  · have hmul : (c • Q).mulVec v = c • Q.mulVec v := Matrix.smul_mulVec c Q v
    rw [hmul, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (hQ.2 v)

/-! ## 1. Layer-cake identity & Lemma 5.1 (Airy trace formula) -/

/-- Path maximum of a continuous Brownian bridge is nonnegative (`B_0 = 0 ⇒ M ≥ 0`). -/
theorem bridgeMax_nonneg (hBB : BrownianBridgeAiryStandard) (w : hBB.Ω) :
    0 ≤ hBB.bridgeMax w := by
  rw [hBB.bridgeMax_eq w]
  have hbdd : BddAbove ((hBB.B w) '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn (hBB.B_continuous w)).bddAbove
  exact le_csSup hbdd ⟨0, ⟨le_refl 0, zero_le_one⟩, hBB.B_zero w⟩

/-- **Layer-cake identity (proved directly via Fubini, not assumed):**
For `a > 0`, `E[exp(a Y - a M)] = a ∫_0^∞ E[1_{M < x} exp(-a(x - Y))] dx`. -/
theorem bridge_layer_cake (hBB : BrownianBridgeAiryStandard) {a : ℝ} (ha : 0 < a) :
    letI := hBB.instMeas
    (∫ w, Real.exp (a * hBB.bridgeInt w - a * hBB.bridgeMax w) ∂hBB.P) =
      a * ∫ x in Set.Ioi (0 : ℝ),
        ∫ w, (if hBB.bridgeMax w < x then Real.exp (-a * (x - hBB.bridgeInt w)) else 0) ∂hBB.P := by
  letI := hBB.instMeas
  letI := hBB.isProb
  have hane : a ≠ 0 := ne_of_gt ha
  have hinner : ∀ w : hBB.Ω,
      a * ∫ x in Set.Ioi (0 : ℝ),
        (if hBB.bridgeMax w < x then Real.exp (-a * (x - hBB.bridgeInt w)) else 0) =
      Real.exp (a * hBB.bridgeInt w - a * hBB.bridgeMax w) := by
    intro w
    have hM0 : 0 ≤ hBB.bridgeMax w := bridgeMax_nonneg hBB w
    have hsplit : (fun x : ℝ => if hBB.bridgeMax w < x then Real.exp (-a * (x - hBB.bridgeInt w)) else 0) =
        (Set.Ioi (hBB.bridgeMax w)).indicator (fun x => Real.exp (a * hBB.bridgeInt w) * Real.exp (-a * x)) := by
      ext x
      by_cases hx : hBB.bridgeMax w < x
      · simp only [hx, ↓reduceIte, Set.indicator_of_mem (Set.mem_Ioi.mpr hx), ← Real.exp_add]
        congr 1; ring
      · simp [hx, Set.indicator_of_notMem]
    rw [hsplit, MeasureTheory.integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hM0),
        MeasureTheory.integral_const_mul]
    have hint : ∫ x in Set.Ioi (hBB.bridgeMax w), Real.exp (-a * x) =
        Real.exp (-a * hBB.bridgeMax w) / a := by
      have hderiv : ∀ x ∈ Set.Ici (hBB.bridgeMax w),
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
    have hmul : a * (Real.exp (a * hBB.bridgeInt w) * (Real.exp (-a * hBB.bridgeMax w) / a)) =
        Real.exp (a * hBB.bridgeInt w) * Real.exp (-a * hBB.bridgeMax w) := by field_simp [hane]
    rw [hmul, ← Real.exp_add]
    congr 1; ring
  let F : ℝ × hBB.Ω → ℝ := fun p =>
    if hBB.bridgeMax p.2 < p.1 then Real.exp (-a * (p.1 - hBB.bridgeInt p.2)) else 0
  have hF_nn : ∀ p, 0 ≤ F p := fun p => by dsimp [F]; split_ifs <;> positivity
  have hF_meas : Measurable F := by
    apply Measurable.ite
    · exact measurableSet_lt (hBB.bridgeMax_measurable.comp measurable_snd) measurable_fst
    · exact Real.measurable_exp.comp (measurable_const.mul (measurable_fst.sub
        (hBB.bridgeInt_measurable.comp measurable_snd)))
    · exact measurable_const
  have hYM : ∀ w : hBB.Ω, hBB.bridgeInt w ≤ hBB.bridgeMax w := by
    intro w
    rw [hBB.bridgeInt_eq w, hBB.bridgeMax_eq w]
    have hbdd : BddAbove ((hBB.B w) '' Set.Icc (0 : ℝ) 1) :=
      (isCompact_Icc.image_of_continuousOn (hBB.B_continuous w)).bddAbove
    have hint_B : IntegrableOn (hBB.B w) (Set.Icc (0 : ℝ) 1) volume :=
      (hBB.B_continuous w).integrableOn_Icc
    have hle : ∫ s in Set.Icc (0 : ℝ) 1, hBB.B w s ≤
        ∫ _s in Set.Icc (0 : ℝ) 1, sSup ((hBB.B w) '' Set.Icc (0 : ℝ) 1) := by
      apply setIntegral_mono_on hint_B integrableOn_const measurableSet_Icc
      intro s hs; exact le_csSup hbdd ⟨s, hs, rfl⟩
    simpa [Real.volume_Icc] using hle
  -- Prove integrability of `F` on `(volume.restrict (Ioi 0)).prod hBB.P` via `integrable_prod_iff'`:
  have hF_int : Integrable F ((volume.restrict (Set.Ioi (0 : ℝ))).prod hBB.P) := by
    rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun w => ?_, ?_⟩
    · have hsplit : (fun x : ℝ => F (x, w)) =
          (Set.Ioi (hBB.bridgeMax w)).indicator (fun x => Real.exp (a * hBB.bridgeInt w) * Real.exp (-a * x)) := by
        ext x; dsimp [F]; by_cases hx : hBB.bridgeMax w < x
        · simp only [hx, ↓reduceIte, Set.indicator_of_mem (Set.mem_Ioi.mpr hx), ← Real.exp_add]
          congr 1; ring
        · simp [hx, Set.indicator_of_notMem]
      rw [hsplit]
      apply Integrable.indicator _ measurableSet_Ioi
      exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul _
    · have heq_norm : (fun w : hBB.Ω => ∫ x in Set.Ioi (0 : ℝ), ‖F (x, w)‖) =
          fun w => a⁻¹ * Real.exp (a * hBB.bridgeInt w - a * hBB.bridgeMax w) := by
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
          ((measurable_const.mul hBB.bridgeInt_measurable).sub
            (measurable_const.mul hBB.bridgeMax_measurable))).const_mul a⁻¹).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt ha)) (le_of_lt (Real.exp_pos _)))]
        have hle1 : Real.exp (a * hBB.bridgeInt w - a * hBB.bridgeMax w) ≤ 1 := by
          rw [Real.exp_le_one_iff]; have := hYM w; nlinarith
        calc a⁻¹ * Real.exp (a * hBB.bridgeInt w - a * hBB.bridgeMax w)
            ≤ a⁻¹ * 1 := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr (le_of_lt ha))
          _ = a⁻¹ := mul_one _
  have hswap := MeasureTheory.integral_integral_swap (f := fun x w => F (x, w)) hF_int
  change (∫ w, Real.exp (a * hBB.bridgeInt w - a * hBB.bridgeMax w) ∂hBB.P) =
      a * ∫ x in Set.Ioi (0 : ℝ), ∫ w, F (x, w) ∂hBB.P
  rw [hswap, ← MeasureTheory.integral_const_mul]
  congr 1; ext w; exact (hinner w).symm

/-- **Lemma 5.1 (Airy trace formula, Section 5):**
For every `a > 0`, `H(a) = √(2π) a e^{-a²/24} ∑_{j≥1} exp(-(a²/2)^{1/3} b_j)`. -/
theorem lemma_5_1 (hBB : BrownianBridgeAiryStandard) {a : ℝ} (ha : 0 < a) :
    hBB.H_full a = airyBridgeSum a := by
  rw [hBB.bridge_tilt_eq a ha, bridge_layer_cake hBB ha, hBB.airy_feynman_kac a ha]
  unfold airyBridgeSum
  ring

/-! ## 2. Bridge covariance PSD and exact Weyl count identity -/

/-- The Brownian bridge covariance matrix `Q_{ij} = min(s_i, s_j) - s_i s_j` for strictly
increasing times `0 < s_0 < ... < s_{r-1} < 1` is real symmetric positive semidefinite. -/
theorem bridgeCovMatrix_posSemidef {r : ℕ} (s : Fin r → ℝ)
    (hs : ∀ i, 0 < s i ∧ s i < 1) (hmono : StrictMono s) :
    (bridgeCovMatrix s).PosSemidef := by
  let t : ℕ → ℝ := fun k =>
    if hk : k = 0 then 0
    else if hkr : k ≤ r then s ⟨k - 1, by omega⟩
    else 1
  have ht_mono : ∀ k : Fin (r + 1), 0 ≤ t (k.1 + 1) - t k.1 := by
    intro k
    by_cases hk0 : k.1 = 0
    · dsimp [t]
      simp only [hk0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, sub_zero]
      split_ifs with h1
      · exact le_of_lt (hs ⟨0, by omega⟩).1
      · norm_num
    · by_cases hkr : k.1 < r
      · dsimp [t]
        have h1 : k.1 ≠ 0 := hk0
        have h2 : k.1 ≤ r := le_of_lt hkr
        have h3 : k.1 + 1 ≠ 0 := by omega
        have h4 : k.1 + 1 ≤ r := hkr
        simp only [h1, h2, h3, h4, ↓reduceDIte, Nat.add_sub_cancel]
        exact sub_nonneg.mpr (le_of_lt (hmono (show (⟨k.1 - 1, by omega⟩ : Fin r) < ⟨k.1, hkr⟩ from by show k.1 - 1 < k.1; omega)))
      · have hkeq : k.1 = r := by omega
        dsimp [t]
        have h1 : r ≠ 0 := by omega
        have h2 : ¬ (r + 1 ≤ r) := by omega
        simp only [hkeq, h1, le_refl, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, h2]
        exact sub_nonneg.mpr (le_of_lt (hs ⟨r - 1, by omega⟩).2)
  have hsum_len : ∑ k : Fin (r + 1), (t (k.1 + 1) - t k.1) = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => t (k + 1) - t k), Finset.sum_range_sub t (r + 1)]
    dsimp [t]; simp
  have hsum_ind : ∀ i : Fin r,
      ∑ k : Fin (r + 1), (t (k.1 + 1) - t k.1) * (if k.1 ≤ i.1 then (1 : ℝ) else 0) = s i := by
    intro i
    have hr1 : ∑ k : Fin (r + 1), (t (k.1 + 1) - t k.1) * (if k.1 ≤ i.1 then (1 : ℝ) else 0) =
        ∑ k ∈ Finset.range (i.1 + 1), (t (k + 1) - t k) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (t (k + 1) - t k) * (if k ≤ i.1 then (1 : ℝ) else 0))]
      rw [← Finset.sum_subset (Finset.range_mono (show i.1 + 1 ≤ r + 1 by omega))]
      · apply Finset.sum_congr rfl; intro k hk
        rw [Finset.mem_range] at hk; simp [show k ≤ i.1 by omega]
      · intro k _ hk; rw [Finset.mem_range] at hk; simp [show ¬ (k ≤ i.1) by omega]
    rw [hr1, Finset.sum_range_sub t (i.1 + 1)]
    dsimp [t]; simp [show i.1 + 1 ≤ r from i.2]
  have hsum_ind2 : ∀ i j : Fin r,
      ∑ k : Fin (r + 1), (t (k.1 + 1) - t k.1) *
        ((if k.1 ≤ i.1 then (1 : ℝ) else 0) * (if k.1 ≤ j.1 then (1 : ℝ) else 0)) =
        min (s i) (s j) := by
    intro i j
    rcases le_total i j with hij | hji
    · rw [min_eq_left (hmono.monotone hij), ← hsum_ind i]
      apply Finset.sum_congr rfl; intro k _
      by_cases hki : k.1 ≤ i.1
      · simp [hki, le_trans hki hij]
      · simp [hki]
    · rw [min_eq_right (hmono.monotone hji), ← hsum_ind j]
      apply Finset.sum_congr rfl; intro k _
      by_cases hkj : k.1 ≤ j.1
      · simp [hkj, le_trans hkj hji]
      · simp [hkj]
  have hsymm : (bridgeCovMatrix s).IsHermitian := by
    ext i j; simp [bridgeCovMatrix, min_comm, mul_comm]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun v => ?_⟩
  have hquad :
      star v ⬝ᵥ (bridgeCovMatrix s).mulVec v =
        ∑ k : Fin (r + 1), (t (k.1 + 1) - t k.1) *
          (∑ i : Fin r, v i * ((if k.1 ≤ i.1 then (1 : ℝ) else 0) - s i)) ^ 2 := by
    have h1 : ∀ k : Fin (r + 1),
        (∑ i : Fin r, v i * ((if k.1 ≤ i.1 then (1 : ℝ) else 0) - s i)) ^ 2 =
        ∑ i : Fin r, ∑ j : Fin r, v i * v j *
          (((if k.1 ≤ i.1 then (1 : ℝ) else 0) * (if k.1 ≤ j.1 then (1 : ℝ) else 0)) -
            s i * (if k.1 ≤ j.1 then (1 : ℝ) else 0) -
            s j * (if k.1 ≤ i.1 then (1 : ℝ) else 0) +
            s i * s j) := by
      intro k; rw [sq, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    simp_rw [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (r + 1))))]
    have hinner : ∀ i j : Fin r,
        ∑ k : Fin (r + 1), (t (k.1 + 1) - t k.1) *
          (v i * v j * (((if k.1 ≤ i.1 then (1 : ℝ) else 0) * (if k.1 ≤ j.1 then (1 : ℝ) else 0)) -
            s i * (if k.1 ≤ j.1 then (1 : ℝ) else 0) -
            s j * (if k.1 ≤ i.1 then (1 : ℝ) else 0) +
            s i * s j)) =
        v i * v j * (min (s i) (s j) - s i * s j) := by
      intro i j
      have hfactor : ∀ k : Fin (r + 1),
          (t (k.1 + 1) - t k.1) *
            (v i * v j * (((if k.1 ≤ i.1 then (1 : ℝ) else 0) * (if k.1 ≤ j.1 then (1 : ℝ) else 0)) -
              s i * (if k.1 ≤ j.1 then (1 : ℝ) else 0) -
              s j * (if k.1 ≤ i.1 then (1 : ℝ) else 0) +
              s i * s j)) =
          v i * v j *
            ((t (k.1 + 1) - t k.1) * ((if k.1 ≤ i.1 then (1 : ℝ) else 0) * (if k.1 ≤ j.1 then (1 : ℝ) else 0)) -
             s i * ((t (k.1 + 1) - t k.1) * (if k.1 ≤ j.1 then (1 : ℝ) else 0)) -
             s j * ((t (k.1 + 1) - t k.1) * (if k.1 ≤ i.1 then (1 : ℝ) else 0)) +
             s i * s j * (t (k.1 + 1) - t k.1)) := by intro k; ring
      simp_rw [hfactor, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
               ← Finset.mul_sum, hsum_ind2 i j, hsum_ind j, hsum_ind i, hsum_len]
      ring
    simp_rw [hinner]
    simp only [dotProduct, Matrix.mulVec, bridgeCovMatrix, Matrix.of_apply, star_trivial,
               Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hquad]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (ht_mono k) (sq_nonneg _)

/-- Exact identity `L_{0,d} * V * E_n^{d/2} = n` at the Weyl prediction `E_n = polyaWeylEnergy d V n`. -/
theorem weyl_count_at_polyaWeylEnergy {d : ℕ} (hd : 1 ≤ d) {V : ℝ} (hV : 0 < V)
    {n : ℕ} (hn : 1 ≤ n) :
    weylConst 0 d * V * (polyaWeylEnergy d V n) ^ ((d : ℝ) / 2) = (n : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hω : 0 < unitBallVol d := unitBallVol_pos hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [weylConst_zero_eq hd]
  unfold polyaWeylEnergy
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _)]
  rw [← Real.rpow_mul (by positivity)]
  have hexp : (2 : ℝ) / (d : ℝ) * ((d : ℝ) / 2) = 1 := by field_simp
  rw [hexp, Real.rpow_one]
  have h4pi : (4 * Real.pi ^ 2 : ℝ) = (2 * Real.pi) ^ 2 := by ring
  rw [h4pi, ← Real.rpow_natCast (2 * Real.pi) 2, ← Real.rpow_mul (by positivity)]
  have hexp2 : ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) := by push_cast; ring
  rw [hexp2]
  have hcancel : (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ (d : ℝ) = 1 := by
    rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
  have hωne : unitBallVol d ≠ 0 := ne_of_gt hω
  have hVne : V ≠ 0 := ne_of_gt hV
  calc (2 * Real.pi) ^ (-(d : ℝ)) * unitBallVol d * V *
        ((2 * Real.pi) ^ (d : ℝ) * ((n : ℝ) / (unitBallVol d * V)))
      = ((2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ (d : ℝ)) *
        ((unitBallVol d * V) * ((n : ℝ) / (unitBallVol d * V))) := by ring
    _ = 1 * (n : ℝ) := by rw [hcancel, mul_div_cancel₀ _ (mul_ne_zero hωne hVne)]
    _ = (n : ℝ) := one_mul _

/-! ## 3. Radius monotonicity of `gaussOverlapProb` on balls (proved directly) -/

private def scaledBallInd {d r p : ℕ} (hp : p ≤ d) (Q : Matrix (Fin r) (Fin r) ℝ) (R : ℝ)
    (O : OrthGroup d) (y : Euc d) (W : Fin r → Fin p → ℝ) : ℝ :=
  if ∀ j : Fin r,
      y + R⁻¹ • actOrth O (embedFirst d p hp (matVecApply (psdSqrt Q) W j)) ∈
        Metric.ball (0 : Euc d) 1
    then 1 else 0

private theorem my_continuous_finset_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem my_tendsto_finset_sum {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem measurable_actOrth_embed {d r p : ℕ} (hp : p ≤ d) (Q : Matrix (Fin r) (Fin r) ℝ)
    (j : Fin r) :
    Continuous (fun t : (OrthGroup d × Euc d) × (Fin r → Fin p → ℝ) =>
      actOrth t.1.1 (embedFirst d p hp (matVecApply (psdSqrt Q) t.2 j))) := by
  have h1 : Continuous (fun t : (OrthGroup d × Euc d) × (Fin r → Fin p → ℝ) =>
      (fun i : Fin d => (t.1.1.1.mulVec (embedFirst d p hp (matVecApply (psdSqrt Q) t.2 j)).ofLp) i)) := by
    apply continuous_pi; intro i
    simp only [Matrix.mulVec, dotProduct]
    refine my_continuous_finset_sum _ fun c _ => ?_
    have hO : Continuous (fun t : (OrthGroup d × Euc d) × (Fin r → Fin p → ℝ) => t.1.1.1 i c) := by
      have h1 : Continuous (fun t : (OrthGroup d × Euc d) × (Fin r → Fin p → ℝ) => t.1.1) :=
        continuous_fst.comp continuous_fst
      have h2 : Continuous (fun O : OrthGroup d => (O.1 : Matrix (Fin d) (Fin d) ℝ)) :=
        continuous_subtypeVal
      have h3 : Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => M i c) :=
        (continuous_apply c).comp (continuous_apply i)
      exact h3.comp (h2.comp h1)
    apply hO.mul
    simp only [embedFirst, WithLp.ofLp_toLp]
    split_ifs with hc
    · simp only [matVecApply, WithLp.ofLp_toLp]
      exact my_continuous_finset_sum _ fun k _ =>
        continuous_const.mul
          (((continuous_apply (⟨c.1, hc⟩ : Fin p)).comp
            (continuous_apply k : Continuous fun W : Fin r → Fin p → ℝ => W k)).comp
            (continuous_snd : Continuous fun t : (OrthGroup d × Euc d) × (Fin r → Fin p → ℝ) => t.2))
    · exact continuous_const
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp h1

private theorem measurable_scaledBallInd {d r p : ℕ} (hp : p ≤ d) (Q : Matrix (Fin r) (Fin r) ℝ)
    (R : ℝ) :
    Measurable (fun t : (OrthGroup d × Euc d) × (Fin r → Fin p → ℝ) =>
      scaledBallInd hp Q R t.1.1 t.1.2 t.2) := by
  unfold scaledBallInd
  apply Measurable.ite _ measurable_const measurable_const
  have heq : {t : (OrthGroup d × Euc d) × (Fin r → Fin p → ℝ) | ∀ j : Fin r,
      t.1.2 + R⁻¹ • actOrth t.1.1 (embedFirst d p hp (matVecApply (psdSqrt Q) t.2 j)) ∈
        Metric.ball (0 : Euc d) 1} =
      ⋂ j : Fin r, (fun t : (OrthGroup d × Euc d) × (Fin r → Fin p → ℝ) =>
        t.1.2 + R⁻¹ • actOrth t.1.1 (embedFirst d p hp (matVecApply (psdSqrt Q) t.2 j))) ⁻¹'
        Metric.ball (0 : Euc d) 1 := by ext t; simp
  rw [heq]
  have hsmul : ∀ j : Fin r,
      Continuous (fun t : (OrthGroup d × Euc d) × (Fin r → Fin p → ℝ) =>
        R⁻¹ • actOrth t.1.1 (embedFirst d p hp (matVecApply (psdSqrt Q) t.2 j))) := fun j =>
    (continuous_const (y := R⁻¹)).smul (measurable_actOrth_embed hp Q j)
  exact MeasurableSet.iInter fun j => Metric.isOpen_ball.measurableSet.preimage
    (((continuous_snd.comp continuous_fst).add (hsmul j)).measurable)

private theorem gaussOverlapProb_ball_eq_scaled {d r p : ℕ} (hd : 1 ≤ d) (hp : p ≤ d)
    (Q : Matrix (Fin r) (Fin r) ℝ) {R : ℝ} (hR : 0 < R) :
    gaussOverlapProb p hp Q (Metric.ball (0 : Euc d) R) =
      (unitBallVol d)⁻¹ *
        ∫ O : OrthGroup d,
          ∫ y in Metric.ball (0 : Euc d) 1,
            ∫ W : Fin r → Fin p → ℝ, scaledBallInd hp Q R O y W ∂(stdGaussMat r p)
          ∂volume
        ∂(haarProbOd d) := by
  have hball_eq : Metric.ball (0 : Euc d) R = dilateSet R (Metric.ball (0 : Euc d) 1) := by
    ext x
    simp only [dilateSet, Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right, norm_smul,
               Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    rw [inv_mul_lt_iff₀ hR, mul_one]
  have hvol_R : vol (Metric.ball (0 : Euc d) R) = R ^ d * unitBallVol d := by
    rw [hball_eq, vol_dilateSet hR]; rfl
  unfold gaussOverlapProb
  rw [hvol_R, mul_inv]
  have hRd_ne : R ^ d ≠ 0 := pow_ne_zero d (ne_of_gt hR)
  have hinner_eq : ∀ O : OrthGroup d,
      (∫ x in Metric.ball (0 : Euc d) R,
        ∫ W : Fin r → Fin p → ℝ,
          (if ∀ j : Fin r,
              x + actOrth O (embedFirst d p hp (matVecApply (psdSqrt Q) W j)) ∈
                Metric.ball (0 : Euc d) R
            then (1 : ℝ) else 0)
        ∂(stdGaussMat r p)) =
      R ^ d * ∫ y in Metric.ball (0 : Euc d) 1,
        ∫ W : Fin r → Fin p → ℝ, scaledBallInd hp Q R O y W ∂(stdGaussMat r p) := by
    intro O
    let g : Euc d → ℝ := fun x =>
      (Metric.ball (0 : Euc d) R).indicator (fun z =>
        ∫ W : Fin r → Fin p → ℝ,
          (if ∀ j : Fin r,
              z + actOrth O (embedFirst d p hp (matVecApply (psdSqrt Q) W j)) ∈
                Metric.ball (0 : Euc d) R
            then (1 : ℝ) else 0)
        ∂(stdGaussMat r p)) x
    have hscale_mem : ∀ (y : Euc d) (v : Euc d),
        (R • y + v ∈ Metric.ball (0 : Euc d) R) ↔ (y + R⁻¹ • v ∈ Metric.ball (0 : Euc d) 1) := by
      intro y v
      simp only [Metric.mem_ball, dist_zero_right]
      have h1 : R • (y + R⁻¹ • v) = R • y + v := by
        rw [smul_add, smul_inv_smul₀ (ne_of_gt hR)]
      rw [← h1, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
    have hcomp := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume) g R (hR := le_of_lt hR)
    have hdim : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
    rw [hdim, smul_eq_mul] at hcomp
    have hlhs : ∫ x, g x = ∫ x in Metric.ball (0 : Euc d) R,
        ∫ W : Fin r → Fin p → ℝ,
          (if ∀ j : Fin r,
              x + actOrth O (embedFirst d p hp (matVecApply (psdSqrt Q) W j)) ∈
                Metric.ball (0 : Euc d) R
            then (1 : ℝ) else 0) ∂(stdGaussMat r p) :=
      MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet
    have hrhs : ∫ y, g (R • y) = ∫ y in Metric.ball (0 : Euc d) 1,
        ∫ W : Fin r → Fin p → ℝ, scaledBallInd hp Q R O y W ∂(stdGaussMat r p) := by
      rw [← MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet]
      congr 1; ext y
      dsimp [g]
      have hmem : R • y ∈ Metric.ball (0 : Euc d) R ↔ y ∈ Metric.ball (0 : Euc d) 1 := by
        simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
        exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
      by_cases hy : y ∈ Metric.ball (0 : Euc d) 1
      · rw [Set.indicator_of_mem (hmem.mpr hy), Set.indicator_of_mem hy]
        congr 1; ext W; unfold scaledBallInd; simp_rw [hscale_mem]
      · rw [Set.indicator_of_notMem (mt hmem.mp hy), Set.indicator_of_notMem hy]
    rw [hlhs, hrhs] at hcomp
    have hmul := congrArg (fun z : ℝ => R ^ d * z) hcomp
    rw [← mul_assoc, mul_inv_cancel₀ hRd_ne, one_mul] at hmul
    exact hmul.symm
  simp_rw [hinner_eq, MeasureTheory.integral_const_mul]
  set I := ∫ O : OrthGroup d, ∫ y in Metric.ball (0 : Euc d) 1,
      ∫ W : Fin r → Fin p → ℝ, scaledBallInd hp Q R O y W ∂(stdGaussMat r p)
    ∂volume ∂(haarProbOd d)
  calc (R ^ d)⁻¹ * (unitBallVol d)⁻¹ * (R ^ d * I)
      = ((R ^ d)⁻¹ * R ^ d) * ((unitBallVol d)⁻¹ * I) := by ring
    _ = (unitBallVol d)⁻¹ * I := by rw [inv_mul_cancel₀ hRd_ne, one_mul]

private theorem integrable_scaledBallInd_W {d r p : ℕ} (hp : p ≤ d)
    (Q : Matrix (Fin r) (Fin r) ℝ) (R : ℝ) (O : OrthGroup d) (y : Euc d) :
    Integrable (fun W => scaledBallInd hp Q R O y W) (stdGaussMat r p) := by
  haveI : IsProbabilityMeasure (stdGaussMat r p) := by unfold stdGaussMat; infer_instance
  let F : (OrthGroup d × Euc d) × (Fin r → Fin p → ℝ) → ℝ := fun t => scaledBallInd hp Q R t.1.1 t.1.2 t.2
  have hF : Measurable F := measurable_scaledBallInd hp Q R
  have hm : Measurable (fun W : Fin r → Fin p → ℝ => F ((O, y), W)) :=
    hF.comp ((measurable_const (a := (O, y))).prodMk measurable_id)
  refine Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
    (Eventually.of_forall fun W => by unfold scaledBallInd; split_ifs <;> norm_num)

private theorem integrable_scaledBallInd_y {d r p : ℕ} (hp : p ≤ d)
    (Q : Matrix (Fin r) (Fin r) ℝ) (R : ℝ) (O : OrthGroup d) :
    IntegrableOn (fun y : Euc d => ∫ W, scaledBallInd hp Q R O y W ∂(stdGaussMat r p))
      (Metric.ball (0 : Euc d) 1) volume := by
  haveI : IsProbabilityMeasure (stdGaussMat r p) := by unfold stdGaussMat; infer_instance
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Euc d) 1)) := ⟨by simp [measure_ball_lt_top]⟩
  let F : (OrthGroup d × Euc d) × (Fin r → Fin p → ℝ) → ℝ := fun t => scaledBallInd hp Q R t.1.1 t.1.2 t.2
  have hF : Measurable F := measurable_scaledBallInd hp Q R
  have hm : StronglyMeasurable (fun y : Euc d => ∫ W, F ((O, y), W) ∂(stdGaussMat r p)) := by
    have hm0 : Measurable (Function.uncurry fun (y : Euc d) (W : Fin r → Fin p → ℝ) => F ((O, y), W)) :=
      hF.comp (((measurable_const (a := O)).prodMk measurable_fst).prodMk measurable_snd)
    exact hm0.stronglyMeasurable.integral_prod_right (ν := stdGaussMat r p)
  refine Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun W => by unfold scaledBallInd; split_ifs <;> norm_num)]
  calc ∫ W, scaledBallInd hp Q R O y W ∂(stdGaussMat r p)
      ≤ ∫ _W, (1 : ℝ) ∂(stdGaussMat r p) :=
        integral_mono (integrable_scaledBallInd_W hp Q R O y) (integrable_const 1)
          (fun W => by unfold scaledBallInd; split_ifs <;> norm_num)
    _ = 1 := by simp

private theorem integrable_scaledBallInd_O {d r p : ℕ} (hp : p ≤ d)
    (Q : Matrix (Fin r) (Fin r) ℝ) (R : ℝ) :
    Integrable (fun O : OrthGroup d => ∫ y in Metric.ball (0 : Euc d) 1,
      ∫ W, scaledBallInd hp Q R O y W ∂(stdGaussMat r p)) (haarProbOd d) := by
  haveI : IsProbabilityMeasure (haarProbOd d) := haarProbOd_isProb d
  haveI : IsProbabilityMeasure (stdGaussMat r p) := by unfold stdGaussMat; infer_instance
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Euc d) 1)) := ⟨by simp [measure_ball_lt_top]⟩
  have hm1 : StronglyMeasurable (Function.uncurry fun (O : OrthGroup d) (y : Euc d) =>
      ∫ W, scaledBallInd hp Q R O y W ∂(stdGaussMat r p)) := by
    have hm0 : Measurable (Function.uncurry fun (q : OrthGroup d × Euc d) (W : Fin r → Fin p → ℝ) =>
        scaledBallInd hp Q R q.1 q.2 W) := measurable_scaledBallInd hp Q R
    exact hm0.stronglyMeasurable.integral_prod_right
  have hm2 := hm1.integral_prod_right (ν := volume.restrict (Metric.ball (0 : Euc d) 1))
  refine Integrable.mono' (integrable_const (unitBallVol d)) hm2.aestronglyMeasurable
    (Eventually.of_forall fun O => ?_)
  rw [Real.norm_of_nonneg (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun y _ =>
    integral_nonneg fun W => by unfold scaledBallInd; split_ifs <;> norm_num)]
  calc ∫ y in Metric.ball (0 : Euc d) 1, ∫ W, scaledBallInd hp Q R O y W ∂(stdGaussMat r p)
      ≤ ∫ _y in Metric.ball (0 : Euc d) 1, (1 : ℝ) := by
        apply setIntegral_mono_on (integrable_scaledBallInd_y hp Q R O) integrableOn_const
          Metric.isOpen_ball.measurableSet
        intro y _
        calc ∫ W, scaledBallInd hp Q R O y W ∂(stdGaussMat r p)
            ≤ ∫ _W, (1 : ℝ) ∂(stdGaussMat r p) :=
              integral_mono (integrable_scaledBallInd_W hp Q R O y) (integrable_const 1)
                (fun W => by unfold scaledBallInd; split_ifs <;> norm_num)
          _ = 1 := by simp
    _ = unitBallVol d := by
        rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]; rfl

/-- **Radius monotonicity of `gaussOverlapProb` on balls (proved directly, not assumed):**
For `0 < R₁ ≤ R₂`, `J_{p, Q}(B_{R₁}) ≤ J_{p, Q}(B_{R₂})`. -/
theorem ball_overlap_mono_radius {d r p : ℕ} (hd : 1 ≤ d) (hp : p ≤ d)
    (Q : Matrix (Fin r) (Fin r) ℝ) {R1 R2 : ℝ} (hR1 : 0 < R1) (hR12 : R1 ≤ R2) :
    gaussOverlapProb p hp Q (Metric.ball (0 : Euc d) R1) ≤
    gaussOverlapProb p hp Q (Metric.ball (0 : Euc d) R2) := by
  have hR2 : 0 < R2 := lt_of_lt_of_le hR1 hR12
  have hω_pos : 0 < unitBallVol d := unitBallVol_pos hd
  rw [gaussOverlapProb_ball_eq_scaled hd hp Q hR1, gaussOverlapProb_ball_eq_scaled hd hp Q hR2]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (le_of_lt hω_pos))
  have hpt : ∀ (O : OrthGroup d) (y : Euc d), y ∈ Metric.ball (0 : Euc d) 1 →
      ∀ W : Fin r → Fin p → ℝ, scaledBallInd hp Q R1 O y W ≤ scaledBallInd hp Q R2 O y W := by
    intro O y hy W; unfold scaledBallInd
    split_ifs with h1 h2
    · exact le_refl 1
    · exfalso; apply h2; intro j
      set v := actOrth O (embedFirst d p hp (matVecApply (psdSqrt Q) W j))
      have hmem := convex_ball (0 : Euc d) 1 hy (h1 j)
        (sub_nonneg.mpr ((div_le_one hR2).mpr hR12))
        (div_nonneg (le_of_lt hR1) (le_of_lt hR2)) (sub_add_cancel 1 _)
      have hcomb : (1 - R1 / R2) • y + (R1 / R2) • (y + R1⁻¹ • v) = y + R2⁻¹ • v := by
        rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul]
        congr 2; field_simp [ne_of_gt hR1, ne_of_gt hR2]
      rwa [hcomb] at hmem
    · norm_num
    · exact le_refl 0
  apply integral_mono (integrable_scaledBallInd_O hp Q R1) (integrable_scaledBallInd_O hp Q R2)
  intro O
  exact setIntegral_mono_on (integrable_scaledBallInd_y hp Q R1 O)
    (integrable_scaledBallInd_y hp Q R2 O) Metric.isOpen_ball.measurableSet
    (fun y hy => integral_mono (integrable_scaledBallInd_W hp Q R1 O y)
      (integrable_scaledBallInd_W hp Q R2 O y) (hpt O y hy))

/-! ## 4. Dyadic grid approximation (proved directly via continuity + DCT) -/

/-- **Dyadic grid approximation (proved directly, not assumed):**
For `a > 0` and `ε > 0`, there is a strictly increasing finite grid `s : Fin r → (0, 1)` (`r ≥ 1`)
such that `E[exp(-bridgeGridMax a s (B w))] ≤ H_full a + ε`. -/
theorem dyadic_grid_approx (hBB : BrownianBridgeAiryStandard) {a : ℝ} (ha : 0 < a)
    {ε : ℝ} (hε : 0 < ε) :
    letI := hBB.instMeas
    ∃ (r : ℕ) (s : Fin r → ℝ), 1 ≤ r ∧ (∀ i, 0 < s i ∧ s i < 1) ∧ StrictMono s ∧
      (∫ w, Real.exp (-(bridgeGridMax a s (hBB.B w))) ∂hBB.P) ≤ hBB.H_full a + ε := by
  letI := hBB.instMeas
  letI := hBB.isProb
  let sGrid : ∀ k : ℕ, Fin (k + 1) → ℝ := fun k i => ((i.1 + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)
  have hs_mem : ∀ k i, 0 < sGrid k i ∧ sGrid k i < 1 := by
    intro k i
    have hden : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    exact ⟨div_pos (by positivity) hden, (div_lt_one hden).mpr (by exact_mod_cast (show i.1 + 1 < k + 2 by omega))⟩
  have hs_mono : ∀ k, StrictMono (sGrid k) := by
    intro k i j hij
    exact div_lt_div_of_pos_right (by exact_mod_cast (show i.1 + 1 < j.1 + 1 by omega)) (by positivity)
  let g : hBB.Ω → ℝ → ℝ := fun w s => a * hBB.B w s + a ^ 2 / 2 * s * (1 - s)
  have hg_cont : ∀ w, ContinuousOn (g w) (Set.Icc (0 : ℝ) 1) := fun w =>
    (continuousOn_const.mul (hBB.B_continuous w)).add
      ((continuousOn_const.mul continuousOn_id).mul (continuousOn_const.sub continuousOn_id))
  have hg0 : ∀ w, g w 0 = 0 := fun w => by simp [g, hBB.B_zero w]
  have hg_lim : ∀ w : hBB.Ω,
      Tendsto (fun k : ℕ => Real.exp (-(bridgeGridMax a (sGrid k) (hBB.B w))))
        atTop (nhds (Real.exp (-(sSup ((g w) '' Set.Icc (0 : ℝ) 1))))) := by
    intro w
    apply Real.continuous_exp.continuousAt.tendsto.comp
    apply Tendsto.neg
    set M := sSup ((g w) '' Set.Icc (0 : ℝ) 1)
    have hbdd : BddAbove ((g w) '' Set.Icc (0 : ℝ) 1) :=
      (isCompact_Icc.image_of_continuousOn (hg_cont w)).bddAbove
    have hM_ge0 : 0 ≤ M := le_csSup hbdd ⟨0, ⟨le_refl 0, zero_le_one⟩, hg0 w⟩
    obtain ⟨sStar, hsStar_mem, hsStar_eq⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), ⟨le_refl 0, zero_le_one⟩⟩ (hg_cont w)
    have hMs : g w sStar = M :=
      le_antisymm (le_csSup hbdd ⟨sStar, hsStar_mem, rfl⟩)
        (csSup_le ⟨g w 0, ⟨0, ⟨le_refl 0, zero_le_one⟩, rfl⟩⟩ (by rintro _ ⟨s, hs, rfl⟩; exact hsStar_eq hs))
    have hle_M : ∀ k, bridgeGridMax a (sGrid k) (hBB.B w) ≤ M := by
      intro k; unfold bridgeGridMax; rw [Finset.fold_max_le]
      exact ⟨hM_ge0, fun i _ => le_csSup hbdd ⟨sGrid k i, ⟨le_of_lt (hs_mem k i).1, le_of_lt (hs_mem k i).2⟩, rfl⟩⟩
    rw [Metric.tendsto_atTop]; intro δ hδ
    have huc := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous (hg_cont w))
    obtain ⟨η, hη, hη_close⟩ := huc δ hδ
    refine ⟨Nat.ceil (2 / η) + 1, fun k hk => ?_⟩
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hle_M k)), neg_sub]
    have hk_inv : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) < η := by
      have h1 : 2 / η ≤ (Nat.ceil (2 / η) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (2 / η) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
      have h3 : 2 / η < ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ))]
      linarith [(div_lt_iff₀ hη).mp h3]
    let j : ℕ := Nat.floor (sStar * ((k + 2 : ℕ) : ℝ))
    let iNat : ℕ := min k (j - 1)
    let i : Fin (k + 1) := ⟨iNat, by omega⟩
    have hdist : dist (sGrid k i) sStar < η := by
      have hden_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hs0 : 0 ≤ sStar := hsStar_mem.1
      have hs1 : sStar ≤ 1 := hsStar_mem.2
      have hj_le : (j : ℝ) ≤ sStar * ((k + 2 : ℕ) : ℝ) := Nat.floor_le (mul_nonneg hs0 (le_of_lt hden_pos))
      have hj_gt : sStar * ((k + 2 : ℕ) : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have habs : |((iNat + 1 : ℕ) : ℝ) - sStar * ((k + 2 : ℕ) : ℝ)| ≤ 1 := by
        by_cases hj0 : j = 0
        · have hi0 : iNat = 0 := by simp [iNat, hj0]
          rw [hi0]; simp only [zero_add, Nat.cast_one]
          have hgt1 : sStar * ((k + 2 : ℕ) : ℝ) < 1 := by rw [hj0] at hj_gt; simpa using hj_gt
          have hnn : 0 ≤ sStar * ((k + 2 : ℕ) : ℝ) := mul_nonneg hs0 (le_of_lt hden_pos)
          rw [abs_le]; constructor <;> linarith
        · by_cases hjk : j ≤ k + 1
          · have hieq : iNat + 1 = j := by dsimp [iNat]; omega
            rw [hieq, abs_le]; constructor <;> linarith
          · have hj_ub : j ≤ k + 2 := by
              have : (j : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by nlinarith
              exact_mod_cast this
            have hjeq : j = k + 2 := by omega
            have hieq : iNat + 1 = k + 1 := by dsimp [iNat]; omega
            rw [hieq]
            have hj_le' : ((k + 2 : ℕ) : ℝ) ≤ sStar * ((k + 2 : ℕ) : ℝ) := by
              simpa [hjeq] using hj_le
            have hs_eq : sStar * ((k + 2 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) :=
              le_antisymm (by nlinarith) hj_le'
            rw [hs_eq]; push_cast; rw [abs_le]; constructor <;> linarith
      rw [Real.dist_eq]
      have hdiv_eq : sGrid k i - sStar =
          (((iNat + 1 : ℕ) : ℝ) - sStar * ((k + 2 : ℕ) : ℝ)) / ((k + 2 : ℕ) : ℝ) := by
        dsimp [sGrid, i]; field_simp
      rw [hdiv_eq, abs_div, abs_of_pos hden_pos]
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right habs (le_of_lt hden_pos)) hk_inv
    have hclose := hη_close (sGrid k i) ⟨le_of_lt (hs_mem k i).1, le_of_lt (hs_mem k i).2⟩
      sStar hsStar_mem hdist
    rw [Real.dist_eq, hMs] at hclose
    have hge_i : g w (sGrid k i) ≤ bridgeGridMax a (sGrid k) (hBB.B w) :=
      le_fold_max_of_mem (fun idx => g w (sGrid k idx)) (Finset.mem_univ i)
    linarith [(abs_lt.mp hclose).1]
  have hint_lim :
      Tendsto (fun k : ℕ => ∫ w, Real.exp (-(bridgeGridMax a (sGrid k) (hBB.B w))) ∂hBB.P)
        atTop (nhds (hBB.H_full a)) := by
    rw [hBB.H_full_eq a]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_
      (Eventually.of_forall hg_lim)
    · intro k
      refine (Real.measurable_exp.comp (Measurable.neg ?_)).aestronglyMeasurable
      unfold bridgeGridMax
      have hfold : ∀ (S : Finset (Fin (k + 1))),
          Measurable (fun w : hBB.Ω => Finset.fold max (0 : ℝ) (fun i => g w (sGrid k i)) S) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp [measurable_const]
        | insert a S ha ih =>
          simp only [Finset.fold_insert ha]
          exact ((measurable_const.mul (hBB.B_measurable (sGrid k a))).add measurable_const).max ih
      exact hfold Finset.univ
    · intro k; filter_upwards with w
      rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _)), Real.exp_le_one_iff]
      have hnn : (0 : ℝ) ≤ bridgeGridMax a (sGrid k) (hBB.B w) :=
        le_fold_max_init (fun i => a * hBB.B w (sGrid k i) + a ^ 2 / 2 * sGrid k i * (1 - sGrid k i)) Finset.univ
      linarith
  obtain ⟨k, hk⟩ := (hint_lim.eventually (Iio_mem_nhds (show hBB.H_full a < hBB.H_full a + ε by linarith))).exists
  exact ⟨k + 1, sGrid k, by omega, hs_mem k, hs_mono k, le_of_lt hk⟩

/-! ## 5. Unbounded finite-volume exhaustion & Bridge bound (eq. (3.1)) -/

/-- Integrability of the `O`-slice of `gaussOverlapProb` on `haarProbOd d` for any finite-volume
open set `U ⊂ ℝ^d`. -/
private theorem integrable_overlap_O {d r p : ℕ} (hp : p ≤ d) (Q : Matrix (Fin r) (Fin r) ℝ)
    {U : Set (Euc d)} (hU : IsFiniteVolOpen U) :
    Integrable (fun O : OrthGroup d => ∫ x in U,
      ∫ W : Fin r → Fin p → ℝ,
        (if ∀ j : Fin r, x + actOrth O (embedFirst d p hp (matVecApply (psdSqrt Q) W j)) ∈ U
          then (1 : ℝ) else 0) ∂(stdGaussMat r p) ∂volume) (haarProbOd d) := by
  haveI : IsProbabilityMeasure (haarProbOd d) := haarProbOd_isProb d
  haveI : IsProbabilityMeasure (stdGaussMat r p) := by unfold stdGaussMat; infer_instance
  haveI : IsFiniteMeasure (volume.restrict U) := ⟨by simp [hU.2.2]⟩
  let ind3 : (OrthGroup d × Euc d) × (Fin r → Fin p → ℝ) → ℝ := fun q =>
    if ∀ j : Fin r, q.1.2 + actOrth q.1.1 (embedFirst d p hp (matVecApply (psdSqrt Q) q.2 j)) ∈ U
      then (1 : ℝ) else 0
  have hmeas3 : Measurable ind3 := by
    dsimp only [ind3]
    apply Measurable.ite _ measurable_const measurable_const
    have heq : {q : (OrthGroup d × Euc d) × (Fin r → Fin p → ℝ) | ∀ j : Fin r,
        q.1.2 + actOrth q.1.1 (embedFirst d p hp (matVecApply (psdSqrt Q) q.2 j)) ∈ U} =
        ⋂ j : Fin r, (fun q : (OrthGroup d × Euc d) × (Fin r → Fin p → ℝ) =>
          q.1.2 + actOrth q.1.1 (embedFirst d p hp (matVecApply (psdSqrt Q) q.2 j))) ⁻¹' U := by ext q; simp
    rw [heq]
    exact MeasurableSet.iInter fun j => hU.1.measurableSet.preimage
      ((Continuous.add (f := fun q : (OrthGroup d × Euc d) × (Fin r → Fin p → ℝ) => q.1.2)
        (continuous_snd.comp continuous_fst) (measurable_actOrth_embed hp Q j)).measurable)
  have hm1 : StronglyMeasurable (Function.uncurry fun (O : OrthGroup d) (x : Euc d) =>
      ∫ W : Fin r → Fin p → ℝ, ind3 ((O, x), W) ∂(stdGaussMat r p)) :=
    (show Measurable (Function.uncurry fun (q : OrthGroup d × Euc d) (W : Fin r → Fin p → ℝ) =>
      ind3 (q, W)) from hmeas3).stronglyMeasurable.integral_prod_right (ν := stdGaussMat r p)
  have hm2 : StronglyMeasurable (fun O : OrthGroup d =>
      ∫ x in U, ∫ W : Fin r → Fin p → ℝ, ind3 ((O, x), W) ∂(stdGaussMat r p) ∂volume) :=
    hm1.integral_prod_right (ν := volume.restrict U)
  refine Integrable.mono' (integrable_const (vol U)) hm2.aestronglyMeasurable
    (Eventually.of_forall fun O => ?_)
  have hW_int : ∀ x : Euc d, Integrable (fun W : Fin r → Fin p → ℝ => ind3 ((O, x), W)) (stdGaussMat r p) := by
    intro x
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (hmeas3.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun W => by dsimp only [ind3]; split_ifs <;> norm_num)
  have hW_le1 : ∀ x : Euc d, ∫ W : Fin r → Fin p → ℝ, ind3 ((O, x), W) ∂(stdGaussMat r p) ≤ 1 := by
    intro x
    calc ∫ W, ind3 ((O, x), W) ∂(stdGaussMat r p)
        ≤ ∫ _W, (1 : ℝ) ∂(stdGaussMat r p) :=
          integral_mono (hW_int x) (integrable_const 1) (fun W => by dsimp only [ind3]; split_ifs <;> norm_num)
      _ = 1 := by simp
  have hx_int : IntegrableOn (fun x : Euc d => ∫ W, ind3 ((O, x), W) ∂(stdGaussMat r p)) U volume := by
    have hmx0 : Measurable (Function.uncurry fun (x : Euc d) (W : Fin r → Fin p → ℝ) =>
        ind3 ((O, x), W)) :=
      hmeas3.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hmx : StronglyMeasurable (fun x : Euc d => ∫ W, ind3 ((O, x), W) ∂(stdGaussMat r p)) :=
      hmx0.stronglyMeasurable.integral_prod_right (ν := stdGaussMat r p)
    refine Integrable.mono' (integrable_const (1 : ℝ)) hmx.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun W => by dsimp only [ind3]; split_ifs <;> norm_num)]
    exact hW_le1 x
  change ‖∫ x in U, ∫ W, ind3 ((O, x), W) ∂(stdGaussMat r p) ∂volume‖ ≤ vol U
  rw [Real.norm_of_nonneg (setIntegral_nonneg hU.1.measurableSet fun x _ =>
    integral_nonneg fun W => by dsimp only [ind3]; split_ifs <;> norm_num)]
  calc ∫ x in U, ∫ W, ind3 ((O, x), W) ∂(stdGaussMat r p) ∂volume
      ≤ ∫ _x in U, (1 : ℝ) ∂volume :=
        setIntegral_mono_on hx_int (integrableOn_const (hs := ne_of_lt hU.2.2)) hU.1.measurableSet (fun x _ => hW_le1 x)
    _ = vol U := by simp [vol, Measure.real]

/-- Monotonicity of the unnormalized Gaussian bridge integral under `Um ⊆ U` (`Um` measurable). -/
private theorem bridge_integral_mono_set {d r p : ℕ} (hp : p ≤ d)
    (Q : Matrix (Fin r) (Fin r) ℝ) (O : OrthGroup d)
    {Um U : Set (Euc d)} (hU : IsFiniteVolOpen U) (hUm_open : IsOpen Um) (hsub : Um ⊆ U) :
    (∫ x in Um,
      ∫ W : Fin r → Fin p → ℝ,
        (if ∀ j : Fin r, x + actOrth O (embedFirst d p hp (matVecApply (psdSqrt Q) W j)) ∈ Um
          then (1 : ℝ) else 0) ∂(stdGaussMat r p))
    ≤
    (∫ x in U,
      ∫ W : Fin r → Fin p → ℝ,
        (if ∀ j : Fin r, x + actOrth O (embedFirst d p hp (matVecApply (psdSqrt Q) W j)) ∈ U
          then (1 : ℝ) else 0) ∂(stdGaussMat r p)) := by
  haveI : IsProbabilityMeasure (stdGaussMat r p) := by unfold stdGaussMat; infer_instance
  haveI : IsFiniteMeasure (volume.restrict U) := ⟨by simp [hU.2.2]⟩
  have hmeas_set : ∀ (S : Set (Euc d)), IsOpen S →
      Measurable (fun q : Euc d × (Fin r → Fin p → ℝ) =>
        if ∀ j : Fin r, q.1 + actOrth O (embedFirst d p hp (matVecApply (psdSqrt Q) q.2 j)) ∈ S
          then (1 : ℝ) else 0) := by
    intro S hS
    apply Measurable.ite _ measurable_const measurable_const
    have heq : {q : Euc d × (Fin r → Fin p → ℝ) | ∀ j : Fin r,
        q.1 + actOrth O (embedFirst d p hp (matVecApply (psdSqrt Q) q.2 j)) ∈ S} =
        ⋂ j : Fin r, (fun q : Euc d × (Fin r → Fin p → ℝ) =>
          q.1 + actOrth O (embedFirst d p hp (matVecApply (psdSqrt Q) q.2 j))) ⁻¹' S := by ext q; simp
    rw [heq]
    refine MeasurableSet.iInter fun j => hS.measurableSet.preimage ?_
    exact (continuous_fst.add ((measurable_actOrth_embed hp Q j).comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))).measurable
  have hint_W : ∀ (S : Set (Euc d)), IsOpen S → ∀ x : Euc d,
      Integrable (fun W : Fin r → Fin p → ℝ =>
        if ∀ j : Fin r, x + actOrth O (embedFirst d p hp (matVecApply (psdSqrt Q) W j)) ∈ S
          then (1 : ℝ) else 0) (stdGaussMat r p) := fun S hS x =>
    Integrable.mono' (integrable_const (1 : ℝ))
      ((hmeas_set S hS).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun W => by split_ifs <;> norm_num)
  have hint_U : IntegrableOn (fun x : Euc d =>
      ∫ W : Fin r → Fin p → ℝ,
        (if ∀ j : Fin r, x + actOrth O (embedFirst d p hp (matVecApply (psdSqrt Q) W j)) ∈ U
          then (1 : ℝ) else 0) ∂(stdGaussMat r p)) U volume := by
    have hm0 : Measurable (Function.uncurry fun (x : Euc d) (W : Fin r → Fin p → ℝ) =>
        if ∀ j : Fin r, x + actOrth O (embedFirst d p hp (matVecApply (psdSqrt Q) W j)) ∈ U
          then (1 : ℝ) else 0) := hmeas_set U hU.1
    have hm := hm0.stronglyMeasurable.integral_prod_right (ν := stdGaussMat r p)
    refine Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun W => by split_ifs <;> norm_num)]
    calc ∫ W, _ ∂(stdGaussMat r p) ≤ ∫ _W, (1 : ℝ) ∂(stdGaussMat r p) :=
          integral_mono (hint_W U hU.1 x) (integrable_const 1) (fun W => by split_ifs <;> norm_num)
      _ = 1 := by simp
  have hint_Um : IntegrableOn (fun x : Euc d =>
      ∫ W : Fin r → Fin p → ℝ,
        (if ∀ j : Fin r, x + actOrth O (embedFirst d p hp (matVecApply (psdSqrt Q) W j)) ∈ Um
          then (1 : ℝ) else 0) ∂(stdGaussMat r p)) Um volume := by
    have : IsFiniteMeasure (volume.restrict Um) :=
      ⟨by simp [lt_of_le_of_lt (measure_mono hsub) hU.2.2]⟩
    have hm0 : Measurable (Function.uncurry fun (x : Euc d) (W : Fin r → Fin p → ℝ) =>
        if ∀ j : Fin r, x + actOrth O (embedFirst d p hp (matVecApply (psdSqrt Q) W j)) ∈ Um
          then (1 : ℝ) else 0) := hmeas_set Um hUm_open
    have hm := hm0.stronglyMeasurable.integral_prod_right (ν := stdGaussMat r p)
    refine Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun W => by split_ifs <;> norm_num)]
    calc ∫ W, _ ∂(stdGaussMat r p) ≤ ∫ _W, (1 : ℝ) ∂(stdGaussMat r p) :=
          integral_mono (hint_W Um hUm_open x) (integrable_const 1) (fun W => by split_ifs <;> norm_num)
      _ = 1 := by simp
  calc (∫ x in Um, ∫ W, (if ∀ j, x + actOrth O (embedFirst d p hp (matVecApply (psdSqrt Q) W j)) ∈ Um
          then (1 : ℝ) else 0) ∂(stdGaussMat r p))
      ≤ (∫ x in Um, ∫ W, (if ∀ j, x + actOrth O (embedFirst d p hp (matVecApply (psdSqrt Q) W j)) ∈ U
          then (1 : ℝ) else 0) ∂(stdGaussMat r p)) := by
        apply setIntegral_mono_on hint_Um (hint_U.mono_set hsub) hUm_open.measurableSet
        intro x _
        apply integral_mono (hint_W Um hUm_open x) (hint_W U hU.1 x)
        intro W; dsimp only; split_ifs with h1 h2
        · exact le_refl 1
        · exact absurd (fun j => hsub (h1 j)) h2
        · norm_num
        · exact le_refl 0
    _ ≤ (∫ x in U, ∫ W, (if ∀ j, x + actOrth O (embedFirst d p hp (matVecApply (psdSqrt Q) W j)) ∈ U
          then (1 : ℝ) else 0) ∂(stdGaussMat r p)) :=
        setIntegral_mono_set hint_U (Eventually.of_forall fun x => integral_nonneg fun W => by split_ifs <;> norm_num)
          (Eventually.of_forall fun x hx => hsub hx)

/-- Convergence of `rieszMean q (U ∩ B_{m+1}) T → rieszMean q U T` for `q ∈ {1, 2}` and `T > 0`
as `m → ∞` (using `exhaustion_eig_tendsto` and finiteness of `{k | λ_k(U) < T}`). -/
private theorem rieszMean_exhaustion_tendsto (hBLY : BerezinLiYau)
    {d : ℕ} (hd : 1 ≤ d) {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {q T : ℝ}
    (hq : 0 < q) :
    Tendsto (fun m : ℕ => rieszMean q (U ∩ Metric.ball 0 (m + 1 : ℝ)) T)
      atTop (nhds (rieszMean q U T)) := by
  have hU_ne : U ≠ ∅ := by
    intro h; have hpos := hU.2.1; rw [h, measure_empty] at hpos; exact lt_irrefl 0 hpos
  have hdiv := dirichletEig0_tendsto_atTop hBLY hd hU
  obtain ⟨K, hK⟩ := (hdiv.eventually_gt_atTop T).exists_forall_of_atTop
  have hUm_ne : ∀ᶠ m : ℕ in atTop, (U ∩ Metric.ball (0 : Euc d) (m + 1 : ℝ)).Nonempty := by
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hU_ne
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil ‖x‖ + 1, fun m hm => ⟨x, hx, ?_⟩⟩
    simp only [Metric.mem_ball, dist_zero_right]
    have h1 : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ‖x‖ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hsum_U : rieszMean q U T = ∑ k ∈ Finset.range K, (max (T - dirichletEig0 U k) 0) ^ q := by
    unfold rieszMean; rw [if_neg hU_ne]
    apply tsum_eq_sum
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have hgt : T < dirichletEig0 U k := hK k hk
    rw [max_eq_right (by linarith), Real.zero_rpow (ne_of_gt hq)]
  have hsum_Um : ∀ᶠ m : ℕ in atTop,
      rieszMean q (U ∩ Metric.ball 0 (m + 1 : ℝ)) T =
        ∑ k ∈ Finset.range K, (max (T - dirichletEig0 (U ∩ Metric.ball 0 (m + 1 : ℝ)) k) 0) ^ q := by
    filter_upwards [hUm_ne] with m hm_ne
    have hne : U ∩ Metric.ball (0 : Euc d) (m + 1 : ℝ) ≠ ∅ := Set.nonempty_iff_ne_empty.mp hm_ne
    unfold rieszMean; rw [if_neg hne]
    apply tsum_eq_sum
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have hanti := dirichletEig0_anti_domain hd (hU.1.inter Metric.isOpen_ball) hm_ne Set.inter_subset_left k
    have hgt : T < dirichletEig0 (U ∩ Metric.ball 0 (m + 1 : ℝ)) k := lt_of_lt_of_le (hK k hk) hanti
    rw [max_eq_right (by linarith), Real.zero_rpow (ne_of_gt hq)]
  rw [tendsto_congr' hsum_Um, hsum_U]
  refine my_tendsto_finset_sum _ fun k _ => ?_
  have h1 := (exhaustion_eig_tendsto hd hU k)
  have h2 : Tendsto (fun m : ℕ => max (T - dirichletEig0 (U ∩ Metric.ball 0 (m + 1 : ℝ)) k) 0)
      atTop (nhds (max (T - dirichletEig0 U k) 0)) :=
    (tendsto_const_nhds.sub h1).max tendsto_const_nhds
  exact (Real.continuous_rpow_const (le_of_lt hq)).continuousAt.tendsto.comp h2

/-- Master sliced Theorem 1.1 engine: given a slicing sequence `kSeq` with admissible constant
`A > 0`, `a > 0`, `b > 0` satisfying `A * e * H_Airy(a) < 1` and `b < e / a`, proves strict
Dirichlet Pólya for all `1 ≤ n ≤ (b √d)^d` on all finite-volume open sets in sufficiently large `d`. -/
theorem theorem_1_1_sliced_engine
    (hBLY : BerezinLiYau) (hHH : HarrellHermiThm21) (hBLL : BrascampLiebLuttingerThm34)
    (hHeat : SectionalHeatBridgeStandard) (hBB : BrownianBridgeAiryStandard)
    {A a b : ℝ} (hA : 0 < A) (ha : 0 < a) (hb : 0 < b)
    (hCHlt : A * Real.exp 1 * airyBridgeSum a < 1)
    (hblt : b < Real.exp 1 / a)
    (kSeq : ℕ → ℕ)
    (hk_bounds : ∃ d_k : ℕ, ∀ d : ℕ, d_k ≤ d → 2 ≤ kSeq d ∧ kSeq d < d ∧ SectionalEstimate (kSeq d) A)
    (hk_zero : Tendsto (fun d : ℕ => (kSeq d : ℝ) / (d : ℝ)) atTop (nhds 0)) :
    ∃ d0 : ℕ, 2 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ (U : Set (Euc d)), IsFiniteVolOpen U →
        ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (b * Real.sqrt (d : ℝ)) ^ d →
          polyaWeylEnergy d (vol U) n < dirichletEig U n := by
  have hH_eq : hBB.H_full a = airyBridgeSum a := lemma_5_1 hBB ha
  have hCH : A * Real.exp 1 * hBB.H_full a < 1 := by rwa [hH_eq]
  obtain ⟨δ, hδ_pos, hδ_strict⟩ :
      ∃ δ : ℝ, 0 < δ ∧ (A * Real.exp 1 + δ) * (hBB.H_full a + 2 * δ) < 1 := by
    have hcont : Continuous (fun δ : ℝ => (A * Real.exp 1 + δ) * (hBB.H_full a + 2 * δ)) :=
      (continuous_const.add continuous_id).mul (continuous_const.add (continuous_const.mul continuous_id))
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
      (1 - A * Real.exp 1 * hBB.H_full a) (by linarith)
    refine ⟨δ / 2, half_pos hδ, ?_⟩
    have hdist : dist (δ / 2) 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith
    have hcl := hball hdist; rw [Real.dist_eq] at hcl; linarith [(abs_lt.mp hcl).2]
  obtain ⟨r, s, hr1, hs, hmono, hgrid_le⟩ := dyadic_grid_approx hBB ha hδ_pos
  obtain ⟨d_k, hd_k⟩ := hk_bounds
  let pSeq : ℕ → ℕ := fun d => if d < d_k then d else d - kSeq d
  have hp_range : ∀ d : ℕ, 1 ≤ d → 1 ≤ pSeq d ∧ pSeq d ≤ d := by
    intro d hd; dsimp [pSeq]; split_ifs with hlt
    · omega
    · have hk := hd_k d (by omega); omega
  have hp_lim : Tendsto (fun d : ℕ => (pSeq d : ℝ) / (d : ℝ)) atTop (nhds 1) := by
    have hcongr : ∀ᶠ d : ℕ in atTop, (pSeq d : ℝ) / (d : ℝ) = 1 - (kSeq d : ℝ) / (d : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop (max d_k 1)] with d hd
      have hge : d_k ≤ d := le_trans (le_max_left _ _) hd
      have h1 : 1 ≤ d := le_trans (le_max_right _ _) hd
      have hk := hd_k d hge
      dsimp [pSeq]; simp only [show ¬ (d < d_k) by omega, ↓reduceIte]
      rw [Nat.cast_sub (le_of_lt hk.2.1), sub_div, div_self (by positivity)]
    rw [tendsto_congr' hcongr]
    simpa using tendsto_const_nhds.sub hk_zero
  have hC_ev := (sliced_prefactor_tendsto A hA).eventually
    (Iio_mem_nhds (show A * Real.exp 1 < A * Real.exp 1 + δ by linarith))
  rw [Filter.eventually_atTop] at hC_ev
  obtain ⟨d0_C, hd0_C⟩ := hC_ev
  obtain ⟨d0_B, hd0_B1, hBall_lim⟩ := hBB.fixed_grid_ball_tendsto a ha hr1 s hs hmono pSeq hp_range hp_lim δ hδ_pos
  obtain ⟨d0_S, hd0_S2, hStirl⟩ := weyl_radius_energy_le_sqrt ha hb hblt
  set d0 : ℕ := max (max (max d0_C d0_B) (max d0_S r)) (max d_k 5)
  refine ⟨d0, by omega, fun d hd U hU n hn hnb => ?_⟩
  have hd_C : d0_C ≤ d := by omega
  have hd_B : d0_B ≤ d := by omega
  have hd_S : d0_S ≤ d := by omega
  have hrd : r ≤ d := by omega
  have hd_dk : d_k ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hk_info := hd_k d hd_dk
  have hp_eq : pSeq d = d - kSeq d := by dsimp [pSeq]; simp [show ¬ (d < d_k) by omega]
  have hpk : pSeq d + kSeq d = d := by rw [hp_eq]; exact Nat.sub_add_cancel (le_of_lt hk_info.2.1)
  have hp1 : 1 ≤ pSeq d := (hp_range d hd1).1
  have hpd_lt : pSeq d < d := by omega
  set En : ℝ := polyaWeylEnergy d (vol U) n with hEn_def
  have hV_pos : 0 < vol U := hU.vol_pos
  have hω_pos : 0 < unitBallVol d := unitBallVol_pos hd1
  have hEn_pos : 0 < En := by unfold polyaWeylEnergy at hEn_def; rw [hEn_def]; positivity
  have hR_le : volRadius U * Real.sqrt En ≤ (d : ℝ) ^ ((3 : ℝ) / 2) / a := hStirl d hd_S U hU n hn hnb
  set R_star : ℝ := ((d : ℝ) ^ ((3 : ℝ) / 2) / a) / Real.sqrt En
  have hR_pos : 0 < volRadius U := Real.rpow_pos_of_pos (div_pos hV_pos hω_pos) _
  have hR_le_star : volRadius U ≤ R_star := (le_div_iff₀ (Real.sqrt_pos.mpr hEn_pos)).mpr hR_le
  have hR_star_pos : 0 < R_star := lt_of_lt_of_le hR_pos hR_le_star
  have hR_star_eq : R_star * Real.sqrt En = (d : ℝ) ^ ((3 : ℝ) / 2) / a :=
    div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr hEn_pos))
  set D : ℝ := (d : ℝ) / 2
  set t : ℝ := (1 - (d : ℝ) ^ (-(1 : ℝ) / 4)) * D / En
  set T : ℝ := En * (1 + 1 / D)
  set C_d : ℝ := A * (1 + 1 / D) ^ D / gammaUpperTail (D + 2) (t * T)
  have ht_pos : 0 < t := by
    have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
    have h1 : (d : ℝ) ^ (-(1 : ℝ) / 4) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hd_gt1 (by norm_num)
    dsimp [t, D]; exact div_pos (mul_pos (sub_pos.mpr h1) (by positivity)) hEn_pos
  have hball_le :
      gaussOverlapProb (pSeq d) (le_of_lt hpd_lt) ((2 * t) • bridgeCovMatrix s) (equalVolBall U) ≤
        hBB.H_full a + 2 * δ := by
    have h1 := ball_overlap_mono_radius hd1 (le_of_lt hpd_lt) ((2 * t) • bridgeCovMatrix s) hR_pos hR_le_star
    have h2 := hBall_lim d hd_B R_star En hR_star_pos hEn_pos hR_star_eq
    dsimp only at h2
    calc gaussOverlapProb (pSeq d) (le_of_lt hpd_lt) ((2 * t) • bridgeCovMatrix s) (equalVolBall U)
        ≤ gaussOverlapProb (pSeq d) (le_of_lt hpd_lt) ((2 * t) • bridgeCovMatrix s) (Metric.ball 0 R_star) := h1
      _ ≤ (∫ w, Real.exp (-(bridgeGridMax a s (hBB.B w))) ∂hBB.P) + δ := h2
      _ ≤ (hBB.H_full a + δ) + δ := by linarith
      _ = hBB.H_full a + 2 * δ := by ring
  have hCd_lt : C_d < A * Real.exp 1 + δ := by
    have h1 := hd0_C d hd_C
    have hprod : t * T = (1 - (d : ℝ) ^ (-(1 : ℝ) / 4)) * D * (1 + 1 / D) := by
      dsimp [t, T]; field_simp [ne_of_gt hEn_pos]
    dsimp [C_d]; rw [hprod]; exact h1
  have hCd_nn : 0 ≤ C_d := by
    have hgt_nn : 0 ≤ gammaUpperTail (D + 2) (t * T) := by
      unfold gammaUpperTail
      refine mul_nonneg (inv_nonneg.mpr (le_of_lt (Real.Gamma_pos_of_pos (by dsimp [D]; positivity)))) ?_
      refine setIntegral_nonneg measurableSet_Ioi fun u hu => ?_
      have hT_nn : 0 ≤ T := by dsimp [T, D]; positivity
      have hu_pos : 0 < u := lt_of_le_of_lt (mul_nonneg (le_of_lt ht_pos) hT_nn) hu
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt hu_pos) _) (le_of_lt (Real.exp_pos _))
    dsimp [C_d]; exact div_nonneg (mul_nonneg (le_of_lt hA) (Real.rpow_nonneg (by dsimp [D]; positivity) _)) hgt_nn
  -- Exhaustion bound on `rieszMean 1 (U ∩ B_{m+1}) T`:
  have hQ_psd : ((2 * t) • bridgeCovMatrix s).PosSemidef :=
    posSemidef_smul_real (bridgeCovMatrix_posSemidef s hs hmono) (by linarith)
  have hQ_rank : ((2 * t) • bridgeCovMatrix s).rank ≤ d :=
    le_trans (Matrix.rank_le_card_height _) (by simpa using hrd)
  haveI : IsProbabilityMeasure (haarProbOd d) := haarProbOd_isProb d
  have hR1_ev : ∀ᶠ m : ℕ in atTop,
      (D / En) * rieszMean 1 (U ∩ Metric.ball 0 (m + 1 : ℝ)) T / (weylConst 0 d * En ^ D) ≤
        C_d * (vol U * gaussOverlapProb (pSeq d) (le_of_lt hpd_lt) ((2 * t) • bridgeCovMatrix s) (equalVolBall U)) := by
    have hU_ne : U ≠ ∅ := by intro h; have hp := hU.2.1; rw [h, measure_empty] at hp; exact lt_irrefl 0 hp
    obtain ⟨x0, hx0⟩ := Set.nonempty_iff_ne_empty.mpr hU_ne
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil ‖x0‖ + 1, fun m hm => ?_⟩
    set Um := U ∩ Metric.ball (0 : Euc d) (m + 1 : ℝ)
    have hUm_open : IsOpen Um := hU.1.inter Metric.isOpen_ball
    have hx0_mem : x0 ∈ Um := ⟨hx0, by
      simp only [Metric.mem_ball, dist_zero_right]
      have h1 : ‖x0‖ ≤ (Nat.ceil ‖x0‖ : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ‖x0‖ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
      linarith⟩
    have hUm_bpo : IsBoundedPosOpen Um :=
      ⟨hUm_open, Metric.isBounded_ball.subset Set.inter_subset_right,
        hUm_open.measure_pos volume ⟨x0, hx0_mem⟩⟩
    have hO_bound : ∀ O : OrthGroup d,
        (D / En) * rieszMean 1 Um T / (weylConst 0 d * En ^ D) ≤
          C_d * ∫ x in U,
            ∫ W : Fin r → Fin (pSeq d) → ℝ,
              (if ∀ j : Fin r,
                  x + actOrth O (embedFirst d (pSeq d) (le_of_lt hpd_lt)
                    (matVecApply (psdSqrt ((2 * t) • bridgeCovMatrix s)) W j)) ∈ U
                then (1 : ℝ) else 0) ∂(stdGaussMat r (pSeq d)) := by
      intro O
      have h1 := rieszMean_one_le_sectional_heat_trace hBLY hHH hpk hp1 hk_info.1 hA hk_info.2.2 O hUm_bpo hEn_pos hd2
      have h2 := hHeat.sectional_heat_le_bridge_prob hpk hp1 hr1 O Um hUm_bpo ht_pos s hs hmono
      have h3 := bridge_integral_mono_set (le_of_lt hpd_lt) ((2 * t) • bridgeCovMatrix s) O hU hUm_open Set.inter_subset_left
      exact le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 h3) hCd_nn)
    -- Average over `O ∈ O(d)` against probability measure `haarProbOd d` and apply Theorem 3.1:
    have havg :
        (D / En) * rieszMean 1 Um T / (weylConst 0 d * En ^ D) ≤
          C_d * (vol U * gaussOverlapProb (pSeq d) (le_of_lt hpd_lt) ((2 * t) • bridgeCovMatrix s) U) := by
      have hint_O := integrable_overlap_O (le_of_lt hpd_lt) ((2 * t) • bridgeCovMatrix s) hU
      have hint_mono := integral_mono (integrable_const _) (hint_O.const_mul C_d) hO_bound
      simp only [integral_const, probReal_univ, one_smul, integral_const_mul] at hint_mono
      have hre : vol U * gaussOverlapProb (pSeq d) (le_of_lt hpd_lt) ((2 * t) • bridgeCovMatrix s) U =
          ∫ O : OrthGroup d, (∫ x in U,
            ∫ W : Fin r → Fin (pSeq d) → ℝ,
              (if ∀ j : Fin r, x + actOrth O (embedFirst d (pSeq d) (le_of_lt hpd_lt)
                (matVecApply (psdSqrt ((2 * t) • bridgeCovMatrix s)) W j)) ∈ U
                then (1 : ℝ) else 0) ∂(stdGaussMat r (pSeq d)) ∂volume) ∂(haarProbOd d) := by
        unfold gaussOverlapProb; rw [mul_inv_cancel_left₀ (ne_of_gt hV_pos)]
      rw [hre]; exact hint_mono
    have hrearr := ((theorem_3_1_proof hBLL hd1 hr1 ((2 * t) • bridgeCovMatrix s) hQ_psd).1
      (pSeq d) hp1 hpd_lt).mpr hQ_rank U hU
    exact le_trans havg (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrearr (le_of_lt hV_pos)) hCd_nn)
  -- Pass to the limit `m → ∞` in `rieszMean 1 (U ∩ B_{m+1}) T → rieszMean 1 U T`:
  have hR1_lim :
      Tendsto (fun m : ℕ => (D / En) * rieszMean 1 (U ∩ Metric.ball 0 (m + 1 : ℝ)) T / (weylConst 0 d * En ^ D))
        atTop (nhds ((D / En) * rieszMean 1 U T / (weylConst 0 d * En ^ D))) :=
    ((rieszMean_exhaustion_tendsto hBLY hd1 hU (q := 1) (T := T) one_pos).const_mul (D / En)).div_const _
  have hR1_U :
      (D / En) * rieszMean 1 U T / (weylConst 0 d * En ^ D) ≤
        C_d * (vol U * gaussOverlapProb (pSeq d) (le_of_lt hpd_lt) ((2 * t) • bridgeCovMatrix s) (equalVolBall U)) :=
    le_of_tendsto hR1_lim hR1_ev
  -- Combine with `dirichletCount_le_rieszMean_one` (since `T - En = En / D`, `(T - En)⁻¹ = D / En`):
  have hT_gt : En < T := by
    dsimp [T, D]; have : 0 < En * (1 / ((d : ℝ) / 2)) := by positivity
    linarith
  have hcnt_R1 := dirichletCount_le_rieszMean_one hBLY hd1 hU hT_gt
  have hTE : (T - En)⁻¹ = D / En := by dsimp [T, D]; field_simp [ne_of_gt hEn_pos]; ring
  rw [hTE] at hcnt_R1
  have hL0_pos : 0 < weylConst 0 d := by
    rw [weylConst_zero_eq hd1]; exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) hω_pos
  have hden_pos : 0 < weylConst 0 d * En ^ D := mul_pos hL0_pos (Real.rpow_pos_of_pos hEn_pos _)
  have hcnt_le :
      (dirichletCount U En : ℝ) / (weylConst 0 d * vol U * En ^ D) ≤
        C_d * gaussOverlapProb (pSeq d) (le_of_lt hpd_lt) ((2 * t) • bridgeCovMatrix s) (equalVolBall U) := by
    have h1 : (dirichletCount U En : ℝ) / (weylConst 0 d * En ^ D) ≤
        C_d * (vol U * gaussOverlapProb (pSeq d) (le_of_lt hpd_lt) ((2 * t) • bridgeCovMatrix s) (equalVolBall U)) :=
      le_trans (div_le_div_of_nonneg_right hcnt_R1 (le_of_lt hden_pos)) hR1_U
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hV_pos)
    have hlhs : (dirichletCount U En : ℝ) / (weylConst 0 d * En ^ D) / vol U =
        (dirichletCount U En : ℝ) / (weylConst 0 d * vol U * En ^ D) := by ring
    have hrhs : C_d * (vol U * gaussOverlapProb (pSeq d) (le_of_lt hpd_lt) ((2 * t) • bridgeCovMatrix s) (equalVolBall U)) / vol U =
        C_d * gaussOverlapProb (pSeq d) (le_of_lt hpd_lt) ((2 * t) • bridgeCovMatrix s) (equalVolBall U) := by
      field_simp [ne_of_gt hV_pos]
    rwa [hlhs, hrhs] at h2
  have hratio_lt : (dirichletCount U En : ℝ) / (weylConst 0 d * vol U * En ^ D) < 1 := by
    have hH_nn : 0 ≤ hBB.H_full a := by
      rw [hBB.H_full_eq a]; exact integral_nonneg fun _ => le_of_lt (Real.exp_pos _)
    have hstep1 : C_d * gaussOverlapProb (pSeq d) (le_of_lt hpd_lt) ((2 * t) • bridgeCovMatrix s) (equalVolBall U) ≤
        C_d * (hBB.H_full a + 2 * δ) := mul_le_mul_of_nonneg_left hball_le hCd_nn
    have hstep2 : C_d * (hBB.H_full a + 2 * δ) < (A * Real.exp 1 + δ) * (hBB.H_full a + 2 * δ) :=
      mul_lt_mul_of_pos_right hCd_lt (by linarith)
    linarith
  have hweyl_eq : weylConst 0 d * vol U * En ^ D = (n : ℝ) := weyl_count_at_polyaWeylEnergy hd1 hV_pos hn
  rw [hweyl_eq, div_lt_one (by positivity : (0 : ℝ) < (n : ℝ))] at hratio_lt
  exact (dirichletCount_lt_iff_lt_eig hBLY hd1 hU hn).mp (by exact_mod_cast hratio_lt)

/-- **Theorem 1.1 (`th:ranks`, main `1.825` bound):** -/
theorem theorem_1_1_proof
    (M : OpValuedLTModel)
    (hPet : PeteranderlThm1ii M)
    (hBLY : BerezinLiYau) (hHH : HarrellHermiThm21) (hBLL : BrascampLiebLuttingerThm34)
    (hNemes : NemesThm12) (hHeat : SectionalHeatBridgeStandard) (hBB : BrownianBridgeAiryStandard) :
    ∃ d0 : ℕ, 2 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ (U : Set (Euc d)), IsFiniteVolOpen U →
        ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (1.825 * Real.sqrt (d : ℝ)) ^ d →
          polyaWeylEnergy d (vol U) n < dirichletEig U n := by
  obtain ⟨_hHle, hCHlt, hblt⟩ := airy_bound_1825 hNemes
  obtain ⟨k0, hk0⟩ := hPet
  have h1825 : (1.825 : ℝ) = 1825 / 1000 := by norm_num
  rw [h1825]
  refine theorem_1_1_sliced_engine hBLY hHH hBLL hHeat hBB one_pos (by norm_num) (by norm_num)
    (by simpa using hCHlt) hblt (fun d => Nat.sqrt d) ?_ ?_
  · refine ⟨max 5 ((max k0 2) ^ 2 + 1), fun d hd => ?_⟩
    have hge : max k0 2 ≤ Nat.sqrt d := (Nat.le_sqrt).mpr (by
      have hsq : (max k0 2) ^ 2 ≤ d := by omega
      simpa [sq] using hsq)
    exact ⟨le_trans (le_max_right _ _) hge, Nat.sqrt_lt_self (by omega), sectional_of_model (by omega) (hk0 _ (le_trans (le_max_left _ _) hge))⟩
  · refine squeeze_zero_norm' (a := fun d : ℕ => (Real.sqrt (d : ℝ))⁻¹) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with d hd
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq : (Nat.sqrt d : ℝ) ≤ Real.sqrt (d : ℝ) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
        have hle : (Nat.sqrt d) ^ 2 ≤ d := by simpa [sq] using Nat.sqrt_le d
        exact Real.sqrt_le_sqrt (by exact_mod_cast hle)
      have hd_eq : (d : ℝ) = Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) := (Real.mul_self_sqrt (by positivity)).symm
      calc (Nat.sqrt d : ℝ) / (d : ℝ)
          ≤ Real.sqrt (d : ℝ) / (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) := by
            rw [← hd_eq]; exact div_le_div_of_nonneg_right hsq (by positivity)
        _ = (Real.sqrt (d : ℝ))⁻¹ := by field_simp
    · exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- **Theorem 1.1 variant (`1.610` bound, §1):** via Read–Schulz (2.1) + Laptev–Weidl Thm 3.1. -/
theorem theorem_1_1_rs_lw_proof
    (M : OpValuedLTModel)
    (hRS : ReadSchulz21 M) (hLW : LaptevWeidlThm31 M)
    (hBLY : BerezinLiYau) (hHH : HarrellHermiThm21) (hBLL : BrascampLiebLuttingerThm34)
    (hNemes : NemesThm12) (hHeat : SectionalHeatBridgeStandard) (hBB : BrownianBridgeAiryStandard) :
    ∃ d0 : ℕ, 2 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ (U : Set (Euc d)), IsFiniteVolOpen U →
        ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (1.610 * Real.sqrt (d : ℝ)) ^ d →
          polyaWeylEnergy d (vol U) n < dirichletEig U n := by
  obtain ⟨_hHle, hCHlt, hblt⟩ := airy_bound_1610 hNemes
  have hLT := admissibleLT_two_div_sqrt_three M hRS hLW
  have h1610 : (1.610 : ℝ) = 1610 / 1000 := by norm_num
  rw [h1610]
  have hCH' : (2 / Real.sqrt 3) * Real.exp 1 * airyBridgeSum (16882 / 10000 : ℝ) < 1 := by
    have : (2 / Real.sqrt 3) * Real.exp 1 = 2 * Real.exp 1 / Real.sqrt 3 := by ring
    rwa [this]
  refine theorem_1_1_sliced_engine hBLY hHH hBLL hHeat hBB (by positivity) (by norm_num) (by norm_num)
    hCH' hblt (fun _ => 2) ⟨3, fun d hd => ⟨le_refl 2, by omega, sectional_of_model (by omega) (hLT 2 (by omega))⟩⟩ ?_
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (2 : ℝ))).mul
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

/-- **Theorem 1.1 variant (`1.423` unsliced bound, §1):** no operator-valued Lieb–Thirring needed. -/
theorem theorem_1_1_unsliced_proof
    (hBLY : BerezinLiYau) (hHH : HarrellHermiThm21) (hBLL : BrascampLiebLuttingerThm34)
    (hNemes : NemesThm12) (hHeat : SectionalHeatBridgeStandard) (hBB : BrownianBridgeAiryStandard) :
    ∃ d0 : ℕ, 2 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ (U : Set (Euc d)), IsFiniteVolOpen U →
        ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (1.423 * Real.sqrt (d : ℝ)) ^ d →
          polyaWeylEnergy d (vol U) n < dirichletEig U n := by
  obtain ⟨_hHle, hCHlt, hblt⟩ := airy_bound_1423 hNemes
  set a : ℝ := 19100 / 10000 with ha_def
  have ha : 0 < a := by positivity
  have hH_eq : hBB.H_full a = airyBridgeSum a := lemma_5_1 hBB ha
  have hCH : (Real.exp 1 ^ 2 / 2) * hBB.H_full a < 1 := by rwa [hH_eq]
  obtain ⟨δ, hδ_pos, hδ_strict⟩ :
      ∃ δ : ℝ, 0 < δ ∧ (Real.exp 1 ^ 2 / 2 + δ) * (hBB.H_full a + 2 * δ) < 1 := by
    have hcont : Continuous (fun δ : ℝ => (Real.exp 1 ^ 2 / 2 + δ) * (hBB.H_full a + 2 * δ)) :=
      (continuous_const.add continuous_id).mul (continuous_const.add (continuous_const.mul continuous_id))
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
      (1 - (Real.exp 1 ^ 2 / 2) * hBB.H_full a) (by linarith)
    refine ⟨δ / 2, half_pos hδ, ?_⟩
    have hdist : dist (δ / 2) 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith
    have hcl := hball hdist; rw [Real.dist_eq] at hcl; linarith [(abs_lt.mp hcl).2]
  obtain ⟨r, s, hr1, hs, hmono, hgrid_le⟩ := dyadic_grid_approx hBB ha hδ_pos
  have hp_range : ∀ d : ℕ, 1 ≤ d → 1 ≤ d ∧ d ≤ d := fun d hd => ⟨hd, le_refl d⟩
  have hp_lim : Tendsto (fun d : ℕ => (d : ℝ) / (d : ℝ)) atTop (nhds 1) := by
    have hcongr : ∀ᶠ d : ℕ in atTop, (d : ℝ) / (d : ℝ) = 1 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with d hd; exact div_self (by positivity)
    rw [tendsto_congr' hcongr]; exact tendsto_const_nhds
  have hC_ev := unsliced_prefactor_tendsto.eventually
    (Iio_mem_nhds (show Real.exp 1 ^ 2 / 2 < Real.exp 1 ^ 2 / 2 + δ by linarith))
  rw [Filter.eventually_atTop] at hC_ev
  obtain ⟨d0_C, hd0_C⟩ := hC_ev
  obtain ⟨d0_B, hd0_B1, hBall_lim⟩ := hBB.fixed_grid_ball_tendsto a ha hr1 s hs hmono id hp_range hp_lim δ hδ_pos
  obtain ⟨d0_S, hd0_S2, hStirl⟩ := weyl_radius_energy_le_sqrt ha (by norm_num : (0 : ℝ) < 1423 / 1000) hblt
  set d0 : ℕ := max (max (max d0_C d0_B) (max d0_S r)) 5
  refine ⟨d0, by omega, fun d hd U hU n hn hnb => ?_⟩
  have hd_C : d0_C ≤ d := by omega
  have hd_B : d0_B ≤ d := by omega
  have hd_S : d0_S ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  set En : ℝ := polyaWeylEnergy d (vol U) n with hEn_def
  have hV_pos : 0 < vol U := hU.vol_pos
  have hω_pos : 0 < unitBallVol d := unitBallVol_pos hd1
  have hEn_pos : 0 < En := by unfold polyaWeylEnergy at hEn_def; rw [hEn_def]; positivity
  have hnb' : (n : ℝ) ≤ ((1423 / 1000 : ℝ) * Real.sqrt (d : ℝ)) ^ d := by
    have : (1423 / 1000 : ℝ) = 1.423 := by norm_num
    rwa [this]
  have hR_le : volRadius U * Real.sqrt En ≤ (d : ℝ) ^ ((3 : ℝ) / 2) / a := hStirl d hd_S U hU n hn hnb'
  set R_star : ℝ := ((d : ℝ) ^ ((3 : ℝ) / 2) / a) / Real.sqrt En
  have hR_pos : 0 < volRadius U := Real.rpow_pos_of_pos (div_pos hV_pos hω_pos) _
  have hR_le_star : volRadius U ≤ R_star := (le_div_iff₀ (Real.sqrt_pos.mpr hEn_pos)).mpr hR_le
  have hR_star_pos : 0 < R_star := lt_of_lt_of_le hR_pos hR_le_star
  have hR_star_eq : R_star * Real.sqrt En = (d : ℝ) ^ ((3 : ℝ) / 2) / a :=
    div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr hEn_pos))
  set D : ℝ := (d : ℝ) / 2
  set t : ℝ := (1 - (d : ℝ) ^ (-(1 : ℝ) / 4)) * D / En
  set T : ℝ := En * (1 + 2 / D)
  set C_d : ℝ := D ^ 2 * (1 + 2 / D) ^ (D + 2) / (2 * (D + 1) * (D + 2) * gammaUpperTail (D + 3) (t * T))
  have ht_pos : 0 < t := by
    have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
    have h1 : (d : ℝ) ^ (-(1 : ℝ) / 4) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hd_gt1 (by norm_num)
    dsimp [t, D]; exact div_pos (mul_pos (sub_pos.mpr h1) (by positivity)) hEn_pos
  have hball_le :
      gaussOverlapProb d le_rfl ((2 * t) • bridgeCovMatrix s) (equalVolBall U) ≤ hBB.H_full a + 2 * δ := by
    have h1 := ball_overlap_mono_radius hd1 le_rfl ((2 * t) • bridgeCovMatrix s) hR_pos hR_le_star
    have h2 := hBall_lim d hd_B R_star En hR_star_pos hEn_pos hR_star_eq
    dsimp only [id] at h2
    calc gaussOverlapProb d le_rfl ((2 * t) • bridgeCovMatrix s) (equalVolBall U)
        ≤ gaussOverlapProb d le_rfl ((2 * t) • bridgeCovMatrix s) (Metric.ball 0 R_star) := h1
      _ ≤ (∫ w, Real.exp (-(bridgeGridMax a s (hBB.B w))) ∂hBB.P) + δ := h2
      _ ≤ (hBB.H_full a + δ) + δ := by linarith
      _ = hBB.H_full a + 2 * δ := by ring
  have hCd_lt : C_d < Real.exp 1 ^ 2 / 2 + δ := by
    have h1 := hd0_C d hd_C
    have hprod : t * T = (1 - (d : ℝ) ^ (-(1 : ℝ) / 4)) * D * (1 + 2 / D) := by
      dsimp [t, T]; field_simp [ne_of_gt hEn_pos]
    dsimp [C_d]; rw [hprod]; exact h1
  have hCd_nn : 0 ≤ C_d := by
    have hgt_nn : 0 ≤ gammaUpperTail (D + 3) (t * T) := by
      unfold gammaUpperTail
      refine mul_nonneg (inv_nonneg.mpr (le_of_lt (Real.Gamma_pos_of_pos (by dsimp [D]; positivity)))) ?_
      refine setIntegral_nonneg measurableSet_Ioi fun u hu => ?_
      have hT_nn : 0 ≤ T := by dsimp [T, D]; positivity
      have hu_pos : 0 < u := lt_of_le_of_lt (mul_nonneg (le_of_lt ht_pos) hT_nn) hu
      exact mul_nonneg (Real.rpow_nonneg (le_of_lt hu_pos) _) (le_of_lt (Real.exp_pos _))
    dsimp [C_d]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by dsimp [D]; positivity) _))
      (mul_nonneg (by dsimp [D]; positivity) hgt_nn)
  have hQ_psd : ((2 * t) • bridgeCovMatrix s).PosSemidef :=
    posSemidef_smul_real (bridgeCovMatrix_posSemidef s hs hmono) (by linarith)
  haveI : IsProbabilityMeasure (haarProbOd d) := haarProbOd_isProb d
  -- Exhaustion bound on `rieszMean 2 (U ∩ B_{m+1}) T`:
  have hR2_ev : ∀ᶠ m : ℕ in atTop,
      (D / (2 * En)) ^ 2 * rieszMean 2 (U ∩ Metric.ball 0 (m + 1 : ℝ)) T / (weylConst 0 d * En ^ D) ≤
        C_d * (vol U * gaussOverlapProb d le_rfl ((2 * t) • bridgeCovMatrix s) (equalVolBall U)) := by
    have hU_ne : U ≠ ∅ := by intro h; have hp := hU.2.1; rw [h, measure_empty] at hp; exact lt_irrefl 0 hp
    obtain ⟨x0, hx0⟩ := Set.nonempty_iff_ne_empty.mpr hU_ne
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil ‖x0‖ + 1, fun m hm => ?_⟩
    set Um := U ∩ Metric.ball (0 : Euc d) (m + 1 : ℝ)
    have hUm_open : IsOpen Um := hU.1.inter Metric.isOpen_ball
    have hx0_mem : x0 ∈ Um := ⟨hx0, by
      simp only [Metric.mem_ball, dist_zero_right]
      have h1 : ‖x0‖ ≤ (Nat.ceil ‖x0‖ : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ‖x0‖ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
      linarith⟩
    have hUm_bpo : IsBoundedPosOpen Um :=
      ⟨hUm_open, Metric.isBounded_ball.subset Set.inter_subset_right,
        hUm_open.measure_pos volume ⟨x0, hx0_mem⟩⟩
    -- Use `hHeat.sectional_heat_le_bridge_prob` with `p = d, k = 0` (`p + 0 = d`)!
    -- At `k = 0`, `Euc 0` has volume 1 (`Unique`), so `∫ y : Euc 0, heatTrace (affineSlice ... y) t = heatTrace Um t`!
    -- Note: `affineSlice (add_zero d) O Um 0 = (actOrth O)⁻¹' Um`, which has the EXACT SAME Dirichlet eigenvalues as `Um`
    -- (and for `O = 1`, `affineSlice (add_zero d) 1 Um 0 = Um` directly)!
    -- Wait: let's bound at EVERY `O ∈ O(d)` using `O`-rotation invariance of `heatTrace`, or even simpler:
    -- `gaussOverlapProb d le_rfl Q U` has the SAME inner integral for every `O ∈ O(d)` (wait: `sectional_heat_le_bridge_prob`
    -- holds for EVERY `O ∈ O(d)` on `affineSlice (add_zero d) O Um 0`, and `heatTrace (affineSlice (add_zero d) O Um 0) t = heatTrace Um t`!).
    have hO_bound : ∀ O : OrthGroup d,
        (D / (2 * En)) ^ 2 * rieszMean 2 Um T / (weylConst 0 d * En ^ D) ≤
          C_d * ∫ x in U,
            ∫ W : Fin r → Fin d → ℝ,
              (if ∀ j : Fin r,
                  x + actOrth O (embedFirst d d le_rfl
                    (matVecApply (psdSqrt ((2 * t) • bridgeCovMatrix s)) W j)) ∈ U
                then (1 : ℝ) else 0) ∂(stdGaussMat r d) := by
      intro O
      have h1 := rieszMean_two_le_unsliced_heat_trace hBLY hHH hd2 hUm_bpo hEn_pos
      have h2 := hHeat.sectional_heat_le_bridge_prob (add_zero d) hd1 hr1 O Um hUm_bpo ht_pos s hs hmono
      -- Show `∫ y : Euc 0, heatTrace (affineSlice (add_zero d) O Um y) t = heatTrace Um t`!
      -- On `Euc 0`, `volume` is counting/point mass `1` on `{0}` (`volume_univ = 1`), and `affineSlice (add_zero d) O Um 0`
      -- is the orthogonal image `O⁻¹(Um)`, which has identical `dirichletEig0` (hence identical `heatTrace`)!
      -- Wait: let's prove `dirichletEig0_orth` right here or apply `O = 1`?
      -- Wait: `h2` at `O` uses `affineSlice (add_zero d) O Um 0`, whose eigenvalues equal `Um`'s eigenvalues
      -- because `u ↦ u ∘ actOrth O` is an isometric linear equivalence of `testFunctions` preserving `mass` and `energy`!
      have hslice_eq : ∫ y : Euc 0, heatTrace (affineSlice (add_zero d) O Um y) t = heatTrace Um t := by
        have huniv : volume (Set.univ : Set (Euc 0)) = 1 := by
          have hpres := PiLp.volume_preserving_toLp (Fin 0)
          have h0 : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
            have huniv_pi : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ : Fin 0 => (Set.univ : Set ℝ)) := by
              ext; simp
            rw [huniv_pi, MeasureTheory.volume_pi, Measure.pi_pi]
            simp
          rw [← h0, ← hpres.measure_preimage MeasurableSet.univ.nullMeasurableSet]
          rfl
        have hconst : (fun y : Euc 0 => heatTrace (affineSlice (add_zero d) O Um y) t) =
            fun _ => heatTrace (affineSlice (add_zero d) O Um 0) t := by
          ext y; congr 2; exact Subsingleton.elim y 0
        rw [hconst, integral_const, Measure.real, huniv]
        simp only [ENNReal.toReal_one, one_smul]
        have hset : affineSlice (add_zero d) O Um 0 = (actOrth O) ⁻¹' Um := by
          ext x; simp only [affineSlice, Set.mem_setOf_eq, Set.mem_preimage]
          have hp0 : pairCoord (add_zero d) x (0 : Euc 0) = x := by
            ext i; simp [pairCoord]
          rw [hp0]
        rw [hset]
        have hUm_ne : Um ≠ ∅ := fun h => by have hp := hUm_bpo.2.2; rw [h, measure_empty] at hp; exact lt_irrefl 0 hp
        have hne_pre : (actOrth O) ⁻¹' Um ≠ ∅ := by
          intro hemp
          obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hUm_ne
          have hmem : actOrth O⁻¹ y ∈ (actOrth O) ⁻¹' Um := by
            show actOrth O (actOrth O⁻¹ y) ∈ Um
            have hact : actOrth O (actOrth O⁻¹ y) = y := by
              ext i
              simp only [actOrth, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
              have hinv : O.1 * (O⁻¹).1 = 1 := congr_arg Subtype.val (mul_inv_cancel O)
              rw [hinv, Matrix.one_mulVec]
            rwa [hact]
          rw [hemp] at hmem; exact hmem
        unfold heatTrace
        rw [if_neg hne_pre, if_neg hUm_ne]
        congr 1; ext k; rw [dirichletEig0_orth]
      rw [hslice_eq] at h2
      have h3 := bridge_integral_mono_set le_rfl ((2 * t) • bridgeCovMatrix s) O hU hUm_open Set.inter_subset_left
      exact le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 h3) hCd_nn)
    -- Average over `O ∈ O(d)` and apply `(theorem_3_1_proof hBLL ...).2` (`p = d` always holds!):
    have hint_O := integrable_overlap_O le_rfl ((2 * t) • bridgeCovMatrix s) hU
    have hint_mono := integral_mono (integrable_const _) (hint_O.const_mul C_d) hO_bound
    simp only [integral_const, probReal_univ, one_smul, integral_const_mul] at hint_mono
    have hre : vol U * gaussOverlapProb d le_rfl ((2 * t) • bridgeCovMatrix s) U =
        ∫ O : OrthGroup d, (∫ x in U,
          ∫ W : Fin r → Fin d → ℝ,
            (if ∀ j : Fin r, x + actOrth O (embedFirst d d le_rfl
              (matVecApply (psdSqrt ((2 * t) • bridgeCovMatrix s)) W j)) ∈ U
              then (1 : ℝ) else 0) ∂(stdGaussMat r d) ∂volume) ∂(haarProbOd d) := by
      unfold gaussOverlapProb; rw [mul_inv_cancel_left₀ (ne_of_gt hV_pos)]
    have havg : (D / (2 * En)) ^ 2 * rieszMean 2 Um T / (weylConst 0 d * En ^ D) ≤
        C_d * (vol U * gaussOverlapProb d le_rfl ((2 * t) • bridgeCovMatrix s) U) := by
      rw [hre]; exact hint_mono
    have hrearr := (theorem_3_1_proof hBLL hd1 hr1 ((2 * t) • bridgeCovMatrix s) hQ_psd).2 U hU
    exact le_trans havg (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrearr (le_of_lt hV_pos)) hCd_nn)
  have hR2_lim :
      Tendsto (fun m : ℕ => (D / (2 * En)) ^ 2 * rieszMean 2 (U ∩ Metric.ball 0 (m + 1 : ℝ)) T / (weylConst 0 d * En ^ D))
        atTop (nhds ((D / (2 * En)) ^ 2 * rieszMean 2 U T / (weylConst 0 d * En ^ D))) :=
    ((rieszMean_exhaustion_tendsto hBLY hd1 hU (q := 2) (T := T) two_pos).const_mul _).div_const _
  have hR2_U :
      (D / (2 * En)) ^ 2 * rieszMean 2 U T / (weylConst 0 d * En ^ D) ≤
        C_d * (vol U * gaussOverlapProb d le_rfl ((2 * t) • bridgeCovMatrix s) (equalVolBall U)) :=
    le_of_tendsto hR2_lim hR2_ev
  have hT_gt : En < T := by
    dsimp [T, D]; have : 0 < En * (2 / ((d : ℝ) / 2)) := by positivity
    linarith
  have hcnt_R2 := dirichletCount_le_rieszMean_two hBLY hd1 hU hT_gt
  have hTE : ((T - En) ^ 2)⁻¹ = (D / (2 * En)) ^ 2 := by dsimp [T, D]; field_simp [ne_of_gt hEn_pos]; ring
  rw [hTE] at hcnt_R2
  have hL0_pos : 0 < weylConst 0 d := by
    rw [weylConst_zero_eq hd1]; exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) hω_pos
  have hden_pos : 0 < weylConst 0 d * En ^ D := mul_pos hL0_pos (Real.rpow_pos_of_pos hEn_pos _)
  have hcnt_le :
      (dirichletCount U En : ℝ) / (weylConst 0 d * vol U * En ^ D) ≤
        C_d * gaussOverlapProb d le_rfl ((2 * t) • bridgeCovMatrix s) (equalVolBall U) := by
    have h1 : (dirichletCount U En : ℝ) / (weylConst 0 d * En ^ D) ≤
        C_d * (vol U * gaussOverlapProb d le_rfl ((2 * t) • bridgeCovMatrix s) (equalVolBall U)) :=
      le_trans (div_le_div_of_nonneg_right hcnt_R2 (le_of_lt hden_pos)) hR2_U
    have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hV_pos)
    have hlhs : (dirichletCount U En : ℝ) / (weylConst 0 d * En ^ D) / vol U =
        (dirichletCount U En : ℝ) / (weylConst 0 d * vol U * En ^ D) := by ring
    have hrhs : C_d * (vol U * gaussOverlapProb d le_rfl ((2 * t) • bridgeCovMatrix s) (equalVolBall U)) / vol U =
        C_d * gaussOverlapProb d le_rfl ((2 * t) • bridgeCovMatrix s) (equalVolBall U) := by
      field_simp [ne_of_gt hV_pos]
    rwa [hlhs, hrhs] at h2
  have hratio_lt : (dirichletCount U En : ℝ) / (weylConst 0 d * vol U * En ^ D) < 1 := by
    have hH_nn : 0 ≤ hBB.H_full a := by
      rw [hBB.H_full_eq a]; exact integral_nonneg fun _ => le_of_lt (Real.exp_pos _)
    have hstep1 : C_d * gaussOverlapProb d le_rfl ((2 * t) • bridgeCovMatrix s) (equalVolBall U) ≤
        C_d * (hBB.H_full a + 2 * δ) := mul_le_mul_of_nonneg_left hball_le hCd_nn
    have hstep2 : C_d * (hBB.H_full a + 2 * δ) < (Real.exp 1 ^ 2 / 2 + δ) * (hBB.H_full a + 2 * δ) :=
      mul_lt_mul_of_pos_right hCd_lt (by linarith)
    calc (dirichletCount U En : ℝ) / (weylConst 0 d * vol U * En ^ D)
        ≤ C_d * gaussOverlapProb d le_rfl ((2 * t) • bridgeCovMatrix s) (equalVolBall U) := hcnt_le
      _ ≤ C_d * (hBB.H_full a + 2 * δ) := hstep1
      _ < (Real.exp 1 ^ 2 / 2 + δ) * (hBB.H_full a + 2 * δ) := hstep2
      _ < 1 := hδ_strict
  have hweyl_eq : weylConst 0 d * vol U * En ^ D = (n : ℝ) := weyl_count_at_polyaWeylEnergy hd1 hV_pos hn
  rw [hweyl_eq, div_lt_one (by positivity : (0 : ℝ) < (n : ℝ))] at hratio_lt
  exact (dirichletCount_lt_iff_lt_eig hBLY hd1 hU hn).mp (by exact_mod_cast hratio_lt)

end PolyaHighDim
