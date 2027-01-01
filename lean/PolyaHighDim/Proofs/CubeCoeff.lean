-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.CubeDefs
import HeatDomain.Slice
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Transverse Fourier coefficients on a four-dimensional cube. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace PolyaHighDim.Cubes

variable {d p : ℕ} {L : ℝ} {ψ : Euc 4 → ℝ} {f : Euc 4 × Euc p → ℝ}

theorem cube_isOpen (a : Euc 4) (L : ℝ) : IsOpen (cube a L) := by
  simp only [cube, ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i)

theorem cube_isBounded (a : Euc 4) (L : ℝ) : Bornology.IsBounded (cube a L) := by
  have hk : IsCompact {x : Fin 4 → ℝ | ∀ i, x i ∈ Icc (a i) (a i + L)} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  refine (hk.image (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ))).isBounded.subset ?_
  intro x hx
  exact ⟨x.ofLp, fun i => ⟨(hx i).1.le, (hx i).2.le⟩, rfl⟩

section Differentiation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Euc 4 × Euc p → E}

private theorem weighted_integrable (a : Euc 4) (L : ℝ) (hψ : Continuous ψ)
    (hg : Continuous g) (y : Euc p) :
    IntegrableOn (fun x => ψ x • g (x, y)) (cube a L) := by
  have h := hψ.smul (hg.comp (continuous_id.prodMk (continuous_const (y := y))))
  exact (h.continuousOn.integrableOn_compact
    (cube_isBounded a L).isCompact_closure).mono_set subset_closure

private theorem transverse_smooth (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) :
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun w : Euc 4 × Euc p => fderiv ℝ (fun z => g (w.1, z)) w.2) := by
  apply ContDiff.fderiv (f := fun (w : Euc 4 × Euc p) z => g (w.1, z))
    (m := ∞) _ contDiff_snd (by simp)
  exact hg.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)

private theorem weighted_hasFDerivAt (a : Euc 4) (L : ℝ) (hψ : Continuous ψ)
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (y : Euc p) :
    HasFDerivAt (fun z => ∫ x in cube a L, ψ x • g (x, z))
      (∫ x in cube a L, ψ x • fderiv ℝ (fun z => g (x, z)) y) y := by
  have hd (x : Euc 4) : Differentiable ℝ (fun z => g (x, z)) :=
    (hg.comp (contDiff_prodMk_right x)).differentiable (by simp)
  have he (x : Euc 4) (z : Euc p) :
      fderiv ℝ (fun w => ψ x • g (x, w)) z = ψ x • fderiv ℝ (fun w => g (x, w)) z :=
    ((hd x z).hasFDerivAt.const_smul (ψ x)).fderiv
  have hb := cube_isBounded a L
  have h := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := volume)
    (F := fun z x => ψ x • g (x, z)) (x₀ := y) univ_mem hb.isCompact_closure
    (cube_isOpen a L).measurableSet hb.measure_lt_top.ne subset_closure
    ((hψ.comp continuous_snd).smul (hg.continuous.comp continuous_swap)).continuousOn
    (fun x _ => ((hd x).const_smul (ψ x)).differentiableOn) (by
      simp_rw [he]
      exact ((hψ.comp continuous_snd).smul
        ((transverse_smooth hg).continuous.comp continuous_swap)).continuousOn)
  simp_rw [he] at h
  exact h

-- The weight is only continuous. Differentiate in the transverse variable
-- and apply the induction hypothesis with a continuous linear map as target.
private theorem weighted_smooth_nat (a : Euc 4) (L : ℝ) (hψ : Continuous ψ)
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (n : ℕ) :
    ContDiff ℝ n (fun z => ∫ x in cube a L, ψ x • g (x, z)) := by
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 fun z =>
      (weighted_hasFDerivAt a L hψ hg z).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun z => (weighted_hasFDerivAt a L hψ hg z).differentiableAt,
      by simp, ?_⟩
    rw [funext (fun z => (weighted_hasFDerivAt a L hψ hg z).fderiv)]
    exact ih (transverse_smooth hg)

end Differentiation

theorem coeff_smooth (a : Euc 4) (_hL : 0 < L) (hψ : Continuous ψ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (sliceCoeff (cube a L) ψ f) :=
  contDiff_infty.mpr (weighted_smooth_nat a L hψ hf)

/-- Taking a coefficient in the first four coordinates gives a test function
on the transverse set, provided the support condition holds on the closed cube. -/
theorem coeff_test (a : Euc 4) (hL : 0 < L) (hψ : Continuous ψ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hc : HasCompactSupport f)
    {G : Set (Euc p)}
    (hG : ∀ x ∈ closure (cube a L), ∀ y, (x, y) ∈ tsupport f → y ∈ G) :
    sliceCoeff (cube a L) ψ f ∈ testFunctions G := by
  let K := tsupport f ∩ (closure (cube a L) ×ˢ (univ : Set (Euc p)))
  have hK : IsCompact K := hc.isCompact.inter_right (isClosed_closure.prod isClosed_univ)
  have hproj := hK.image continuous_snd
  have hs : tsupport (sliceCoeff (cube a L) ψ f) ⊆ Prod.snd '' K := by
    apply closure_minimal _ hproj.isClosed
    intro y hy
    by_contra h
    apply hy
    unfold sliceCoeff coeff
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hz : (x, y) ∉ tsupport f := fun ht =>
      h ⟨(x, y), ⟨ht, subset_closure hx, mem_univ _⟩, rfl⟩
    simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  refine ⟨coeff_smooth a hL hψ hf, hproj.of_isClosed_subset (isClosed_tsupport _) hs, ?_⟩
  rintro y hy
  obtain ⟨⟨x, z⟩, hz, rfl⟩ := hs hy
  exact hG x hz.2.1 z hz.1

/-- Transverse partial differentiation commutes with taking a cube coefficient. -/
theorem coeff_pd (a : Euc 4) (_hL : 0 < L) (hψ : Continuous ψ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) :
    ∀ (i : Fin p) (y : Euc p), pd i (sliceCoeff (cube a L) ψ f) y =
      coeff (cube a L) ψ (fun x => pd i (fun z => f (x, z)) y) := by
  intro i y
  unfold pd
  have h : fderiv ℝ (sliceCoeff (cube a L) ψ f) y =
      ∫ x in cube a L, ψ x • fderiv ℝ (fun z => f (x, z)) y :=
    (weighted_hasFDerivAt a L hψ hf y).fderiv
  rw [h]
  exact ContinuousLinearMap.integral_apply
    (weighted_integrable a L hψ (transverse_smooth hf).continuous y) _

theorem coeff_add (a : Euc 4) (L : ℝ) (hψ : Continuous ψ)
    {u v : Euc 4 → ℝ} (hu : Continuous u) (hv : Continuous v) :
    coeff (cube a L) ψ (u + v) = coeff (cube a L) ψ u + coeff (cube a L) ψ v := by
  have hint {w : Euc 4 → ℝ} (hw : Continuous w) :
      IntegrableOn (fun x => ψ x * w x) (cube a L) :=
    ((hψ.mul hw).continuousOn.integrableOn_compact
      (cube_isBounded a L).isCompact_closure).mono_set subset_closure
  simp only [coeff, Pi.add_apply, mul_add]
  exact integral_add (hint hu) (hint hv)

theorem coeff_smul (D : Set (Euc 4)) (ψ : Euc 4 → ℝ) (c : ℝ) (u : Euc 4 → ℝ) :
    coeff D ψ (c • u) = c • coeff D ψ u := by
  simp only [coeff, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _)

/-- The transverse coefficient of a test function in rotated coordinates. -/
def sliceCoeffLinear (h4 : 4 + p = d) (O : OrthGroup d) (U : Set (Euc d))
    (a : Euc 4) (L : ℝ) (hψ : Continuous ψ) :
    testFunctions U →ₗ[ℝ] (Euc p → ℝ) where
  toFun u := sliceCoeff (cube a L) ψ (u.val ∘ ltPair h4 O)
  map_add' u v := by
    funext y
    have h : Continuous (fun x => ltPair h4 O (x, y)) :=
      (HeatDomain.continuous_actOrth_pairCoord h4 O).comp
        (continuous_id.prodMk continuous_const)
    exact coeff_add a L hψ (u.property.1.continuous.comp h) (v.property.1.continuous.comp h)
  map_smul' c u := by
    funext y
    exact coeff_smul (cube a L) ψ c (fun x => u.val (ltPair h4 O (x, y)))

@[simp] theorem sliceCoeffLinear_apply (h4 : 4 + p = d) (O : OrthGroup d)
    (U : Set (Euc d)) (a : Euc 4) (L : ℝ) (hψ : Continuous ψ) (u : testFunctions U) :
    sliceCoeffLinear h4 O U a L hψ u = sliceCoeff (cube a L) ψ (u.val ∘ ltPair h4 O) :=
  rfl

theorem coeff_ltPair_test (h4 : 4 + p = d) (O : OrthGroup d) {U : Set (Euc d)}
    (a : Euc 4) (hL : 0 < L) (hψ : Continuous ψ) {G : Set (Euc p)}
    (hG : ∀ x ∈ closure (cube a L), ∀ y, ltPair h4 O (x, y) ∈ U → y ∈ G)
    {u : Euc d → ℝ} (hu : u ∈ testFunctions U) :
    sliceCoeff (cube a L) ψ (u ∘ ltPair h4 O) ∈ testFunctions G := by
  have hc : Continuous (ltPair h4 O) := HeatDomain.continuous_actOrth_pairCoord h4 O
  have hg := lt_coords h4 O hu
  exact coeff_test a hL hψ hg.1 hg.2.1 fun x hx y hy =>
    hG x hx y (hu.2.2 (tsupport_comp_subset_preimage u hc hy))

/-- The coefficient map with codomain restricted using the closed-cube
condition in `Pack.inside`. -/
def sliceCoeffTestLinear (h4 : 4 + p = d) (O : OrthGroup d) {U : Set (Euc d)}
    (a : Euc 4) (hL : 0 < L) (hψ : Continuous ψ) {G : Set (Euc p)}
    (hG : ∀ x ∈ closure (cube a L), ∀ y, ltPair h4 O (x, y) ∈ U → y ∈ G) :
    testFunctions U →ₗ[ℝ] testFunctions G :=
  (sliceCoeffLinear h4 O U a L hψ).codRestrict (testFunctions G) fun u =>
    coeff_ltPair_test h4 O a hL hψ hG u.property

@[simp] theorem sliceCoeffTestLinear_apply (h4 : 4 + p = d) (O : OrthGroup d)
    {U : Set (Euc d)} (a : Euc 4) (hL : 0 < L) (hψ : Continuous ψ) {G : Set (Euc p)}
    (hG : ∀ x ∈ closure (cube a L), ∀ y, ltPair h4 O (x, y) ∈ U → y ∈ G)
    (u : testFunctions U) :
    (sliceCoeffTestLinear h4 O a hL hψ hG u).val =
      sliceCoeff (cube a L) ψ (u.val ∘ ltPair h4 O) :=
  rfl

end PolyaHighDim.Cubes

end
