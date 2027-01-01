-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
import HeatDomain.Slice
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff

namespace PolyaHighDim

/-- Coordinates in the orthogonal frame with blocks of dimensions `p` and `k`. -/
def ltPair {d p k : ℕ} (hpk : p + k = d) (O : OrthGroup d) (z : Euc p × Euc k) :=
  actOrth O (pairCoord hpk z.1 z.2)

variable {d p k : ℕ}

/-- With the Hilbert product norm the coordinate map is an isometry. -/
private def ltIso (hpk : p + k = d) (O : OrthGroup d) :
    WithLp 2 (Euc p × Euc k) ≃ₗᵢ[ℝ] Euc d := by
  let L : WithLp 2 (Euc p × Euc k) →ₗᵢ[ℝ] Euc d :=
    { toFun := fun z => ltPair hpk O z.ofLp
      map_add' := by
        intro z w
        have h : pairCoord hpk (z.fst + w.fst) (z.snd + w.snd) =
            pairCoord hpk z.fst z.snd + pairCoord hpk w.fst w.snd := by
          ext i
          by_cases hi : i.val < p <;> simp [pairCoord, hi]
        change actOrth O (pairCoord hpk (z.fst + w.fst) (z.snd + w.snd)) = _
        rw [h]
        exact congrArg (WithLp.toLp 2) (Matrix.mulVec_add O.1 _ _)
      map_smul' := by
        intro c z
        have h : pairCoord hpk (c • z.fst) (c • z.snd) = c • pairCoord hpk z.fst z.snd := by
          ext i
          by_cases hi : i.val < p <;> simp [pairCoord, hi]
        change actOrth O (pairCoord hpk (c • z.fst) (c • z.snd)) = _
        rw [h]
        exact congrArg (WithLp.toLp 2) (Matrix.mulVec_smul O.1 c _)
      norm_map' := by
        intro z
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
        exact HeatDomain.norm_sq_actOrth_pairCoord hpk O z.fst z.snd }
  refine L.toLinearIsometryEquiv ?_
  rw [(WithLp.linearEquiv 2 ℝ (Euc p × Euc k)).finrank_eq, Module.finrank_prod]
  simpa [Euc] using hpk

private def ltEquiv (hpk : p + k = d) (O : OrthGroup d) : (Euc p × Euc k) ≃L[ℝ] Euc d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc p) (Euc k)).symm.trans
    (ltIso hpk O).toContinuousLinearEquiv

private theorem lt_integral_comp (hpk : p + k = d) (O : OrthGroup d) (u : Euc d → ℝ) :
    (∫ z, u (ltPair hpk O z) ∂(volume.prod volume)) = ∫ x, u x := by
  have h : MeasurePreserving (ltPair hpk O) (volume.prod volume) volume :=
    HeatDomain.measurePreserving_actOrth_pairCoord hpk O
  exact h.integral_comp (ltEquiv hpk O).toHomeomorph.toMeasurableEquiv.measurableEmbedding u

/-- Parseval's identity for the differential in an arbitrary orthonormal frame. -/
private theorem lt_gradSq_basis {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ (Euc d))
    (f : Euc d → ℝ) (x : Euc d) :
    gradSq f x = ∑ i, (fderiv ℝ f x (b i)) ^ 2 := by
  have h (a : Type) [Fintype a] (e : OrthonormalBasis a ℝ (Euc d)) :
      ∑ i, (fderiv ℝ f x (e i)) ^ 2 = ‖gradient f x‖ ^ 2 := by
    simpa only [inner_gradient_left] using e.sum_sq_inner_left (gradient f x)
  rw [h ι b]
  simpa only [gradSq, pd, EuclideanSpace.basisFun_apply] using
    h (Fin d) (EuclideanSpace.basisFun (Fin d) ℝ)

private theorem lt_gradSq_left {g : Euc p × Euc k → ℝ} (hg : Differentiable ℝ g)
    (z : Euc p × Euc k) :
    gradSq (fun x => g (x, z.2)) z.1 =
      ∑ i : Fin p, (fderiv ℝ g z (EuclideanSpace.single i 1, 0)) ^ 2 := by
  have h : fderiv ℝ (fun x => g (x, z.2)) z.1 =
      (fderiv ℝ g z).comp (ContinuousLinearMap.inl ℝ (Euc p) (Euc k)) :=
    ((hg z).hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left z.1 z.2)).fderiv
  simp only [gradSq, pd, h]
  rfl

theorem lt_gradSq_right {g : Euc p × Euc k → ℝ} (hg : Differentiable ℝ g)
    (z : Euc p × Euc k) :
    gradSq (fun y => g (z.1, y)) z.2 =
      ∑ j : Fin k, (fderiv ℝ g z (0, EuclideanSpace.single j 1)) ^ 2 := by
  have h : fderiv ℝ (fun y => g (z.1, y)) z.2 =
      (fderiv ℝ g z).comp (ContinuousLinearMap.inr ℝ (Euc p) (Euc k)) :=
    ((hg z).hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).fderiv
  simp only [gradSq, pd, h]
  rfl

/-- Split the differential into the two blocks of the rotated product basis. -/
theorem lt_gradSq_split (hpk : p + k = d) (O : OrthGroup d)
    {f : Euc d → ℝ} (hf : Differentiable ℝ f) (z : Euc p × Euc k) :
    let g := f ∘ ltPair hpk O
    gradSq f (ltPair hpk O z) =
      gradSq (fun x => g (x, z.2)) z.1 + gradSq (fun y => g (z.1, y)) z.2 := by
  let g := f ∘ ltPair hpk O
  have hg : Differentiable ℝ g := hf.comp (ltEquiv hpk O).differentiable
  have h : fderiv ℝ g z =
      (fderiv ℝ f (ltPair hpk O z)).comp (ltEquiv hpk O).toContinuousLinearMap :=
    ((hf (ltPair hpk O z)).hasFDerivAt.comp z
      (ltEquiv hpk O).toContinuousLinearMap.hasFDerivAt).fderiv
  let b := (EuclideanSpace.basisFun (Fin p) ℝ).prod (EuclideanSpace.basisFun (Fin k) ℝ)
  dsimp only
  rw [lt_gradSq_left hg z, lt_gradSq_right hg z, lt_gradSq_basis (b.map (ltIso hpk O))]
  simp only [b, Fintype.sum_sum_type, OrthonormalBasis.map_apply, OrthonormalBasis.prod_apply,
    Sum.elim_inl, Sum.elim_inr, Function.comp_apply, EuclideanSpace.basisFun_apply, h]
  rfl

private theorem lt_integrable_directions {ι : Type} [Fintype ι] {g : Euc p × Euc k → ℝ}
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (hc : HasCompactSupport g)
    (v : ι → Euc p × Euc k) :
    Integrable (fun z => ∑ i, (fderiv ℝ g z (v i)) ^ 2) (volume.prod volume) := by
  refine integrable_finsetSum _ fun i _ => ?_
  have h : Continuous (fun z => fderiv ℝ g z (v i)) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  simp only [sq]
  exact (h.mul h).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (v i)).mul_right

theorem lt_fubini (hpk : p + k = d) (O : OrthGroup d) {u : Euc d → ℝ}
    (hu : Integrable u) :
    Integrable (fun y => ∫ x, u (ltPair hpk O (x, y))) ∧
      (∫ y, ∫ x, u (ltPair hpk O (x, y))) = ∫ z, u z := by
  have h : MeasurePreserving (ltPair hpk O) (volume.prod volume) volume :=
    HeatDomain.measurePreserving_actOrth_pairCoord hpk O
  have hi := h.integrable_comp_of_integrable hu
  exact ⟨hi.integral_prod_right, (integral_prod_symm _ hi).symm.trans (lt_integral_comp hpk O u)⟩

/-- Integrating the inner products on parallel slices recovers the original inner product. -/
theorem lt_inner_coords (hpk : p + k = d) (O : OrthGroup d) {U : Set (Euc d)}
    {f g : Euc d → ℝ} (hf : f ∈ testFunctions U) (hg : g ∈ testFunctions U) :
    (∫ y, l2Inner (fun x => f (ltPair hpk O (x, y))) (fun x => g (ltPair hpk O (x, y)))) =
      l2Inner f g := by
  have hi : Integrable (f * g) :=
    (hf.1.continuous.mul hg.1.continuous).integrable_of_hasCompactSupport hf.2.1.mul_right
  exact (lt_fubini hpk O hi).2

private theorem lt_energy (hpk : p + k = d) (O : OrthGroup d)
    {f : Euc d → ℝ} (hf : Differentiable ℝ f)
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) (f ∘ ltPair hpk O))
    (hc : HasCompactSupport (f ∘ ltPair hpk O)) :
    let g := f ∘ ltPair hpk O
    Integrable (fun y => energy (fun x => g (x, y))) ∧
      energy f = (∫ y, energy (fun x => g (x, y))) + (∫ x, energy (fun y => g (x, y))) := by
  let g := f ∘ ltPair hpk O
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  let A := fun z : Euc p × Euc k => gradSq (fun x => g (x, z.2)) z.1
  let B := fun z : Euc p × Euc k => gradSq (fun y => g (z.1, y)) z.2
  have ha : Integrable A (volume.prod volume) := by
    simp only [A, lt_gradSq_left hd]
    exact lt_integrable_directions hg hc (fun i : Fin p => (EuclideanSpace.single i 1, 0))
  have hb : Integrable B (volume.prod volume) := by
    simp only [B, lt_gradSq_right hd]
    exact lt_integrable_directions hg hc (fun j : Fin k => (0, EuclideanSpace.single j 1))
  refine ⟨ha.integral_prod_right, ?_⟩
  calc
    energy f = ∫ z, gradSq f (ltPair hpk O z) ∂(volume.prod volume) :=
      (lt_integral_comp hpk O (gradSq f)).symm
    _ = ∫ z, A z + B z ∂(volume.prod volume) :=
      integral_congr_ae (ae_of_all _ (lt_gradSq_split hpk O hf))
    _ = (∫ z, A z ∂(volume.prod volume)) + (∫ z, B z ∂(volume.prod volume)) :=
      integral_add ha hb
    _ = _ := congrArg₂ (· + ·) (integral_prod_symm _ ha) (integral_prod _ hb)

/-- A test function in rotated coordinates has smooth, compactly supported slices.
Mass disintegrates along the slices, and the two blocks account for all Dirichlet energy. -/
theorem lt_coords (hpk : p + k = d) (O : OrthGroup d) {U : Set (Euc d)}
    {f : Euc d → ℝ} (hf : f ∈ testFunctions U) :
    let g := f ∘ ltPair hpk O
    ContDiff ℝ (∞ : WithTop ℕ∞) g ∧ HasCompactSupport g ∧
    (∀ y, (fun x => g (x, y)) ∈ testFunctions (affineSlice hpk O U y)) ∧
    Integrable (fun y => mass (fun x => g (x, y))) ∧
    Integrable (fun y => energy (fun x => g (x, y))) ∧
    (∫ y, mass (fun x => g (x, y))) = mass f ∧
    energy f = (∫ y, energy (fun x => g (x, y))) + (∫ x, energy (fun y => g (x, y))) := by
  let g := f ∘ ltPair hpk O
  have hg : ContDiff ℝ (∞ : WithTop ℕ∞) g := hf.1.comp (ltEquiv hpk O).contDiff
  have hc : HasCompactSupport g := hf.2.1.comp_homeomorph (ltEquiv hpk O).toHomeomorph
  have hi : Integrable (fun z => f z ^ 2) := by
    simp only [sq]
    exact (hf.1.continuous.mul hf.1.continuous).integrable_of_hasCompactSupport hf.2.1.mul_right
  obtain ⟨hmi, hm⟩ := lt_fubini hpk O hi
  obtain ⟨hei, he⟩ := lt_energy hpk O (hf.1.differentiable (by simp)) hg hc
  refine ⟨hg, hc, ?_, hmi, hei, hm, he⟩
  intro y
  have hy : Topology.IsClosedEmbedding (fun x : Euc p => (x, y)) :=
    ⟨isEmbedding_prodMkLeft y, (isClosedMap_prodMk_right y).isClosed_range⟩
  refine ⟨hg.comp (contDiff_prodMk_left y), hc.comp_isClosedEmbedding hy, ?_⟩
  have hcont : Continuous (fun x => ltPair hpk O (x, y)) :=
    (ltEquiv hpk O).continuous.comp hy.continuous
  intro x hx
  exact hf.2.2 (tsupport_comp_subset_preimage f hcont hx)

end PolyaHighDim

end
