-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeatDomain.Flat
public import HeatDomain.Coordinates
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin

public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

namespace HeatDomain



variable {d p k : ℕ}

/-! Orthogonal action as a linear isometric equivalence. -/

private def orthIso (O : OrthGroup d) :
    Space d ≃ₗᵢ[ℝ] Space d := by
  have hR : O.1 * O.1ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp O.2
  have hL : O.1ᵀ * O.1 = 1 := by
    have hu : O.1 ∈ Matrix.unitaryGroup (Fin d) ℝ := O.2
    rw [Matrix.mem_unitaryGroup_iff'] at hu
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial O.1]
    exact hu
  let e := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  refine ((e.trans (Matrix.toLin'OfInv hL hR)).trans
    e.symm).isometryOfInner ?_
  intro x y
  change inner ℝ (actOrth O x) (actOrth O y) = inner ℝ x y
  unfold actOrth
  rw [EuclideanSpace.inner_toLp_toLp,
    EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]

private theorem orthIso_apply (O : OrthGroup d) (x : Space d) :
    orthIso O x = actOrth O x :=
  rfl

theorem continuous_actOrth (O : OrthGroup d) :
    Continuous (actOrth O) :=
  (orthIso O).continuous

theorem measurePreserving_actOrth (O : OrthGroup d) :
    MeasurePreserving (actOrth O) volume volume :=
  (orthIso O).measurePreserving

/-! The Euclidean product splitting. -/

private def splitIso (hpk : p + k = d) :
    Space d ≃ₗᵢ[ℝ] WithLp 2 (Space p × Space k) := by
  subst d
  exact
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finSumFinEquiv : Fin p ⊕ Fin k ≃ Fin (p + k)).symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2
        (fun _ : Fin p ⊕ Fin k => ℝ))

private theorem pairCoord_eq_splitIso_symm
    (hpk : p + k = d) (x : Space p) (y : Space k) :
    pairCoord hpk x y =
      (splitIso hpk).symm (WithLp.toLp 2 (x, y)) := by
  apply (splitIso hpk).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  subst d
  apply (WithLp.linearEquiv 2 ℝ (Space p × Space k)).injective
  apply Prod.ext
  · ext i
    change pairCoord (d := p + k) rfl x y (Fin.castAdd k i) = x i
    simp [pairCoord, i.isLt]
  · ext i
    change pairCoord (d := p + k) rfl x y (Fin.natAdd p i) = y i
    have hi : ¬ (Fin.natAdd p i).val < p :=
      not_lt_of_ge (Nat.le_add_right p i.val)
    simp only [pairCoord, PiLp.toLp_apply, dite_eq_right hi]
    apply congrArg (fun j : Fin k => y j)
    apply Fin.ext
    change p + i.val - p = i.val
    simp

theorem continuous_pairCoord (hpk : p + k = d) :
    Continuous (fun w : Space p × Space k =>
      pairCoord hpk w.1 w.2) := by
  simp_rw [pairCoord_eq_splitIso_symm hpk]
  exact (splitIso hpk).symm.continuous.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (Space p) (Space k)).symm.continuous

theorem measurePreserving_pairCoord (hpk : p + k = d) :
    MeasurePreserving
      (fun w : Space p × Space k => pairCoord hpk w.1 w.2)
      (volume.prod volume) volume := by
  simp_rw [pairCoord_eq_splitIso_symm hpk]
  exact (splitIso hpk).symm.measurePreserving.comp
    (WithLp.volume_preserving_toLp (Space p) (Space k))

/-! The change of variables for the sectional bridge integral. -/

theorem measurePreserving_actOrth_pairCoord
    (hpk : p + k = d) (O : OrthGroup d) :
    MeasurePreserving
      (fun w : Space p × Space k =>
        actOrth O (pairCoord hpk w.1 w.2))
      (volume.prod volume) volume :=
  (measurePreserving_actOrth O).comp
    (measurePreserving_pairCoord hpk)

theorem continuous_actOrth_pairCoord
    (hpk : p + k = d) (O : OrthGroup d) :
    Continuous (fun w : Space p × Space k =>
      actOrth O (pairCoord hpk w.1 w.2)) :=
  (continuous_actOrth O).comp (continuous_pairCoord hpk)

/-! Geometry of the individual affine slices. -/

theorem continuous_affineSlice_map
    (hpk : p + k = d) (O : OrthGroup d) (y : Space k) :
    Continuous (fun x : Space p => actOrth O (pairCoord hpk x y)) :=
  (continuous_actOrth_pairCoord hpk O).comp
    (show Continuous (fun x : Space p => (x, y)) from
      continuous_id.prodMk continuous_const)

theorem isOpen_affineSlice
    (hpk : p + k = d) (O : OrthGroup d)
    {U : Set (Space d)} (hU : IsOpen U) (y : Space k) :
    IsOpen (affineSlice hpk O U y) :=
  hU.preimage (continuous_affineSlice_map hpk O y)

theorem norm_sq_actOrth_pairCoord
    (hpk : p + k = d) (O : OrthGroup d)
    (x : Space p) (y : Space k) :
    ‖actOrth O (pairCoord hpk x y)‖ ^ 2 =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [← orthIso_apply O, LinearIsometryEquiv.norm_map,
    pairCoord_eq_splitIso_symm hpk,
    LinearIsometryEquiv.norm_map]
  exact WithLp.prod_norm_sq_eq_of_L2 _

theorem isBounded_affineSlice
    (hpk : p + k = d) (O : OrthGroup d)
    {U : Set (Space d)} (hU : Bornology.IsBounded U)
    (y : Space k) :
    Bornology.IsBounded (affineSlice hpk O U y) := by
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_ball (0 : Space d)).mp hU
  refine (Metric.isBounded_iff_subset_ball (0 : Space p)).mpr
    ⟨R, ?_⟩
  intro x hx
  change actOrth O (pairCoord hpk x y) ∈ U at hx
  have h := hR hx
  rw [Metric.mem_ball, dist_zero_right] at h ⊢
  refine lt_of_le_of_lt ?_ h
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sq_actOrth_pairCoord]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-! Translation of the first coordinate, in the form used by
    SectionalHeatBridgeStandard. -/

theorem actOrth_pairCoord_add
    (hpk : p + k = d) (O : OrthGroup d)
    (x : Space p) (y : Space k) (v : Space p) :
    actOrth O (pairCoord hpk (x + v) y) =
      actOrth O (pairCoord hpk x y) +
        actOrth O
          (embedFirst d p (hpk ▸ Nat.le_add_right p k) v) := by
  have hp : p ≤ d := hpk ▸ Nat.le_add_right p k
  have hpair :
      pairCoord hpk (x + v) y =
        pairCoord hpk x y + embedFirst d p hp v := by
    ext i
    by_cases hi : i.val < p <;> simp [pairCoord, embedFirst, hi]
  rw [hpair]
  exact map_add (orthIso O) (pairCoord hpk x y)
    (embedFirst d p hp v)

end HeatDomain

end
