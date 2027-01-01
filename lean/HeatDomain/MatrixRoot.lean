-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeatDomain.Coordinates
public import HeatDomain.Flat
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

namespace HeatDomain

variable {r p : ℕ}

/-! ## The spectral square root used for Gaussian rows -/

/-- The concrete spectral square root in `psdSqrt`
recovers a positive semidefinite covariance matrix. -/
theorem psdSqrt_mul_transpose
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Q.PosSemidef) :
    psdSqrt Q * (psdSqrt Q)ᵀ = Q := by
  let D : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.diagonal (fun i => Real.sqrt (hQ.isHermitian.eigenvalues i))
  let Φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin r) (Fin r) ℝ)
    hQ.isHermitian.eigenvectorUnitary

  have hroot : psdSqrt Q = Φ D := by
    simp only [psdSqrt, dite_eq_left hQ, Φ, D,
      Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]

  have hstar : star D = D := by
    simp only [D, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.diagonal_transpose]

  have hsq : D * D = Matrix.diagonal hQ.isHermitian.eigenvalues := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_diagonal_iff]
    intro i
    exact Real.mul_self_sqrt (hQ.eigenvalues_nonneg i)

  rw [hroot, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.star_eq_conjTranspose, ← map_star Φ D, hstar,
    ← map_mul Φ D D, hsq]
  exact hQ.isHermitian.spectral_theorem.symm

/-- A supplied real factorization already implies positive
semidefiniteness. The factor may even be rectangular. -/
theorem psdSqrt_mul_transpose_of_factor
    {m : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (A : Matrix (Fin r) (Fin m) ℝ) (hA : A * Aᵀ = Q) :
    psdSqrt Q * (psdSqrt Q)ᵀ = Q := by
  apply psdSqrt_mul_transpose
  rw [← hA]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose A

/-! ## Gaussian row coordinates -/

/-- Interpret each row of a scalar Gaussian matrix as a vector
in Euclidean space. -/
def gaussRows (r p : ℕ) :
    (Fin r → Fin p → ℝ) ≃ᵐ (Fin r → Space p) :=
  MeasurableEquiv.arrowCongr' (Equiv.refl (Fin r))
    (MeasurableEquiv.toLp 2 (Fin p → ℝ))

@[simp]
theorem gaussRows_apply (W : Fin r → Fin p → ℝ) (j : Fin r) :
    gaussRows r p W j = WithLp.toLp 2 (W j) := by
  rfl

/-- The nested product of scalar standard Gaussians in `stdGaussMat`
becomes the product of standard Euclidean Gaussian measures. -/
theorem map_stdGaussMat_gaussRows (r p : ℕ) :
    (stdGaussMat r p).map (gaussRows r p) =
      Measure.pi (fun _ : Fin r => stdGaussian (Space p)) := by
  let μ : Measure (Fin p → ℝ) :=
    Measure.pi (fun _ : Fin p => gaussianReal 0 1)
  let e : (Fin p → ℝ) ≃ᵐ Space p :=
    MeasurableEquiv.toLp 2 (Fin p → ℝ)

  have hrow : μ.map e = stdGaussian (Space p) := by
    exact ProbabilityTheory.map_pi_eq_stdGaussian (ι := Fin p)

  have : SigmaFinite (μ.map e) := by
    rw [hrow]
    infer_instance

  change (Measure.pi (fun _ : Fin r => μ)).map
    (fun W j => e (W j)) = _

  rw [Measure.pi_map_pi
    (X := fun _ : Fin r => Fin p → ℝ)
    (Y := fun _ : Fin r => Space p)
    (μ := fun _ => μ)
    (f := fun _ => ⇑e)
    (fun _ => e.measurable.aemeasurable)]

  exact congrArg
    (fun ν : Measure (Space p) =>
      Measure.pi (fun _ : Fin r => ν)) hrow

/-- The scalar-coordinate formula in `matVecApply` is exactly
the corresponding finite linear combination of Euclidean vectors. -/
theorem matVecApply_eq_sum
    (A : Matrix (Fin r) (Fin r) ℝ)
    (W : Fin r → Fin p → ℝ) :
    matVecApply A W =
      fun j => ∑ k, A j k • gaussRows r p W k := by
  funext j
  apply PiLp.ext
  intro c
  let L : Space p →ₗ[ℝ] ℝ := EuclideanSpace.projₗ c
  change (∑ k, A j k * W k c) =
    L (∑ k, A j k • gaussRows r p W k)
  exact (map_sum L
    (fun k => A j k • gaussRows r p W k) Finset.univ).symm

/-- Convert the Gaussian integral appearing in the Pólya bridge
interface to the product of Euclidean standard Gaussian measures. -/
theorem integral_matVecApply_stdGaussMat
    (A : Matrix (Fin r) (Fin r) ℝ)
    (f : (Fin r → Space p) → ℝ) :
    (∫ W, f (matVecApply A W) ∂(stdGaussMat r p)) =
      (∫ W, f (fun j => ∑ k, A j k • W k)
        ∂(Measure.pi (fun _ : Fin r => stdGaussian (Space p)))) := by
  rw [← map_stdGaussMat_gaussRows r p, integral_map_equiv]
  exact integral_congr_ae (Filter.Eventually.of_forall fun W =>
    congrArg f (matVecApply_eq_sum A W))

end HeatDomain
