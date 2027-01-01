-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HeatDomain.Flat
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Orthogonal
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public noncomputable section
open MeasureTheory
open scoped Matrix
open Classical
namespace HeatDomain

abbrev OrthGroup (d : ℕ) : Type := Matrix.orthogonalGroup (Fin d) ℝ

def actOrth {d : ℕ} (O : OrthGroup d) (v : Space d) : Space d :=
  WithLp.toLp 2 (O.1.mulVec v.ofLp)

def psdSqrt {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  if hQ : Q.PosSemidef then
    let U := (hQ.isHermitian.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
    U * Matrix.diagonal (fun i => Real.sqrt (hQ.isHermitian.eigenvalues i)) * Uᵀ
  else 0

/-- Embed `ℝ^p` into the first `p` coordinates of `ℝ^d` (`p ≤ d`). -/

def embedFirst (d p : ℕ) (_hp : p ≤ d) (v : Space p) : Space d :=
  WithLp.toLp 2 (fun i : Fin d => if h : i.1 < p then v ⟨i.1, h⟩ else 0)

/-- Standard Gaussian product measure on `(ℝ^p)^r`, represented as `Fin r → Fin p → ℝ`. -/

def stdGaussMat (r p : ℕ) : Measure (Fin r → Fin p → ℝ) :=
  Measure.pi (fun _ : Fin r => Measure.pi (fun _ : Fin p => ProbabilityTheory.gaussianReal 0 1))

/-- Linear combination `(A W)_j ∈ ℝ^p` of `r` vectors `W_k ∈ ℝ^p` with matrix `A ∈ ℝ^{r × r}`. -/

def matVecApply {r p : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (W : Fin r → Fin p → ℝ)
    (j : Fin r) : Space p :=
  WithLp.toLp 2 (fun c : Fin p => ∑ k : Fin r, A j k * W k c)

def pairCoord {d p k : ℕ} (hpk : p + k = d) (x : Space p) (y : Space k) : Space d :=
  WithLp.toLp 2 (fun i : Fin d =>
    if h : i.1 < p then x ⟨i.1, h⟩
    else y ⟨i.1 - p, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (hpk ▸ i.2)⟩)

/-- Affine `p`-dimensional slice `S_y = {x ∈ ℝ^p : O(x, y) ∈ U}` along orthogonal splitting `O ∈ O(d)`. -/

def affineSlice {d p k : ℕ} (hpk : p + k = d) (O : OrthGroup d) (U : Set (Space d))
    (y : Space k) : Set (Space p) :=
  {x : Space p | actOrth O (pairCoord hpk x y) ∈ U}

end HeatDomain
