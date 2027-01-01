-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.LTCoordinates

/-! Four-dimensional Neumann cubes in the given coordinates. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff Pointwise ENNReal InnerProductSpace
open Classical
namespace PolyaHighDim.Cubes
variable {d p : ℕ} {L : ℝ}

abbrev Mode := Fin 4 → ℕ

def cube (a : Euc 4) (L : ℝ) : Set (Euc 4) :=
  {x | ∀ i, a i < x i ∧ x i < a i + L}

def freq (L : ℝ) (k : Mode) := (Real.pi / L)^2 * ∑ i, (k i : ℝ)^2

def coeff (D : Set (Euc 4)) (ψ f : Euc 4 → ℝ) :=
  ∫ x in D, ψ x * f x

def sliceCoeff (D : Set (Euc 4)) (ψ : Euc 4 → ℝ) (f : Euc 4 × Euc p → ℝ)
    (y : Euc p) := coeff D ψ (fun x => f (x,y))

def bound (L : ℝ) (G : Set (Euc p)) :=
  (dirichletCount G 1 : ℝ) +
    4 * L * weylConst 0 1 * rieszMean (1 / 2) G 1 +
    6 * L ^ 2 * weylConst 0 2 * rieszMean 1 G 1 +
    4 * L ^ 3 * weylConst 0 3 * rieszMean (3 / 2) G 1 +
    L ^ 4 * weylConst 0 4 * rieszMean 2 G 1

def latticeBound (L E : ℝ) :=
  1 + 4 * L * weylConst 0 1 * E ^ ((1:ℝ)/2) +
    6 * L ^ 2 * weylConst 0 2 * E +
    4 * L ^ 3 * weylConst 0 3 * E ^ ((3:ℝ)/2) +
    L ^ 4 * weylConst 0 4 * E ^ 2

/-- A finite collection of disjoint cubes and the transverse bases.
The covering is required only almost everywhere in the cube coordinates. -/
structure Pack (h4 : 4+p=d) (O : OrthGroup d) (U : Set (Euc d)) (L : ℝ)
    (n : ℕ) (a : Fin n → Euc 4) (G : Fin n → Set (Euc p)) : Prop where
  bounded : ∀ j, IsBoundedPosOpen (G j) ∧ Convex ℝ (G j)
  disjoint : Pairwise (fun i j => Disjoint (cube (a i) L) (cube (a j) L))
  cover : ∀ᵐ x : Euc 4, ∀ y : Euc p, ltPair h4 O (x,y) ∈ U → ∃ j, x ∈ cube (a j) L
  inside : ∀ j, ∀ x ∈ closure (cube (a j) L), ∀ y : Euc p, ltPair h4 O (x,y) ∈ U → y ∈ G j

/-- Scalar variational form of Fourier cosine expansion in a box.
The first inequality is Bessel. The second keeps a finite set of low
frequencies and bounds the energy of the orthogonal remainder by its
first possible eigenvalue. See Gittins and Larson, arXiv:1703.10249,
Section 1.3 (3), and Laugesen, arXiv:1203.2344, Theorem 4.1, (5.1),
(5.3) and (9.3). Take products of four normalized interval cosines.
This is a statement on the form domain, so the smooth trial function
itself need not satisfy a boundary condition. -/
def CosineExpansion : Prop :=
  ∀ (a : Euc 4) (L : ℝ), 0 < L →
    ∃ ψ : Mode → Euc 4 → ℝ, (∀ k, Continuous (ψ k)) ∧
      ∀ f : Euc 4 → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) f →
        ∀ S : Finset Mode,
        (∑ k ∈ S, (coeff (cube a L) (ψ k) f)^2) ≤ (∫ x in cube a L, f x ^2) ∧
        ∀ T : ℝ, (∀ k ∉ S, T ≤ freq L k) →
          T * (∫ x in cube a L, f x ^2) ≤
            (∫ x in cube a L, gradSq f x) +
            ∑ k ∈ S, (T - freq L k) * (coeff (cube a L) (ψ k) f)^2

end PolyaHighDim.Cubes
