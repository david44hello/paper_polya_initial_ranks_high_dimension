-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.LiminfLimsup
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Instances.Matrix

/-!
# Core Definitions for High-Dimensional Pólya Initial Ranks and Eigenvalue-Volume Increments

Defines all mathematical objects used in the main theorems of
*High-Dimensional Drums of Any Shape Obey Pólya's (1954) Conjecture at Every Tone up to a
Superexponential Rank*:
- Euclidean space `Euc d`, Lebesgue volume `vol`, unit ball volume `unitBallVol`, volume radius
  `volRadius`, equal-volume ball `equalVolBall`, and semiclassical Weyl constants `weylConst`.
- Real test functions `testFunctions U` (`C_c^∞(U; ℝ)`), Dirichlet energy and `L²` mass,
  variational Dirichlet eigenvalues `dirichletEig0` (0-indexed) and `dirichletEig` (1-indexed),
  closed counting function `dirichletCount`, Riesz means `rieszMean`, and normalized heat trace
  `heatTrace`.
- Optimal volume infima `optVolInf d j` (`m_j`) and optimal unit-volume eigenvalue infima
  `optEigInf d j` (`Λ_j`).
- Concrete Haar probability measure on `O(d)` and finite-sample Gaussian overlap probability
  `gaussOverlapProb p Q U` (`J_{p,Q}(U)`).
- Minkowski outer surface area `surfaceArea U`, parallel `m`-dimensional sections `sectionAt`,
  and the Airy function `airyAi` with its positive reversed zeros `airyZero`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Matrix Pointwise
open Classical

noncomputable section

namespace PolyaHighDim

/-! ## 1. Euclidean geometry, volumes, and Weyl constants -/

/-- `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Volume `ω_d` of the open unit ball in `ℝ^d`. -/
def unitBallVol (d : ℕ) : ℝ :=
  (volume (Metric.ball (0 : Euc d) 1)).toReal

/-- Lebesgue measure `|U|` of a set `U ⊂ ℝ^d`, as a real number. -/
def vol {d : ℕ} (U : Set (Euc d)) : ℝ :=
  (volume U).toReal

/-- An open set `U ⊂ ℝ^d` of positive finite Lebesgue measure `0 < |U| < ∞`. -/
def IsFiniteVolOpen {d : ℕ} (U : Set (Euc d)) : Prop :=
  IsOpen U ∧ 0 < volume U ∧ volume U < ⊤

/-- A bounded open set `U ⊂ ℝ^d` of positive Lebesgue measure. -/
def IsBoundedPosOpen {d : ℕ} (U : Set (Euc d)) : Prop :=
  IsOpen U ∧ Bornology.IsBounded U ∧ 0 < volume U

/-- Volume radius `R = (|U| / ω_d)^{1/d}` of a set `U ⊂ ℝ^d`. -/
def volRadius {d : ℕ} (U : Set (Euc d)) : ℝ :=
  (vol U / unitBallVol d) ^ (1 / (d : ℝ))

/-- Open Euclidean ball `B_R` centered at `0` with the same volume as `U`. -/
def equalVolBall {d : ℕ} (U : Set (Euc d)) : Set (Euc d) :=
  Metric.ball (0 : Euc d) (volRadius U)

/-- Semiclassical constant `L_{γ,m} = Γ(1 + γ) / ((4π)^{m/2} Γ(1 + γ + m/2))`. -/
def weylConst (γ : ℝ) (m : ℕ) : ℝ :=
  Real.Gamma (1 + γ) / ((4 * Real.pi) ^ ((m : ℝ) / 2) * Real.Gamma (1 + γ + (m : ℝ) / 2))

/-- Leading Weyl / Pólya energy prediction `4π² (n / (ω_d V))^{2/d}`. -/
def polyaWeylEnergy (d : ℕ) (V : ℝ) (n : ℕ) : ℝ :=
  4 * Real.pi ^ 2 * ((n : ℝ) / (unitBallVol d * V)) ^ ((2 : ℝ) / (d : ℝ))

/-- Minkowski outer surface area `S(U) = liminf_{ε → 0⁺} (|U + ε B_1| - |U|) / ε`.
For every bounded open convex set `U ⊂ ℝ^d` this coincides with the `(d-1)`-dimensional
Hausdorff measure of `∂U` and the first variation in Steiner's formula. -/
def surfaceArea {d : ℕ} (U : Set (Euc d)) : ℝ :=
  Filter.liminf (fun ε : ℝ => (vol (U + ε • Metric.ball (0 : Euc d) 1) - vol U) / ε) (𝓝[>] 0)

/-- Coordinate embedding `(y, x) ↦ (y_0, ..., y_{d-m-1}, x_0, ..., x_{m-1})` identifying
`ℝ^{d-m} × ℝ^m` with `ℝ^d` when `m ≤ d`. -/
def splitCoord (d m : ℕ) (hm : m ≤ d) (y : Euc (d - m)) (x : Euc m) : Euc d :=
  WithLp.toLp 2 (fun i : Fin d =>
    if h : i.1 < d - m then y ⟨i.1, h⟩
    else x ⟨i.1 - (d - m), Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h)
      (Nat.lt_of_lt_of_eq i.2 (Nat.sub_add_cancel hm).symm)⟩)

/-- Parallel `m`-dimensional section `U_y = {x ∈ ℝ^m : (y, x) ∈ U}` at height `y ∈ ℝ^{d-m}`. -/
def sectionAt {d : ℕ} (m : ℕ) (hm : m ≤ d) (U : Set (Euc d)) (y : Euc (d - m)) : Set (Euc m) :=
  {x : Euc m | splitCoord d m hm y x ∈ U}

/-- Translate `U + y = {x : x - y ∈ U}`. -/
def translateSet {d : ℕ} (U : Set (Euc d)) (y : Euc d) : Set (Euc d) :=
  {x : Euc d | x - y ∈ U}

/-- Dilation `r U = {x : r⁻¹ • x ∈ U}` for `r > 0`. -/
def dilateSet {d : ℕ} (r : ℝ) (U : Set (Euc d)) : Set (Euc d) :=
  {x : Euc d | r⁻¹ • x ∈ U}

/-! ## 2. Real Dirichlet test functions, variational eigenvalues, counts, and Riesz means -/

/-- Partial derivative `∂_i u(x)` along the `i`-th standard basis vector. -/
def pd {d : ℕ} (i : Fin d) (u : Euc d → ℝ) (x : Euc d) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

/-- Squared Euclidean gradient norm `|∇u(x)|² = ∑_i (∂_i u(x))²`. -/
def gradSq {d : ℕ} (u : Euc d → ℝ) (x : Euc d) : ℝ :=
  ∑ i : Fin d, (pd i u x) ^ 2

/-- Squared `L²` norm `∫ |u|²`. -/
def mass {d : ℕ} (u : Euc d → ℝ) : ℝ :=
  ∫ x : Euc d, (u x) ^ 2

/-- Dirichlet energy `∫ |∇u|²`. -/
def energy {d : ℕ} (u : Euc d → ℝ) : ℝ :=
  ∫ x : Euc d, gradSq u x

/-- Real `L²` inner product `∫ u v`. -/
def l2Inner {d : ℕ} (u v : Euc d → ℝ) : ℝ :=
  ∫ x : Euc d, u x * v x

/-- `C_c^∞(U; ℝ)`: smooth real-valued functions with compact support contained in `U`. -/
def testFunctions {d : ℕ} (U : Set (Euc d)) : Submodule ℝ (Euc d → ℝ) where
  carrier := {u | ContDiff ℝ (∞ : WithTop ℕ∞) u ∧ HasCompactSupport u ∧ tsupport u ⊆ U}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero,
    Eq.substr (p := fun s => s ⊆ U) (tsupport_zero (X := Euc d) (α := ℝ)) (Set.empty_subset U)⟩
  add_mem' := fun ⟨hu1, hu2, hu3⟩ ⟨hv1, hv2, hv3⟩ =>
    ⟨hu1.add hv1, hu2.add hv2, (tsupport_add _ _).trans (Set.union_subset hu3 hv3)⟩
  smul_mem' := fun c _ ⟨hu1, hu2, hu3⟩ =>
    ⟨contDiff_const.smul hu1, hu2.smul_left (f := fun _ => c),
      (tsupport_smul_subset_right (fun _ => c) _).trans hu3⟩

/-- The `(k + 1)`-st Dirichlet eigenvalue `λ_{k+1}(U)` (0-indexed by `k : ℕ`) of `-Δ` on `U ⊂ ℝ^d`,
defined via the Courant–Fischer min-max principle on the real form core `C_c^∞(U)`. -/
def dirichletEig0 {d : ℕ} (U : Set (Euc d)) (k : ℕ) : ℝ :=
  sInf {m : ℝ | ∃ V : Submodule ℝ (Euc d → ℝ),
    V ≤ testFunctions U ∧ Module.finrank ℝ V = k + 1 ∧ ∀ u ∈ V, energy u ≤ m * mass u}

/-- The `n`-th Dirichlet eigenvalue `λ_n(U)` (`n ≥ 1`), ordered nondecreasingly with multiplicity. -/
def dirichletEig {d : ℕ} (U : Set (Euc d)) (n : ℕ) : ℝ :=
  dirichletEig0 U (n - 1)

open Classical in
/-- Closed Dirichlet eigenvalue counting function `N_U(E) = #{n ≥ 1 : λ_n(U) ≤ E}`.
Empty sets have zero count. -/
def dirichletCount {d : ℕ} (U : Set (Euc d)) (E : ℝ) : ℕ :=
  if U = ∅ then 0 else Set.ncard {k : ℕ | dirichletEig0 U k ≤ E}

open Classical in
/-- Riesz mean `R_γ(U, z) = ∑_k (z - λ_{k+1}(U))_+^γ` for `γ > 0`. Empty sets contribute `0`. -/
def rieszMean {d : ℕ} (γ : ℝ) (U : Set (Euc d)) (z : ℝ) : ℝ :=
  if U = ∅ then 0 else ∑' k : ℕ, (max (z - dirichletEig0 U k) 0) ^ γ

open Classical in
/-- Dirichlet heat trace `Tr e^{-t A_U} = ∑_k e^{-t λ_{k+1}(U)}`. Empty sets contribute `0`. -/
def heatTrace {d : ℕ} (U : Set (Euc d)) (t : ℝ) : ℝ :=
  if U = ∅ then 0 else ∑' k : ℕ, Real.exp (-t * dirichletEig0 U k)

/-- Normalized Riesz mean `M_q(S, z) = R_q(S, z) / (L_{q,p} |S| z^{q + p/2})`. -/
def normRieszMean {p : ℕ} (q : ℝ) (S : Set (Euc p)) (z : ℝ) : ℝ :=
  rieszMean q S z / (weylConst q p * vol S * z ^ (q + (p : ℝ) / 2))

/-- Normalized heat trace `Z_S(t) = (4πt)^{p/2} Tr(e^{-t A_S}) / |S|`. -/
def normHeatTrace {p : ℕ} (S : Set (Euc p)) (t : ℝ) : ℝ :=
  (4 * Real.pi * t) ^ ((p : ℝ) / 2) * heatTrace S t / vol S

/-- Optimal volume infimum `m_j = inf { |U| : U ⊂ ℝ^d open, 0 < |U| < ∞, N_U(1) ≥ j }`. -/
def optVolInf (d j : ℕ) : ℝ :=
  sInf {V : ℝ | ∃ U : Set (Euc d), IsFiniteVolOpen U ∧ vol U = V ∧ j ≤ dirichletCount U 1}

/-- Optimal unit-volume eigenvalue infimum `Λ_j = inf { λ_j(U) : U ⊂ ℝ^d open, |U| = 1 }`. -/
def optEigInf (d j : ℕ) : ℝ :=
  sInf {l : ℝ | ∃ U : Set (Euc d), IsFiniteVolOpen U ∧ vol U = 1 ∧ dirichletEig U j = l}

/-! ## 3. Orthogonal group `O(d)`, Haar probability measure, and `J_{p,Q}(U)` -/

/-- The real orthogonal group `O(d)` as a subtype of `d × d` real matrices. -/
abbrev OrthGroup (d : ℕ) : Type := Matrix.orthogonalGroup (Fin d) ℝ

/-- `O(d)` is a topological group (multiplication is polynomial and inversion is transposition). -/
instance instIsTopologicalGroupOrthGroup (d : ℕ) : IsTopologicalGroup (OrthGroup d) where
  continuous_mul :=
    Continuous.subtype_mk
      ((continuous_subtypeVal.comp continuous_fst).matrix_mul
        (continuous_subtypeVal.comp continuous_snd)) _
  continuous_inv :=
    Continuous.subtype_mk
      (Continuous.matrix_transpose continuous_subtypeVal) _

/-- Every entry of an orthogonal matrix has absolute value at most `1`. -/
theorem orthGroup_entry_abs_le_one {d : ℕ} (O : OrthGroup d) (i j : Fin d) :
    |O.1 i j| ≤ 1 := by
  have hrow : ∑ k : Fin d, (O.1 i k) ^ 2 = 1 := by
    have hmul : (O.1 * O.1ᵀ) i i = (1 : Matrix (Fin d) (Fin d) ℝ) i i := by
      rw [(Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp O.2]
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hmul
  have hle : (O.1 i j) ^ 2 ≤ 1 := by
    rw [← hrow]
    exact Finset.single_le_sum (f := fun k : Fin d => (O.1 i k) ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith [sq_abs (O.1 i j)]

/-- `O(d)` is compact as a closed bounded subset of `Matrix (Fin d) (Fin d) ℝ`. -/
instance instCompactSpaceOrthGroup (d : ℕ) : CompactSpace (OrthGroup d) := by
  rw [← isCompact_univ_iff]
  have hclosed : IsClosed (Matrix.orthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) := by
    have heq : (Matrix.orthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) =
        (fun M : Matrix (Fin d) (Fin d) ℝ => M * Mᵀ) ⁻¹' {(1 : Matrix (Fin d) (Fin d) ℝ)} := by
      ext M
      exact Matrix.mem_orthogonalGroup_iff (Fin d) ℝ
    rw [heq]
    exact isClosed_singleton.preimage (continuous_id.matrix_mul continuous_id.matrix_transpose)
  have hsub : (Matrix.orthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) ⊆
      Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)) := by
    intro M hM i _ j _
    exact abs_le.mp (orthGroup_entry_abs_le_one ⟨M, hM⟩ i j)
  have hcomp : IsCompact (Matrix.orthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)) :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
      hclosed hsub
  exact isCompact_iff_isCompact_univ.mp hcomp

/-- Canonical Borel measurable space on `O(d)`. -/
instance instMeasurableSpaceOrthGroup (d : ℕ) : MeasurableSpace (OrthGroup d) := borel (OrthGroup d)

instance instBorelSpaceOrthGroup (d : ℕ) : BorelSpace (OrthGroup d) := ⟨rfl⟩

/-- Normalized Haar probability measure on `O(d)`. -/
def haarProbOd (d : ℕ) : Measure (OrthGroup d) :=
  (Measure.haar (G := OrthGroup d) Set.univ)⁻¹ • Measure.haar (G := OrthGroup d)

/-- Apply an orthogonal matrix `O ∈ O(d)` to a vector `v ∈ ℝ^d`. -/
def actOrth {d : ℕ} (O : OrthGroup d) (v : Euc d) : Euc d :=
  WithLp.toLp 2 (O.1.mulVec v.ofLp)

/-- Uniform spherical probability average on `S^{N-1} ⊂ ℝ^N` (`N ≥ 1`), defined concretely by
pushing forward Haar probability measure on `O(N)` along `O ↦ O e_0`. -/
def sphereAvg {N : ℕ} (hN : 1 ≤ N) (f : Euc N → ℝ) : ℝ :=
  ∫ O : OrthGroup N, f (actOrth O (EuclideanSpace.single ⟨0, hN⟩ 1)) ∂(haarProbOd N)

/-- Finite-grid maximum `max ({0} ∪ {a B(s_i) + (a²/2) s_i (1 - s_i) : i : Fin r})`. -/
def bridgeGridMax {r : ℕ} (a : ℝ) (s : Fin r → ℝ) (B : ℝ → ℝ) : ℝ :=
  Finset.fold max 0 (fun i : Fin r => a * B (s i) + a ^ 2 / 2 * s i * (1 - s i)) Finset.univ

open Classical in
/-- Symmetric positive semidefinite square root `Q^{1/2}` of a real PSD matrix `Q`, defined via
spectral decomposition (and `0` if `Q` is not PSD). -/
def psdSqrt {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  if hQ : Q.PosSemidef then
    let U := (hQ.isHermitian.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
    U * Matrix.diagonal (fun i => Real.sqrt (hQ.isHermitian.eigenvalues i)) * Uᵀ
  else 0

/-- Embed `ℝ^p` into the first `p` coordinates of `ℝ^d` (`p ≤ d`). -/
def embedFirst (d p : ℕ) (_hp : p ≤ d) (v : Euc p) : Euc d :=
  WithLp.toLp 2 (fun i : Fin d => if h : i.1 < p then v ⟨i.1, h⟩ else 0)

/-- Standard Gaussian product measure on `(ℝ^p)^r`, represented as `Fin r → Fin p → ℝ`. -/
def stdGaussMat (r p : ℕ) : Measure (Fin r → Fin p → ℝ) :=
  Measure.pi (fun _ : Fin r => Measure.pi (fun _ : Fin p => ProbabilityTheory.gaussianReal 0 1))

/-- Linear combination `(A W)_j ∈ ℝ^p` of `r` vectors `W_k ∈ ℝ^p` with matrix `A ∈ ℝ^{r × r}`. -/
def matVecApply {r p : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (W : Fin r → Fin p → ℝ)
    (j : Fin r) : Euc p :=
  WithLp.toLp 2 (fun c : Fin p => ∑ k : Fin r, A j k * W k c)

open Classical in
/-- Finite-sample Gaussian overlap probability `J_{p,Q}(U)` of Section 3:
the probability that `x + Z_j ∈ U` for all `j : Fin r`, where `x` is uniform on `U`,
`P = O(ℝ^p × {0})` is a Haar-random `p`-plane, and conditionally on `P` the displacements `Z_j`
are centered jointly Gaussian in `P` with covariance `Q_{ij} I_p`. -/
def gaussOverlapProb {d r : ℕ} (p : ℕ) (hp : p ≤ d)
    (Q : Matrix (Fin r) (Fin r) ℝ) (U : Set (Euc d)) : ℝ :=
  (vol U)⁻¹ *
    ∫ O : OrthGroup d,
      ∫ x in U,
        ∫ W : Fin r → Fin p → ℝ,
          (if ∀ j : Fin r, x + actOrth O (embedFirst d p hp (matVecApply (psdSqrt Q) W j)) ∈ U
            then (1 : ℝ) else 0)
        ∂(stdGaussMat r p)
      ∂volume
    ∂(haarProbOd d)

/-! ## 4. Concrete Airy function `Ai(x)` and its positive reversed zeros `b_j` -/

/-- Power series coefficients `a_n` of the Airy solution `f(x) = ∑ a_n x^{3n}`. -/
def airyA : ℕ → ℝ
  | 0 => 1
  | n + 1 => airyA n / (((3 * (n + 1) : ℕ) : ℝ) * (((3 * (n + 1) - 1 : ℕ) : ℝ)))

/-- Power series coefficients `b_n` of the Airy solution `g(x) = ∑ b_n x^{3n+1}`. -/
def airyB : ℕ → ℝ
  | 0 => 1
  | n + 1 => airyB n / (((3 * (n + 1) + 1 : ℕ) : ℝ) * (((3 * (n + 1) : ℕ) : ℝ)))

/-- Airy normalization constants `c₁ = Ai(0)` and `c₂ = -Ai'(0)`. -/
def airyC1 : ℝ := ((3 : ℝ) ^ ((2 : ℝ) / 3) * Real.Gamma ((2 : ℝ) / 3))⁻¹
def airyC2 : ℝ := ((3 : ℝ) ^ ((1 : ℝ) / 3) * Real.Gamma ((1 : ℝ) / 3))⁻¹

/-- Real Airy function of the first kind `Ai(x) = c₁ ∑ a_n x^{3n} - c₂ ∑ b_n x^{3n+1}`. -/
def airyAi (x : ℝ) : ℝ :=
  airyC1 * (∑' n : ℕ, airyA n * x ^ (3 * n)) - airyC2 * (∑' n : ℕ, airyB n * x ^ (3 * n + 1))

/-- Positive zeros `b_j` (`j ≥ 1`) of `x ↦ Ai(-x)` in strictly increasing order (`airyZero 0 = 0`). -/
def airyZero : ℕ → ℝ
  | 0 => 0
  | j + 1 => sInf {s : ℝ | airyZero j < s ∧ airyAi (-s) = 0}

/-- The Airy trace formula `H_Airy(a) = √(2π) a e^{-a²/24} ∑_{j≥1} exp(-(a²/2)^{1/3} b_j)`. -/
def airyBridgeSum (a : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi) * a * Real.exp (-(a ^ 2) / 24) *
    ∑' j : ℕ, Real.exp (-((a ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero (j + 1)))


/-! ## Published External Inputs -/

/-! ## Berezin–Li–Yau (1972/1983) and Harrell–Hermi (2007) -/

/-- **Cited Input — Berezin (1972) and Li–Yau (1983)** (cited in §1 and §6):
For every `d ≥ 1`, `γ ≥ 1`, open set `U ⊂ ℝ^d` of positive finite volume, and `z > 0`,
`R_γ(U, z) ≤ L_{γ, d} |U| z^{γ + d/2}`. -/
def BerezinLiYau : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {γ : ℝ}, 1 ≤ γ →
    ∀ {U : Set (Euc d)}, IsFiniteVolOpen U → ∀ {z : ℝ}, 0 < z →
      rieszMean γ U z ≤ weylConst γ d * vol U * z ^ (γ + (d : ℝ) / 2)

/-- **Cited Input — Harrell and Hermi (2007), Theorem 2.1, (2.5)** (`arXiv:0705.3673v1`, cited in §2.2):
For every `p ≥ 1`, `q ≥ 2`, and bounded open set `S ⊂ ℝ^p` of positive volume, the normalized
Riesz mean `z ↦ M_q(S, z)` is nondecreasing on `(0, ∞)`. -/
def HarrellHermiThm21 : Prop :=
  ∀ {p : ℕ}, 1 ≤ p → ∀ {q : ℝ}, 2 ≤ q →
    ∀ {S : Set (Euc p)}, IsBoundedPosOpen S →
      MonotoneOn (normRieszMean q S) (Set.Ioi 0)

/-! ## Brascamp–Lieb–Luttinger (1974), Theorem 3.4 -/

open Classical in
/-- **Cited Input — Brascamp, Lieb, and Luttinger (1974), Theorem 3.4**
(*J. Funct. Anal.* 17, 227–237):
General rearrangement inequality for multiple integrals, specialized to indicators of a finite-volume
open set `U ⊂ ℝ^d` and independent standard Gaussian vectors `G_1, ..., G_m ∈ ℝ^d`. -/
def BrascampLiebLuttingerThm34 : Prop :=
  ∀ (d r m : ℕ), 1 ≤ d → 1 ≤ r →
    ∀ (U : Set (Euc d)), IsFiniteVolOpen U →
    ∀ (C : Matrix (Fin r) (Fin m) ℝ),
      (∫ x in U,
        ∫ G : Fin m → Fin d → ℝ,
          (if ∀ j : Fin r,
              x + WithLp.toLp 2 (fun c : Fin d => ∑ l : Fin m, C j l * G l c) ∈ U
            then (1 : ℝ) else 0)
        ∂(stdGaussMat m d))
      ≤
      (∫ x in equalVolBall U,
        ∫ G : Fin m → Fin d → ℝ,
          (if ∀ j : Fin r,
              x + WithLp.toLp 2 (fun c : Fin d => ∑ l : Fin m, C j l * G l c) ∈ equalVolBall U
            then (1 : ℝ) else 0)
        ∂(stdGaussMat m d))

/-! ## Nemes (2021), Theorem 1.2 and (1.5) -/

/-- **Cited Input — Nemes (2021), Theorem 1.2 and (1.5)** (`arXiv:2010.13069v2`, `α = 0, N = 3`):
Enveloping lower bound for the `j`-th positive zero `b_j = airyZero j` of `x ↦ Ai(-x)`,
with `u_j = (3π/2)(j - 1/4)`. -/
def NemesThm12 : Prop :=
  ∀ j : ℕ,
    let u : ℝ := (3 * Real.pi / 2) * (((j + 1 : ℕ) : ℝ) - 1 / 4)
    u ^ ((2 : ℝ) / 3) * (1 + 5 / (48 * u ^ 2) - 5 / (36 * u ^ 4)) ≤ airyZero (j + 1)

/-! ## Salato (2025), Section 5, (39) (Friedland–Hayman spherical two-phase inequality) -/

/-- The unique nonnegative root `α ≥ 0` of `α (α + N - 2) = λ` for `N ≥ 3`, `λ ≥ 0`. -/
def sphericalCharExponent (N : ℕ) (lam : ℝ) : ℝ :=
  (-((N : ℝ) - 2) + Real.sqrt (((N : ℝ) - 2) ^ 2 + 4 * lam)) / 2

/-- Spherical gradient squared `|∇_{S^{N-1}} f(w)|² = |∇f(w)|² - (w · ∇f(w))²` at `w ∈ ℝ^N`. -/
def sphereGradSq {N : ℕ} (f : Euc N → ℝ) (w : Euc N) : ℝ :=
  gradSq f w - (∑ i : Fin N, w i * pd i f w) ^ 2

/-- **Cited Input — Salato (2025), Section 5, (39)** (`arXiv:2506.13473v2`, proving the
Friedland–Hayman 1976 spherical inequality):
For `N ≥ 3` and two smooth (`C^∞`) nonnegative functions `f_1, f_2 : ℝ^N → ℝ` with disjoint
positivity sets on the unit sphere `S^{N-1}` and positive spherical `L²` norms (with respect to
the concrete uniform spherical probability average `sphereAvg`), the spherical Rayleigh quotients
`λ_i` satisfy `α_1 + α_2 ≥ 2` where `α_i (α_i + N - 2) = λ_i`, `α_i ≥ 0`. -/
def SalatoSphericalTwoPhase : Prop :=
  ∀ (N : ℕ) (hN : 3 ≤ N),
    ∀ (f1 f2 : Euc N → ℝ),
      ContDiff ℝ (∞ : WithTop ℕ∞) f1 →
      ContDiff ℝ (∞ : WithTop ℕ∞) f2 →
      (∀ w : Euc N, ‖w‖ = 1 → 0 ≤ f1 w) →
      (∀ w : Euc N, ‖w‖ = 1 → 0 ≤ f2 w) →
      (∀ w : Euc N, ‖w‖ = 1 → f1 w * f2 w = 0) →
      0 < sphereAvg (Nat.le_of_succ_le (Nat.le_of_succ_le hN)) (fun w => (f1 w) ^ 2) →
      0 < sphereAvg (Nat.le_of_succ_le (Nat.le_of_succ_le hN)) (fun w => (f2 w) ^ 2) →
      let lam1 := sphereAvg (Nat.le_of_succ_le (Nat.le_of_succ_le hN)) (sphereGradSq f1) /
        sphereAvg (Nat.le_of_succ_le (Nat.le_of_succ_le hN)) (fun w => (f1 w) ^ 2)
      let lam2 := sphereAvg (Nat.le_of_succ_le (Nat.le_of_succ_le hN)) (sphereGradSq f2) /
        sphereAvg (Nat.le_of_succ_le (Nat.le_of_succ_le hN)) (fun w => (f2 w) ^ 2)
      2 ≤ sphericalCharExponent N lam1 + sphericalCharExponent N lam2

/- The following definitions come from different modules. At each module
boundary, start a fresh cache of automatically generated helper lemmas,
as Lean does when compiling the files separately. This keeps the names of
proofs for numeric literals and type class instances identical. -/
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

namespace LT
/-- Spectral data of a single positive finite-rank operator. Different cells
may use different orthonormal families. Zero is the empty family. -/
structure Frame (p : ℕ) where
  m : ℕ
  φ : Fin m → Euc p → ℝ
  smooth : ∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (φ j)
  compact : ∀ j, HasCompactSupport (φ j)
  orth : ∀ i j, l2Inner (φ i) (φ j) = if i = j then 1 else 0
  val : Fin m → ℝ
  nonneg : ∀ j, 0 ≤ val j

variable {p k n : ℕ}

def Frame.form (V : Frame p) (u : Euc p → ℝ) : ℝ :=
  ∑ j, V.val j * l2Inner u (V.φ j) ^ 2

def Frame.moment (V : Frame p) (q : ℝ) : ℝ :=
  ∑ j, (V.val j) ^ q

def trial (g : Fin n → Euc p × Euc k → ℝ) : Prop :=
  (∀ i, ContDiff ℝ (∞ : WithTop ℕ∞) (g i)) ∧
  (∀ i, HasCompactSupport (g i)) ∧
  ∀ i j, (∫ y, l2Inner (fun x => g i (x,y)) (fun x => g j (x,y))) =
    if i = j then 1 else 0

def kinetic (f : Euc p × Euc k → ℝ) : ℝ :=
  ∫ x, energy (fun y => f (x,y))

/-- Restriction of the operator-valued Lieb–Thirring bound to orthonormal
trials. The left hand side sums powers of the positive parts of the
expectations of V + Δ. By the variational principle (or scalar Jensen for
the spectral measures), this is bounded by the corresponding trace for
orders at least one. The sets D give a simple potential, zero elsewhere. -/
def FiniteLT (k : ℕ) (γ q L : ℝ) : Prop :=
  ∀ {p n : ℕ}, 1 ≤ p → ∀ (g : Fin n → Euc p × Euc k → ℝ), trial g →
    ∀ (N : ℕ) (V : Fin N → Frame p) (D : Fin N → Set (Euc k)),
    (∀ j, MeasurableSet (D j)) → (∀ j, Bornology.IsBounded (D j)) →
    Pairwise (fun i j => Disjoint (D i) (D j)) →
    (∑ i, (max ((∑ j, ∫ y in D j, (V j).form (fun x => g i (x,y))) -
      kinetic (g i)) 0) ^ γ) ≤ L * ∑ j, volume.real (D j) * (V j).moment q

/-- Peteranderl, arXiv:2612.37724, (1.2) and Theorem 1(ii), γ = 1. -/
def Peteranderl : Prop :=
  ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → FiniteLT k 1 (1 + (k:ℝ)/2) (weylConst 1 k)

/-- Read and Schulz, arXiv:2609.10478, (2.1). -/
def ReadSchulz : Prop :=
  FiniteLT 1 1 (3/2) (4 / (3 * Real.sqrt 3 * Real.pi))

/-- Laptev and Weidl, arXiv:math-ph/9903007, Theorem 2.1 (2.6), the line
case of Theorem 3.1, applied to the potential −V with γ = 3/2. -/
def LaptevWeidl : Prop :=
  FiniteLT 1 (3/2) 2 (weylConst (3/2) 1)

end LT

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

open ProbabilityTheory

def StandardBridgeLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : Ω → ℝ → ℝ) : Prop :=
  ∀ (r : ℕ) (s : Fin r → ℝ), (∀ i, 0 ≤ s i ∧ s i ≤ 1) → ∀ c : Fin r → ℝ,
    ∃ σ : NNReal, (σ : ℝ) = (∑ i, ∑ j, c i * c j * (min (s i) (s j) - s i * s j)) ∧
      HasLaw (fun w => ∑ i, c i * B w (s i)) (gaussianReal 0 σ) P

/-- Darling (1983), *On the supremum of a certain Gaussian process*.
The normalization here is Janson, *Brownian excursion area, Wright's
constants in graph enumeration, and other Brownian areas* (2007),
arXiv:0704.2289 equations (18) and (80). The zeros are positive magnitudes.
The input uses only the usual centered, continuous bridge of length one. -/
def Darling1983 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Ω → ℝ → ℝ), (∀ w, ContinuousOn (B w) (Icc 0 1)) →
    (∀ w, B w 0 = 0) → (∀ t, Measurable (fun w => B w t)) → StandardBridgeLaw P B →
    ∀ a : ℝ, 0 < a →
    (∫ w, Real.exp (-a * (sSup (B w '' Icc 0 1) - ∫ t in Icc (0:ℝ) 1, B w t)) ∂P) =
      Real.sqrt (2 * Real.pi) * a * ∑' j : ℕ,
        Real.exp (-((2:ℝ) ^ (-(1:ℝ) / 3) * airyZero (j + 1) * a ^ ((2:ℝ)/3)))

run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

namespace ConvexBody
variable {d : ℕ}

def supportAt (A : Set (Euc d)) (ν : Euc d) :=
  sSup ((fun x => inner ℝ ν x) '' A)

structure FirstVariation (U : Set (Euc d)) (μ : Measure (Euc d)) : Prop where
  finite : IsFiniteMeasure μ
  unit : ∀ᵐ ν ∂μ, ‖ν‖ = 1
  total : μ.real univ = surfaceArea U
  mass : (∫ ν, supportAt (closure U) ν ∂μ) = d * vol U
  first : ∀ A : Set (Euc d), IsCompact A → Convex ℝ A → A.Nonempty →
    Integrable (supportAt A) μ ∧
      vol A ^ ((1:ℝ) / d) * (d * vol U) ≤
        vol U ^ ((1:ℝ) / d) * ∫ ν, supportAt A ν ∂μ

/-- Classical Minkowski first inequality, integral representation and
the first variation in the direction of the unit ball. See Schneider
and Weil, Stochastic and Integral Geometry, Section 14.3, (14.20)–(14.23)
and (14.30). The comparison includes lower-dimensional bodies. -/
def MinkowskiFirst : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)}, IsBoundedPosOpen U → Convex ℝ U →
    ∃ μ : Measure (Euc d), FirstVariation U μ

end ConvexBody

namespace Cubes

abbrev Mode := Fin 4 → ℕ

def cube (a : Euc 4) (L : ℝ) : Set (Euc 4) :=
  {x | ∀ i, a i < x i ∧ x i < a i + L}

def freq (L : ℝ) (k : Mode) := (Real.pi / L)^2 * ∑ i, (k i : ℝ)^2

def coeff (D : Set (Euc 4)) (ψ f : Euc 4 → ℝ) :=
  ∫ x in D, ψ x * f x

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

end Cubes

/-! ## The remaining assumption from the paper for Theorem 7.1 -/

/-- Random 4-frame sectional penalty and averaged trace assembly input for Section 7
(Theorem 7.1), packaging the §7.1–§7.3 divergence-form Yang, cyclic trace, and two-caps radial
rearrangement estimate with uniform domain-independent constants. -/
structure ParallelSectionStandard where
  /-- Uniform (domain-independent) constants for the Section 7 random 4-frame fiber estimate
  and two-caps radial rearrangement assembly. -/
  section_fiber_assembly :
    ∃ (C_vol c_2 c_7 : ℝ), 0 < C_vol ∧ 0 < c_2 ∧ 0 < c_7 ∧
    ∀ (η : ℝ), 0 < η →
      ∃ (F1 κ C_κ : ℝ), 1 < F1 ∧ 0 < κ ∧ 0 < C_κ ∧ C_vol * κ * F1 < 4 * c_2 ∧
        ∀ (α : ℝ), 0 < α →
          ∃ (m0 : ℕ), ∀ {d m : ℕ}, m0 ≤ m → (hmd : m < d) →
            ∀ (U : Set (Euc d)), IsBoundedPosOpen U →
              (∀ᵐ y : Euc (d - m), Convex ℝ (sectionAt m (le_of_lt hmd) U y)) →
              volRadius U ≤ α * (d : ℝ) * Real.sqrt ((d : ℝ) * (m : ℝ)) →
              ∃ (Vg Vb Ig Zavg : ℝ),
                0 ≤ Vg ∧ 0 ≤ Vb ∧ 0 ≤ Ig ∧ Vg + Vb = vol U ∧
                (dirichletCount U 1 : ℝ) / weylConst 0 d ≤
                  (1 + C_κ / Real.sqrt m) * Zavg ∧
                5 * Zavg ≤
                  (5 - c_7 / (α * Real.sqrt m)) * Vg +
                    (C_vol * κ * F1 - 4 * c_2) * Ig +
                    4 * Real.exp 1 * η * Vb

/-! ## Version 3 comparison statements

Each declaration has explicit parameters for its outside inputs.
Only Theorem 7.1 also takes the paper's parallel-section estimate. -/

namespace V3

theorem theorem_1_1
    (hPet : LT.Peteranderl)
    (hBLY : BerezinLiYau) (hHH : HarrellHermiThm21) (hBLL : BrascampLiebLuttingerThm34)
    (hNemes : NemesThm12) (hD : Darling1983) :
    ∃ d0 : ℕ, 2 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ (U : Set (Euc d)), IsFiniteVolOpen U →
        ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (1.825 * Real.sqrt (d : ℝ)) ^ d →
          polyaWeylEnergy d (vol U) n < dirichletEig U n := by sorry

theorem theorem_1_1_rs_lw
    (hRS : LT.ReadSchulz) (hLW : LT.LaptevWeidl)
    (hBLY : BerezinLiYau) (hHH : HarrellHermiThm21) (hBLL : BrascampLiebLuttingerThm34)
    (hNemes : NemesThm12) (hD : Darling1983) :
    ∃ d0 : ℕ, 2 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ (U : Set (Euc d)), IsFiniteVolOpen U →
        ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (1.610 * Real.sqrt (d : ℝ)) ^ d →
          polyaWeylEnergy d (vol U) n < dirichletEig U n := by sorry

theorem theorem_1_1_unsliced
    (hBLY : BerezinLiYau)
    (hHH : HarrellHermiThm21)
    (hBLL : BrascampLiebLuttingerThm34)
    (hNemes : NemesThm12)
    (hD : Darling1983) :
    ∃ d0 : ℕ, 2 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ (U : Set (Euc d)), IsFiniteVolOpen U →
        ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (1.423 * Real.sqrt (d : ℝ)) ^ d →
          polyaWeylEnergy d (vol U) n < dirichletEig U n := by sorry

theorem theorem_3_1
    (hBLL : BrascampLiebLuttingerThm34)
    {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (Q : Matrix (Fin r) (Fin r) ℝ) (hQ : Q.PosSemidef) :
    (∀ (p : ℕ) (_hp1 : 1 ≤ p) (hpd : p < d),
      (∀ (U : Set (Euc d)), IsFiniteVolOpen U →
        gaussOverlapProb p (le_of_lt hpd) Q U ≤
          gaussOverlapProb p (le_of_lt hpd) Q (equalVolBall U)) ↔
      Q.rank ≤ d) ∧
    (∀ (U : Set (Euc d)), IsFiniteVolOpen U →
      gaussOverlapProb d le_rfl Q U ≤ gaussOverlapProb d le_rfl Q (equalVolBall U)) := by sorry

theorem theorem_6_1
    (hBLY : BerezinLiYau)
    (hHH : HarrellHermiThm21)
    (hM : ConvexBody.MinkowskiFirst)
    (hCos : Cubes.CosineExpansion) :
    ∃ (C c : ℝ) (d0 : ℕ), 0 < C ∧ 0 < c ∧ 5 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ (U : Set (Euc d)), IsBoundedPosOpen U → Convex ℝ U →
        (∀ E : ℝ, 0 < E →
          C / (d : ℝ) ≤ surfaceArea U / (vol U * Real.sqrt E) →
          (dirichletCount U E : ℝ) < weylConst 0 d * vol U * E ^ ((d : ℝ) / 2)) ∧
        (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (c * (d : ℝ)) ^ d →
          polyaWeylEnergy d (vol U) n < dirichletEig U n) := by sorry

theorem theorem_7_1
    (hBLY : BerezinLiYau)
    (hHH : HarrellHermiThm21)
    (hBLL : BrascampLiebLuttingerThm34)
    (hNemes : NemesThm12)
    (hD : Darling1983)
    (hPar : ParallelSectionStandard) :
    ∃ (c : ℝ) (d0 : ℕ), 0 < c ∧ 5 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ (m : ℕ) (_hm1 : 1 ≤ m) (hmd : m < d),
        ∀ (U : Set (Euc d)), IsBoundedPosOpen U →
          (∀ᵐ y : Euc (d - m), Convex ℝ (sectionAt m (le_of_lt hmd) U y)) →
          ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (c * Real.sqrt ((d : ℝ) * (m : ℝ))) ^ d →
            polyaWeylEnergy d (vol U) n < dirichletEig U n := by sorry

theorem theorem_8_1
    (hBLY : BerezinLiYau)
    (hSal : SalatoSphericalTwoPhase)
    (d : ℕ) (hd : 2 ≤ d) :
    ∃ (c_d c'_d : ℝ), 0 < c_d ∧ 0 < c'_d ∧ ∀ j : ℕ, 1 ≤ j →
      (c_d * (j : ℝ) ^ (-(((d : ℝ) - 1) / 2)) ≤ optVolInf d (j + 1) - optVolInf d j ∧
        optVolInf d (j + 1) - optVolInf d j ≤ optVolInf d 1) ∧
      1 + c'_d * (j : ℝ) ^ (-(((d : ℝ) + 1) / 2)) ≤ optEigInf d (j + 1) / optEigInf d j ∧
      (∀ (U : Set (Euc d)), IsFiniteVolOpen U → vol U = 1 →
        dirichletEig U j = optEigInf d j →
        1 + c'_d * (j : ℝ) ^ (-(((d : ℝ) + 1) / 2)) ≤
          dirichletEig U (j + 1) / dirichletEig U j) := by sorry

theorem theorem_8_2
    (hSal : SalatoSphericalTwoPhase)
    (d : ℕ) (hd : 2 ≤ d) :
    ∃ b_d : ℝ, 0 < b_d ∧
      ∀ (U : Set (Euc d)), IsOpen U → Bornology.IsBounded U → 2 ≤ dirichletCount U 1 →
        ∃ G_tilde : Set (Euc d),
          IsOpen G_tilde ∧ Bornology.IsBounded G_tilde ∧
          dirichletCount U 1 - 1 ≤ dirichletCount G_tilde 1 ∧
          vol G_tilde ≤ vol U - b_d * (1 + vol U) ^ (-(((d : ℝ) - 1) / 2)) := by sorry

end V3
end PolyaHighDim
