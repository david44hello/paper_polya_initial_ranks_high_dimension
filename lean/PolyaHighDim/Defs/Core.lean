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
public import Mathlib.Probability.Distributions.Gaussian.Real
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

/-! ## 1. Berezin–Li–Yau (1972/1983) and Harrell–Hermi (2007) -/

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

/-! ## 2. Operator-valued Lieb–Thirring interface (§2.1) -/

/-- Orthogonal coordinate pairing `(x, y) ∈ ℝ^p × ℝ^k ↦ ℝ^d` when `p + k = d`. -/
def pairCoord {d p k : ℕ} (hpk : p + k = d) (x : Euc p) (y : Euc k) : Euc d :=
  WithLp.toLp 2 (fun i : Fin d =>
    if h : i.1 < p then x ⟨i.1, h⟩
    else y ⟨i.1 - p, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) (hpk ▸ i.2)⟩)

/-- Affine `p`-dimensional slice `S_y = {x ∈ ℝ^p : O(x, y) ∈ U}` along orthogonal splitting `O ∈ O(d)`. -/
def affineSlice {d p k : ℕ} (hpk : p + k = d) (O : OrthGroup d) (U : Set (Euc d))
    (y : Euc k) : Set (Euc p) :=
  {x : Euc p | actOrth O (pairCoord hpk x y) ∈ U}

/-- Abstract interface for operator-valued Schrödinger Riesz means `Tr(-Δ_k ⊗ I - V)_-^γ` on
`L²(ℝ^k; H)` for bounded strongly measurable nonnegative compact operator potentials `V` of
bounded support, together with the variational slicing and dimensional-splitting reductions. -/
structure OpValuedLTModel where
  Potential : ℕ → Type
  momentIntegral : ∀ {k : ℕ}, ℝ → Potential k → ℝ
  negRieszTrace : ∀ {k : ℕ}, ℝ → Potential k → ℝ
  splitFirstCoord : ∀ {k : ℕ}, 2 ≤ k → Potential k → Potential 1
  split_variational_le : ∀ {k : ℕ} (hk : 2 ≤ k) (V : Potential k),
    negRieszTrace 1 V ≤ negRieszTrace 1 (splitFirstCoord hk V)
  split_moment_eq_slice_trace : ∀ {k : ℕ} (hk : 2 ≤ k) (V : Potential k),
    ∃ (slicePot : ℝ → Potential (k - 1)),
      momentIntegral 1 (splitFirstCoord hk V) = ∫ s : ℝ, negRieszTrace (3 / 2) (slicePot s) ∧
      (∫ s : ℝ, momentIntegral (3 / 2) (slicePot s)) = momentIntegral 1 V ∧
      Integrable (fun s : ℝ => momentIntegral (3 / 2) (slicePot s)) ∧
      Integrable (fun s : ℝ => negRieszTrace (3 / 2) (slicePot s))
  sectionPotential : ∀ {d p k : ℕ}, p + k = d → 1 ≤ p → 1 ≤ k →
    OrthGroup d → Set (Euc d) → ℝ → Potential k
  section_variational_le : ∀ {d p k : ℕ} (hpk : p + k = d) (hp : 1 ≤ p) (hk : 1 ≤ k)
    (O : OrthGroup d) (U : Set (Euc d)) (_hU : IsBoundedPosOpen U) (T : ℝ) (_hT : 0 < T),
    rieszMean 1 U T ≤ negRieszTrace 1 (sectionPotential hpk hp hk O U T)
  section_moment_eq : ∀ {d p k : ℕ} (hpk : p + k = d) (hp : 1 ≤ p) (hk : 1 ≤ k)
    (O : OrthGroup d) (U : Set (Euc d)) (_hU : IsBoundedPosOpen U) (T : ℝ) (_hT : 0 < T),
    momentIntegral 1 (sectionPotential hpk hp hk O U T) =
      ∫ y : Euc k, rieszMean (1 + (k : ℝ) / 2) (affineSlice hpk O U y) T

/-- Admissibility of an operator-valued Lieb–Thirring factor `A` in dimension `k` at order `γ = 1`. -/
def AdmissibleLTConst (M : OpValuedLTModel) (k : ℕ) (A : ℝ) : Prop :=
  ∀ V : M.Potential k, M.negRieszTrace 1 V ≤ A * weylConst 1 k * M.momentIntegral 1 V

/-- **Cited Input — Peteranderl (2026), Theorem 1(ii)** (`arXiv:2612.37724v1`):
For all sufficiently large `k`, `A_k^{LT} = 1` holds in `M`. -/
def PeteranderlThm1ii (M : OpValuedLTModel) : Prop :=
  ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → AdmissibleLTConst M k 1

/-- **Cited Input — Read and Schulz (2026), eq. (2.1)** (`arXiv:2609.10478v2`):
The 1D operator-valued Lieb–Thirring inequality holds with constant `4 / (3 √3 π)` in `M`. -/
def ReadSchulz21 (M : OpValuedLTModel) : Prop :=
  ∀ V : M.Potential 1,
    M.negRieszTrace 1 V ≤ (4 / (3 * Real.sqrt 3 * Real.pi)) * M.momentIntegral 1 V

/-- **Cited Input — Laptev and Weidl (1999), Theorem 3.1** (`arXiv:math-ph/9903007v2`):
The sharp operator-valued Lieb–Thirring inequality at order `γ = 3/2` holds with constant
`L_{3/2, m}` in `M`. -/
def LaptevWeidlThm31 (M : OpValuedLTModel) : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ V : M.Potential m,
    M.negRieszTrace (3 / 2) V ≤ weylConst (3 / 2) m * M.momentIntegral (3 / 2) V

/-! ## 3. Brascamp–Lieb–Luttinger (1974), Theorem 3.4 -/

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

/-! ## 4. Nemes (2021), Theorem 1.2 and (1.5) -/

/-- **Cited Input — Nemes (2021), Theorem 1.2 and (1.5)** (`arXiv:2010.13069v2`, `α = 0, N = 3`):
Enveloping lower bound for the `j`-th positive zero `b_j = airyZero j` of `x ↦ Ai(-x)`,
with `u_j = (3π/2)(j - 1/4)`. -/
def NemesThm12 : Prop :=
  ∀ j : ℕ,
    let u : ℝ := (3 * Real.pi / 2) * (((j + 1 : ℕ) : ℝ) - 1 / 4)
    u ^ ((2 : ℝ) / 3) * (1 + 5 / (48 * u ^ 2) - 5 / (36 * u ^ 4)) ≤ airyZero (j + 1)

/-! ## 5. Salato (2025), Section 5, (39) (Friedland–Hayman spherical two-phase inequality) -/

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


/-! ## Analytic, Spectral, Geometric, and Probabilistic Input Interfaces -/

/-! ## S1. Dirichlet heat-kernel interfaces (§3 & §6) -/

/-- Bridge covariance matrix `Q_{ij} = min(s_i, s_j) - s_i s_j` for times `s : Fin r → ℝ`. -/
def bridgeCovMatrix {r : ℕ} (s : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => min (s i) (s j) - s i * s j

/-- Sectional Dirichlet heat-trace-to-bridge inequality (§3): fixed-plane sectional heat trace
bounded by the finite-time Gaussian bridge stay-in-`U` integral (used by Theorem 1.1 and
Theorem 7.1). -/
structure SectionalHeatBridgeStandard where
  sectional_heat_le_bridge_prob : ∀ {d p k r : ℕ} (hpk : p + k = d) (_hp : 1 ≤ p) (_hr : 1 ≤ r)
    (O : OrthGroup d) (U : Set (Euc d)) (_hU : IsBoundedPosOpen U) {t : ℝ} (_ht : 0 < t)
    (s : Fin r → ℝ) (_hs : ∀ i, 0 < s i ∧ s i < 1) (_hmono : StrictMono s),
    (4 * Real.pi * t) ^ ((p : ℝ) / 2) *
      (∫ y : Euc k, heatTrace (affineSlice hpk O U y) t) ≤
    ∫ x in U,
      ∫ W : Fin r → Fin p → ℝ,
        (if ∀ j : Fin r,
            x + actOrth O (embedFirst d p (hpk ▸ Nat.le_add_right p k)
              (matVecApply (psdSqrt ((2 * t) • bridgeCovMatrix s)) W j)) ∈ U
          then (1 : ℝ) else 0)
      ∂(stdGaussMat r p)

/-- Convex-domain Dirichlet heat-kernel diagonal half-space reflection interface (§6, used only
by Theorem 6.1). -/
structure ConvexHeatKernelStandard where
  kernel : ∀ {p : ℕ}, Set (Euc p) → ℝ → Euc p → Euc p → ℝ
  heatTrace_eq_integral_diag : ∀ {p : ℕ}, 1 ≤ p → ∀ {S : Set (Euc p)}, IsBoundedPosOpen S →
    ∀ {t : ℝ}, 0 < t → heatTrace S t = ∫ x in S, kernel S t x x
  /-- Half-space reflection domination for convex bounded open `G`: at each `x ∈ G`,
  `p_G(t; x, x) ≤ (4πt)^{-p/2} (1 - exp(-dist(x, ∂G)² / t))`. -/
  kernel_diag_le_halfSpace : ∀ {p : ℕ}, 1 ≤ p → ∀ {G : Set (Euc p)},
    IsBoundedPosOpen G → Convex ℝ G → ∀ {t : ℝ}, 0 < t → ∀ x ∈ G,
      kernel G t x x ≤
        (4 * Real.pi * t) ^ (-((p : ℝ) / 2)) *
          (1 - Real.exp (-(Metric.infDist x (frontier G) ^ 2) / t))
  kernel_diag_integrable : ∀ {p : ℕ}, 1 ≤ p → ∀ {G : Set (Euc p)},
    IsBoundedPosOpen G → ∀ {t : ℝ}, 0 < t → IntegrableOn (fun x => kernel G t x x) G volume

/-! ## S2. Standard Brownian bridge & Dirichlet Feynman–Kac for `-½ d²/dx² + a x` (§§4–5) -/

/-- Probabilistic background for Sections 4–5: continuous Brownian bridge `(B_s)`, Cameron–Martin
tilting, Dirichlet Feynman–Kac for `-½ d²/dx² + a x`, and fixed-grid polar-coordinate weak
convergence on `B_R`. (Layer-cake, dyadic grid approximation, and radius monotonicity of
`gaussOverlapProb` are proved in `PolyaHighDim.Proofs.BridgeLimitAndRanks`.) -/
structure BrownianBridgeAiryStandard where
  Ω : Type
  instMeas : MeasurableSpace Ω
  P : @Measure Ω instMeas
  isProb : @IsProbabilityMeasure Ω instMeas P
  B : Ω → ℝ → ℝ
  B_continuous : ∀ w : Ω, ContinuousOn (B w) (Set.Icc 0 1)
  B_zero : ∀ w : Ω, B w 0 = 0
  B_measurable : ∀ s : ℝ, @Measurable Ω ℝ instMeas _ (fun w => B w s)
  bridgeMax : Ω → ℝ
  bridgeInt : Ω → ℝ
  bridgeMax_eq : ∀ w : Ω, bridgeMax w = sSup ((B w) '' Set.Icc 0 1)
  bridgeInt_eq : ∀ w : Ω, bridgeInt w = ∫ s in Set.Icc (0 : ℝ) 1, B w s
  bridgeMax_measurable : @Measurable Ω ℝ instMeas _ bridgeMax
  bridgeInt_measurable : @Measurable Ω ℝ instMeas _ bridgeInt
  /-- Tilted bridge functional `H(a) = E[exp(-max_{0 ≤ s ≤ 1} (a B_s + (a²/2) s(1-s)))]`. -/
  H_full : ℝ → ℝ
  H_full_eq : ∀ a : ℝ,
    H_full a =
      ∫ w, Real.exp (-(sSup ((fun s => a * B w s + a ^ 2 / 2 * s * (1 - s)) '' Set.Icc 0 1))) ∂P
  /-- Cameron–Martin / Girsanov tilting for the Brownian bridge by `exp(a Y - a²/24)`. -/
  bridge_tilt_eq : ∀ a : ℝ, 0 < a →
    H_full a = Real.exp (-(a ^ 2) / 24) * ∫ w, Real.exp (a * bridgeInt w - a * bridgeMax w) ∂P
  /-- Dirichlet Feynman–Kac formula for `-½ d²/dx² + a x` on `(0, ∞)` with Airy eigenvalues
  `(a²/2)^{1/3} b_j`. -/
  airy_feynman_kac : ∀ a : ℝ, 0 < a →
    (∫ x in Set.Ioi (0 : ℝ),
      ∫ w, (if bridgeMax w < x then Real.exp (-a * (x - bridgeInt w)) else 0) ∂P)
    = Real.sqrt (2 * Real.pi) *
        ∑' j : ℕ, Real.exp (-((a ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero (j + 1)))
  /-- Fixed-grid polar-coordinate weak convergence on the ball `B_R` (Section 4):
  for a fixed finite grid `s : Fin r → (0, 1)` and `p(d)/d → 1` (`1 ≤ p(d) ≤ d` for `d ≥ 1`),
  at `R √E = d^{3/2} / a` and `t = (1 - d^{-1/4}) d / (2 E)`, `J_{p(d), 2 t Q}(B_R)` converges
  to `E[exp(-bridgeGridMax a s (B w))]`. -/
  fixed_grid_ball_tendsto : ∀ (a : ℝ), 0 < a → ∀ {r : ℕ} (_hr : 1 ≤ r) (s : Fin r → ℝ),
    (∀ i, 0 < s i ∧ s i < 1) → StrictMono s →
    ∀ (pSeq : ℕ → ℕ) (hp : ∀ d, 1 ≤ d → 1 ≤ pSeq d ∧ pSeq d ≤ d),
      Tendsto (fun d : ℕ => (pSeq d : ℝ) / (d : ℝ)) atTop (nhds 1) →
      ∀ ε : ℝ, 0 < ε →
        ∃ d0 : ℕ, ∃ hd0 : 1 ≤ d0, ∀ d : ℕ, ∀ hd : d0 ≤ d,
          ∀ (R E : ℝ), 0 < R → 0 < E →
            R * Real.sqrt E = (d : ℝ) ^ ((3 : ℝ) / 2) / a →
            let t := (1 - (d : ℝ) ^ (-(1 : ℝ) / 4)) * ((d : ℝ) / 2) / E
            gaussOverlapProb (pSeq d) (hp d (le_trans hd0 hd)).2 ((2 * t) • bridgeCovMatrix s)
              (Metric.ball 0 R) ≤
              (∫ w, Real.exp (-(bridgeGridMax a s (B w))) ∂P) + ε

/-! ## S3. Convex geometry background (§6) -/

/-- Convex-geometry and 4D Neumann-cube covering inputs used in Section 6 (Theorem 6.1). -/
structure ConvexGeometryStandard where
  /-- Euclidean isoperimetric inequality for bounded open convex sets: `S(U) / |U| ≥ d / R_U`. -/
  isoperimetric : ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)},
    IsBoundedPosOpen U → Convex ℝ U →
      (d : ℝ) / volRadius U ≤ surfaceArea U / vol U
  /-- Inner parallel volume root concavity + Steiner derivative `-S / (d V)` for bounded open
  convex sets. -/
  inner_parallel_root_tangent : ∀ {d : ℕ}, 2 ≤ d → ∀ {U : Set (Euc d)},
    IsBoundedPosOpen U → Convex ℝ U → ∀ {h : ℝ}, 0 ≤ h →
      (vol {x ∈ U | h < Metric.infDist x (frontier U)}) ^ ((1 : ℝ) / d) ≤
        (vol U) ^ ((1 : ℝ) / d) * max (1 - h * (surfaceArea U / vol U) / (d : ℝ)) 0
  /-- Projected boundary area `projArea U e = ∫_{∂U} |ν · e| dS` and its rotation average. -/
  projArea : ∀ {d : ℕ}, Set (Euc d) → Euc d → ℝ
  projArea_nonneg : ∀ {d : ℕ} (U : Set (Euc d)) (e : Euc d), 0 ≤ projArea U e
  projArea_continuous : ∀ {d : ℕ} {U : Set (Euc d)},
    IsBoundedPosOpen U → Convex ℝ U → Continuous (projArea U)
  projArea_rot_avg_le : ∀ {d : ℕ}, 1 ≤ d → ∀ {U : Set (Euc d)},
    IsBoundedPosOpen U → Convex ℝ U →
    ∀ (i : Fin d),
      (∫ O : OrthGroup d, (projArea U (actOrth O (EuclideanSpace.single i 1))) ^ 2 ∂(haarProbOd d))
        ≤ (surfaceArea U) ^ 2 / (d : ℝ)
  /-- Outer tangent bound for adding `L Q` along an orthonormal 4-frame `O`. -/
  outer_cube_root_tangent : ∀ {d : ℕ} (hd : 5 ≤ d), ∀ {U : Set (Euc d)},
    IsBoundedPosOpen U → Convex ℝ U → ∀ (O : OrthGroup d) {L : ℝ}, 0 ≤ L →
      let M := ∑ i : Fin 4, projArea U (actOrth O (EuclideanSpace.single ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt i.2) hd⟩ 1))
      let Q := {v : Euc d | (∀ i : Fin 4, |v ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt i.2) hd⟩| ≤ L) ∧
                            (∀ i : Fin d, 4 ≤ i.1 → v i = 0)}
      (vol (closure U + (actOrth O '' Q))) ^ ((1 : ℝ) / d) ≤
        (vol U) ^ ((1 : ℝ) / d) * (1 + L * M / ((d : ℝ) * vol U))
  /-- Inner depth tangent bound for `K_h = {x : x + h (B ∩ P) ⊂ closure U + L Q}`. -/
  inner_depth_root_tangent : ∀ {d : ℕ} (hd : 5 ≤ d), ∀ {U : Set (Euc d)},
    IsBoundedPosOpen U → Convex ℝ U → ∀ (O : OrthGroup d) {L h : ℝ}, 0 ≤ L → 0 ≤ h →
      let M := ∑ i : Fin 4, projArea U (actOrth O (EuclideanSpace.single ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt i.2) hd⟩ 1))
      let Q := {v : Euc d | (∀ i : Fin 4, |v ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt i.2) hd⟩| ≤ L) ∧
                            (∀ i : Fin d, 4 ≤ i.1 → v i = 0)}
      let Pball := {v : Euc d | (∀ i : Fin 4, v ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt i.2) hd⟩ = 0) ∧ ‖v‖ ≤ h}
      let Kh := {x : Euc d | ∀ v ∈ Pball, x + actOrth O v ∈ closure U + (actOrth O '' Q)}
      (vol Kh) ^ ((1 : ℝ) / d) ≤
        (vol U) ^ ((1 : ℝ) / d) *
          max (1 + ((L + h) * M - h * surfaceArea U) / ((d : ℝ) * vol U)) 0
  /-- Neumann-cube × Dirichlet-base product covering and orthant lattice count (eq. (6.4)). -/
  neumann_cube_dirichlet_base : ∀ {d : ℕ} (hd : 5 ≤ d), ∀ {U : Set (Euc d)},
    IsBoundedPosOpen U → Convex ℝ U → ∀ (O : OrthGroup d) {L h : ℝ}, 0 < L → 0 ≤ h →
      let Q := {v : Euc d | (∀ i : Fin 4, |v ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt i.2) hd⟩| ≤ L) ∧
                            (∀ i : Fin d, 4 ≤ i.1 → v i = 0)}
      let Pball := {v : Euc d | (∀ i : Fin 4, v ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt i.2) hd⟩ = 0) ∧ ‖v‖ ≤ h}
      let W := closure U + (actOrth O '' Q)
      let Kh := {x : Euc d | ∀ v ∈ Pball, x + actOrth O v ∈ W}
      ∃ (n : ℕ) (G : Fin n → Set (Euc (d - 4))),
        (∀ j, IsBoundedPosOpen (G j) ∧ Convex ℝ (G j)) ∧
        (∑ j : Fin n, L ^ 4 * vol (G j)) ≤ vol W ∧
        (∑ j : Fin n, L ^ 4 * vol {x ∈ G j | h ≤ Metric.infDist x (frontier (G j))}) ≤ vol Kh ∧
        (dirichletCount U 1 : ℝ) ≤
          ∑ j : Fin n,
            ((dirichletCount (G j) 1 : ℝ) +
             4 * L * weylConst 0 1 * rieszMean (1 / 2) (G j) 1 +
             6 * L ^ 2 * weylConst 0 2 * rieszMean 1 (G j) 1 +
             4 * L ^ 3 * weylConst 0 3 * rieszMean (3 / 2) (G j) 1 +
             L ^ 4 * weylConst 0 4 * rieszMean 2 (G j) 1)

/-! ## S4. Parallel-section fiber assembly interface (§7) -/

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

/-! ## S5. Smooth Gaussian Sobolev & spectral transport background (§§9–11) -/

/-- Standard Gaussian density `(2π)^{-n/2} exp(-|x|²/2)` on `ℝ^n`. -/
def gaussDensity {n : ℕ} (x : Euc n) : ℝ :=
  (2 * Real.pi) ^ (-((n : ℝ) / 2)) * Real.exp (-(‖x‖ ^ 2) / 2)

/-- Gaussian `L²` norm squared `∫ g² dγ_n`. -/
def gaussMass {n : ℕ} (g : Euc n → ℝ) : ℝ :=
  ∫ x : Euc n, (g x) ^ 2 * gaussDensity x

/-- Gaussian gradient Dirichlet energy `∫ |∇g|² dγ_n`. -/
def gaussEnergy {n : ℕ} (g : Euc n → ℝ) : ℝ :=
  ∫ x : Euc n, gradSq g x * gaussDensity x

/-- Gaussian Rayleigh quotient `R(g) = ∫ |∇g|² dγ_n / ∫ g² dγ_n`. -/
def gaussRayleigh {n : ℕ} (g : Euc n → ℝ) : ℝ :=
  gaussEnergy g / gaussMass g

/-- Smooth compactly supported nonnegative Gaussian test function predicate (excluding
discontinuous indicator functions whose classical gradient vanishes a.e.). -/
def IsSmoothGaussTest {n : ℕ} (g : Euc n → ℝ) : Prop :=
  ContDiff ℝ (∞ : WithTop ℕ∞) g ∧ HasCompactSupport g ∧ ∀ x, 0 ≤ g x

/-- Background Sobolev, spherical-limit, Poincaré, and spectral-transport inputs for Sections 9–11.
Every function input carries `IsSmoothGaussTest` so classical gradients coincide with Sobolev
gradients and every field is consistent and non-vacuous. -/
structure TwoPhaseSobolevStandard where
  /-- Polar-coordinate sphere-to-Gaussian scaling limit on concrete `sphereAvg`. -/
  sphere_to_gauss_limit : ∀ {n : ℕ}, 1 ≤ n → ∀ (g : Euc n → ℝ),
    IsSmoothGaussTest g →
    let f : ∀ N, Euc N → ℝ := fun N w =>
      g (WithLp.toLp 2 (fun i : Fin n =>
        Real.sqrt (N : ℝ) * (if h : i.1 < N then w ⟨i.1, h⟩ else 0)))
    Tendsto (fun N : ℕ =>
      if hN : 1 ≤ N then sphereAvg hN (fun w => (f N w) ^ 2) else 0)
      atTop (nhds (gaussMass g)) ∧
    Tendsto (fun N : ℕ =>
      if hN : 1 ≤ N then sphereAvg hN (sphereGradSq (f N)) / (N : ℝ) else 0)
      atTop (nhds (gaussEnergy g))
  /-- 3D radial lifting identity for smooth compactly supported `g_1, g_2` supported in `x_1 < 0`
  (vanishing on `x_1 ≥ 0`): gives smooth compactly supported `G_1, G_2` on `ℝ^{n+2}` with
  `gaussMass G_i = 2 gaussMass g_i` and `gaussEnergy G_i = 2 (gaussEnergy g_i - gaussMass g_i)`. -/
  radial_lift_gauss : ∀ {n : ℕ} (hn : 1 ≤ n), ∀ (g1 g2 : Euc n → ℝ),
    IsSmoothGaussTest g1 → IsSmoothGaussTest g2 →
    (∀ x, g1 x * g2 x = 0) →
    (∀ x : Euc n, 0 ≤ x ⟨0, hn⟩ → g1 x = 0 ∧ g2 x = 0) →
    0 < gaussMass g1 → 0 < gaussMass g2 →
    ∃ (G1 G2 : Euc (n + 2) → ℝ),
      IsSmoothGaussTest G1 ∧ IsSmoothGaussTest G2 ∧
      (∀ z, G1 z * G2 z = 0) ∧
      gaussMass G1 = 2 * gaussMass g1 ∧
      gaussMass G2 = 2 * gaussMass g2 ∧
      gaussEnergy G1 = 2 * (gaussEnergy g1 - gaussMass g1) ∧
      gaussEnergy G2 = 2 * (gaussEnergy g2 - gaussMass g2)
  /-- Gaussian conjugation + ball-cover Poincaré + linear cutoff + translation by `-√a`
  (Lemma 9.1 Sobolev step, strictly on smooth compactly supported tests). -/
  conjugate_cutoff_poincare : ∀ (d : ℕ) (hd : 2 ≤ d),
    ∃ C_d : ℝ, 0 < C_d ∧
    ∀ {a : ℝ}, 0 < a → a ≤ 1 →
      ∀ (g1 g2 : Euc d → ℝ),
        IsSmoothGaussTest g1 → IsSmoothGaussTest g2 →
        (∀ x, g1 x * g2 x = 0) →
        0 < gaussMass g1 → 0 < gaussMass g2 →
        (∀ p : Euc d, 0 < p ⟨0, Nat.le_of_succ_le hd⟩ →
          vol ({x | g1 x > 0 ∨ g2 x > 0} ∩ Metric.ball p a) ≤
            (1 / 2) * vol (Metric.ball p a)) →
        ∃ (h1 h2 : Euc d → ℝ),
          IsSmoothGaussTest h1 ∧ IsSmoothGaussTest h2 ∧
          (∀ x, h1 x * h2 x = 0) ∧
          (∀ x : Euc d, 0 ≤ x ⟨0, Nat.le_of_succ_le hd⟩ → h1 x = 0 ∧ h2 x = 0) ∧
          0 < gaussMass h1 ∧ 0 < gaussMass h2 ∧
          gaussRayleigh h1 + gaussRayleigh h2 ≤ gaussRayleigh g1 + gaussRayleigh g2 + C_d * Real.sqrt a
  /-- Highest dense ball center `p` via ball Poincaré + boundedness (§11 step 1). -/
  highest_dense_ball : ∀ (d : ℕ) (hd : 2 ≤ d),
    ∀ (δ : ℝ), 0 < δ → δ < (1 / 2) * unitBallVol d →
    ∃ h0 : ℝ, 0 < h0 ∧
      ∀ (U : Set (Euc d)), IsBoundedPosOpen U → 1 ≤ dirichletCount U 1 →
        ∀ {h : ℝ}, 0 < h → h ≤ h0 →
          ∃ p : Euc d,
            δ * h ^ d ≤ vol (U ∩ Metric.ball p h) ∧
            ∀ q : Euc d, p ⟨0, Nat.le_of_succ_le hd⟩ < q ⟨0, Nat.le_of_succ_le hd⟩ →
              vol (U ∩ Metric.ball q h) ≤ δ * h ^ d
  /-- Spectral evolution `u_s = e^{sH} u` + cutoff + radial deformation transport (§§9.2–11),
  consuming Lemma 9.1 strictly on `IsSmoothGaussTest` pairs. -/
  spectral_evolution_and_radial_transport : ∀ (d : ℕ) (hd : 2 ≤ d),
    ∃ (δ_max C_ev C_cut c_rad C_vol : ℝ),
      0 < δ_max ∧ δ_max < (1 / 2) * unitBallVol d ∧
      0 < C_ev ∧ 0 < C_cut ∧ 0 < c_rad ∧ 0 < C_vol ∧
      ∀ (U : Set (Euc d)), IsBoundedPosOpen U → 2 ≤ dirichletCount U 1 →
        ∀ (p : Euc d) {h : ℝ}, 0 < h → h ≤ 1 / 4 →
          δ_max * h ^ d ≤ vol (U ∩ Metric.ball p h) →
          (∀ q : Euc d, p ⟨0, Nat.le_of_succ_le hd⟩ < q ⟨0, Nat.le_of_succ_le hd⟩ →
            vol (U ∩ Metric.ball q h) ≤ δ_max * h ^ d) →
          ∀ (C_a : ℝ), 0 < C_a →
            (∀ {a : ℝ}, 0 < a → a ≤ 1 →
              ∀ (g1 g2 : Euc d → ℝ),
                IsSmoothGaussTest g1 → IsSmoothGaussTest g2 →
                (∀ x, g1 x * g2 x = 0) →
                0 < gaussMass g1 → 0 < gaussMass g2 →
                (∀ q : Euc d, 0 < q ⟨0, Nat.le_of_succ_le hd⟩ →
                  vol ({x | g1 x > 0 ∨ g2 x > 0} ∩ Metric.ball q a) ≤
                    (1 / 2) * vol (Metric.ball q a)) →
                4 - C_a * Real.sqrt a ≤ gaussRayleigh g1 + gaussRayleigh g2) →
            let θ := C_cut * Real.exp (C_ev * C_a) * h ^ (d + 2)
            θ ≤ 1 / 8 →
            ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 20 → 4 * θ ≤ c_rad * ε →
              ∃ G_tilde : Set (Euc d),
                IsBoundedPosOpen G_tilde ∧
                dirichletCount U 1 - 1 ≤ dirichletCount G_tilde 1 ∧
                vol G_tilde ≤
                  vol (U \ Metric.closedBall p h) + C_vol * ε * (vol U) ^ (1 - 1 / (d : ℝ))


/-! ## 5. Concrete non-vacuity and sanity witnesses -/

/-- `haarProbOd d` is a probability measure on `O(d)`. -/
theorem haarProbOd_isProb (d : ℕ) : IsProbabilityMeasure (haarProbOd d) := by
  constructor
  unfold haarProbOd
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hpos : Measure.haar (G := OrthGroup d) Set.univ ≠ 0 :=
    IsOpen.measure_ne_zero Measure.haar isOpen_univ ⟨1, Set.mem_univ _⟩
  have hfin : Measure.haar (G := OrthGroup d) Set.univ ≠ ⊤ :=
    ne_of_lt (isCompact_univ.measure_lt_top)
  exact ENNReal.inv_mul_cancel hpos hfin


/-- `ω_d > 0` for every dimension `d ≥ 1`. -/
theorem unitBallVol_pos {d : ℕ} (hd : 1 ≤ d) : 0 < unitBallVol d := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  unfold unitBallVol
  rw [EuclideanSpace.volume_ball]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
  have hpos : 0 < √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
    apply div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d)
    exact Real.Gamma_pos_of_pos (by positivity)
  rw [ENNReal.toReal_ofReal (le_of_lt hpos)]
  exact hpos

/-- `L_{0,d} = (2π)^{-d} ω_d` for every dimension `d ≥ 1`. -/
theorem weylConst_zero_eq {d : ℕ} (hd : 1 ≤ d) :
    weylConst 0 d = (2 * Real.pi) ^ (-(d : ℝ)) * unitBallVol d := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  unfold weylConst unitBallVol
  rw [EuclideanSpace.volume_ball]
  simp only [add_zero, Real.Gamma_one, ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
  have hpos : 0 < √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
    apply div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d)
    exact Real.Gamma_pos_of_pos (by positivity)
  rw [ENNReal.toReal_ofReal (le_of_lt hpos)]
  have hgamma : (1 : ℝ) + (d : ℝ) / 2 = (d : ℝ) / 2 + 1 := add_comm 1 _
  rw [hgamma]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h4pi : (4 * Real.pi) ^ ((d : ℝ) / 2) = (2 * √Real.pi) ^ d := by
    have h4 : (4 * Real.pi : ℝ) = (2 * √Real.pi) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hpi)]; ring
    rw [h4, ← Real.rpow_natCast (2 * √Real.pi) 2, ← Real.rpow_mul (by positivity)]
    have hexp : ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  have h2pi : (2 * Real.pi) ^ (-(d : ℝ)) = ((2 * Real.pi) ^ d)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [h4pi, h2pi, mul_pow, mul_pow]
  have h2d : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d two_ne_zero
  have hsq : (√Real.pi) ^ d ≠ 0 := pow_ne_zero d (ne_of_gt (Real.sqrt_pos.mpr hpi))
  have hpid : Real.pi ^ d = (√Real.pi) ^ d * (√Real.pi) ^ d := by
    rw [← mul_pow, Real.mul_self_sqrt (le_of_lt hpi)]
  have hG : Real.Gamma ((d : ℝ) / 2 + 1) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
  rw [hpid]
  field_simp

/-- Concrete non-vacuity witness: the unit ball `B_1(0)` is bounded, open, convex, of positive
finite volume, and carries a nonzero real smooth compactly supported test function in
`testFunctions (Metric.ball 0 1)`. -/
theorem unitBall_isBoundedPosOpen_and_nontrivial {d : ℕ} (hd : 1 ≤ d) :
    IsBoundedPosOpen (Metric.ball (0 : Euc d) 1) ∧
    IsFiniteVolOpen (Metric.ball (0 : Euc d) 1) ∧
    Convex ℝ (Metric.ball (0 : Euc d) 1) ∧
    ∃ u ∈ testFunctions (Metric.ball (0 : Euc d) 1), u 0 ≠ 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hvol_pos : 0 < volume (Metric.ball (0 : Euc d) 1) := by
    have hu := unitBallVol_pos hd
    unfold unitBallVol at hu
    exact ENNReal.toReal_pos_iff.mp hu |>.1
  have hvol_lt : volume (Metric.ball (0 : Euc d) 1) < ⊤ := measure_ball_lt_top
  refine ⟨⟨Metric.isOpen_ball, Metric.isBounded_ball, hvol_pos⟩,
          ⟨Metric.isOpen_ball, hvol_pos, hvol_lt⟩,
          convex_ball 0 1, ?_⟩
  let b : ContDiffBump (0 : Euc d) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨b, ⟨b.contDiff, b.hasCompactSupport, ?_⟩, ?_⟩
  · rw [b.tsupport_eq]
    intro x hx
    simp only [Metric.mem_closedBall, Metric.mem_ball] at hx ⊢
    change dist x 0 ≤ 1 / 2 at hx
    linarith
  · rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]
    exact one_ne_zero

/-- Concrete non-vacuity witness for `gaussOverlapProb`: for `Q = 0`, `J_{p,0}(B_1) = 1`. -/
theorem psdSqrt_zero (r : ℕ) : psdSqrt (0 : Matrix (Fin r) (Fin r) ℝ) = 0 := by
  unfold psdSqrt
  split_ifs with hQ
  · have heig : ∀ i : Fin r, hQ.isHermitian.eigenvalues i = 0 := by
      intro i
      have hspec := hQ.isHermitian.spectral_theorem
      have h0 : Matrix.diagonal (RCLike.ofReal ∘ hQ.isHermitian.eigenvalues) =
          (0 : Matrix (Fin r) (Fin r) ℝ) := by
        have h1 : ((Unitary.conjStarAlgAut ℝ (Matrix (Fin r) (Fin r) ℝ))
            hQ.isHermitian.eigenvectorUnitary)
            (Matrix.diagonal (RCLike.ofReal ∘ hQ.isHermitian.eigenvalues)) = 0 := hspec.symm
        exact (Unitary.conjStarAlgAut ℝ (Matrix (Fin r) (Fin r) ℝ)
          hQ.isHermitian.eigenvectorUnitary).injective (by simpa using h1)
      have h2 := congr_fun (congr_fun h0 i) i
      simpa [Matrix.diagonal_apply] using h2
    simp [heig]
  · rfl

end PolyaHighDim
