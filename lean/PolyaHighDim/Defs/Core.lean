-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Matrix

/-!
# Core Definitions and External Hypothesis — Theorem 3.1 (Random-Plane Gaussian Rearrangement)

Self-contained definitions and sole external hypothesis (`BrascampLiebLuttingerThm34`) for
Section 3, Theorem 3.1 of version 2 of *High-Dimensional Drums of Any Shape Obey Pólya's (1954)
Conjecture at Every Tone up to a Superexponential Rank*.
Declared in the exact order matching `RegistryChallenge.lean`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Matrix
open Classical

noncomputable section

namespace PolyaHighDim

/-! ## 1. Euclidean space, volume, and equal-volume ball -/

/-- `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Volume `ω_d` of the open unit ball in `ℝ^d`. -/
def unitBallVol (d : ℕ) : ℝ :=
  (volume (Metric.ball (0 : Euc d) 1)).toReal

/-- Real-valued Lebesgue volume `(volume U).toReal` of a set `U ⊂ ℝ^d`. Because `ENNReal.toReal`
maps `⊤` to `0`, this equals the Lebesgue measure `|U|` on finite-measure sets (supplied by
`IsFiniteVolOpen U` in `theorem_3_1`). -/
def vol {d : ℕ} (U : Set (Euc d)) : ℝ :=
  (volume U).toReal

/-- An open set `U ⊂ ℝ^d` of positive finite Lebesgue measure `0 < |U| < ∞`. -/
def IsFiniteVolOpen {d : ℕ} (U : Set (Euc d)) : Prop :=
  IsOpen U ∧ 0 < volume U ∧ volume U < ⊤

/-- Volume radius `R = (|U| / ω_d)^{1/d}` of a set `U ⊂ ℝ^d`. -/
def volRadius {d : ℕ} (U : Set (Euc d)) : ℝ :=
  (vol U / unitBallVol d) ^ (1 / (d : ℝ))

/-- Open Euclidean ball `B_R` centered at `0` of radius `volRadius U`. For finite-volume sets in
positive dimension `d ≥ 1` (both supplied by `theorem_3_1`), this ball satisfies `|B_R| = |U|`. -/
def equalVolBall {d : ℕ} (U : Set (Euc d)) : Set (Euc d) :=
  Metric.ball (0 : Euc d) (volRadius U)

/-! ## 2. Orthogonal group `O(d)`, Haar probability measure, and `J_{p,Q}(U)` -/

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
/-- Finite-sample Gaussian overlap functional `J_{p,Q}(U)` of Section 3. When `1 ≤ d`,
`IsFiniteVolOpen U`, and `Q.PosSemidef` (all supplied by `theorem_3_1`; off PSD matrices
`psdSqrt Q = 0`), this equals the probability that `x + Z_j ∈ U` for all `j : Fin r`, where `x`
is uniform on `U`, `P = O(ℝ^p × {0})` is an independent Haar-random `p`-plane, and conditionally
on `P` the displacements `Z_j` are centered jointly Gaussian in `P` with covariance `Q_{ij} I_p`. -/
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

/-! ## 3. Sole External Published Input -/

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

/-! ## 4. Proof-Only Helpers and Non-Vacuity Witnesses (Not in `RegistryChallenge.lean`) -/

/-- Dilation `r U = {x : r⁻¹ • x ∈ U}` for `r > 0`. -/
def dilateSet {d : ℕ} (r : ℝ) (U : Set (Euc d)) : Set (Euc d) :=
  {x : Euc d | r⁻¹ • x ∈ U}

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

/-- The unit ball in `ℝ^d` (`d ≥ 1`) has strictly positive Lebesgue volume. -/
theorem unitBallVol_pos {d : ℕ} (hd : 1 ≤ d) : 0 < unitBallVol d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  unfold unitBallVol
  rw [EuclideanSpace.volume_ball]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
  have hpos : 0 < √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
    apply div_pos
    · exact pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d
    · exact Real.Gamma_pos_of_pos (by positivity)
  rw [ENNReal.toReal_ofReal (le_of_lt hpos)]
  exact hpos

/-- Concrete non-vacuity witness: for `d ≥ 1`, the open unit ball `B_1(0) ⊂ ℝ^d` is open,
bounded, and satisfies `IsFiniteVolOpen (Metric.ball 0 1)`. -/
theorem unitBall_isBoundedPosOpen_and_nontrivial {d : ℕ} (hd : 1 ≤ d) :
    (IsOpen (Metric.ball (0 : Euc d) 1) ∧ Bornology.IsBounded (Metric.ball (0 : Euc d) 1)) ∧
    IsFiniteVolOpen (Metric.ball (0 : Euc d) 1) ∧ True := by
  have hvol_pos : 0 < volume (Metric.ball (0 : Euc d) 1) := by
    have hu := unitBallVol_pos hd
    unfold unitBallVol at hu
    exact (ENNReal.toReal_pos_iff.mp hu).1
  exact ⟨⟨Metric.isOpen_ball, Metric.isBounded_ball⟩,
         ⟨Metric.isOpen_ball, hvol_pos, measure_ball_lt_top⟩, trivial⟩

/-- Concrete witness for `psdSqrt`: `psdSqrt 0 = 0`. -/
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
