-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Inputs.Published
public import PolyaHighDim.Inputs.Standard
import PolyaHighDim.Proofs.CoreSpectral
import PolyaHighDim.Proofs.VolumeSaving
import PolyaHighDim.Proofs.GaussianRearrangement
import PolyaHighDim.Proofs.BridgeLimitAndRanks
import PolyaHighDim.Proofs.ConvexRange
import PolyaHighDim.Proofs.ParallelSections

/-!
# Formal Statements and Proofs of All Main Theorems (Version 2)

Theorem numbers match version 2 of
*High-Dimensional Drums of Any Shape Obey Pólya's (1954) Conjecture at Every Tone up to a
Superexponential Rank*:

- `theorem_1_1` (Theorem 1.1): strict Dirichlet Pólya bound for `1 ≤ n ≤ (1.825 √d)^d` on every
  finite-volume open set in sufficiently high dimension `d`.
- `theorem_1_1_rs_lw` (Theorem 1.1, §1 variant): constant `1.610` using Read–Schulz (2.1) and
  Laptev–Weidl Theorem 3.1.
- `theorem_1_1_unsliced` (Theorem 1.1, §1 variant): constant `1.423` via the unsliced order-2
  Riesz mean (no operator-valued Lieb–Thirring hypothesis).
- `theorem_3_1` (Theorem 3.1): finite-sample Gaussian overlap comparison
  `J_{p,Q}(U) ≤ J_{p,Q}(B_R)` holds for all finite-volume open `U` iff `rank Q ≤ d` (for
  `1 ≤ p < d`), and always for `p = d`.
- `theorem_6_1` (Theorem 6.1): `(c d)^d` initial rank range and surface-area count criterion for
  bounded open convex sets in sufficiently high dimension `d`.
- `theorem_7_1` (Theorem 7.1): `(c √(d m))^d` initial rank range for bounded open sets with a.e.
  parallel `m`-section convex or empty (`1 ≤ m < d`).
- `theorem_8_1` (Theorem 8.1): in every dimension `d ≥ 2` and every `j ≥ 1`,
  `c_d j^{-(d-1)/2} ≤ m_{j+1} - m_j ≤ m_1`, `Λ_{j+1}/Λ_j ≥ 1 + c'_d j^{-(d+1)/2}`, and the same
  ratio bound for any volume-1 minimizer of `λ_j`.
- `theorem_8_2` (Theorem 8.2): volume-saving cutoff theorem in every dimension `d ≥ 2`, saving at
  least `b_d (1 + V)^{-(d-1)/2}` in volume while retaining at least `N_U(1) - 1` eigenvalues at
  most `1`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Matrix

noncomputable section

namespace PolyaHighDim

/-- **Theorem 1.1 (main `1.825` bound):**
Assuming an operator-valued Lieb–Thirring model `M : OpValuedLTModel` satisfying Peteranderl
Theorem 1(ii) (`PeteranderlThm1ii M`), together with Berezin–Li–Yau (`BerezinLiYau`),
Harrell–Hermi Theorem 2.1 (`HarrellHermiThm21`), Brascamp–Lieb–Luttinger Theorem 3.4
(`BrascampLiebLuttingerThm34`), Nemes Theorem 1.2 (`NemesThm12`), the sectional heat-trace
bridge comparison (`SectionalHeatBridgeStandard`), and the Brownian-bridge / Airy Feynman–Kac /
fixed-grid ball limit interface (`BrownianBridgeAiryStandard`), there exists `d0 ≥ 2` such that
for every `d ≥ d0`, every open set `U ⊂ ℝ^d` of positive finite volume (`IsFiniteVolOpen U`),
and every integer `1 ≤ n ≤ (1.825 √d)^d`,
`4π² (n / (ω_d |U|))^{2/d} < λ_n(U)`. -/
theorem theorem_1_1
    (M : OpValuedLTModel)
    (hPet : PeteranderlThm1ii M)
    (hBLY : BerezinLiYau)
    (hHH : HarrellHermiThm21)
    (hBLL : BrascampLiebLuttingerThm34)
    (hNemes : NemesThm12)
    (hHeat : SectionalHeatBridgeStandard)
    (hBB : BrownianBridgeAiryStandard) :
    ∃ d0 : ℕ, 2 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ (U : Set (Euc d)), IsFiniteVolOpen U →
        ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (1.825 * Real.sqrt (d : ℝ)) ^ d →
          polyaWeylEnergy d (vol U) n < dirichletEig U n :=
  theorem_1_1_proof M hPet hBLY hHH hBLL hNemes hHeat hBB

/-- **Theorem 1.1 (`1.610` variant, §1):**
Assuming an operator-valued Lieb–Thirring model `M : OpValuedLTModel` satisfying Read–Schulz
(2.1) (`ReadSchulz21 M`) and Laptev–Weidl Theorem 3.1 (`LaptevWeidlThm31 M`), together with
`BerezinLiYau`, `HarrellHermiThm21`, `BrascampLiebLuttingerThm34`, `NemesThm12`,
`SectionalHeatBridgeStandard`, and `BrownianBridgeAiryStandard`, there exists `d0 ≥ 2` such that
for every `d ≥ d0`, every open set `U ⊂ ℝ^d` of positive finite volume (`IsFiniteVolOpen U`),
and every integer `1 ≤ n ≤ (1.610 √d)^d`,
`4π² (n / (ω_d |U|))^{2/d} < λ_n(U)`. -/
theorem theorem_1_1_rs_lw
    (M : OpValuedLTModel)
    (hRS : ReadSchulz21 M)
    (hLW : LaptevWeidlThm31 M)
    (hBLY : BerezinLiYau)
    (hHH : HarrellHermiThm21)
    (hBLL : BrascampLiebLuttingerThm34)
    (hNemes : NemesThm12)
    (hHeat : SectionalHeatBridgeStandard)
    (hBB : BrownianBridgeAiryStandard) :
    ∃ d0 : ℕ, 2 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ (U : Set (Euc d)), IsFiniteVolOpen U →
        ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (1.610 * Real.sqrt (d : ℝ)) ^ d →
          polyaWeylEnergy d (vol U) n < dirichletEig U n :=
  theorem_1_1_rs_lw_proof M hRS hLW hBLY hHH hBLL hNemes hHeat hBB

/-- **Theorem 1.1 (`1.423` unsliced variant, §1):**
Assuming `BerezinLiYau`, `HarrellHermiThm21`, `BrascampLiebLuttingerThm34`, `NemesThm12`,
`SectionalHeatBridgeStandard`, and `BrownianBridgeAiryStandard` (with no operator-valued
Lieb–Thirring hypothesis), there exists `d0 ≥ 2` such that for every `d ≥ d0`, every open set
`U ⊂ ℝ^d` of positive finite volume (`IsFiniteVolOpen U`), and every integer
`1 ≤ n ≤ (1.423 √d)^d`, `4π² (n / (ω_d |U|))^{2/d} < λ_n(U)`. -/
theorem theorem_1_1_unsliced
    (hBLY : BerezinLiYau)
    (hHH : HarrellHermiThm21)
    (hBLL : BrascampLiebLuttingerThm34)
    (hNemes : NemesThm12)
    (hHeat : SectionalHeatBridgeStandard)
    (hBB : BrownianBridgeAiryStandard) :
    ∃ d0 : ℕ, 2 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ (U : Set (Euc d)), IsFiniteVolOpen U →
        ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (1.423 * Real.sqrt (d : ℝ)) ^ d →
          polyaWeylEnergy d (vol U) n < dirichletEig U n :=
  theorem_1_1_unsliced_proof hBLY hHH hBLL hNemes hHeat hBB

/-- **Theorem 3.1:**
Assuming only Brascamp–Lieb–Luttinger Theorem 3.4 (`BrascampLiebLuttingerThm34`), for all
`d ≥ 1`, `r ≥ 1`, and real symmetric positive semidefinite `r × r` matrices `Q` (`Q.PosSemidef`):
(a) for every `1 ≤ p < d`, the Gaussian overlap inequality `J_{p,Q}(U) ≤ J_{p,Q}(B_R)` holds
    for every open set `U ⊂ ℝ^d` of positive finite volume (`IsFiniteVolOpen U`) if and only if
    `Q.rank ≤ d`;
(b) for `p = d`, `J_{d,Q}(U) ≤ J_{d,Q}(B_R)` holds for every `IsFiniteVolOpen U`. -/
theorem theorem_3_1
    (hBLL : BrascampLiebLuttingerThm34)
    {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (Q : Matrix (Fin r) (Fin r) ℝ) (hQ : Q.PosSemidef) :
    (∀ (p : ℕ) (hp1 : 1 ≤ p) (hpd : p < d),
      (∀ (U : Set (Euc d)), IsFiniteVolOpen U →
        gaussOverlapProb p (le_of_lt hpd) Q U ≤
          gaussOverlapProb p (le_of_lt hpd) Q (equalVolBall U)) ↔
      Q.rank ≤ d) ∧
    (∀ (U : Set (Euc d)), IsFiniteVolOpen U →
      gaussOverlapProb d le_rfl Q U ≤ gaussOverlapProb d le_rfl Q (equalVolBall U)) :=
  theorem_3_1_proof hBLL hd hr Q hQ

/-- **Theorem 6.1:**
Assuming `BerezinLiYau`, `HarrellHermiThm21`, the convex heat-kernel diagonal half-space
reflection interface (`ConvexHeatKernelStandard`), and the convex-geometry / 4D Neumann-cube
covering interface (`ConvexGeometryStandard`), there exist constants `C > 0`, `c > 0`, and
`d0 ≥ 5` such that for all `d ≥ d0` and every bounded open convex set `U ⊂ ℝ^d` of positive
volume (`IsBoundedPosOpen U`, `Convex ℝ U`):
(a) for every `E > 0`, `C / d ≤ surfaceArea U / (vol U * √E)` implies
    `N_U(E) < L_{0,d} |U| E^{d/2}`;
(b) for every integer `1 ≤ n ≤ (c d)^d`, `4π² (n / (ω_d |U|))^{2/d} < λ_n(U)`. -/
theorem theorem_6_1
    (hBLY : BerezinLiYau)
    (hHH : HarrellHermiThm21)
    (hHeat : ConvexHeatKernelStandard)
    (hConv : ConvexGeometryStandard) :
    ∃ (C c : ℝ) (d0 : ℕ), 0 < C ∧ 0 < c ∧ 5 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ (U : Set (Euc d)), IsBoundedPosOpen U → Convex ℝ U →
        (∀ E : ℝ, 0 < E →
          C / (d : ℝ) ≤ surfaceArea U / (vol U * Real.sqrt E) →
          (dirichletCount U E : ℝ) < weylConst 0 d * vol U * E ^ ((d : ℝ) / 2)) ∧
        (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (c * (d : ℝ)) ^ d →
          polyaWeylEnergy d (vol U) n < dirichletEig U n) :=
  theorem_6_1_proof hBLY hHH hHeat hConv

/-- **Theorem 7.1:**
Assuming `BerezinLiYau`, `HarrellHermiThm21`, `BrascampLiebLuttingerThm34`, `NemesThm12`,
`SectionalHeatBridgeStandard`, `BrownianBridgeAiryStandard`, and the Section 7 parallel-section
fiber assembly interface (`ParallelSectionStandard`), there exist constants `c > 0` and `d0 ≥ 5`
such that for all `d ≥ d0`, every `1 ≤ m < d`, every bounded open set `U ⊂ ℝ^d` of positive
volume (`IsBoundedPosOpen U`) whose parallel `m`-sections `sectionAt m _ U y` are convex (or
empty) for almost every `y ∈ ℝ^{d-m}`, and every integer `1 ≤ n ≤ (c √(d m))^d`,
`4π² (n / (ω_d |U|))^{2/d} < λ_n(U)`. -/
theorem theorem_7_1
    (hBLY : BerezinLiYau)
    (hHH : HarrellHermiThm21)
    (hBLL : BrascampLiebLuttingerThm34)
    (hNemes : NemesThm12)
    (hHeat : SectionalHeatBridgeStandard)
    (hBB : BrownianBridgeAiryStandard)
    (hPar : ParallelSectionStandard) :
    ∃ (c : ℝ) (d0 : ℕ), 0 < c ∧ 5 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmd : m < d),
        ∀ (U : Set (Euc d)), IsBoundedPosOpen U →
          (∀ᵐ y : Euc (d - m), Convex ℝ (sectionAt m (le_of_lt hmd) U y)) →
          ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (c * Real.sqrt ((d : ℝ) * (m : ℝ))) ^ d →
            polyaWeylEnergy d (vol U) n < dirichletEig U n :=
  theorem_7_1_proof hBLY hHH hBLL hNemes hHeat hBB hPar

/-- **Theorem 8.1:**
Assuming `BerezinLiYau`, Salato Section 5 (39) (`SalatoSphericalTwoPhase`), and the two-phase
Gaussian Sobolev / spectral-transport interface (`TwoPhaseSobolevStandard`), for each dimension
`d ≥ 2` there exist constants `c_d > 0` and `c'_d > 0` such that for every `j ≥ 1`:
(a) `c_d j^{-(d-1)/2} ≤ m_{j+1} - m_j ≤ m_1`;
(b) `1 + c'_d j^{-(d+1)/2} ≤ Λ_{j+1} / Λ_j`;
(c) for any open set `U ⊂ ℝ^d` of volume `1` (`IsFiniteVolOpen U`, `vol U = 1`) attaining
    `λ_j(U) = Λ_j`, `1 + c'_d j^{-(d+1)/2} ≤ λ_{j+1}(U) / λ_j(U)`.
No existence or regularity of optimal sets is assumed. -/
theorem theorem_8_1
    (hBLY : BerezinLiYau)
    (hSob : TwoPhaseSobolevStandard)
    (hSal : SalatoSphericalTwoPhase)
    (d : ℕ) (hd : 2 ≤ d) :
    ∃ (c_d c'_d : ℝ), 0 < c_d ∧ 0 < c'_d ∧ ∀ j : ℕ, 1 ≤ j →
      (c_d * (j : ℝ) ^ (-(((d : ℝ) - 1) / 2)) ≤ optVolInf d (j + 1) - optVolInf d j ∧
        optVolInf d (j + 1) - optVolInf d j ≤ optVolInf d 1) ∧
      1 + c'_d * (j : ℝ) ^ (-(((d : ℝ) + 1) / 2)) ≤ optEigInf d (j + 1) / optEigInf d j ∧
      (∀ (U : Set (Euc d)), IsFiniteVolOpen U → vol U = 1 →
        dirichletEig U j = optEigInf d j →
        1 + c'_d * (j : ℝ) ^ (-(((d : ℝ) + 1) / 2)) ≤
          dirichletEig U (j + 1) / dirichletEig U j) := by
  obtain ⟨b_d, hb, hCut⟩ := theorem_8_2_proof hSob hSal d hd
  exact theorem_8_1_of_cut hBLY hd hb hCut

/-- **Theorem 8.2:**
Assuming Salato Section 5 (39) (`SalatoSphericalTwoPhase`) and the two-phase Gaussian Sobolev /
spectral-transport interface (`TwoPhaseSobolevStandard`), for every dimension `d ≥ 2` there
exists `b_d > 0` such that for every bounded open set `U ⊂ ℝ^d` (`IsOpen U`,
`Bornology.IsBounded U`) with `N_U(1) ≥ 2`, there exists a bounded open set `G̃ ⊂ ℝ^d`
satisfying `N_{G̃}(1) ≥ N_U(1) - 1` and `|G̃| ≤ |U| - b_d (1 + |U|)^{-(d-1)/2}`. -/
theorem theorem_8_2
    (hSob : TwoPhaseSobolevStandard)
    (hSal : SalatoSphericalTwoPhase)
    (d : ℕ) (hd : 2 ≤ d) :
    ∃ b_d : ℝ, 0 < b_d ∧
      ∀ (U : Set (Euc d)), IsOpen U → Bornology.IsBounded U → 2 ≤ dirichletCount U 1 →
        ∃ G_tilde : Set (Euc d),
          IsOpen G_tilde ∧ Bornology.IsBounded G_tilde ∧
          dirichletCount U 1 - 1 ≤ dirichletCount G_tilde 1 ∧
          vol G_tilde ≤ vol U - b_d * (1 + vol U) ^ (-(((d : ℝ) - 1) / 2)) :=
  theorem_8_2_proof hSob hSal d hd

end PolyaHighDim
