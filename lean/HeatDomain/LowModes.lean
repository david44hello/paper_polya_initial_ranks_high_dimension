-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeatDomain.Operators
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.LinearAlgebra.LinearIndependent.SpanEq
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace HeatDomain.LowModes

section Abstract

variable {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (b : HilbertBasis ℕ ℝ H)
  (eig : ℕ → ℝ)
  (S : Finset ℕ)

/-! ### Low spectral subspace -/

theorem finite_low (htop : Tendsto eig atTop atTop) :
    {k : ℕ | eig k ≤ 1}.Finite := by
  obtain ⟨N, hN⟩ :=
    (htop.eventually_gt_atTop 1).exists_forall_of_atTop
  refine (Set.finite_Iio N).subset fun k (hk : eig k ≤ 1) => ?_
  change k < N
  exact lt_of_not_ge fun h => (hN k h).not_ge hk

def lowModes (htop : Tendsto eig atTop atTop) : Finset ℕ :=
  (finite_low eig htop).toFinset

@[simp]
theorem mem_lowModes (htop : Tendsto eig atTop atTop) {k : ℕ} :
    k ∈ lowModes eig htop ↔ eig k ≤ 1 :=
  Set.Finite.mem_toFinset (finite_low eig htop)

def lowSpan : Submodule ℝ H :=
  Submodule.span ℝ (b '' {k : ℕ | eig k ≤ 1})

def modeSpan : Submodule ℝ H :=
  Submodule.span ℝ (b '' (S : Set ℕ))

theorem modeSpan_lowModes (htop : Tendsto eig atTop atTop) :
    modeSpan b (lowModes eig htop) = lowSpan b eig := by
  simp only [modeSpan, lowModes, Set.Finite.coe_toFinset, lowSpan]

theorem finiteDimensional_lowSpan
    (htop : Tendsto eig atTop atTop) :
    FiniteDimensional ℝ (lowSpan b eig) :=
  FiniteDimensional.span_of_finite ℝ
    ((finite_low eig htop).image b)

theorem finrank_lowSpan :
    Module.finrank ℝ (lowSpan b eig) =
      {k : ℕ | eig k ≤ 1}.ncard :=
  b.orthonormal.linearIndependent.finrank_span_image
    {k : ℕ | eig k ≤ 1}

theorem finrank_modeSpan :
    Module.finrank ℝ (modeSpan b S) = S.card := by
  rw [modeSpan,
    b.orthonormal.linearIndependent.finrank_span_image,
    Set.ncard_coe_finset]

/-! ### Finite spectral multipliers -/

/-- The finite spectral multiplier with coefficients `a`. -/
def diag (a : ℕ → ℝ) (f : H) : H :=
  ∑ k ∈ S, a k • (⟪b k, f⟫_ℝ • b k)

theorem diag_mem (a : ℕ → ℝ) (f : H) :
    diag b S a f ∈ modeSpan b S := by
  unfold diag modeSpan
  refine Submodule.sum_mem _ fun k hk => ?_
  exact Submodule.smul_mem _ _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩))

theorem inner_diag (a : ℕ → ℝ) (f : H)
    {i : ℕ} (hi : i ∈ S) :
    ⟪b i, diag b S a f⟫_ℝ =
      a i * ⟪b i, f⟫_ℝ := by
  simp only [diag, smul_smul]
  exact b.orthonormal.inner_right_sum
    (fun k => a k * ⟪b k, f⟫_ℝ) hi

theorem reconstruct {f : H} (hf : f ∈ modeSpan b S) :
    (∑ k ∈ S, ⟪b k, f⟫_ℝ • b k) = f := by
  have horth :=
    b.orthonormal.comp ((↑) : S → ℕ) Subtype.val_injective
  rw [modeSpan, Set.image_eq_range] at hf
  rw [← Finset.sum_coe_sort S (fun k => ⟪b k, f⟫_ℝ • b k)]
  exact horth.sum_inner_smul_eq_of_mem_span hf

/-! ### Backward evolution -/

def evol (s : ℝ) (f : H) : H :=
  diag b S (fun k => Real.exp (s * eig k)) f

theorem evol_mem (s : ℝ) (f : H) :
    evol b eig S s f ∈ modeSpan b S :=
  diag_mem b S (fun k => Real.exp (s * eig k)) f

theorem inner_evol (s : ℝ) (f : H)
    {k : ℕ} (hk : k ∈ S) :
    ⟪b k, evol b eig S s f⟫_ℝ =
      Real.exp (s * eig k) * ⟪b k, f⟫_ℝ :=
  inner_diag b S (fun j => Real.exp (s * eig j)) f hk

theorem evol_zero {f : H} (hf : f ∈ modeSpan b S) :
    evol b eig S 0 f = f := by
  simpa only [evol, diag, zero_mul, Real.exp_zero, one_smul]
    using reconstruct b S hf

/-- The backward heat equation on the finite spectral subspace. -/
theorem hasDerivAt_evol (s : ℝ) (f : H) :
    HasDerivAt (fun t => evol b eig S t f)
      (diag b S eig (evol b eig S s f)) s := by
  have hd (k : ℕ) (hk : k ∈ S) :
      HasDerivAt
        (fun t : ℝ =>
          Real.exp (t * eig k) • (⟪b k, f⟫_ℝ • b k))
        (eig k • (⟪b k, evol b eig S s f⟫_ℝ • b k)) s := by
    have he : HasDerivAt
        (fun t : ℝ => Real.exp (t * eig k))
        (eig k * Real.exp (s * eig k)) s := by
      simpa only [mul_comm] using
        Real.hasDerivAt_exp_mul (eig k) s
    rw [inner_evol b eig S s f hk]
    simpa only [smul_smul, mul_assoc] using
      he.smul_const (⟪b k, f⟫_ℝ • b k)
  exact HasDerivAt.fun_sum (u := S) hd

theorem deriv_evol (s : ℝ) (f : H) :
    deriv (fun t => evol b eig S t f) s =
      diag b S eig (evol b eig S s f) :=
  (hasDerivAt_evol b eig S s f).deriv

/-! ### Parseval and coefficient comparison -/

theorem norm_sq_eq_sum {g : H} (hg : g ∈ modeSpan b S) :
    ‖g‖ ^ 2 = ∑ k ∈ S, ‖⟪b k, g⟫_ℝ‖ ^ 2 := by
  have h := b.orthonormal.norm_sub_sum_inner_smul_sq S g
  rw [reconstruct b S hg, sub_self, norm_zero,
    zero_pow two_ne_zero] at h
  exact sub_eq_zero.mp h.symm

/-- Coordinatewise domination implies norm domination.
Only the vector on the left must belong to the selected span. -/
theorem norm_le_of_coeff
    {g f : H} {C : ℝ}
    (hg : g ∈ modeSpan b S) (hC : 0 ≤ C)
    (hc : ∀ k ∈ S,
      |⟪b k, g⟫_ℝ| ≤ C * |⟪b k, f⟫_ℝ|) :
    ‖g‖ ≤ C * ‖f‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg hC (norm_nonneg _)),
    norm_sq_eq_sum b S hg, mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (b.orthonormal.sum_inner_products_le (s := S) f)
    (sq_nonneg C))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [← mul_pow, Real.norm_eq_abs, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hc k hk) 2

/-! ### Evolution estimates -/

/-- The growth estimate holds for every initial vector. -/
theorem norm_evol
    (hS : ∀ k ∈ S, eig k ≤ 1)
    {s : ℝ} (hs : 0 ≤ s) (f : H) :
    ‖evol b eig S s f‖ ≤ Real.exp s * ‖f‖ := by
  refine norm_le_of_coeff b S
    (evol_mem b eig S s f) (Real.exp_pos s).le ?_
  intro k hk
  rw [inner_evol b eig S s f hk, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_left (hS k hk) hs).trans_eq
    (mul_one s)

/-- The residual estimate accepts any `Hf` satisfying the
selected spectral coefficient identities. -/
theorem norm_evol_one_sub_of_inner
    (hS : ∀ k ∈ S, eig k ≤ 1)
    {f Hf : H} (hf : f ∈ modeSpan b S)
    (hHf : ∀ k ∈ S,
      ⟪b k, Hf⟫_ℝ = eig k * ⟪b k, f⟫_ℝ) :
    ‖evol b eig S 1 f - Real.exp 1 • f‖ ≤
      Real.exp 1 * ‖f - Hf‖ := by
  have hm :
      evol b eig S 1 f - Real.exp 1 • f ∈ modeSpan b S :=
    (modeSpan b S).sub_mem
      (evol_mem b eig S 1 f)
      ((modeSpan b S).smul_mem _ hf)
  refine norm_le_of_coeff b S hm (Real.exp_pos 1).le ?_
  intro k hk
  rw [inner_sub_right, inner_evol b eig S 1 f hk,
    one_mul, real_inner_smul_right,
    ← sub_mul, abs_mul, abs_sub_comm,
    inner_sub_right, hHf k hk,
    ← one_sub_mul, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (Real.abs_exp_sub_exp_le (le_refl (1 : ℝ)) (hS k hk))
    (abs_nonneg _)

/-- The residual estimate for the finite spectral generator. -/
theorem norm_evol_one_sub
    (hS : ∀ k ∈ S, eig k ≤ 1)
    {f : H} (hf : f ∈ modeSpan b S) :
    ‖evol b eig S 1 f - Real.exp 1 • f‖ ≤
      Real.exp 1 * ‖f - diag b S eig f‖ :=
  norm_evol_one_sub_of_inner b eig S hS hf
    (fun _ hk => inner_diag b S eig f hk)

/-! ### All modes below the cutoff -/

theorem low_estimates
    (htop : Tendsto eig atTop atTop)
    {f : H} (hf : f ∈ lowSpan b eig) :
    let A := lowModes eig htop
    let u := fun s => evol b eig A s f
    u 0 = f ∧
    (∀ s, HasDerivAt u (diag b A eig (u s)) s) ∧
    (∀ s, 0 ≤ s → ‖u s‖ ≤ Real.exp s * ‖f‖) ∧
    ‖u 1 - Real.exp 1 • f‖ ≤
      Real.exp 1 * ‖f - diag b A eig f‖ := by
  intro A u
  have hf' : f ∈ modeSpan b (lowModes eig htop) := by
    rwa [modeSpan_lowModes]
  have hA : ∀ k ∈ A, eig k ≤ 1 :=
    fun _ hk => (mem_lowModes eig htop).mp hk
  exact ⟨evol_zero b eig A hf',
    fun s => hasDerivAt_evol b eig A s f,
    fun _ hs => norm_evol b eig A hA hs f,
    norm_evol_one_sub b eig A hA hf'⟩

end Abstract

variable {d : ℕ} {U : Set (Space d)}

theorem finrank_lowSpan_count (h : RegularData U) :
    Module.finrank ℝ
      (lowSpan (spectralFlow h).basis (eigenvalue U)) =
        HeatDomain.count U 1 := by
  rw [finrank_lowSpan, HeatDomain.count,
    ite_eq_right h.nonempty.ne_empty]

/-- Forward heat cancels the finite backward evolution. -/
theorem heat_evol
    (F : SpectralFlow volume U) (S : Finset ℕ)
    {s : ℝ} (hs : 0 ≤ s)
    {f : L2On volume U} (hf : f ∈ modeSpan F.basis S) :
    F.heat s (evol F.basis (eigenvalue U) S s f) = f := by
  refine Eq.trans ?_ (reconstruct F.basis S hf)
  rw [evol, diag, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, F.heat_modes s hs k,
    smul_comm (⟪F.basis k, f⟫_ℝ)
      (Real.exp (-eigenvalue U k * s)),
    smul_smul, ← Real.exp_add, neg_mul,
    mul_comm (eigenvalue U k) s,
    add_neg_cancel, Real.exp_zero, one_smul]

end HeatDomain.LowModes
