-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Diagonal
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.MeasureTheory.Function.Lp.Order

public section

open Filter MeasureTheory

namespace HeatDomain

/-- An operator diagonal in a Hilbert basis with uniformly bounded
real coefficients has the corresponding operator norm bound. -/
theorem norm_le_of_hilbertBasis_diagonal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : H →L[ℝ] H)
    (b : HilbertBasis ℕ ℝ H)
    (w : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ k, ‖w k‖ ≤ C)
    (hb : ∀ k, J (b k) = w k • b k) :
    ‖J‖ ≤ C := by
  let m : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
    ⟨w, memℓp_infty_iff.mpr ⟨C, by
      rintro _ ⟨k, rfl⟩
      exact hw k⟩⟩
  have hdiag : J = b.diagonal m := by
    refine b.ext_continuousLinearMap fun k ↦ ?_
    rw [b.diagonal_apply_self]
    exact hb k
  rw [hdiag, HilbertBasis.norm_diagonal]
  exact lp.norm_le_of_forall_le hC fun k ↦ hw k

/-- The resolvent below the first eigenvalue preserves
almost-everywhere nonnegativity. The Neumann series converges
in operator norm. -/
theorem exists_positive_resolvent_below
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hJ : ∀ f : Lp ℝ 2 μ,
      0 ≤ᵐ[μ] (f : X → ℝ) →
      0 ≤ᵐ[μ] (J f : X → ℝ))
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ))
    (eig : ℕ → ℝ)
    (hm : Monotone eig)
    (hn : ∀ k, 0 ≤ eig k)
    {a E : ℝ} (ha : 0 < a)
    (hb : ∀ k, J (b k) = (eig k + a)⁻¹ • b k)
    (hE : E < eig 0)
    (hEa : 0 ≤ E + a) :
    ∃ K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
      HasSum (fun n : ℕ ↦ ((E + a) • J) ^ n * J) K ∧
      (∀ f : Lp ℝ 2 μ,
        0 ≤ᵐ[μ] (f : X → ℝ) →
        0 ≤ᵐ[μ] (K f : X → ℝ)) ∧
      ∀ k, K (b k) = (eig k - E)⁻¹ • b k := by
  have hden (k : ℕ) : 0 < eig k + a :=
    add_pos_of_nonneg_of_pos (hn k) ha

  -- The spectral multiplier is bounded by its zeroth entry.
  have hnorm : ‖J‖ ≤ (eig 0 + a)⁻¹ := by
    refine norm_le_of_hilbertBasis_diagonal J b
      (fun k ↦ (eig k + a)⁻¹)
      (inv_nonneg.mpr (hden 0).le) ?_ hb
    intro k
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hden k).le)]
    exact inv_anti₀ (hden 0)
      (add_le_add (hm (Nat.zero_le k)) le_rfl)

  let A := (E + a) • J

  have hA : ‖A‖ < 1 := by
    change ‖(E + a) • J‖ < 1
    rw [norm_smul, Real.norm_of_nonneg hEa]
    refine (mul_le_mul_of_nonneg_left hnorm hEa).trans_lt ?_
    rw [← div_eq_mul_inv, div_lt_one (hden 0)]
    exact add_lt_add_of_lt_of_le hE le_rfl

  -- The Neumann series in the Banach algebra of operators.
  let K := Ring.inverse (1 - A) * J

  have hsum : HasSum (fun n : ℕ ↦ A ^ n * J) K :=
    (hasSum_geom_series_inverse A hA).mul_right J

  refine ⟨K, hsum, ?_, ?_⟩

  · -- Positivity in the ordered L² space.
    intro f hf

    have hJord (g : Lp ℝ 2 μ) (hg : 0 ≤ g) : 0 ≤ J g :=
      (Lp.coeFn_nonneg (J g)).mp
        (hJ g ((Lp.coeFn_nonneg g).mpr hg))

    have hp (n : ℕ) : 0 ≤ (A ^ n * J) f := by
      rw [mul_apply_eq_comp]
      induction n with
      | zero =>
        rw [pow_zero, one_apply_eq_self]
        exact hJord f ((Lp.coeFn_nonneg f).mp hf)
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp]
        change 0 ≤ (E + a) • J ((A ^ n) (J f))
        exact smul_nonneg hEa (hJord _ ih)

    have hs : HasSum (fun n : ℕ ↦ (A ^ n * J) f) (K f) :=
      hsum.mapL (ContinuousLinearMap.apply ℝ (Lp ℝ 2 μ) f)

    refine (Lp.coeFn_nonneg (K f)).mpr ?_
    exact ge_of_tendsto' hs.tendsto_sum_nat fun _ ↦
      Finset.sum_nonneg fun n _ ↦ hp n

  · -- Identify the resolvent on every basis vector.
    intro k

    have hgap : 0 < eig k - E :=
      sub_pos.mpr (hE.trans_le (hm (Nat.zero_le k)))

    have hstep :
        (1 - A) (b k) = (eig k - E) • J (b k) := by
      calc
        (1 - A) (b k) =
            b k - (E + a) • J (b k) := rfl
        _ = (eig k + a) • J (b k) -
            (E + a) • J (b k) := by
          rw [hb k, smul_inv_smul₀ (hden k).ne']
        _ = (eig k - E) • J (b k) := by
          rw [← sub_smul, add_sub_add_right_eq_sub]

    have hsolve :
        (1 - A) ((eig k - E)⁻¹ • b k) = J (b k) := by
      rw [map_smul, hstep, inv_smul_smul₀ hgap.ne']

    have hu : IsUnit (1 - A) :=
      isUnit_one_sub_of_norm_lt_one hA

    change Ring.inverse (1 - A) (J (b k)) = _
    rw [← hsolve]
    exact ContinuousLinearMap.ringInverse_apply_apply hu _

end HeatDomain
