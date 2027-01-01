-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeatDomain.Flat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix

namespace HeatDomain

def bridgeCovMatrix {r : ℕ} (s : Fin r → ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => min (s i) (s j) - s i * s j

variable {r p : ℕ}

/-- Remaining times after conditioning at the first time. -/
def bridgeTail (s : Fin (r + 1) → ℝ) (i : Fin r) : ℝ :=
  (s i.succ - s 0) / (1 - s 0)

/-- Standard deviation of the first bridge displacement. -/
def bridgeSigma (t a : ℝ) : ℝ :=
  Real.sqrt (2 * t * a * (1 - a))

/-- Extend a covariance factor for the remaining bridge by one row
and one column. -/
def bridgeStepMatrix (s : Fin (r + 1) → ℝ) (t : ℝ)
    (B : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.of <|
    @Fin.cons r (fun _ => Fin (r + 1) → ℝ)
      (@Fin.cons r (fun _ => ℝ)
        (bridgeSigma t (s 0)) (0 : Fin r → ℝ))
      (fun i =>
        @Fin.cons r (fun _ => ℝ)
          ((1 - bridgeTail s i) * bridgeSigma t (s 0))
          (B i))

variable {s : Fin (r + 1) → ℝ}

theorem bridgeTail_times
    (hs : ∀ i, 0 < s i ∧ s i < 1)
    (hm : StrictMono s) :
    (∀ i, 0 < bridgeTail s i ∧ bridgeTail s i < 1) ∧
      StrictMono (bridgeTail s) := by
  have hd : 0 < 1 - s 0 := sub_pos.mpr (hs 0).2
  constructor
  · intro i
    unfold bridgeTail
    exact ⟨div_pos (sub_pos.mpr (hm (Fin.succ_pos i))) hd,
      (div_lt_one hd).mpr (sub_lt_sub_right (hs i.succ).2 _)⟩
  · intro i j hij
    unfold bridgeTail
    exact div_lt_div_of_pos_right
      (sub_lt_sub_right (hm (Fin.succ_lt_succ_iff.mpr hij)) _) hd

theorem bridgeTail_time_pos {t : ℝ}
    (ht : 0 < t) (ha : s 0 < 1) :
    0 < (1 - s 0) * t :=
  mul_pos (sub_pos.mpr ha) ht

theorem bridgeTail_recover (ha : s 0 < 1) (i : Fin r) :
    s i.succ = bridgeTail s i * (1 - s 0) + s 0 := by
  unfold bridgeTail
  rw [div_mul_cancel₀ _ (sub_pos.mpr ha).ne', sub_add_cancel]

theorem bridgeSigma_mul_self {t a : ℝ}
    (ht : 0 < t) (ha : 0 < a) (ha' : a < 1) :
    bridgeSigma t a * bridgeSigma t a =
      2 * t * a * (1 - a) := by
  unfold bridgeSigma
  exact Real.mul_self_sqrt
    (mul_pos (mul_pos (mul_pos zero_lt_two ht) ha)
      (sub_pos.mpr ha')).le

/-- The affine change of time commutes with the minimum. -/
theorem bridgeTail_min
    (hs : ∀ i, 0 < s i ∧ s i < 1)
    (hm : StrictMono s) (i j : Fin r) :
    min (s i.succ) (s j.succ) =
      min (bridgeTail s i) (bridgeTail s j) *
        (1 - s 0) + s 0 := by
  have hv := (bridgeTail_times hs hm).2
  have hrec := bridgeTail_recover (s := s) (hs 0).2
  rcases le_total i j with hij | hji
  · rw [min_eq_left (hm.monotone (Fin.succ_le_succ_iff.mpr hij)),
        min_eq_left (hv.monotone hij), hrec i]
  · rw [min_eq_right (hm.monotone (Fin.succ_le_succ_iff.mpr hji)),
        min_eq_right (hv.monotone hji), hrec j]

/-- The algebraic Brownian bridge covariance time step. -/
theorem bridgeStepMatrix_cov {t : ℝ}
    (ht : 0 < t)
    (hs : ∀ i, 0 < s i ∧ s i < 1)
    (hm : StrictMono s)
    (B : Matrix (Fin r) (Fin r) ℝ)
    (hB : B * Bᵀ =
      (2 * ((1 - s 0) * t)) • bridgeCovMatrix (bridgeTail s)) :
    bridgeStepMatrix s t B * (bridgeStepMatrix s t B)ᵀ =
      (2 * t) • bridgeCovMatrix s := by
  have hσ := bridgeSigma_mul_self ht (hs 0).1 (hs 0).2
  have hrec := bridgeTail_recover (s := s) (hs 0).2
  have hmin := bridgeTail_min hs hm
  have hdot (i j : Fin r) :
      (∑ k, B i k * B j k) =
        2 * ((1 - s 0) * t) *
          (min (bridgeTail s i) (bridgeTail s j) -
            bridgeTail s i * bridgeTail s j) := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, bridgeCovMatrix,
      Matrix.of_apply] using
      congrArg (fun M : Matrix (Fin r) (Fin r) ℝ => M i j) hB

  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul, bridgeStepMatrix, bridgeCovMatrix,
      Matrix.of_apply, Fin.cons_zero, Fin.cons_succ,
      Pi.zero_apply, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero]

  -- Entry (0, 0).
  · rw [min_self, hσ]
    ring

  -- Entry (0, j.succ).
  · rename_i j
    rw [min_eq_left (hm (Fin.succ_pos j)).le,
        hrec j, mul_left_comm (bridgeSigma t (s 0)), hσ]
    ring

  -- Entry (i.succ, 0).
  · rename_i i
    rw [min_eq_right (hm (Fin.succ_pos i)).le,
        hrec i, mul_assoc (1 - bridgeTail s i), hσ]
    ring

  -- Entry (i.succ, j.succ).
  · rename_i i j
    rw [mul_mul_mul_comm, hσ, hdot i j,
        hmin i j, hrec i, hrec j]
    ring

/-! ### Bridge points and the finite-grid event -/

/-- Bridge sample at a given grid time, with vector-valued noise. -/
def bridgePoint {n : ℕ} (u : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ)
    (x z : Space p) (W : Fin n → Space p)
    (j : Fin n) : Space p :=
  (1 - u j) • x + u j • z + ∑ k, C j k • W k

/-- Position immediately after the first time step. -/
def bridgeFirst (t a : ℝ) (x z w : Space p) : Space p :=
  (1 - a) • x + a • z + bridgeSigma t a • w

variable (t : ℝ) (B : Matrix (Fin r) (Fin r) ℝ)
  (x z : Space p) (W : Fin (r + 1) → Space p)

/-- The first row depends only on the first noise vector. -/
theorem bridgeStep_zero :
    bridgePoint s (bridgeStepMatrix s t B) x z W 0 =
      bridgeFirst t (s 0) x z (W 0) := by
  simp only [bridgePoint, bridgeFirst, Fin.sum_univ_succ,
    bridgeStepMatrix, Matrix.of_apply, Fin.cons_zero,
    Fin.cons_succ, Pi.zero_apply, zero_smul,
    Finset.sum_const_zero, add_zero]

/-- The remaining rows form a bridge from the first position to z. -/
theorem bridgeStep_succ (ha : s 0 < 1) (i : Fin r) :
    bridgePoint s (bridgeStepMatrix s t B) x z W i.succ =
      bridgePoint (bridgeTail s) B
        (bridgeFirst t (s 0) x z (W 0)) z
        (fun k => W k.succ) i := by
  have hrec := bridgeTail_recover (s := s) ha i
  have hx : 1 - s i.succ =
      (1 - bridgeTail s i) * (1 - s 0) := by
    rw [hrec]
    ring
  have hz : s i.succ =
      (1 - bridgeTail s i) * s 0 + bridgeTail s i := by
    rw [hrec]
    ring

  unfold bridgePoint bridgeFirst
  rw [Fin.sum_univ_succ]
  simp only [bridgeStepMatrix, Matrix.of_apply,
    Fin.cons_zero, Fin.cons_succ]
  rw [hx, hz, add_smul]
  simp only [mul_smul, smul_add]
  abel

/-- Split a finite-grid bridge event into its first point
and the event for the remaining bridge. -/
theorem bridgeStep_event_iff (ha : s 0 < 1)
    (P : Space p → Prop) :
    (∀ j, P (bridgePoint s (bridgeStepMatrix s t B) x z W j)) ↔
      P (bridgeFirst t (s 0) x z (W 0)) ∧
        ∀ i, P (bridgePoint (bridgeTail s) B
          (bridgeFirst t (s 0) x z (W 0)) z
          (fun k => W k.succ) i) := by
  rw [Fin.forall_fin_succ, bridgeStep_zero]
  simp only [bridgeStep_succ (s := s) t B x z W ha]

end HeatDomain
