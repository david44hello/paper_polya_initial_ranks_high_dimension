-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.RadialDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace PolyaHighDim.Radial

variable {d : ℕ} {R ε r : ℝ}

/- Both denominators in -ell lie between 1 and tau. -/
private theorem risk_ell_bounds (hd : 0 ≤ (d : ℝ) - 1) (hR : 0 < R)
    (he : 0 < ε) (hr : 0 < r) (ht : R * w R r ≤ 1) :
    0 ≤ -ell d R ε r ∧
    -ell d R ε r ≤ ((d : ℝ) - 1 + 2) * w R r ^ 2 ∧
    (1 - ε * w R r) * ((2 * (R * w R r) + ((d : ℝ) - 1)) * w R r ^ 2) ≤
      -ell d R ε r := by
  have hw := w_pos hR hr.le
  have hl : 1 ≤ lam R ε r := le_add_of_nonneg_right (by positivity)
  have hb : 1 ≤ tau R ε r := le_add_of_nonneg_right (by positivity)
  have hlb : lam R ε r ≤ tau R ε r := by
    unfold lam tau
    linarith only [mul_le_mul_of_nonneg_left ht (mul_pos he hw).le]
  let D := (d : ℝ) - 1
  let A := 2 * R * w R r ^ 3
  let B := D * w R r ^ 2
  have ha : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := mul_nonneg hd (sq_nonneg _)
  have hsum : (2 * (R * w R r) + D) * w R r ^ 2 = A + B := by unfold A B; ring
  have hell : -ell d R ε r = A / lam R ε r + B / tau R ε r := by
    unfold ell A B D
    ring
  rw [hell]
  refine ⟨by positivity, ?_, ?_⟩
  · calc
      _ ≤ A + B := add_le_add (div_le_self ha hl) (div_le_self hB hb)
      _ ≤ _ := by
        rw [← hsum]
        exact mul_le_mul_of_nonneg_right (by unfold D; linarith only [ht]) (sq_nonneg _)
  · have hinv : 1 - ε * w R r ≤ 1 / tau R ε r := by
      rw [le_div_iff₀ (tau_pos hR he hr.le)]
      unfold tau
      linarith only [sq_nonneg (ε * w R r)]
    rw [hsum]
    calc
      _ ≤ 1 / tau R ε r * (A + B) := mul_le_mul_of_nonneg_right hinv (add_nonneg ha hB)
      _ = A / tau R ε r + B / tau R ε r := by ring
      _ ≤ _ := add_le_add_left (div_le_div_of_nonneg_left ha (lam_pos hR he hr.le) hlb) _

private theorem risk_ellD_le (hd : 0 ≤ (d : ℝ) - 1) (hR : 0 < R)
    (he : 0 < ε) (hr : 0 < r) :
    ellD d R ε r ≤ (6 * (R * w R r) + 2 * ((d : ℝ) - 1)) * w R r ^ 3 := by
  have hw := w_pos hR hr.le
  have hl : 1 ≤ lam R ε r := le_add_of_nonneg_right (by positivity)
  have hb : 1 ≤ tau R ε r := le_add_of_nonneg_right (by positivity)
  unfold ellD
  calc
    _ ≤ 6 * R * w R r ^ 4 / lam R ε r + 2 * ((d : ℝ) - 1) * w R r ^ 3 / tau R ε r :=
      (sub_le_self _ (by positivity)).trans
        (add_le_add_left (sub_le_self _ (by positivity)) _)
    _ ≤ 6 * R * w R r ^ 4 + 2 * ((d : ℝ) - 1) * w R r ^ 3 :=
      add_le_add (div_le_self (by positivity) hl) (div_le_self (by positivity) hb)
    _ = _ := by ring

/- Multiply by 2r lam² before estimating. This keeps the error uniform
even as r tends to zero. -/
private theorem risk_scaled_le (hd : 0 ≤ (d : ℝ) - 1) (hR : 0 < R)
    (he : 0 < ε) (hr : 0 < r) (ht : R * w R r ≤ 1) (hm : r * w R r ≤ 1) :
    2 * r * lam R ε r ^ 2 * risk d R ε r ≤
      (r * w R r * (6 * (R * w R r) + 2 * ((d : ℝ) - 1)) -
        ((d : ℝ) - 1) * (2 * (R * w R r) + ((d : ℝ) - 1)) +
        2 * ε * w R r * ((d : ℝ) - 1 + 2) ^ 2) * w R r ^ 2 := by
  have hw := w_pos hR hr.le
  have hl := lam_pos hR he hr.le
  obtain ⟨hs, hu, hlow⟩ := risk_ell_bounds hd hR he hr ht
  have hD := risk_ellD_le hd hR he hr
  let D := (d : ℝ) - 1
  let t := R * w R r
  let m := r * w R r
  have hsq : ell d R ε r ^ 2 ≤ ((D + 2) * w R r ^ 2) ^ 2 := by
    rw [← neg_sq]
    exact pow_le_pow_left₀ hs hu 2
  have hneg : 4 * ε * R * w R r ^ 3 * r * ell d R ε r / lam R ε r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonneg.mp hs)) hl.le
  have herr : D * (2 * t + D) + m / 2 * (D + 2) ^ 2 ≤ 2 * (D + 2) ^ 2 := by
    unfold D t m
    linarith only [hd, mul_le_mul_of_nonneg_left ht hd,
      mul_le_mul_of_nonneg_right hm (sq_nonneg ((d : ℝ) - 1 + 2)), sq_nonneg ((d : ℝ) - 1)]
  calc
    _ = r * ellD d R ε r + D * ell d R ε r +
        4 * ε * R * w R r ^ 3 * r * ell d R ε r / lam R ε r +
        ε / 2 * r * ell d R ε r ^ 2 := by
      unfold risk dripD drip D
      field_simp
      ring
    _ ≤ r * ((6 * t + 2 * D) * w R r ^ 3) -
        D * ((1 - ε * w R r) * ((2 * t + D) * w R r ^ 2)) +
        ε / 2 * r * ((D + 2) * w R r ^ 2) ^ 2 := by
      unfold t D
      linarith only [hneg, mul_le_mul_of_nonneg_left hD hr.le,
        mul_le_mul_of_nonneg_left hlow hd,
        mul_le_mul_of_nonneg_left hsq (show 0 ≤ ε / 2 * r by positivity)]
    _ = (m * (6 * t + 2 * D) - D * (2 * t + D) +
        ε * w R r * (D * (2 * t + D) + m / 2 * (D + 2) ^ 2)) * w R r ^ 2 := by
      unfold m
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      change _ ≤ m * (6 * t + 2 * D) - D * (2 * t + D) + 2 * ε * w R r * (D + 2) ^ 2
      linarith only [mul_le_mul_of_nonneg_left herr (mul_pos he hw).le]

/-- The radial risk has a cubic upper bound in dimension two and a
negative quartic upper bound in every higher dimension. -/
theorem risk_bound (hd : 2 ≤ d) (hR : 1000000 * ((d : ℝ) + 1) ^ 2 ≤ R)
    (he : 0 < ε) (he' : ε ≤ 1 / 20) (hr : 0 < r) :
    if d = 2 then risk d R ε r ≤ (4 / 5 : ℝ) * w R r ^ 3
    else risk d R ε r ≤ -(1 / 4 : ℝ) * R * w R r ^ 4 := by
  have hd' : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have hR1 : 1 ≤ R := by linarith only [hR, hd', sq_nonneg (d : ℝ)]
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hw := w_pos hR0 hr.le
  let D := (d : ℝ) - 1
  let t := R * w R r
  let m := r * w R r
  let L := lam R ε r
  have hD : 0 ≤ D := by unfold D; linarith only [hd']
  have ht : 0 < t := mul_pos hR0 hw
  have hm : 0 < m := mul_pos hr hw
  have hsum : t + m = 1 := by
    unfold t m w
    rw [← add_mul, mul_inv_cancel₀ (by positivity)]
  have ht1 : t ≤ 1 := by linarith only [hsum, hm]
  have hm1 : m ≤ 1 := by linarith only [hsum, ht]
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  -- The error in the scaled estimate is at most t/100, uniformly in d.
  have herr : 2 * ε * w R r * (D + 2) ^ 2 ≤ t / 100 := by
    have h : 2 * ε * ((d : ℝ) + 1) ^ 2 ≤ R / 100 := by
      linarith only [hR, mul_le_mul_of_nonneg_right he' (sq_nonneg ((d : ℝ) + 1)),
        sq_nonneg ((d : ℝ) + 1)]
    unfold D t
    linarith only [mul_le_mul_of_nonneg_right h hw.le]
  have finish (c : ℝ)
      (hc : m * (6 * t + 2 * D) - D * (2 * t + D) + t / 100 ≤ 2 * m * L ^ 2 * c) :
      risk d R ε r ≤ c * w R r ^ 3 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2 * r * L ^ 2 by positivity)
    refine (risk_scaled_le hD hR0 he hr ht1 hm1).trans ?_
    calc
      _ ≤ (2 * m * L ^ 2 * c) * w R r ^ 2 :=
        mul_le_mul_of_nonneg_right ((add_le_add_right herr _).trans hc) (sq_nonneg _)
      _ = _ := by unfold m; ring
  split
  · next h =>
      have hD1 : D = 1 := by unfold D; rw [h]; norm_num
      apply finish
      rw [hD1, show m = 1 - t by linarith only [hsum]]
      linarith only [sq_nonneg (t - 3 / 10), ht1,
        mul_le_mul_of_nonneg_left (one_le_pow₀ hL (n := 2))
          (sub_nonneg.mpr ht1)]
  · next h =>
      have hD2 : 2 ≤ D := by
        have hd3 : 3 ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
        unfold D
        linarith only [hd3]
      have hL2 : L ^ 2 ≤ 2 := by
        have hw1 : w R r ≤ 1 := (le_mul_of_one_le_left hw.le hR1).trans ht1
        have hL' : L ≤ 4 / 3 := by
          unfold L lam
          linarith only [mul_le_mul_of_nonneg_left ht1 (mul_pos he hw).le,
            mul_le_mul_of_nonneg_left hw1 he.le, he']
        linarith only [pow_le_pow_left₀ hL0.le hL' 2]
      rw [show -(1 / 4 : ℝ) * R * w R r ^ 4 = (-t / 4) * w R r ^ 3 by unfold t; ring]
      apply finish
      calc
        _ ≤ -t := by
          rw [show m = 1 - t by linarith only [hsum]]
          linarith only [ht, sq_nonneg t, mul_le_mul_of_nonneg_right hD2 ht.le,
            mul_le_mul_of_nonneg_right hD2 hD]
        _ ≤ _ := by
          have hml : m * L ^ 2 ≤ 2 :=
            (mul_le_of_le_one_left (sq_nonneg L) hm1).trans hL2
          linarith only [mul_le_mul_of_nonneg_left hml ht.le]

end PolyaHighDim.Radial
