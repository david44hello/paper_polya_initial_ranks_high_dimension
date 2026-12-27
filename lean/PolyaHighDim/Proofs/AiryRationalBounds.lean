-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Inputs.Published
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 5: Rational Airy Trace Bounds and Stirling Asymptotics

Proofs of the Section 5 rational bounds:
- `airy_bound_1825`, `airy_bound_1610`, `airy_bound_1423`: the three printed rational upper
  bounds for `airyBridgeSum a` from `NemesThm12` (using 7-term Taylor lower bounds raised to the
  32nd power + explicit antiderivative tail bound).
- `volRadius_mul_sqrt_polyaWeylEnergy`: exact Weyl radius-energy identity.
- `stirling_gamma_ratio_tendsto`: `2 Γ(1 + d/2)^{2/d} / d → e^{-1}` via Mathlib's Stirling
  asymptotic and Gamma monotonicity.
- `weyl_radius_energy_le_sqrt`, `weyl_radius_energy_le_linear`, `weyl_radius_energy_le_parallel`:
  rank-to-energy conversions for Theorems 1.1, 6.1, and 7.1.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped Real

noncomputable section

namespace PolyaHighDim

/-! ## 1. Elementary rational-certificate helpers for `exp(-x)` and Nemes's Airy lower bound -/

/-- Rational upper bound on `exp(-x)` via `exp(x) = exp(x/32)^32 ≥ (∑_{r<8} (x/32)^r / r!)^32`. -/
private theorem exp_neg_le_of_taylor32 {x q s_lo : ℝ} (hx : 0 ≤ x) (hs0 : 0 < s_lo)
    (hs : s_lo ≤ ∑ r ∈ Finset.range 8, (x / 32) ^ r / (Nat.factorial r : ℝ))
    (hq : 1 ≤ q * s_lo ^ 32) :
    Real.exp (-x) ≤ q := by
  have htay : s_lo ≤ Real.exp (x / 32) :=
    le_trans hs (Real.sum_le_exp_of_nonneg (by positivity) 8)
  have h32 : s_lo ^ 32 ≤ Real.exp x := by
    calc s_lo ^ 32 ≤ (Real.exp (x / 32)) ^ 32 := pow_le_pow_left₀ (le_of_lt hs0) htay 32
      _ = Real.exp ((32 : ℕ) * (x / 32)) := (Real.exp_natCast_mul 32 (x / 32)).symm
      _ = Real.exp x := by congr 1; push_cast; ring
  have hs32_pos : 0 < s_lo ^ 32 := pow_pos hs0 32
  have hq_pos : 0 < q := by nlinarith
  rw [Real.exp_neg]
  calc (Real.exp x)⁻¹ ≤ (s_lo ^ 32)⁻¹ := inv_anti₀ hs32_pos h32
    _ ≤ q := (inv_le_comm₀ hs32_pos hq_pos).mpr ((inv_le_iff_one_le_mul₀ hq_pos).mpr (by linarith))

/-- Same trick with `2^3 = 8` for small `x` (such as `a² / 24`). -/
private theorem exp_neg_le_of_taylor8 {x q s_lo : ℝ} (hx : 0 ≤ x) (hs0 : 0 < s_lo)
    (hs : s_lo ≤ ∑ r ∈ Finset.range 8, (x / 8) ^ r / (Nat.factorial r : ℝ))
    (hq : 1 ≤ q * s_lo ^ 8) :
    Real.exp (-x) ≤ q := by
  have htay : s_lo ≤ Real.exp (x / 8) :=
    le_trans hs (Real.sum_le_exp_of_nonneg (by positivity) 8)
  have h8 : s_lo ^ 8 ≤ Real.exp x := by
    calc s_lo ^ 8 ≤ (Real.exp (x / 8)) ^ 8 := pow_le_pow_left₀ (le_of_lt hs0) htay 8
      _ = Real.exp ((8 : ℕ) * (x / 8)) := (Real.exp_natCast_mul 8 (x / 8)).symm
      _ = Real.exp x := by congr 1; push_cast; ring
  have hs8_pos : 0 < s_lo ^ 8 := pow_pos hs0 8
  have hq_pos : 0 < q := by nlinarith
  rw [Real.exp_neg]
  calc (Real.exp x)⁻¹ ≤ (s_lo ^ 8)⁻¹ := inv_anti₀ hs8_pos h8
    _ ≤ q := (inv_le_comm₀ hs8_pos hq_pos).mpr ((inv_le_iff_one_le_mul₀ hq_pos).mpr (by linarith))

/-- Monotonicity of Nemes's lower bound function `u ↦ u^{2/3} (1 + 5/(48 u²) - 5/(36 u⁴))` on `[3, ∞)`. -/
private theorem nemes_rhs_mono {u1 u2 : ℝ} (hu1 : 3 ≤ u1) (h12 : u1 ≤ u2) :
    u1 ^ ((2 : ℝ) / 3) * (1 + 5 / (48 * u1 ^ 2) - 5 / (36 * u1 ^ 4)) ≤
    u2 ^ ((2 : ℝ) / 3) * (1 + 5 / (48 * u2 ^ 2) - 5 / (36 * u2 ^ 4)) := by
  let f : ℝ → ℝ := fun u =>
    u ^ ((2 : ℝ) / 3) + (5 / 48) * u ^ (-(4 : ℝ) / 3) - (5 / 36) * u ^ (-(10 : ℝ) / 3)
  have hf_eq : ∀ u : ℝ, 0 < u →
      u ^ ((2 : ℝ) / 3) * (1 + 5 / (48 * u ^ 2) - 5 / (36 * u ^ 4)) = f u := by
    intro u hu
    dsimp [f]
    have h2 : u ^ ((2 : ℝ) / 3) * (5 / (48 * u ^ 2)) = (5 / 48) * u ^ (-(4 : ℝ) / 3) := by
      have hu2 : (u ^ 2)⁻¹ = u ^ (-2 : ℝ) := by rw [Real.rpow_neg (le_of_lt hu)]; norm_cast
      have hmul : u ^ ((2 : ℝ) / 3) * u ^ (-2 : ℝ) = u ^ (-(4 : ℝ) / 3) := by
        rw [← Real.rpow_add hu]; congr 1; ring
      calc u ^ ((2 : ℝ) / 3) * (5 / (48 * u ^ 2))
          = (5 / 48) * (u ^ ((2 : ℝ) / 3) * (u ^ 2)⁻¹) := by ring
        _ = (5 / 48) * u ^ (-(4 : ℝ) / 3) := by rw [hu2, hmul]
    have h4 : u ^ ((2 : ℝ) / 3) * (5 / (36 * u ^ 4)) = (5 / 36) * u ^ (-(10 : ℝ) / 3) := by
      have hu4 : (u ^ 4)⁻¹ = u ^ (-4 : ℝ) := by rw [Real.rpow_neg (le_of_lt hu)]; norm_cast
      have hmul : u ^ ((2 : ℝ) / 3) * u ^ (-4 : ℝ) = u ^ (-(10 : ℝ) / 3) := by
        rw [← Real.rpow_add hu]; congr 1; ring
      calc u ^ ((2 : ℝ) / 3) * (5 / (36 * u ^ 4))
          = (5 / 36) * (u ^ ((2 : ℝ) / 3) * (u ^ 4)⁻¹) := by ring
        _ = (5 / 36) * u ^ (-(10 : ℝ) / 3) := by rw [hu4, hmul]
    linarith
  rw [hf_eq u1 (by linarith), hf_eq u2 (by linarith)]
  have hmono : MonotoneOn f (Set.Ici 3) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 3)
    · intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu
      exact (((Real.continuousAt_rpow_const u _ (Or.inl (ne_of_gt hu_pos))).add
        (continuousAt_const.mul (Real.continuousAt_rpow_const u _ (Or.inl (ne_of_gt hu_pos))))).sub
        (continuousAt_const.mul (Real.continuousAt_rpow_const u _ (Or.inl (ne_of_gt hu_pos))))).continuousWithinAt
    · intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) (interior_subset hu)
      have h1 := (Real.hasDerivAt_rpow_const (x := u) (p := (2 : ℝ) / 3) (Or.inl (ne_of_gt hu_pos))).differentiableAt
      have h2 := ((Real.hasDerivAt_rpow_const (x := u) (p := -(4 : ℝ) / 3) (Or.inl (ne_of_gt hu_pos))).const_mul (5 / 48)).differentiableAt
      have h3 := ((Real.hasDerivAt_rpow_const (x := u) (p := -(10 : ℝ) / 3) (Or.inl (ne_of_gt hu_pos))).const_mul (5 / 36)).differentiableAt
      exact ((h1.add h2).sub h3).differentiableWithinAt
    · intro u hu
      have hu3 : 3 ≤ u := interior_subset hu
      have hu_pos : 0 < u := by linarith
      have hd1 : HasDerivAt (fun t : ℝ => t ^ ((2 : ℝ) / 3)) (((2 : ℝ) / 3) * u ^ ((2 : ℝ) / 3 - 1)) u :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu_pos))
      have hd2 : HasDerivAt (fun t : ℝ => (5 / 48) * t ^ (-(4 : ℝ) / 3))
          ((5 / 48) * ((-(4 : ℝ) / 3) * u ^ (-(4 : ℝ) / 3 - 1))) u :=
        (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu_pos))).const_mul _
      have hd3 : HasDerivAt (fun t : ℝ => (5 / 36) * t ^ (-(10 : ℝ) / 3))
          ((5 / 36) * ((-(10 : ℝ) / 3) * u ^ (-(10 : ℝ) / 3 - 1))) u :=
        (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu_pos))).const_mul _
      have hdf : HasDerivAt f (((2 : ℝ) / 3) * u ^ ((2 : ℝ) / 3 - 1) +
          (5 / 48) * ((-(4 : ℝ) / 3) * u ^ (-(4 : ℝ) / 3 - 1)) -
          (5 / 36) * ((-(10 : ℝ) / 3) * u ^ (-(10 : ℝ) / 3 - 1))) u :=
        (hd1.add hd2).sub hd3
      rw [hdf.deriv]
      have hge1 : u ^ (-(4 : ℝ) / 3 - 1) ≤ u ^ ((2 : ℝ) / 3 - 1) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hnn1 : 0 ≤ u ^ ((2 : ℝ) / 3 - 1) := Real.rpow_nonneg (le_of_lt hu_pos) _
      have hnn2 : 0 ≤ u ^ (-(10 : ℝ) / 3 - 1) := Real.rpow_nonneg (le_of_lt hu_pos) _
      nlinarith
  exact hmono hu1 (le_trans hu1 h12) h12

/-- For a single term `j : ℕ`, if `x_j ^ 3 ≤ a² * (u_lo)² / 2` and `v_j ≤ x_j * (1 + 5/(48 u_lo²) - 5/(36 u_lo⁴))`
with `3 ≤ u_lo ≤ (3π/2)(j + 3/4)`, then `v_j ≤ (a²/2)^{1/3} * airyZero (j + 1)`. -/
private theorem airy_term_lower (hNemes : NemesThm12) {a u_lo x_j v_j : ℝ} {j : ℕ}
    (ha : 0 < a) (hu3 : 3 ≤ u_lo) (hulo : u_lo ≤ (3 * Real.pi / 2) * (((j + 1 : ℕ) : ℝ) - 1 / 4))
    (hx0 : 0 ≤ x_j) (hx3 : x_j ^ 3 ≤ a ^ 2 * u_lo ^ 2 / 2)
    (hv : v_j ≤ x_j * (1 + 5 / (48 * u_lo ^ 2) - 5 / (36 * u_lo ^ 4))) :
    v_j ≤ (a ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero (j + 1) := by
  have h1 := hNemes j
  dsimp only at h1
  have h2 := nemes_rhs_mono hu3 hulo
  have h3 := le_trans h2 h1
  have hxj_le : x_j ≤ (a ^ 2 / 2) ^ ((1 : ℝ) / 3) * u_lo ^ ((2 : ℝ) / 3) := by
    have hrhs_pos : 0 < a ^ 2 * u_lo ^ 2 / 2 := by positivity
    have hcube : ((a ^ 2 / 2) ^ ((1 : ℝ) / 3) * u_lo ^ ((2 : ℝ) / 3)) ^ 3 = a ^ 2 * u_lo ^ 2 / 2 := by
      rw [mul_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_natCast _ 3,
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by linarith)]
      norm_num; ring
    have hnn_r : 0 ≤ (a ^ 2 / 2) ^ ((1 : ℝ) / 3) * u_lo ^ ((2 : ℝ) / 3) := by positivity
    set R := (a ^ 2 / 2) ^ ((1 : ℝ) / 3) * u_lo ^ ((2 : ℝ) / 3)
    by_contra hlt
    push_neg at hlt
    have h1 : R ^ 3 < x_j ^ 3 := pow_lt_pow_left₀ hlt hnn_r (by norm_num)
    linarith
  have hpar_pos : 0 ≤ 1 + 5 / (48 * u_lo ^ 2) - 5 / (36 * u_lo ^ 4) := by
    have h4 : 5 / (36 * u_lo ^ 4) ≤ 5 / (48 * u_lo ^ 2) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have hu2 : 9 ≤ u_lo ^ 2 := by nlinarith
      nlinarith
    linarith
  calc v_j ≤ x_j * (1 + 5 / (48 * u_lo ^ 2) - 5 / (36 * u_lo ^ 4)) := hv
    _ ≤ ((a ^ 2 / 2) ^ ((1 : ℝ) / 3) * u_lo ^ ((2 : ℝ) / 3)) *
          (1 + 5 / (48 * u_lo ^ 2) - 5 / (36 * u_lo ^ 4)) :=
        mul_le_mul_of_nonneg_right hxj_le hpar_pos
    _ = (a ^ 2 / 2) ^ ((1 : ℝ) / 3) *
          (u_lo ^ ((2 : ℝ) / 3) * (1 + 5 / (48 * u_lo ^ 2) - 5 / (36 * u_lo ^ 4))) := by ring
    _ ≤ (a ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero (j + 1) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)

/-- **Exact tail integral & series bound (§5):**
For `u > 0` (`u = 47/4`) and `x > 0` (`x = x_{12}`), the tail series
`∑_{k : ℕ} exp(-x * ((u + k + 1) / u)^{2/3})` is summable and bounded above by
`(3 u / (2 x)) * (1 + 1 / (2 x)) * exp(-x)`. -/
private theorem airy_tail_tsum_le {u x : ℝ} (hu : 0 < u) (hx : 0 < x) :
    Summable (fun k : ℕ => Real.exp (-x * ((u + (k : ℝ) + 1) / u) ^ ((2 : ℝ) / 3))) ∧
    (∑' k : ℕ, Real.exp (-x * ((u + (k : ℝ) + 1) / u) ^ ((2 : ℝ) / 3))) ≤
      (3 * u / (2 * x)) * (1 + 1 / (2 * x)) * Real.exp (-x) := by
  let f : ℝ → ℝ := fun s => Real.exp (-x * (s / u) ^ ((2 : ℝ) / 3))
  let Ψ : ℝ → ℝ := fun s =>
    -(3 * u / (2 * x)) * ((s / u) ^ ((1 : ℝ) / 3) + 1 / (2 * x)) * Real.exp (-x * (s / u) ^ ((2 : ℝ) / 3))
  have hf_nn : ∀ s : ℝ, 0 ≤ f s := fun s => le_of_lt (Real.exp_pos _)
  have hf_anti : AntitoneOn f (Set.Ici u) := by
    intro s1 hs1 s2 hs2 h12
    apply Real.exp_le_exp.mpr
    have hdiv : s1 / u ≤ s2 / u := div_le_div_of_nonneg_right h12 (le_of_lt hu)
    have hrpow : (s1 / u) ^ ((2 : ℝ) / 3) ≤ (s2 / u) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (div_nonneg (le_trans (le_of_lt hu) hs1) (le_of_lt hu)) hdiv (by norm_num)
    nlinarith
  -- Compute `Ψ'(s) ≥ f(s)` for all `s ≥ u`:
  have hΨ_deriv : ∀ s : ℝ, u ≤ s →
      ∃ dΨ : ℝ, HasDerivAt Ψ dΨ s ∧ f s ≤ dΨ := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hu hs
    have hsu_pos : 0 < s / u := div_pos hs_pos hu
    have hsu_ge1 : 1 ≤ s / u := (one_le_div hu).mpr hs
    have hr_ge1 : 1 ≤ (s / u) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hsu_ge1 (by norm_num)
    have hr_pos : 0 < (s / u) ^ ((1 : ℝ) / 3) := by linarith
    have hdiv_d : HasDerivAt (fun t : ℝ => t / u) u⁻¹ s := by
      simpa using (hasDerivAt_id s).div_const u
    have hd13 : HasDerivAt (fun t : ℝ => (t / u) ^ ((1 : ℝ) / 3))
        (((1 : ℝ) / 3) * (s / u) ^ ((1 : ℝ) / 3 - 1) * u⁻¹) s := by
      simpa [Function.comp_def] using
        HasDerivAt.comp s (Real.hasDerivAt_rpow_const (x := s / u) (p := (1 : ℝ) / 3) (Or.inl (ne_of_gt hsu_pos))) hdiv_d
    have hd23 : HasDerivAt (fun t : ℝ => (t / u) ^ ((2 : ℝ) / 3))
        (((2 : ℝ) / 3) * (s / u) ^ ((2 : ℝ) / 3 - 1) * u⁻¹) s := by
      simpa [Function.comp_def] using
        HasDerivAt.comp s (Real.hasDerivAt_rpow_const (x := s / u) (p := (2 : ℝ) / 3) (Or.inl (ne_of_gt hsu_pos))) hdiv_d
    have hexp_d : HasDerivAt (fun t : ℝ => Real.exp (-x * (t / u) ^ ((2 : ℝ) / 3)))
        (Real.exp (-x * (s / u) ^ ((2 : ℝ) / 3)) *
          (-x * (((2 : ℝ) / 3) * (s / u) ^ ((2 : ℝ) / 3 - 1) * u⁻¹))) s :=
      (hd23.const_mul (-x)).exp
    have hfac_d : HasDerivAt (fun t : ℝ => -(3 * u / (2 * x)) * ((t / u) ^ ((1 : ℝ) / 3) + 1 / (2 * x)))
        (-(3 * u / (2 * x)) * (((1 : ℝ) / 3) * (s / u) ^ ((1 : ℝ) / 3 - 1) * u⁻¹)) s :=
      (hd13.add_const _).const_mul _
    refine ⟨_, hfac_d.mul hexp_d, ?_⟩
    -- Simplify `dΨ` using `r = (s / u)^{1/3} ≥ 1`:
    set r := (s / u) ^ ((1 : ℝ) / 3)
    have hr_sq : (s / u) ^ ((2 : ℝ) / 3) = r ^ 2 := by
      dsimp [r]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hsu_pos)]; norm_num
    have hpow1 : (s / u) ^ ((1 : ℝ) / 3 - 1) = (r ^ 2)⁻¹ := by
      have : (1 : ℝ) / 3 - 1 = -(2 : ℝ) / 3 := by ring
      rw [this, show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg (le_of_lt hsu_pos), hr_sq]
    have hpow2 : (s / u) ^ ((2 : ℝ) / 3 - 1) = r⁻¹ := by
      have : (2 : ℝ) / 3 - 1 = -((1 : ℝ) / 3) := by ring
      rw [this, Real.rpow_neg (le_of_lt hsu_pos)]
    rw [hpow1, hpow2]
    dsimp [f]
    have hcoeff :
        -(3 * u / (2 * x)) * (1 / 3 * (r ^ 2)⁻¹ * u⁻¹) * Real.exp (-x * (s / u) ^ ((2 : ℝ) / 3)) +
        -(3 * u / (2 * x)) * (r + 1 / (2 * x)) *
          (Real.exp (-x * (s / u) ^ ((2 : ℝ) / 3)) * (-x * (2 / 3 * r⁻¹ * u⁻¹))) =
        (1 + (r - 1) / (2 * x * r ^ 2)) * Real.exp (-x * (s / u) ^ ((2 : ℝ) / 3)) := by
      have hune : u ≠ 0 := ne_of_gt hu
      have hxne : x ≠ 0 := ne_of_gt hx
      have hrne : r ≠ 0 := ne_of_gt hr_pos
      field_simp
      ring
    rw [hcoeff]
    have hbonus : 0 ≤ (r - 1) / (2 * x * r ^ 2) := div_nonneg (by linarith) (by positivity)
    nlinarith [Real.exp_pos (-x * (s / u) ^ ((2 : ℝ) / 3))]
  -- For any `N : ℕ`, `∑_{k < N} f(u + k + 1) ≤ Ψ(u + N) - Ψ(u) ≤ -Ψ(u)`:
  have hfin_le : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, f (u + (k : ℝ) + 1)) ≤ -Ψ u := by
    intro N
    have hstep : ∀ k : ℕ, f (u + (k : ℝ) + 1) ≤ Ψ (u + (k : ℝ) + 1) - Ψ (u + (k : ℝ)) := by
      intro k
      -- Apply MVT (`exists_hasDerivAt_eq_slope`) to `Ψ` on `[u + k, u + k + 1]`:
      have hcont : ContinuousOn Ψ (Set.Icc (u + (k : ℝ)) (u + (k : ℝ) + 1)) := by
        intro s hs
        exact (hΨ_deriv s (by linarith [hs.1])).choose_spec.1.continuousAt.continuousWithinAt
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope Ψ
        (fun s => if hs : u ≤ s then (hΨ_deriv s hs).choose else 0)
        (by linarith : u + (k : ℝ) < u + (k : ℝ) + 1) hcont
        (fun s hs => by
          have hs' : u ≤ s := by linarith [hs.1]
          simpa [hs'] using (hΨ_deriv s hs').choose_spec.1)
      have hc_ge : u ≤ c := by linarith [hc_mem.1]
      simp only [hc_ge, ↓reduceDIte, add_sub_cancel_left, div_one] at hc_eq
      have hfc_ge : f (u + (k : ℝ) + 1) ≤ f c :=
        hf_anti hc_ge (by linarith : u ≤ u + (k : ℝ) + 1) (le_of_lt hc_mem.2)
      have hderiv_ge : f c ≤ (hΨ_deriv c hc_ge).choose := (hΨ_deriv c hc_ge).choose_spec.2
      linarith
    have hsum_le : (∑ k ∈ Finset.range N, f (u + (k : ℝ) + 1)) ≤
        ∑ k ∈ Finset.range N, (Ψ (u + ((k + 1 : ℕ) : ℝ)) - Ψ (u + (k : ℝ))) := by
      apply Finset.sum_le_sum
      intro k _
      have := hstep k
      have hcast : u + ((k + 1 : ℕ) : ℝ) = u + (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]; exact this
    rw [Finset.sum_range_sub (fun k : ℕ => Ψ (u + (k : ℝ))) N] at hsum_le
    have hΨ_nonpos : Ψ (u + (N : ℝ)) ≤ 0 := by
      dsimp [Ψ]
      have h1 : 0 ≤ (3 * u / (2 * x)) * (((u + (N : ℝ)) / u) ^ ((1 : ℝ) / 3) + 1 / (2 * x)) *
          Real.exp (-x * ((u + (N : ℝ)) / u) ^ ((2 : ℝ) / 3)) := by positivity
      linarith
    simp only [Nat.cast_zero, add_zero] at hsum_le
    linarith
  have hΨu : -Ψ u = (3 * u / (2 * x)) * (1 + 1 / (2 * x)) * Real.exp (-x) := by
    dsimp [Ψ]
    rw [div_self (ne_of_gt hu), Real.one_rpow, Real.one_rpow, mul_one]
    ring
  have hsumb : Summable (fun k : ℕ => f (u + (k : ℝ) + 1)) :=
    summable_of_sum_range_le (fun k => hf_nn _) (fun N => hfin_le N)
  refine ⟨hsumb, ?_⟩
  rw [← hΨu]
  exact hsumb.tsum_le_of_sum_range_le (fun N => hfin_le N)

/-- Combine `12` explicit rational term bounds (`j = 0..11`) and the tail bound (`j ≥ 12`) to
upper-bound `airyBridgeSum a`. -/
private theorem airyBridgeSum_le_of_cert (hNemes : NemesThm12)
    {a pref_ub x12 ub12 tot_ub H_ub : ℝ}
    (ha : 0 < a) (hx12_pos : 0 < x12)
    (hx12_cube : x12 ^ 3 ≤ a ^ 2 * ((3 / 2 : ℝ) * (314159 / 100000) * (47 / 4)) ^ 2 / 2)
    (hpref : Real.exp (-(a ^ 2) / 24) ≤ pref_ub)
    (hub12 : Real.exp (-x12) ≤ ub12)
    (hsum12 : (∑ j ∈ Finset.range 12,
      Real.exp (-((a ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero (j + 1)))) ≤ tot_ub)
    (hfinal : (250664 / 100000 : ℝ) * a * pref_ub *
      (tot_ub + (3 * (47 / 4 : ℝ) / (2 * x12)) * (1 + 1 / (2 * x12)) * ub12) ≤ H_ub) :
    airyBridgeSum a ≤ H_ub := by
  have hpi_lo : (314159 / 100000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_hi : Real.pi < (314160 / 100000 : ℝ) := by linarith [Real.pi_lt_d6]
  have hsqrt2pi : Real.sqrt (2 * Real.pi) ≤ (250664 / 100000 : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num <;> linarith
  -- Bound tail terms `j = k + 12`:
  have htail_pt : ∀ k : ℕ,
      Real.exp (-((a ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero (k + 12 + 1))) ≤
        Real.exp (-x12 * (((47 / 4 : ℝ) + (k : ℝ) + 1) / (47 / 4 : ℝ)) ^ ((2 : ℝ) / 3)) := by
    intro k
    apply Real.exp_le_exp.mpr
    have hN := hNemes (k + 12)
    dsimp only at hN
    set uj : ℝ := (3 * Real.pi / 2) * (((k + 12 + 1 : ℕ) : ℝ) - 1 / 4)
    have huj_ge3 : 3 ≤ uj := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      dsimp [uj]; push_cast; nlinarith
    have hpar_ge1 : 1 ≤ 1 + 5 / (48 * uj ^ 2) - 5 / (36 * uj ^ 4) := by
      have hu2 : 9 ≤ uj ^ 2 := by nlinarith
      have : 5 / (36 * uj ^ 4) ≤ 5 / (48 * uj ^ 2) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity); nlinarith
      linarith
    have hair_ge : uj ^ ((2 : ℝ) / 3) ≤ airyZero (k + 12 + 1) := by
      have hpos : 0 ≤ uj ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
      nlinarith
    set u12_lo : ℝ := (3 / 2 : ℝ) * (314159 / 100000) * (47 / 4)
    have hx12_le : x12 ≤ (a ^ 2 / 2) ^ ((1 : ℝ) / 3) * u12_lo ^ ((2 : ℝ) / 3) := by
      have hcube : ((a ^ 2 / 2) ^ ((1 : ℝ) / 3) * u12_lo ^ ((2 : ℝ) / 3)) ^ 3 = a ^ 2 * u12_lo ^ 2 / 2 := by
        rw [mul_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_natCast _ 3,
            ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by dsimp [u12_lo]; positivity)]
        norm_num; ring
      have hnn : 0 ≤ (a ^ 2 / 2) ^ ((1 : ℝ) / 3) * u12_lo ^ ((2 : ℝ) / 3) := by dsimp [u12_lo]; positivity
      set R := (a ^ 2 / 2) ^ ((1 : ℝ) / 3) * u12_lo ^ ((2 : ℝ) / 3)
      by_contra hlt
      push_neg at hlt
      have h1 : R ^ 3 < x12 ^ 3 := pow_lt_pow_left₀ hlt hnn (by norm_num)
      linarith
    have hratio_le : u12_lo * (((47 / 4 : ℝ) + (k : ℝ) + 1) / (47 / 4 : ℝ)) ≤ uj := by
      dsimp [u12_lo, uj]; push_cast
      have h1 : (3 / 2 : ℝ) * (314159 / 100000) * (47 / 4) * ((47 / 4 + (k : ℝ) + 1) / (47 / 4)) =
          (3 / 2 : ℝ) * (314159 / 100000) * ((k : ℝ) + 12 + 1 - 1 / 4) := by ring
      rw [h1]
      have hk_pos : (0 : ℝ) < (k : ℝ) + 12 + 1 - 1 / 4 := by
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
      nlinarith
    have hrpow_le : u12_lo ^ ((2 : ℝ) / 3) * (((47 / 4 : ℝ) + (k : ℝ) + 1) / (47 / 4 : ℝ)) ^ ((2 : ℝ) / 3) ≤
        uj ^ ((2 : ℝ) / 3) := by
      rw [← Real.mul_rpow (by dsimp [u12_lo]; positivity) (by positivity)]
      exact Real.rpow_le_rpow (by dsimp [u12_lo]; positivity) hratio_le (by norm_num)
    have hbound : x12 * (((47 / 4 : ℝ) + (k : ℝ) + 1) / (47 / 4 : ℝ)) ^ ((2 : ℝ) / 3) ≤
        (a ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero (k + 12 + 1) := by
      calc x12 * (((47 / 4 : ℝ) + (k : ℝ) + 1) / (47 / 4 : ℝ)) ^ ((2 : ℝ) / 3)
          ≤ ((a ^ 2 / 2) ^ ((1 : ℝ) / 3) * u12_lo ^ ((2 : ℝ) / 3)) *
              (((47 / 4 : ℝ) + (k : ℝ) + 1) / (47 / 4 : ℝ)) ^ ((2 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right hx12_le (by positivity)
        _ = (a ^ 2 / 2) ^ ((1 : ℝ) / 3) *
              (u12_lo ^ ((2 : ℝ) / 3) * (((47 / 4 : ℝ) + (k : ℝ) + 1) / (47 / 4 : ℝ)) ^ ((2 : ℝ) / 3)) := by ring
        _ ≤ (a ^ 2 / 2) ^ ((1 : ℝ) / 3) * uj ^ ((2 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
        _ ≤ (a ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero (k + 12 + 1) :=
            mul_le_mul_of_nonneg_left hair_ge (by positivity)
    linarith
  obtain ⟨htail_sumb, htail_le⟩ := airy_tail_tsum_le (u := (47 / 4 : ℝ)) (x := x12) (by norm_num) hx12_pos
  have hshift_sumb : Summable (fun k : ℕ => Real.exp (-((a ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero (k + 12 + 1)))) :=
    Summable.of_nonneg_of_le (fun _ => le_of_lt (Real.exp_pos _)) htail_pt htail_sumb
  have hall_sumb : Summable (fun j : ℕ => Real.exp (-((a ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero (j + 1)))) :=
    (summable_nat_add_iff 12).mp hshift_sumb
  have hsplit := hall_sumb.sum_add_tsum_nat_add 12
  have htsum_le :
      (∑' j : ℕ, Real.exp (-((a ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero (j + 1)))) ≤
        tot_ub + (3 * (47 / 4 : ℝ) / (2 * x12)) * (1 + 1 / (2 * x12)) * ub12 := by
    rw [← hsplit]
    have htail1 :
        (∑' k : ℕ, Real.exp (-((a ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero (k + 12 + 1)))) ≤
          (3 * (47 / 4 : ℝ) / (2 * x12)) * (1 + 1 / (2 * x12)) * ub12 :=
      le_trans (hshift_sumb.tsum_le_tsum htail_pt htail_sumb)
        (le_trans htail_le (mul_le_mul_of_nonneg_left hub12 (by positivity)))
    linarith
  unfold airyBridgeSum
  have hpref_nn : 0 ≤ Real.exp (-(a ^ 2) / 24) := le_of_lt (Real.exp_pos _)
  have hpref_ub_nn : 0 ≤ pref_ub := le_trans hpref_nn hpref
  have htsum_nn : 0 ≤ ∑' j : ℕ, Real.exp (-((a ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero (j + 1))) :=
    tsum_nonneg fun _ => le_of_lt (Real.exp_pos _)
  have hfac_le : Real.sqrt (2 * Real.pi) * a * Real.exp (-(a ^ 2) / 24) ≤
      (250664 / 100000 : ℝ) * a * pref_ub := by
    have h1 : Real.sqrt (2 * Real.pi) * a ≤ (250664 / 100000 : ℝ) * a :=
      mul_le_mul_of_nonneg_right hsqrt2pi (le_of_lt ha)
    exact mul_le_mul h1 hpref hpref_nn (by positivity)
  exact le_trans (mul_le_mul hfac_le htsum_le htsum_nn (by positivity)) hfinal

/-- Helper to certify a single term `exp(-((a²/2)^{1/3} airyZero (j+1))) ≤ q` from `x_j, v_j, s_lo`. -/
private theorem airy_one_term_ub (hNemes : NemesThm12) {a x_j v_j s_lo q : ℝ} {j : ℕ}
    (ha : 0 < a) (hx0 : 0 ≤ x_j) (hv0 : 0 ≤ v_j) (hs0 : 0 < s_lo)
    (hu3 : 3 ≤ (3 / 2 : ℝ) * (314159 / 100000) * (((j + 1 : ℕ) : ℝ) - 1 / 4))
    (hx3 : x_j ^ 3 ≤ a ^ 2 * ((3 / 2 : ℝ) * (314159 / 100000) * (((j + 1 : ℕ) : ℝ) - 1 / 4)) ^ 2 / 2)
    (hv : v_j ≤ x_j * (1 + 5 / (48 * ((3 / 2 : ℝ) * (314159 / 100000) * (((j + 1 : ℕ) : ℝ) - 1 / 4)) ^ 2) -
      5 / (36 * ((3 / 2 : ℝ) * (314159 / 100000) * (((j + 1 : ℕ) : ℝ) - 1 / 4)) ^ 4)))
    (hs : s_lo ≤ ∑ r ∈ Finset.range 8, (v_j / 32) ^ r / (Nat.factorial r : ℝ))
    (hq : 1 ≤ q * s_lo ^ 32) :
    Real.exp (-((a ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero (j + 1))) ≤ q := by
  have hpi_lo : (314159 / 100000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hjpos : (0 : ℝ) < (((j + 1 : ℕ) : ℝ) - 1 / 4) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hulo : (3 / 2 : ℝ) * (314159 / 100000) * (((j + 1 : ℕ) : ℝ) - 1 / 4) ≤
      (3 * Real.pi / 2) * (((j + 1 : ℕ) : ℝ) - 1 / 4) := by nlinarith
  have hvle := airy_term_lower hNemes ha hu3 hulo hx0 hx3 hv
  exact le_trans (Real.exp_le_exp.mpr (by linarith)) (exp_neg_le_of_taylor32 hv0 hs0 hs hq)

/-! ## 2. Exact rational Airy bounds for all three rows of §5 -/

/-- Exact rational bound for Row 1 (`C = e`, `a = 1.4894`, `b = 1.825`). -/
theorem airy_bound_1825 (hNemes : NemesThm12) :
    airyBridgeSum (14894 / 10000 : ℝ) ≤ (367859 / 1000000 : ℝ) ∧
    Real.exp 1 * airyBridgeSum (14894 / 10000 : ℝ) < 1 ∧
    (1825 / 1000 : ℝ) < Real.exp 1 / (14894 / 10000 : ℝ) := by
  have hH : airyBridgeSum (14894 / 10000 : ℝ) ≤ (367859 / 1000000 : ℝ) := by
    apply airyBridgeSum_le_of_cert hNemes
      (pref_ub := 911713320 / 1000000000) (x12 := 15037765 / 1000000)
      (ub12 := 295 / 1000000000) (tot_ub := 108073100 / 1000000000)
    · norm_num
    · norm_num
    · norm_num
    · rw [neg_div]
      exact exp_neg_le_of_taylor8 (s_lo := 1011620712 / 1000000000) (by norm_num) (by norm_num)
        (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
    · exact exp_neg_le_of_taylor32 (s_lo := 1599882385 / 1000000000) (by norm_num) (by norm_num)
        (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
    · rw [show (12 : ℕ) = 11 + 1 from rfl]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have t0 : Real.exp (-(((14894 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 1)) ≤ 88951501 / 1000000000 :=
        airy_one_term_ub hNemes (j := 0) (x_j := 2401774 / 1000000) (v_j := 2419664 / 1000000)
          (s_lo := 1078546714 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t1 : Real.exp (-(((14894 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 2)) ≤ 14529547 / 1000000000 :=
        airy_one_term_ub hNemes (j := 1) (x_j := 4225227 / 1000000) (v_j := 4231571 / 1000000)
          (s_lo := 1141378330 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t2 : Real.exp (-(((14894 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 3)) ≤ 3297710 / 1000000000 :=
        airy_one_term_ub hNemes (j := 2) (x_j := 5711013 / 1000000) (v_j := 5714527 / 1000000)
          (s_lo := 1195517288 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t3 : Real.exp (-(((14894 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 4)) ≤ 889223 / 1000000000 :=
        airy_one_term_ub hNemes (j := 3) (x_j := 7022831 / 1000000) (v_j := 7025163 / 1000000)
          (s_lo := 1245499113 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t4 : Real.exp (-(((14894 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 5)) ≤ 268340 / 1000000000 :=
        airy_one_term_ub hNemes (j := 4) (x_j := 8221552 / 1000000) (v_j := 8223256 / 1000000)
          (s_lo := 1293015063 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t5 : Real.exp (-(((14894 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 6)) ≤ 87869 / 1000000000 :=
        airy_one_term_ub hNemes (j := 5) (x_j := 9338346 / 1000000) (v_j := 9339668 / 1000000)
          (s_lo := 1338921747 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t6 : Real.exp (-(((14894 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 7)) ≤ 30649 / 1000000000 :=
        airy_one_term_ub hNemes (j := 6) (x_j := 10391875 / 1000000) (v_j := 10392943 / 1000000)
          (s_lo := 1383725454 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t7 : Real.exp (-(((14894 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 8)) ≤ 11249 / 1000000000 :=
        airy_one_term_ub hNemes (j := 7) (x_j := 11394428 / 1000000) (v_j := 11395317 / 1000000)
          (s_lo := 1427755529 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t8 : Real.exp (-(((14894 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 9)) ≤ 4307 / 1000000000 :=
        airy_one_term_ub hNemes (j := 8) (x_j := 12354640 / 1000000) (v_j := 12355396 / 1000000)
          (s_lo := 1471240785 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t9 : Real.exp (-(((14894 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 10)) ≤ 1710 / 1000000000 :=
        airy_one_term_ub hNemes (j := 9) (x_j := 13278871 / 1000000) (v_j := 13279525 / 1000000)
          (s_lo := 1514348239 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t10 : Real.exp (-(((14894 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 11)) ≤ 700 / 1000000000 :=
        airy_one_term_ub hNemes (j := 10) (x_j := 14171975 / 1000000) (v_j := 14172549 / 1000000)
          (s_lo := 1557204351 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t11 : Real.exp (-(((14894 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 12)) ≤ 295 / 1000000000 :=
        airy_one_term_ub hNemes (j := 11) (x_j := 15037765 / 1000000) (v_j := 15038275 / 1000000)
          (s_lo := 1599907883 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      linarith
    · norm_num
  have he_lt : Real.exp 1 < 2718281829 / 1000000000 := by linarith [Real.exp_one_lt_d9]
  have he_gt : 2718281828 / 1000000000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hH_nn : 0 ≤ airyBridgeSum (14894 / 10000 : ℝ) := by
    unfold airyBridgeSum
    exact mul_nonneg (by positivity) (tsum_nonneg fun _ => le_of_lt (Real.exp_pos _))
  refine ⟨hH, ?_, ?_⟩
  · calc Real.exp 1 * airyBridgeSum (14894 / 10000 : ℝ)
        ≤ Real.exp 1 * (367859 / 1000000 : ℝ) := mul_le_mul_of_nonneg_left hH (le_of_lt (Real.exp_pos 1))
      _ < (2718281829 / 1000000000 : ℝ) * (367859 / 1000000 : ℝ) := by nlinarith
      _ < 1 := by norm_num
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 14894 / 10000)]
    linarith

/-- Exact rational bound for Row 2 (`C = 2e / √3`, `a = 1.6882`, `b = 1.610`). -/
theorem airy_bound_1610 (hNemes : NemesThm12) :
    airyBridgeSum (16882 / 10000 : ℝ) ≤ (318562 / 1000000 : ℝ) ∧
    (2 * Real.exp 1 / Real.sqrt 3) * airyBridgeSum (16882 / 10000 : ℝ) < 1 ∧
    (1610 / 1000 : ℝ) < Real.exp 1 / (16882 / 10000 : ℝ) := by
  have hH : airyBridgeSum (16882 / 10000 : ℝ) ≤ (318562 / 1000000 : ℝ) := by
    apply airyBridgeSum_le_of_cert hNemes
      (pref_ub := 888029071 / 1000000000) (x12 := 16347763 / 1000000)
      (ub12 := 80 / 1000000000) (tot_ub := 84771423 / 1000000000)
    · norm_num
    · norm_num
    · norm_num
    · rw [neg_div]
      exact exp_neg_le_of_taylor8 (s_lo := 1014954567 / 1000000000) (by norm_num) (by norm_num)
        (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
    · exact exp_neg_le_of_taylor32 (s_lo := 1666736496 / 1000000000) (by norm_num) (by norm_num)
        (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
    · rw [show (12 : ℕ) = 11 + 1 from rfl]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have t0 : Real.exp (-(((16882 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 1)) ≤ 72045965 / 1000000000 :=
        airy_one_term_ub hNemes (j := 0) (x_j := 2611002 / 1000000) (v_j := 2630451 / 1000000)
          (s_lo := 1085674652 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t1 : Real.exp (-(((16882 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 2)) ≤ 10049826 / 1000000000 :=
        airy_one_term_ub hNemes (j := 1) (x_j := 4593303 / 1000000) (v_j := 4600200 / 1000000)
          (s_lo := 1154602639 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t2 : Real.exp (-(((16882 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 3)) ≤ 2004538 / 1000000000 :=
        airy_one_term_ub hNemes (j := 2) (x_j := 6208522 / 1000000) (v_j := 6212342 / 1000000)
          (s_lo := 1214261031 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t3 : Real.exp (-(((16882 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 4)) ≤ 482200 / 1000000000 :=
        airy_one_term_ub hNemes (j := 3) (x_j := 7634617 / 1000000) (v_j := 7637152 / 1000000)
          (s_lo := 1269548086 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t4 : Real.exp (-(((16882 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 5)) ≤ 131092 / 1000000000 :=
        airy_one_term_ub hNemes (j := 4) (x_j := 8937763 / 1000000) (v_j := 8939616 / 1000000)
          (s_lo := 1322287246 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t5 : Real.exp (-(((16882 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 6)) ≤ 38949 / 1000000000 :=
        airy_one_term_ub hNemes (j := 5) (x_j := 10151845 / 1000000) (v_j := 10153282 / 1000000)
          (s_lo := 1373400883 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t6 : Real.exp (-(((16882 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 7)) ≤ 12394 / 1000000000 :=
        airy_one_term_ub hNemes (j := 6) (x_j := 11297151 / 1000000) (v_j := 11298312 / 1000000)
          (s_lo := 1423433976 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t7 : Real.exp (-(((16882 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 8)) ≤ 4169 / 1000000000 :=
        airy_one_term_ub hNemes (j := 7) (x_j := 12387041 / 1000000) (v_j := 12388007 / 1000000)
          (s_lo := 1472740881 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t8 : Real.exp (-(((16882 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 9)) ≤ 1468 / 1000000000 :=
        airy_one_term_ub hNemes (j := 8) (x_j := 13430900 / 1000000) (v_j := 13431722 / 1000000)
          (s_lo := 1521567869 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t9 : Real.exp (-(((16882 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 10)) ≤ 538 / 1000000000 :=
        airy_one_term_ub hNemes (j := 9) (x_j := 14435644 / 1000000) (v_j := 14436355 / 1000000)
          (s_lo := 1570094902 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t10 : Real.exp (-(((16882 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 11)) ≤ 204 / 1000000000 :=
        airy_one_term_ub hNemes (j := 10) (x_j := 15406550 / 1000000) (v_j := 15407175 / 1000000)
          (s_lo := 1618458530 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t11 : Real.exp (-(((16882 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 12)) ≤ 80 / 1000000000 :=
        airy_one_term_ub hNemes (j := 11) (x_j := 16347763 / 1000000) (v_j := 16348318 / 1000000)
          (s_lo := 1666765403 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      linarith
    · norm_num
  have he_lt : Real.exp 1 < 2718281829 / 1000000000 := by linarith [Real.exp_one_lt_d9]
  have he_gt : 2718281828 / 1000000000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hsqrt3_gt : (173205 / 100000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine ⟨hH, ?_, ?_⟩
  · have hC_lt : 2 * Real.exp 1 / Real.sqrt 3 < 2 * (2718281829 / 1000000000 : ℝ) / (173205 / 100000 : ℝ) := by
      have h1 : 2 * Real.exp 1 < 2 * (2718281829 / 1000000000 : ℝ) := by linarith
      calc 2 * Real.exp 1 / Real.sqrt 3
          < (2 * (2718281829 / 1000000000 : ℝ)) / Real.sqrt 3 := div_lt_div_of_pos_right h1 (by positivity)
        _ < (2 * (2718281829 / 1000000000 : ℝ)) / (173205 / 100000 : ℝ) :=
          div_lt_div_of_pos_left (by norm_num) (by norm_num) hsqrt3_gt
    calc (2 * Real.exp 1 / Real.sqrt 3) * airyBridgeSum (16882 / 10000 : ℝ)
        ≤ (2 * Real.exp 1 / Real.sqrt 3) * (318562 / 1000000 : ℝ) :=
          mul_le_mul_of_nonneg_left hH (by positivity)
      _ < (2 * (2718281829 / 1000000000 : ℝ) / (173205 / 100000 : ℝ)) * (318562 / 1000000 : ℝ) := by nlinarith
      _ < 1 := by norm_num
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 16882 / 10000)]; linarith

/-- Exact rational bound for Row 3 (`C = e² / 2`, `a = 1.9100`, `b = 1.423`). -/
theorem airy_bound_1423 (hNemes : NemesThm12) :
    airyBridgeSum (19100 / 10000 : ℝ) ≤ (270516 / 1000000 : ℝ) ∧
    (Real.exp 1 ^ 2 / 2) * airyBridgeSum (19100 / 10000 : ℝ) < 1 ∧
    (1423 / 1000 : ℝ) < Real.exp 1 / (19100 / 10000 : ℝ) := by
  have hH : airyBridgeSum (19100 / 10000 : ℝ) ≤ (270516 / 1000000 : ℝ) := by
    apply airyBridgeSum_le_of_cert hNemes
      (pref_ub := 858984705 / 1000000000) (x12 := 17749985 / 1000000)
      (ub12 := 20 / 1000000000) (tot_ub := 65778139 / 1000000000)
    · norm_num
    · norm_num
    · norm_num
    · rw [neg_div]
      exact exp_neg_le_of_taylor8 (s_lo := 1019182179 / 1000000000) (by norm_num) (by norm_num)
        (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
    · exact exp_neg_le_of_taylor32 (s_lo := 1741395660 / 1000000000) (by norm_num) (by norm_num)
        (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
    · rw [show (12 : ℕ) = 11 + 1 from rfl]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have t0 : Real.exp (-(((19100 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 1)) ≤ 57493925 / 1000000000 :=
        airy_one_term_ub hNemes (j := 0) (x_j := 2834959 / 1000000) (v_j := 2856076 / 1000000)
          (s_lo := 1093356557 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t1 : Real.exp (-(((19100 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 2)) ≤ 6773212 / 1000000000 :=
        airy_one_term_ub hNemes (j := 1) (x_j := 4987291 / 1000000) (v_j := 4994780 / 1000000)
          (s_lo := 1168927749 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t2 : Real.exp (-(((19100 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 3)) ≤ 1176510 / 1000000000 :=
        airy_one_term_ub hNemes (j := 2) (x_j := 6741055 / 1000000) (v_j := 6745203 / 1000000)
          (s_lo := 1234650079 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t3 : Real.exp (-(((19100 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 4)) ≤ 250457 / 1000000000 :=
        airy_one_term_ub hNemes (j := 3) (x_j := 8289473 / 1000000) (v_j := 8292226 / 1000000)
          (s_lo := 1295804920 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t4 : Real.exp (-(((19100 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 5)) ≤ 60893 / 1000000000 :=
        airy_one_term_ub hNemes (j := 4) (x_j := 9704395 / 1000000) (v_j := 9706407 / 1000000)
          (s_lo := 1354354852 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t5 : Real.exp (-(((19100 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 6)) ≤ 16303 / 1000000000 :=
        airy_one_term_ub hNemes (j := 5) (x_j := 11022615 / 1000000) (v_j := 11024176 / 1000000)
          (s_lo := 1411291858 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t6 : Real.exp (-(((19100 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 7)) ≤ 4703 / 1000000000 :=
        airy_one_term_ub hNemes (j := 6) (x_j := 12266159 / 1000000) (v_j := 12267420 / 1000000)
          (s_lo := 1467201532 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t7 : Real.exp (-(((19100 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 8)) ≤ 1441 / 1000000000 :=
        airy_one_term_ub hNemes (j := 7) (x_j := 13449533 / 1000000) (v_j := 13450582 / 1000000)
          (s_lo := 1522464907 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t8 : Real.exp (-(((19100 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 9)) ≤ 464 / 1000000000 :=
        airy_one_term_ub hNemes (j := 8) (x_j := 14582930 / 1000000) (v_j := 14583822 / 1000000)
          (s_lo := 1577347133 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t9 : Real.exp (-(((19100 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 10)) ≤ 156 / 1000000000 :=
        airy_one_term_ub hNemes (j := 9) (x_j := 15673855 / 1000000) (v_j := 15674627 / 1000000)
          (s_lo := 1632042079 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t10 : Real.exp (-(((19100 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 11)) ≤ 55 / 1000000000 :=
        airy_one_term_ub hNemes (j := 10) (x_j := 16728040 / 1000000) (v_j := 16728718 / 1000000)
          (s_lo := 1686697289 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      have t11 : Real.exp (-(((19100 / 10000 : ℝ) ^ 2 / 2) ^ ((1 : ℝ) / 3) * airyZero 12)) ≤ 20 / 1000000000 :=
        airy_one_term_ub hNemes (j := 11) (x_j := 17749985 / 1000000) (v_j := 17750587 / 1000000)
          (s_lo := 1741428420 / 1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      linarith
    · norm_num
  have he_lt : Real.exp 1 < 2718281829 / 1000000000 := by linarith [Real.exp_one_lt_d9]
  have he_gt : 2718281828 / 1000000000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  refine ⟨hH, ?_, ?_⟩
  · have hC_lt : Real.exp 1 ^ 2 / 2 < (2718281829 / 1000000000 : ℝ) ^ 2 / 2 := by
      have : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith
    calc (Real.exp 1 ^ 2 / 2) * airyBridgeSum (19100 / 10000 : ℝ)
        ≤ (Real.exp 1 ^ 2 / 2) * (270516 / 1000000 : ℝ) :=
          mul_le_mul_of_nonneg_left hH (by positivity)
      _ < ((2718281829 / 1000000000 : ℝ) ^ 2 / 2) * (270516 / 1000000 : ℝ) := by nlinarith
      _ < 1 := by norm_num
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 19100 / 10000)]; linarith

/-! ## 3. Exact Weyl radius-energy identity and Stirling asymptotics -/

/-- Exact Weyl radius-energy identity: at `E_n = polyaWeylEnergy d V n` with `V = vol U > 0`,
`volRadius U * √E_n = 2 * Γ(1 + d/2)^{2/d} * n^{1/d}`. -/
theorem volRadius_mul_sqrt_polyaWeylEnergy {d : ℕ} (hd : 1 ≤ d)
    {U : Set (Euc d)} (hU : IsFiniteVolOpen U) {n : ℕ} (hn : 1 ≤ n) :
    volRadius U * Real.sqrt (polyaWeylEnergy d (vol U) n) =
      2 * (Real.Gamma (1 + (d : ℝ) / 2)) ^ ((2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hV_pos : 0 < vol U := ENNReal.toReal_pos (ne_of_gt hU.2.1) (ne_of_lt hU.2.2)
  have hω_pos : 0 < unitBallVol d := unitBallVol_pos hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Compute `unitBallVol d = √π ^ d / Γ(1 + d/2)`:
  have hω_eq : unitBallVol d = √Real.pi ^ d / Real.Gamma (1 + (d : ℝ) / 2) := by
    unfold unitBallVol
    rw [EuclideanSpace.volume_ball]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
    have hpos : 0 < √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) :=
      div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d) (Real.Gamma_pos_of_pos (by positivity))
    rw [ENNReal.toReal_ofReal (le_of_lt hpos), add_comm 1]
  unfold volRadius polyaWeylEnergy
  rw [Real.sqrt_mul (by positivity),
      show Real.sqrt (4 * Real.pi ^ 2) = 2 * Real.pi by
        rw [show (4 * Real.pi ^ 2 : ℝ) = (2 * Real.pi) ^ 2 by ring, Real.sqrt_sq (by positivity)],
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      show (2 : ℝ) / (d : ℝ) * (1 / 2) = 1 / (d : ℝ) by ring]
  have hmul : (vol U / unitBallVol d) ^ (1 / (d : ℝ)) * ((n : ℝ) / (unitBallVol d * vol U)) ^ (1 / (d : ℝ)) =
      ((n : ℝ) / (unitBallVol d) ^ 2) ^ (1 / (d : ℝ)) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp [ne_of_gt hV_pos, ne_of_gt hω_pos]
  calc (vol U / unitBallVol d) ^ (1 / (d : ℝ)) *
        (2 * Real.pi * ((n : ℝ) / (unitBallVol d * vol U)) ^ (1 / (d : ℝ)))
      = 2 * Real.pi * ((vol U / unitBallVol d) ^ (1 / (d : ℝ)) *
          ((n : ℝ) / (unitBallVol d * vol U)) ^ (1 / (d : ℝ))) := by ring
    _ = 2 * Real.pi * ((n : ℝ) / (unitBallVol d) ^ 2) ^ (1 / (d : ℝ)) := by rw [hmul]
    _ = 2 * Real.pi * ((n : ℝ) ^ (1 / (d : ℝ)) / ((unitBallVol d) ^ 2) ^ (1 / (d : ℝ))) := by
        rw [Real.div_rpow (le_of_lt hn_pos) (sq_nonneg _)]
    _ = 2 * (Real.pi / (unitBallVol d) ^ ((2 : ℝ) / (d : ℝ))) * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
        rw [← Real.rpow_natCast (unitBallVol d) 2, ← Real.rpow_mul (le_of_lt hω_pos)]
        push_cast; ring
    _ = 2 * (Real.Gamma (1 + (d : ℝ) / 2)) ^ ((2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
        congr 2
        rw [hω_eq, Real.div_rpow (pow_nonneg (Real.sqrt_nonneg _) d)
              (le_of_lt (Real.Gamma_pos_of_pos (by positivity)))]
        have hpi_pow : (√Real.pi ^ d) ^ ((2 : ℝ) / (d : ℝ)) = Real.pi := by
          rw [← Real.rpow_natCast (√Real.pi) d, ← Real.rpow_mul (Real.sqrt_nonneg _)]
          have hdne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
          have : (d : ℝ) * (2 / (d : ℝ)) = (2 : ℕ) := by push_cast; field_simp
          rw [this, Real.rpow_natCast, Real.sq_sqrt (le_of_lt Real.pi_pos)]
        rw [hpi_pow, div_div_eq_mul_div, mul_div_cancel_left₀ _ (ne_of_gt Real.pi_pos)]

/-- Stirling limit for factorials: `(k!)^{1/k} / k → e^{-1}` as `k → ∞`. -/
private theorem tendsto_factorial_root_div :
    Tendsto (fun k : ℕ => ((Nat.factorial k : ℝ) ^ ((1 : ℝ) / (k : ℝ))) / (k : ℝ))
      atTop (nhds (Real.exp (-1))) := by
  have hst := Stirling.tendsto_stirlingSeq_sqrt_pi
  -- From `stirlingSeq k = k! / (√(2 k) (k / e)^k) → √π`, we get
  -- `(k!)^{1/k} / k = e^{-1} * (√(2 k) * stirlingSeq k)^{1/k} → e^{-1} * 1 = e^{-1}`!
  have hcongr : ∀ᶠ k : ℕ in atTop,
      ((Nat.factorial k : ℝ) ^ ((1 : ℝ) / (k : ℝ))) / (k : ℝ) =
        Real.exp (-1) * (Real.sqrt (2 * (k : ℝ)) * Stirling.stirlingSeq k) ^ ((1 : ℝ) / (k : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1,
      hst.eventually (Ioi_mem_nhds (show (0 : ℝ) < Real.sqrt Real.pi by positivity))] with k hk hpos
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hfac_eq : (Nat.factorial k : ℝ) =
        Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k * Stirling.stirlingSeq k := by
      unfold Stirling.stirlingSeq
      have hden : Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k ≠ 0 := by positivity
      field_simp [hden]
    rw [show Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k * Stirling.stirlingSeq k =
        ((k : ℝ) / Real.exp 1) ^ k * (Real.sqrt (2 * (k : ℝ)) * Stirling.stirlingSeq k) by ring] at hfac_eq
    rw [hfac_eq, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast ((k : ℝ) / Real.exp 1) k,
        ← Real.rpow_mul (by positivity),
        show (k : ℝ) * (1 / (k : ℝ)) = 1 by field_simp, Real.rpow_one, Real.exp_neg]
    field_simp [ne_of_gt hk_pos]
  rw [tendsto_congr' hcongr]
  -- Show `(√(2 k) * stirlingSeq k)^{1/k} → 1` by taking `log`: `(1/k) log(√(2k) * stirlingSeq k) → 0`!
  have hpow1 : Tendsto (fun k : ℕ => (Real.sqrt (2 * (k : ℝ)) * Stirling.stirlingSeq k) ^ ((1 : ℝ) / (k : ℝ)))
      atTop (nhds 1) := by
    have hlog0 : Tendsto (fun k : ℕ =>
        (1 / (k : ℝ)) * Real.log (Real.sqrt (2 * (k : ℝ)) * Stirling.stirlingSeq k)) atTop (nhds 0) := by
      have hsplit : ∀ᶠ k : ℕ in atTop,
          (1 / (k : ℝ)) * Real.log (Real.sqrt (2 * (k : ℝ)) * Stirling.stirlingSeq k) =
            (1 / 2) * (Real.log (2 * (k : ℝ)) / (k : ℝ)) +
            (1 / (k : ℝ)) * Real.log (Stirling.stirlingSeq k) := by
        filter_upwards [Filter.eventually_ge_atTop 1,
          hst.eventually (Ioi_mem_nhds (show (0 : ℝ) < Real.sqrt Real.pi by positivity))] with k hk hpos
        rw [Real.log_mul (by positivity) (ne_of_gt hpos), Real.log_sqrt (by positivity)]
        ring
      rw [tendsto_congr' hsplit]
      have h1 : Tendsto (fun k : ℕ => Real.log (2 * (k : ℝ)) / (k : ℝ)) atTop (nhds 0) := by
        have hlogx := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
        have h2k : Tendsto (fun k : ℕ => 2 * (k : ℝ)) atTop atTop :=
          Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
        have hcomp := hlogx.comp h2k
        have hrew : ∀ k : ℕ, Real.log (2 * (k : ℝ)) / (k : ℝ) =
            2 * (Real.log (2 * (k : ℝ)) ^ 1 / (1 * (2 * (k : ℝ)) + 0)) := by
          intro k; simp; ring
        simp_rw [hrew]
        simpa [Function.comp_def] using (tendsto_const_nhds (x := (2 : ℝ))).mul hcomp
      have h2 : Tendsto (fun k : ℕ => (1 / (k : ℝ)) * Real.log (Stirling.stirlingSeq k)) atTop (nhds 0) := by
        have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) atTop (nhds 0) := by
          simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have hls : Tendsto (fun k : ℕ => Real.log (Stirling.stirlingSeq k)) atTop (nhds (Real.log (Real.sqrt Real.pi))) :=
          (Real.continuousAt_log (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))).tendsto.comp hst
        simpa [Function.comp_def] using hinv.mul hls
      simpa using ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul h1).add h2
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog0
    rw [Real.exp_zero] at hexp
    refine hexp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1,
      hst.eventually (Ioi_mem_nhds (show (0 : ℝ) < Real.sqrt Real.pi by positivity))] with k hk hpos
    have hprod_pos : 0 < Real.sqrt (2 * (k : ℝ)) * Stirling.stirlingSeq k := by positivity
    change Real.exp (1 / (k : ℝ) * Real.log (Real.sqrt (2 * (k : ℝ)) * Stirling.stirlingSeq k)) =
      (Real.sqrt (2 * (k : ℝ)) * Stirling.stirlingSeq k) ^ (1 / (k : ℝ))
    rw [Real.rpow_def_of_pos hprod_pos, mul_comm]
  simpa using (tendsto_const_nhds (x := Real.exp (-1))).mul hpow1

/-- Elementary induction: for every `k ≥ 1`, `k! ≤ Γ(k + 3/2) ≤ (k + 1)!`. -/
private theorem factorial_le_gamma_half_le (k : ℕ) (hk : 1 ≤ k) :
    (Nat.factorial k : ℝ) ≤ Real.Gamma ((k : ℝ) + 3 / 2) ∧
    Real.Gamma ((k : ℝ) + 3 / 2) ≤ (Nat.factorial (k + 1) : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hG : Real.Gamma ((1 : ℕ) + 3 / 2 : ℝ) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
      have h1 : (1 : ℝ) + 3 / 2 = (3 / 2 : ℝ) + 1 := by norm_num
      have h2 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
      simp only [Nat.cast_one]
      rw [h1, Real.Gamma_add_one (by norm_num), h2, Real.Gamma_add_one (by norm_num),
          Real.Gamma_one_half_eq]
      ring
    rw [hG]
    have hpi_lo : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    have hpi_hi : Real.pi < (4 : ℝ) := by linarith [Real.pi_lt_four]
    have hs_lo : (4 / 3 : ℝ) ≤ Real.sqrt Real.pi := by
      rw [Real.le_sqrt (by norm_num) (le_of_lt Real.pi_pos)]; nlinarith
    have hs_hi : Real.sqrt Real.pi ≤ 2 := by
      rw [Real.sqrt_le_iff]; constructor <;> linarith
    simp [Nat.factorial]
    constructor <;> nlinarith
  | succ k hk ih =>
    have hG : Real.Gamma (((k + 1 : ℕ) : ℝ) + 3 / 2) =
        ((k : ℝ) + 3 / 2) * Real.Gamma ((k : ℝ) + 3 / 2) := by
      have h1 : ((k + 1 : ℕ) : ℝ) + 3 / 2 = ((k : ℝ) + 3 / 2) + 1 := by push_cast; ring
      rw [h1, Real.Gamma_add_one (by positivity)]
    rw [hG, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have hG_nn : 0 ≤ Real.Gamma ((k : ℝ) + 3 / 2) := le_of_lt (Real.Gamma_pos_of_pos (by positivity))
    constructor
    · exact mul_le_mul (by linarith) ih.1 (by positivity) (by positivity)
    · exact mul_le_mul (by linarith) ih.2 hG_nn (by positivity)

/-- For every `d ≥ 4`, `(d/2)! ≤ Γ(1 + d/2) ≤ (d/2 + 1)!`. -/
private theorem gamma_half_sandwich {d : ℕ} (hd : 4 ≤ d) :
    (Nat.factorial (d / 2) : ℝ) ≤ Real.Gamma (1 + (d : ℝ) / 2) ∧
    Real.Gamma (1 + (d : ℝ) / 2) ≤ (Nat.factorial (d / 2 + 1) : ℝ) := by
  set k := d / 2
  have hk2 : 2 ≤ k := by omega
  rcases Nat.even_or_odd' d with ⟨m, rfl | rfl⟩
  · have hkm : k = m := by dsimp [k]; omega
    rw [hkm]
    have h1 : (1 : ℝ) + ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) + 1 := by push_cast; ring
    rw [h1, Real.Gamma_nat_eq_factorial]
    refine ⟨le_refl _, ?_⟩
    exact_mod_cast Nat.factorial_le (by omega)
  · have hkm : k = m := by dsimp [k]; omega
    rw [hkm]
    have h1 : (1 : ℝ) + ((2 * m + 1 : ℕ) : ℝ) / 2 = (m : ℝ) + 3 / 2 := by push_cast; ring
    rw [h1]
    exact factorial_le_gamma_half_le m (by omega)

/-- Stirling limit for the Gamma factor: `2 Γ(1 + d/2)^{2/d} / d → e^{-1}` as `d → ∞`. -/
theorem stirling_gamma_ratio_tendsto :
    Tendsto (fun d : ℕ => 2 * (Real.Gamma (1 + (d : ℝ) / 2)) ^ ((2 : ℝ) / (d : ℝ)) / (d : ℝ))
      atTop (nhds (Real.exp (-1))) := by
  have hlog_fac : Tendsto (fun k : ℕ => Real.log (Nat.factorial k : ℝ) / (k : ℝ) - Real.log (k : ℝ))
      atTop (nhds (-1)) := by
    have h1 := (Real.continuousAt_log (ne_of_gt (Real.exp_pos (-1)))).tendsto.comp tendsto_factorial_root_div
    rw [Real.log_exp] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    simp only [Function.comp_def]
    rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hfac_pos _)) (ne_of_gt hk_pos),
        Real.log_rpow hfac_pos, one_div_mul_eq_div]
  have hlog_div_k : Tendsto (fun k : ℕ => Real.log (k : ℝ) / (k : ℝ)) atTop (nhds 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h
  have hlog_fac_k2 : Tendsto (fun k : ℕ => Real.log (Nat.factorial k : ℝ) / ((k : ℝ) ^ 2)) atTop (nhds 0) := by
    have hcongr : ∀ᶠ k : ℕ in atTop,
        Real.log (Nat.factorial k : ℝ) / ((k : ℝ) ^ 2) =
          (Real.log (Nat.factorial k : ℝ) / (k : ℝ) - Real.log (k : ℝ)) / (k : ℝ) +
            Real.log (k : ℝ) / (k : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      field_simp [hk_ne]; ring
    rw [tendsto_congr' hcongr]
    have h1 : Tendsto (fun k : ℕ => (Real.log (Nat.factorial k : ℝ) / (k : ℝ) - Real.log (k : ℝ)) / (k : ℝ))
        atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using hlog_fac.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa using h1.add hlog_div_k
  have hL : Tendsto (fun d : ℕ => (2 / (d : ℝ)) * Real.log (Real.Gamma (1 + (d : ℝ) / 2)) - Real.log ((d : ℝ) / 2))
      atTop (nhds (-1)) := by
    have hdiv2 : Tendsto (fun d : ℕ => d / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun d hd => by omega⟩
    have hdiv2_succ : Tendsto (fun d : ℕ => d / 2 + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp hdiv2
    let loL : ℕ → ℝ := fun d =>
      (Real.log (Nat.factorial (d / 2) : ℝ) / ((d / 2 : ℕ) : ℝ) - Real.log ((d / 2 : ℕ) : ℝ)) -
      Real.log (Nat.factorial (d / 2) : ℝ) / (((d / 2 : ℕ) : ℝ) ^ 2) -
      Real.log (1 + 1 / ((d / 2 : ℕ) : ℝ))
    let hiL : ℕ → ℝ := fun d =>
      (Real.log (Nat.factorial (d / 2 + 1) : ℝ) / ((d / 2 + 1 : ℕ) : ℝ) - Real.log ((d / 2 + 1 : ℕ) : ℝ)) +
      Real.log (Nat.factorial (d / 2 + 1) : ℝ) / (((d / 2 : ℕ) : ℝ) ^ 2) +
      Real.log (1 + 1 / ((d / 2 : ℕ) : ℝ))
    have h1inv : Tendsto (fun d : ℕ => (1 : ℝ) + 1 / ((d / 2 : ℕ) : ℝ)) atTop (nhds 1) := by
      have h0 : Tendsto (fun d : ℕ => ((d / 2 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hdiv2)
      simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    have hlog1 : Tendsto (fun d : ℕ => Real.log (1 + 1 / ((d / 2 : ℕ) : ℝ))) atTop (nhds 0) := by
      have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp h1inv
      simpa [Function.comp_def, Real.log_one] using hcomp
    have hlo_lim : Tendsto loL atTop (nhds (-1)) := by
      have h1 := hlog_fac.comp hdiv2
      have h2 := hlog_fac_k2.comp hdiv2
      simpa [loL, Function.comp_def] using (h1.sub h2).sub hlog1
    have hhi_lim : Tendsto hiL atTop (nhds (-1)) := by
      have h1 := hlog_fac.comp hdiv2_succ
      have h2 : Tendsto (fun d : ℕ => Real.log (Nat.factorial (d / 2 + 1) : ℝ) / (((d / 2 : ℕ) : ℝ) ^ 2))
          atTop (nhds 0) := by
        have hcongr : ∀ᶠ d : ℕ in atTop,
            Real.log (Nat.factorial (d / 2 + 1) : ℝ) / (((d / 2 : ℕ) : ℝ) ^ 2) =
              (Real.log (Nat.factorial (d / 2 + 1) : ℝ) / (((d / 2 + 1 : ℕ) : ℝ) ^ 2)) *
                ((((d / 2 + 1 : ℕ) : ℝ) / ((d / 2 : ℕ) : ℝ)) ^ 2) := by
          filter_upwards [Filter.eventually_ge_atTop 4] with d hd
          have hk_ne : ((d / 2 : ℕ) : ℝ) ≠ 0 := by
            have : 2 ≤ d / 2 := by omega
            positivity
          have hk1_ne : ((d / 2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hk_ne, hk1_ne]
        rw [tendsto_congr' hcongr]
        have hr : Tendsto (fun d : ℕ => ((d / 2 + 1 : ℕ) : ℝ) / ((d / 2 : ℕ) : ℝ)) atTop (nhds 1) := by
          have hc : ∀ᶠ d : ℕ in atTop, ((d / 2 + 1 : ℕ) : ℝ) / ((d / 2 : ℕ) : ℝ) = 1 + 1 / ((d / 2 : ℕ) : ℝ) := by
            filter_upwards [Filter.eventually_ge_atTop 4] with d hd
            have hk_ne : ((d / 2 : ℕ) : ℝ) ≠ 0 := by
              have : 2 ≤ d / 2 := by omega
              positivity
            push_cast; field_simp [hk_ne]
          rw [tendsto_congr' hc]
          exact h1inv
        simpa [Function.comp_def] using (hlog_fac_k2.comp hdiv2_succ).mul (hr.pow 2)
      simpa [hiL, Function.comp_def] using (h1.add h2).add hlog1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 4] with d hd
      set k := d / 2
      have hk2 : 2 ≤ k := by omega
      have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hk_le_d2 : (k : ℝ) ≤ (d : ℝ) / 2 := by
        have : 2 * k ≤ d := Nat.mul_div_le d 2
        have : (2 * k : ℝ) ≤ (d : ℝ) := by exact_mod_cast this
        linarith
      have hd2_le_k1 : (d : ℝ) / 2 ≤ (k : ℝ) + 1 := by
        have : d ≤ 2 * k + 1 := by omega
        have : (d : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast this
        linarith
      have hG_ge : (Nat.factorial k : ℝ) ≤ Real.Gamma (1 + (d : ℝ) / 2) := (gamma_half_sandwich hd).1
      have hlog_ge : Real.log (Nat.factorial k : ℝ) ≤ Real.log (Real.Gamma (1 + (d : ℝ) / 2)) :=
        Real.log_le_log (by positivity) hG_ge
      have hlog_fac_nn : 0 ≤ Real.log (Nat.factorial k : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.factorial_pos k)
      have hcoeff_diff : 1 / (k : ℝ) - 1 / ((k : ℝ) ^ 2) ≤ 2 / (d : ℝ) := by
        have h1 : (2 : ℝ) / (d : ℝ) ≥ 1 / ((k : ℝ) + 1) := by
          rw [ge_iff_le, div_le_div_iff₀ (by positivity) hd_pos]; linarith
        have h2 : 1 / (k : ℝ) - 1 / ((k : ℝ) ^ 2) ≤ 1 / ((k : ℝ) + 1) := by
          rw [div_sub_div _ _ (ne_of_gt hk_pos) (pow_ne_zero 2 (ne_of_gt hk_pos)),
              div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      have hlog_d2 : Real.log ((d : ℝ) / 2) ≤ Real.log (k : ℝ) + Real.log (1 + 1 / (k : ℝ)) := by
        rw [← Real.log_mul (ne_of_gt hk_pos) (by positivity)]
        apply Real.log_le_log (by positivity)
        have : (k : ℝ) * (1 + 1 / (k : ℝ)) = (k : ℝ) + 1 := by field_simp
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcoeff_diff hlog_fac_nn
      have hmul2 := mul_le_mul_of_nonneg_left hlog_ge (by positivity : (0 : ℝ) ≤ 2 / (d : ℝ))
      dsimp [loL, k] at *
      have hrew : (1 / (k : ℝ) - 1 / (k : ℝ) ^ 2) * Real.log (Nat.factorial k : ℝ) =
          Real.log (Nat.factorial k : ℝ) / (k : ℝ) - Real.log (Nat.factorial k : ℝ) / (k : ℝ) ^ 2 := by ring
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 4] with d hd
      set k := d / 2
      have hk2 : 2 ≤ k := by omega
      have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
      have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
      have hk_le_d2 : (k : ℝ) ≤ (d : ℝ) / 2 := by
        have : 2 * k ≤ d := Nat.mul_div_le d 2
        have : (2 * k : ℝ) ≤ (d : ℝ) := by exact_mod_cast this
        linarith
      have hd2_le_k1 : (d : ℝ) / 2 ≤ (k : ℝ) + 1 := by
        have : d ≤ 2 * k + 1 := by omega
        have : (d : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast this
        linarith
      have hG_le : Real.Gamma (1 + (d : ℝ) / 2) ≤ (Nat.factorial (k + 1) : ℝ) := (gamma_half_sandwich hd).2
      have hlog_le : Real.log (Real.Gamma (1 + (d : ℝ) / 2)) ≤ Real.log (Nat.factorial (k + 1) : ℝ) :=
        Real.log_le_log (Real.Gamma_pos_of_pos (by positivity)) hG_le
      have hlog_fac_nn : 0 ≤ Real.log (Nat.factorial (k + 1) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.factorial_pos (k + 1))
      have hcoeff : 2 / (d : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) + 1 / ((k : ℝ) ^ 2) := by
        have h1 : 2 / (d : ℝ) ≤ 1 / (k : ℝ) := by
          rw [div_le_div_iff₀ hd_pos hk_pos]; linarith
        have h2 : 1 / (k : ℝ) ≤ 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) ^ 2) := by
          rw [div_add_div _ _ (by positivity) (pow_ne_zero 2 (ne_of_gt hk_pos)),
              div_le_div_iff₀ hk_pos (by positivity)]
          nlinarith
        push_cast; linarith
      have hlog_d2 : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (1 + 1 / (k : ℝ)) ≤ Real.log ((d : ℝ) / 2) := by
        have h1 : Real.log ((k + 1 : ℕ) : ℝ) = Real.log (k : ℝ) + Real.log (1 + 1 / (k : ℝ)) := by
          rw [← Real.log_mul (ne_of_gt hk_pos) (by positivity)]
          congr 1; push_cast; field_simp
        have h2 : Real.log (k : ℝ) ≤ Real.log ((d : ℝ) / 2) := Real.log_le_log hk_pos hk_le_d2
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcoeff hlog_fac_nn
      have hmul2 := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 2 / (d : ℝ))
      dsimp [hiL, k] at *
      have hrew : (1 / ((k + 1 : ℕ) : ℝ) + 1 / (k : ℝ) ^ 2) * Real.log (Nat.factorial (k + 1) : ℝ) =
          Real.log (Nat.factorial (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) +
          Real.log (Nat.factorial (k + 1) : ℝ) / (k : ℝ) ^ 2 := by ring
      linarith
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hL
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hG_pos : 0 < Real.Gamma (1 + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  simp only [Function.comp_def]
  rw [Real.exp_sub, Real.exp_log (by positivity : 0 < (d : ℝ) / 2),
      Real.rpow_def_of_pos hG_pos, mul_comm (Real.log _)]
  field_simp [ne_of_gt hd_pos]

/-! ## 4. Rank-to-energy conversions for Theorems 1.1, 6.1, and 7.1 -/

/-- Rank-to-energy conversion for Theorem 1.1 (`(b √d)^d`). -/
theorem weyl_radius_energy_le_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hba : b < Real.exp 1 / a) :
    ∃ d0 : ℕ, 2 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ (U : Set (Euc d)), IsFiniteVolOpen U →
        ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (b * Real.sqrt (d : ℝ)) ^ d →
          volRadius U * Real.sqrt (polyaWeylEnergy d (vol U) n) ≤
            (d : ℝ) ^ ((3 : ℝ) / 2) / a := by
  have hlt : Real.exp (-1) < 1 / (a * b) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by positivity)]
    have := (lt_div_iff₀ ha).mp hba
    rw [one_div, inv_inv]; linarith
  obtain ⟨d0, hd0⟩ := (stirling_gamma_ratio_tendsto.eventually (Iio_mem_nhds hlt)).exists_forall_of_atTop
  refine ⟨max d0 2, le_max_right _ _, fun d hd U hU n hn hnb => ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  rw [volRadius_mul_sqrt_polyaWeylEnergy hd1 hU hn]
  have hn_root : (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ b * Real.sqrt (d : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hnb (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity),
        show (d : ℝ) * (1 / (d : ℝ)) = 1 by field_simp, Real.rpow_one] at h1
    exact h1
  have hgam := le_of_lt (hd0 d (le_trans (le_max_left _ _) hd))
  have hgam' : 2 * (Real.Gamma (1 + (d : ℝ) / 2)) ^ ((2 : ℝ) / (d : ℝ)) ≤ (d : ℝ) / (a * b) := by
    have := (div_le_iff₀ hd_pos).mp hgam
    linarith [show (1 / (a * b)) * (d : ℝ) = (d : ℝ) / (a * b) by ring]
  have hd32 : (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (le_of_lt hd_pos) (by norm_num)]
    congr 1; norm_num
  calc 2 * (Real.Gamma (1 + (d : ℝ) / 2)) ^ ((2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))
      ≤ ((d : ℝ) / (a * b)) * (b * Real.sqrt (d : ℝ)) :=
        mul_le_mul hgam' hn_root (by positivity) (by positivity)
    _ = ((d : ℝ) * Real.sqrt (d : ℝ)) / a := by field_simp [ne_of_gt ha, ne_of_gt hb]
    _ = (d : ℝ) ^ ((3 : ℝ) / 2) / a := by rw [hd32]

/-- Rank-to-energy conversion for Theorem 6.1 (`(c d)^d`). -/
theorem weyl_radius_energy_le_linear {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hcC : c < Real.exp 1 / C) :
    ∃ d0 : ℕ, 2 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ (U : Set (Euc d)), IsFiniteVolOpen U →
        ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (c * (d : ℝ)) ^ d →
          volRadius U * Real.sqrt (polyaWeylEnergy d (vol U) n) ≤ (d : ℝ) ^ 2 / C := by
  have hlt : Real.exp (-1) < 1 / (C * c) := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by positivity)]
    have := (lt_div_iff₀ hC).mp hcC
    rw [one_div, inv_inv]; linarith
  obtain ⟨d0, hd0⟩ := (stirling_gamma_ratio_tendsto.eventually (Iio_mem_nhds hlt)).exists_forall_of_atTop
  refine ⟨max d0 2, le_max_right _ _, fun d hd U hU n hn hnb => ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  rw [volRadius_mul_sqrt_polyaWeylEnergy hd1 hU hn]
  have hn_root : (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ c * (d : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hnb (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity),
        show (d : ℝ) * (1 / (d : ℝ)) = 1 by field_simp, Real.rpow_one] at h1
    exact h1
  have hgam := le_of_lt (hd0 d (le_trans (le_max_left _ _) hd))
  have hgam' : 2 * (Real.Gamma (1 + (d : ℝ) / 2)) ^ ((2 : ℝ) / (d : ℝ)) ≤ (d : ℝ) / (C * c) := by
    have := (div_le_iff₀ hd_pos).mp hgam
    linarith [show (1 / (C * c)) * (d : ℝ) = (d : ℝ) / (C * c) by ring]
  calc 2 * (Real.Gamma (1 + (d : ℝ) / 2)) ^ ((2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))
      ≤ ((d : ℝ) / (C * c)) * (c * (d : ℝ)) :=
        mul_le_mul hgam' hn_root (by positivity) (by positivity)
    _ = (d : ℝ) ^ 2 / C := by field_simp [ne_of_gt hC, ne_of_gt hc]

/-- Rank-to-energy conversion for Theorem 7.1 (`(c √(d m))^d`). -/
theorem weyl_radius_energy_le_parallel {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hcα : c < Real.exp 1 * α) :
    ∃ d0 : ℕ, 2 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
      ∀ (m : ℕ), 1 ≤ m → m < d →
        ∀ (U : Set (Euc d)), IsFiniteVolOpen U →
          ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (c * Real.sqrt ((d : ℝ) * (m : ℝ))) ^ d →
            volRadius U * Real.sqrt (polyaWeylEnergy d (vol U) n) ≤
              α * (d : ℝ) * Real.sqrt ((d : ℝ) * (m : ℝ)) := by
  have hlt : Real.exp (-1) < α / c := by
    rw [Real.exp_neg, lt_div_iff₀ hc, inv_mul_eq_div, div_lt_iff₀ (Real.exp_pos 1)]
    linarith
  obtain ⟨d0, hd0⟩ := (stirling_gamma_ratio_tendsto.eventually (Iio_mem_nhds hlt)).exists_forall_of_atTop
  refine ⟨max d0 2, le_max_right _ _, fun d hd m _ _ U hU n hn hnb => ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  rw [volRadius_mul_sqrt_polyaWeylEnergy hd1 hU hn]
  have hn_root : (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ c * Real.sqrt ((d : ℝ) * (m : ℝ)) := by
    have h1 := Real.rpow_le_rpow (by positivity) hnb (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    rw [← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity),
        show (d : ℝ) * (1 / (d : ℝ)) = 1 by field_simp, Real.rpow_one] at h1
    exact h1
  have hgam := le_of_lt (hd0 d (le_trans (le_max_left _ _) hd))
  have hgam' : 2 * (Real.Gamma (1 + (d : ℝ) / 2)) ^ ((2 : ℝ) / (d : ℝ)) ≤ (α / c) * (d : ℝ) :=
    (div_le_iff₀ hd_pos).mp hgam
  calc 2 * (Real.Gamma (1 + (d : ℝ) / 2)) ^ ((2 : ℝ) / (d : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ))
      ≤ ((α / c) * (d : ℝ)) * (c * Real.sqrt ((d : ℝ) * (m : ℝ))) :=
        mul_le_mul hgam' hn_root (by positivity) (by positivity)
    _ = α * (d : ℝ) * Real.sqrt ((d : ℝ) * (m : ℝ)) := by field_simp [ne_of_gt hc]

end PolyaHighDim
