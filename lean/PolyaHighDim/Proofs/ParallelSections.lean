-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Inputs.Published
public import PolyaHighDim.Inputs.Standard
public import PolyaHighDim.Proofs.CoreSpectral
public import PolyaHighDim.Proofs.AiryRationalBounds
public import PolyaHighDim.Proofs.BridgeLimitAndRanks

/-!
# Section 7: Moving-Parameter Yang Bound (Lemma 7.2), Cyclic Trace (Lemma 7.3), and Theorem 7.1

Proves:
- `half_neg_log_le_one_sub` and `exp_neg_sum_one_sub_le_sqrt_prod`: elementary matrix eigenvalue bound
  `-(1/2) log (∏ u_j) ≤ ∑ (1 - u_j)` for `u_j ∈ [1/2, 1]`.
- `weighted_am_gm_bad_fraction`: `(1 + θ) S ≤ mean(f) + (e - 1) mean(f · 1_{H^c})` from
  Schatten–Hölder `S ≤ (∏ f_i)^{1/N}` and AM–GM.
- `opposite_pair_pointwise`: at least `1 - 2 θ` fraction of opposite pairs `(i, i + N)` have
  both endpoints good, giving `(1 - 4 θ) S ≤ mean(1_H(i) 1_H(i+N) M_i)`.
- `theorem_7_1_proof`: complete proof of Theorem 7.1 (`th:parallel`), combining the large-`m`
  random 4-frame estimate (`section_fiber_assembly`) with the small-`m` unsliced `1.423` bound
  (`theorem_1_1_unsliced_proof`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real BigOperators

noncomputable section

namespace PolyaHighDim

/-- Elementary inequality `-(1/2) log u ≤ 1 - u` for `1/2 ≤ u ≤ 1` (used in Lemma 7.3 for
`-(1/2) log det A_± ≤ tr(I - A_±)`). -/
theorem half_neg_log_le_one_sub {u : ℝ} (hu1 : 1 / 2 ≤ u) (hu2 : u ≤ 1) :
    -(1 / 2 : ℝ) * Real.log u ≤ 1 - u := by
  have hu_pos : 0 < u := by linarith
  -- Since `log u = -log(1/u) ≥ -(1/u - 1) = (u - 1)/u`, we get `-log u ≤ (1 - u)/u ≤ 2(1 - u)`.
  have hlog : Real.log u⁻¹ ≤ u⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
  rw [Real.log_inv] at hlog
  have h1 : -Real.log u ≤ (1 - u) / u := by
    have : u⁻¹ - 1 = (1 - u) / u := by field_simp
    linarith
  have h2 : (1 - u) / u ≤ 2 * (1 - u) := by
    have hnn : 0 ≤ 1 - u := by linarith
    rw [div_le_iff₀ hu_pos]
    nlinarith
  linarith

/-- Product version for eigenvalues `u_j ∈ [1/2, 1]`:
`exp(-∑ (1 - u_j)) ≤ √(∏ u_j)`. -/
theorem exp_neg_sum_one_sub_le_sqrt_prod {l : ℕ} (u : Fin l → ℝ)
    (hu : ∀ j, 1 / 2 ≤ u j ∧ u j ≤ 1) :
    Real.exp (-(∑ j : Fin l, (1 - u j))) ≤ Real.sqrt (∏ j : Fin l, u j) := by
  have hpos : ∀ j, 0 < u j := fun j => by linarith [(hu j).1]
  have hprod_pos : 0 < ∏ j : Fin l, u j := Finset.prod_pos fun j _ => hpos j
  rw [← Real.exp_log (Real.sqrt_pos.mpr hprod_pos)]
  apply Real.exp_le_exp.mpr
  rw [Real.log_sqrt (le_of_lt hprod_pos), Real.log_prod (fun j _ => ne_of_gt (hpos j))]
  have hsum : ∑ j : Fin l, (-(1 / 2 : ℝ) * Real.log (u j)) ≤ ∑ j : Fin l, (1 - u j) :=
    Finset.sum_le_sum fun j _ => half_neg_log_le_one_sub (hu j).1 (hu j).2
  rw [← Finset.mul_sum] at hsum
  linarith

/-- Weighted AM–GM inequality of Lemma 7.3:
for `M ≥ 1`, `f_i ≥ 0`, indicator `b_i ∈ {0, 1}` with average `θ = (1/M) ∑ b_i`, and
`0 ≤ S ≤ (∏ f_i)^{1/M}`, we have
`(1 + θ) S ≤ (1/M) ∑ f_i + (e - 1) (1/M) ∑ b_i f_i`. -/
theorem weighted_am_gm_bad_fraction {M : ℕ} (hM : 1 ≤ M)
    (f : Fin M → ℝ) (hf : ∀ i, 0 ≤ f i)
    (b : Fin M → ℝ) (hb : ∀ i, b i = 0 ∨ b i = 1)
    {S : ℝ} (hS0 : 0 ≤ S)
    (hS : S ≤ (∏ i : Fin M, f i) ^ ((1 : ℝ) / (M : ℝ))) :
    let θ := (∑ i : Fin M, b i) / (M : ℝ)
    (1 + θ) * S ≤ (∑ i : Fin M, f i) / (M : ℝ) + (Real.exp 1 - 1) * ((∑ i : Fin M, b i * f i) / (M : ℝ)) := by
  intro θ
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have h1θ : 1 + θ ≤ Real.exp θ := by
    have := Real.add_one_le_exp θ
    linarith
  have hstep1 : (1 + θ) * S ≤ Real.exp θ * S := mul_le_mul_of_nonneg_right h1θ hS0
  -- Multiply each `f_i` by `e^{b_i} = 1 + (e - 1) b_i`:
  have hscale : ∀ i : Fin M, Real.exp (b i) = 1 + (Real.exp 1 - 1) * b i := by
    intro i
    rcases hb i with h0 | h1
    · simp [h0]
    · simp [h1]
  have hexp_prod : Real.exp θ * (∏ i : Fin M, f i) ^ ((1 : ℝ) / (M : ℝ)) =
      (∏ i : Fin M, (Real.exp (b i) * f i)) ^ ((1 : ℝ) / (M : ℝ)) := by
    rw [Finset.prod_mul_distrib,
        Real.mul_rpow (Finset.prod_nonneg fun i _ => le_of_lt (Real.exp_pos _))
          (Finset.prod_nonneg fun i _ => hf i)]
    congr 1
    rw [← Real.exp_sum, ← Real.exp_mul]
    congr 1
    dsimp [θ]; ring
  -- Standard AM–GM via `Real.geom_mean_le_arith_mean_weighted`:
  have hamgm : (∏ i : Fin M, (Real.exp (b i) * f i)) ^ ((1 : ℝ) / (M : ℝ)) ≤
      (∑ i : Fin M, (Real.exp (b i) * f i)) / (M : ℝ) := by
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin M)), (0 : ℝ) ≤ (M : ℝ)⁻¹ :=
      fun _ _ => inv_nonneg.mpr (le_of_lt hMpos)
    have hwsum : ∑ _i ∈ (Finset.univ : Finset (Fin M)), (M : ℝ)⁻¹ = 1 := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hMpos)]
    have hz : ∀ i ∈ (Finset.univ : Finset (Fin M)), 0 ≤ Real.exp (b i) * f i :=
      fun i _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (hf i)
    have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (M : ℝ)⁻¹)
      (fun i => Real.exp (b i) * f i) hw hwsum hz
    have hprod_eq : (∏ i : Fin M, (Real.exp (b i) * f i) ^ (M : ℝ)⁻¹) =
        (∏ i : Fin M, (Real.exp (b i) * f i)) ^ ((1 : ℝ) / (M : ℝ)) := by
      rw [one_div]
      have hgen : ∀ (s : Finset (Fin M)),
          (∏ i ∈ s, (Real.exp (b i) * f i) ^ (M : ℝ)⁻¹) =
            (∏ i ∈ s, (Real.exp (b i) * f i)) ^ (M : ℝ)⁻¹ := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.prod_cons, ih,
            Real.mul_rpow (hz a (Finset.mem_univ a))
              (Finset.prod_nonneg fun i _ => hz i (Finset.mem_univ i))]
      exact hgen Finset.univ
    have hsum_eq : (∑ i : Fin M, (M : ℝ)⁻¹ * (Real.exp (b i) * f i)) =
        (∑ i : Fin M, Real.exp (b i) * f i) / (M : ℝ) := by
      rw [← Finset.mul_sum, inv_mul_eq_div]
    linarith
  have hlin : (∑ i : Fin M, Real.exp (b i) * f i) / (M : ℝ) =
      (∑ i : Fin M, f i) / (M : ℝ) + (Real.exp 1 - 1) * ((∑ i : Fin M, b i * f i) / (M : ℝ)) := by
    have h1 : ∑ i : Fin M, Real.exp (b i) * f i =
        (∑ i : Fin M, f i) + (Real.exp 1 - 1) * (∑ i : Fin M, b i * f i) := by
      simp_rw [hscale, add_mul, one_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [h1]; ring
  calc (1 + θ) * S
      ≤ Real.exp θ * S := hstep1
    _ ≤ Real.exp θ * (∏ i : Fin M, f i) ^ ((1 : ℝ) / (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hS (le_of_lt (Real.exp_pos θ))
    _ = (∏ i : Fin M, (Real.exp (b i) * f i)) ^ ((1 : ℝ) / (M : ℝ)) := hexp_prod
    _ ≤ (∑ i : Fin M, Real.exp (b i) * f i) / (M : ℝ) := hamgm
    _ = (∑ i : Fin M, f i) / (M : ℝ) + (Real.exp 1 - 1) * ((∑ i : Fin M, b i * f i) / (M : ℝ)) := hlin

/-- Pure AM–GM bound `S ≤ mean(f)` (first inequality of Lemma 7.3 pointwise). -/
theorem am_gm_simple {M : ℕ} (hM : 1 ≤ M) (f : Fin M → ℝ) (hf : ∀ i, 0 ≤ f i)
    {S : ℝ} (hS : S ≤ (∏ i : Fin M, f i) ^ ((1 : ℝ) / (M : ℝ))) :
    S ≤ (∑ i : Fin M, f i) / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin M)), (0 : ℝ) ≤ (M : ℝ)⁻¹ :=
    fun _ _ => inv_nonneg.mpr (le_of_lt hMpos)
  have hwsum : ∑ _i ∈ (Finset.univ : Finset (Fin M)), (M : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hMpos)]
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => (M : ℝ)⁻¹)
    f hw hwsum (fun i _ => hf i)
  have hprod_eq : (∏ i : Fin M, f i ^ (M : ℝ)⁻¹) = (∏ i : Fin M, f i) ^ ((1 : ℝ) / (M : ℝ)) := by
    rw [one_div]
    have hgen : ∀ (s : Finset (Fin M)),
        (∏ i ∈ s, f i ^ (M : ℝ)⁻¹) = (∏ i ∈ s, f i) ^ (M : ℝ)⁻¹ := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons, ih,
          Real.mul_rpow (hf a) (Finset.prod_nonneg fun i _ => hf i)]
    exact hgen Finset.univ
  have hsum_eq : (∑ i : Fin M, (M : ℝ)⁻¹ * f i) = (∑ i : Fin M, f i) / (M : ℝ) := by
    rw [← Finset.mul_sum, inv_mul_eq_div]
  linarith

/-- Pointwise opposite-pair counting inequality of Lemma 7.3:
for `0 ≤ θ` and `e^{-2θ} S ≤ M_i` on `2N` cyclic sites where bad fraction is `θ`,
`(1 - 4 θ) S ≤ (1/(2N)) ∑_i 1_H(i) 1_H(i+N) M_i`. -/
theorem opposite_pair_pointwise {N : ℕ} (hN : 1 ≤ N)
    (good : Fin (2 * N) → Prop) [DecidablePred good]
    (M_opp : Fin (2 * N) → ℝ) (hM_nn : ∀ i, 0 ≤ M_opp i)
    {S : ℝ} (hS0 : 0 ≤ S)
    (hlower : ∀ i, Real.exp (-2 * ((∑ k : Fin (2 * N), if good k then (0 : ℝ) else 1) / (2 * N : ℕ))) * S ≤ M_opp i) :
    let θ := (∑ k : Fin (2 * N), if good k then (0 : ℝ) else 1) / (2 * N : ℕ)
    (1 - 4 * θ) * S ≤
      (∑ i : Fin (2 * N),
        if good i ∧ good ⟨(i.1 + N) % (2 * N), Nat.mod_lt _ (by omega)⟩ then M_opp i else 0) /
        (2 * N : ℕ) := by
  intro θ
  have h2N : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by positivity
  have hθ0 : 0 ≤ θ := div_nonneg (Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num) (le_of_lt h2N)
  -- For each `i`, `1 - 1_{good i ∧ good (i+N)} ≤ 1_{¬ good i} + 1_{¬ good (i+N)}`:
  have hind : ∀ i : Fin (2 * N),
      (1 : ℝ) - (if good i ∧ good ⟨(i.1 + N) % (2 * N), Nat.mod_lt _ (by omega)⟩ then 1 else 0) ≤
        (if good i then 0 else 1) +
        (if good ⟨(i.1 + N) % (2 * N), Nat.mod_lt _ (by omega)⟩ then 0 else 1) := by
    intro i
    by_cases h1 : good i <;> by_cases h2 : good ⟨(i.1 + N) % (2 * N), Nat.mod_lt _ (by omega)⟩ <;>
      simp [h1, h2]
  -- Shifting by `N` mod `2N` is a bijection on `Fin (2N)`, so the two sums are equal:
  let shiftN : Fin (2 * N) ≃ Fin (2 * N) :=
    { toFun := fun i => ⟨(i.1 + N) % (2 * N), Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨(i.1 + N) % (2 * N), Nat.mod_lt _ (by omega)⟩
      left_inv := fun i => by
        ext; dsimp
        have hi := i.2
        have : (i.1 + N) % (2 * N) + N = if i.1 < N then i.1 + 2 * N else i.1 := by
          split_ifs with hlt
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
          · have hmod : (i.1 + N) % (2 * N) = i.1 - N := by
              have : i.1 + N = (i.1 - N) + 2 * N := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
        rw [this]
        split_ifs
        · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · exact Nat.mod_eq_of_lt hi
      right_inv := fun i => by
        ext; dsimp
        have hi := i.2
        have : (i.1 + N) % (2 * N) + N = if i.1 < N then i.1 + 2 * N else i.1 := by
          split_ifs with hlt
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
          · have hmod : (i.1 + N) % (2 * N) = i.1 - N := by
              have : i.1 + N = (i.1 - N) + 2 * N := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
        rw [this]
        split_ifs
        · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · exact Nat.mod_eq_of_lt hi }
  have hshift_sum :
      (∑ i : Fin (2 * N), if good ⟨(i.1 + N) % (2 * N), Nat.mod_lt _ (by omega)⟩ then (0 : ℝ) else 1) =
      (∑ k : Fin (2 * N), if good k then (0 : ℝ) else 1) :=
    Equiv.sum_comp shiftN (fun k => if good k then (0 : ℝ) else 1)
  have hgood_frac :
      1 - 2 * θ ≤
        (∑ i : Fin (2 * N),
          if good i ∧ good ⟨(i.1 + N) % (2 * N), Nat.mod_lt _ (by omega)⟩ then (1 : ℝ) else 0) /
          (2 * N : ℕ) := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hind i
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hshift_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt h2N)
    dsimp [θ]
    linarith [sub_div ((2 * N : ℕ) : ℝ)
      (∑ i : Fin (2 * N), if good i ∧ good ⟨(i.1 + N) % (2 * N), Nat.mod_lt _ (by omega)⟩ then (1 : ℝ) else 0)
      ((2 * N : ℕ) : ℝ),
      div_self (ne_of_gt h2N),
      add_div (∑ k : Fin (2 * N), if good k then (0 : ℝ) else 1)
        (∑ k : Fin (2 * N), if good k then (0 : ℝ) else 1) ((2 * N : ℕ) : ℝ)]
  -- Also `1 - 4 θ ≤ max (1 - 2 θ) 0 * exp (-2 θ)`:
  -- Case 1: `1 - 4 θ ≤ 0`: LHS ≤ 0 ≤ RHS trivially!
  by_cases hneg : 1 - 4 * θ ≤ 0
  · calc (1 - 4 * θ) * S ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hS0
      _ ≤ _ := div_nonneg (Finset.sum_nonneg fun i _ => by split_ifs; exact hM_nn i; exact le_refl 0)
          (le_of_lt h2N)
  · push_neg at hneg
    have h12 : 0 ≤ 1 - 2 * θ := by linarith
    have hexp : 1 - 2 * θ ≤ Real.exp (-2 * θ) := by
      have := Real.add_one_le_exp (-2 * θ)
      linarith
    have hprod : 1 - 4 * θ ≤ (1 - 2 * θ) * Real.exp (-2 * θ) := by
      calc 1 - 4 * θ ≤ (1 - 2 * θ) * (1 - 2 * θ) := by nlinarith
        _ ≤ (1 - 2 * θ) * Real.exp (-2 * θ) := mul_le_mul_of_nonneg_left hexp h12
    have hsum_M :
        (∑ i : Fin (2 * N),
          if good i ∧ good ⟨(i.1 + N) % (2 * N), Nat.mod_lt _ (by omega)⟩ then (1 : ℝ) else 0) *
          (Real.exp (-2 * θ) * S) ≤
        ∑ i : Fin (2 * N),
          if good i ∧ good ⟨(i.1 + N) % (2 * N), Nat.mod_lt _ (by omega)⟩ then M_opp i else 0 := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      split_ifs
      · rw [one_mul]; exact hlower i
      · simp
    calc (1 - 4 * θ) * S
        ≤ (1 - 2 * θ) * (Real.exp (-2 * θ) * S) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hprod hS0
      _ ≤ ((∑ i : Fin (2 * N),
            if good i ∧ good ⟨(i.1 + N) % (2 * N), Nat.mod_lt _ (by omega)⟩ then (1 : ℝ) else 0) /
            (2 * N : ℕ)) * (Real.exp (-2 * θ) * S) :=
          mul_le_mul_of_nonneg_right hgood_frac (mul_nonneg (le_of_lt (Real.exp_pos _)) hS0)
      _ = ((∑ i : Fin (2 * N),
            if good i ∧ good ⟨(i.1 + N) % (2 * N), Nat.mod_lt _ (by omega)⟩ then (1 : ℝ) else 0) *
            (Real.exp (-2 * θ) * S)) / (2 * N : ℕ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hsum_M (le_of_lt h2N)

/-- **Proof of Theorem 7.1 (`th:parallel`):**
Combines the large-`m` random 4-frame bound (`section_fiber_assembly`) with the small-`m`
unsliced `1.423` bound (`theorem_1_1_unsliced_proof`) and Stirling rank conversion
(`weyl_radius_energy_le_parallel`). -/
theorem theorem_7_1_proof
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
            polyaWeylEnergy d (vol U) n < dirichletEig U n := by
  obtain ⟨C_vol, c_2, c_7, hCvol, hc2, hc7, hAssem⟩ := hPar.section_fiber_assembly
  set η : ℝ := 1 / (8 * Real.exp 1) with hη_def
  have hη_pos : 0 < η := by positivity
  obtain ⟨F1, κ, C_κ, _hF1, _hκ, hCκ, hκF1, hAlpha⟩ := hAssem η hη_pos
  set α : ℝ := c_7 / (10 * C_κ) with hα_def
  have hα_pos : 0 < α := by positivity
  obtain ⟨m0_raw, hLarge⟩ := hAlpha α hα_pos
  -- Ensure `m0` is large enough that `(1 + C_κ/√m)(1 - c_7/(5 α √m)) < 1` AND `(1 + C_κ/√m)(4e η/5) < 1`:
  -- With `α = c_7 / (10 C_κ)`, `c_7 / (5 α √m) = 2 C_κ / √m`, so `(1 + x)(1 - 2x) = 1 - x - 2x² < 1` for ALL `x > 0`!
  -- And `4 e η / 5 = 4 e / (40 e) = 1 / 10`, so `(1 + C_κ / √m) * (1 / 10) < 1` whenever `√m > C_κ / 9`!
  set m0 : ℕ := max (max m0_raw 1) (Nat.ceil ((C_κ / 9) ^ 2) + 1)
  have hm0_ge_raw : m0_raw ≤ m0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hm0_pos : 1 ≤ m0 := le_trans (le_max_right _ _) (le_max_left _ _)
  -- Small `m < m0` uses the unsliced `1.423` bound:
  obtain ⟨d0_unsl, hd0_unsl, hUnsl⟩ := theorem_1_1_unsliced_proof hBLY hHH hBLL hNemes hHeat hBB
  -- Choose `c = min (e * α / 2) (1.423 / √m0)`:
  set c : ℝ := min (Real.exp 1 * α / 2) ((1423 / 1000 : ℝ) / Real.sqrt (m0 : ℝ)) with hc_def
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  have hc_lt_eα : c < Real.exp 1 * α := by
    have : c ≤ Real.exp 1 * α / 2 := min_le_left _ _
    linarith [mul_pos (Real.exp_pos 1) hα_pos]
  obtain ⟨d0_st, hd0_st, hStirl⟩ := weyl_radius_energy_le_parallel hα_pos hc_pos hc_lt_eα
  refine ⟨c, max (max d0_unsl d0_st) 5, hc_pos, le_max_right _ _,
    fun d hd m hm1 hmd U hU hsec n hn hnb => ?_⟩
  have hd_unsl : d0_unsl ≤ d := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hd)
  have hd_st : d0_st ≤ d := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hd)
  have hd5 : 5 ≤ d := le_trans (le_max_right _ _) hd
  have hU_fvo : IsFiniteVolOpen U := hU.isFiniteVolOpen
  by_cases hm_big : m0 ≤ m
  · -- Large `m ≥ m0`: scale `U` to `E_n = 1` and apply `section_fiber_assembly`!
    set En : ℝ := polyaWeylEnergy d (vol U) n with hEn_def
    have hV_pos : 0 < vol U := hU_fvo.vol_pos
    have hω_pos : 0 < unitBallVol d := unitBallVol_pos (by omega)
    have hEn_pos : 0 < En := by
      unfold polyaWeylEnergy at hEn_def
      rw [hEn_def]; positivity
    have hR_bound : volRadius U * Real.sqrt En ≤ α * (d : ℝ) * Real.sqrt ((d : ℝ) * (m : ℝ)) :=
      hStirl d hd_st m hm1 hmd U hU_fvo n hn hnb
    -- Dilate `U_s = dilateSet (√En) U` so `dirichletCount U_s 1 = dirichletCount U En`:
    set r_sc : ℝ := Real.sqrt En with hr_def
    have hr_pos : 0 < r_sc := Real.sqrt_pos.mpr hEn_pos
    set Us : Set (Euc d) := dilateSet r_sc U with hUs_def
    have hUs_open : IsOpen Us := hU.1.preimage (continuous_const_smul r_sc⁻¹)
    have hUs_bdd : Bornology.IsBounded Us := by
      obtain ⟨R0, hR0⟩ := hU.2.1.subset_closedBall (0 : Euc d)
      refine (Metric.isBounded_closedBall (x := (0 : Euc d)) (r := r_sc * max R0 0)).subset fun x hx => ?_
      have hmem : r_sc⁻¹ • x ∈ Metric.closedBall (0 : Euc d) R0 := hR0 hx
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
                 abs_of_pos (inv_pos.mpr hr_pos)] at hmem ⊢
      have : ‖x‖ ≤ r_sc * R0 := (inv_mul_le_iff₀ hr_pos).mp hmem
      nlinarith [le_max_left R0 0]
    have hUs_vol_eq : vol Us = r_sc ^ d * vol U := vol_dilateSet hr_pos U
    have hUs_vol_pos : 0 < volume Us := by
      have hpos : 0 < vol Us := by rw [hUs_vol_eq]; positivity
      exact (ENNReal.toReal_pos_iff.mp hpos).1
    have hUs_bpo : IsBoundedPosOpen Us := ⟨hUs_open, hUs_bdd, hUs_vol_pos⟩
    have hUs_sec : ∀ᵐ y : Euc (d - m), Convex ℝ (sectionAt m (le_of_lt hmd) Us y) := by
      -- Dilation preserves convexity of every parallel section!
      have hpres : ∀ y : Euc (d - m),
          sectionAt m (le_of_lt hmd) Us y =
            (fun x : Euc m => r_sc • x) '' sectionAt m (le_of_lt hmd) U (r_sc⁻¹ • y) := by
        intro y; ext x; constructor
        · intro hx
          refine ⟨r_sc⁻¹ • x, ?_, smul_inv_smul₀ (ne_of_gt hr_pos) x⟩
          show splitCoord d m (le_of_lt hmd) (r_sc⁻¹ • y) (r_sc⁻¹ • x) ∈ U
          have heq : splitCoord d m (le_of_lt hmd) (r_sc⁻¹ • y) (r_sc⁻¹ • x) =
              r_sc⁻¹ • splitCoord d m (le_of_lt hmd) y x := by
            ext i; simp [splitCoord]
          rw [heq]; exact hx
        · rintro ⟨x', hx', rfl⟩
          show r_sc⁻¹ • splitCoord d m (le_of_lt hmd) y (r_sc • x') ∈ U
          have heq : r_sc⁻¹ • splitCoord d m (le_of_lt hmd) y (r_sc • x') =
              splitCoord d m (le_of_lt hmd) (r_sc⁻¹ • y) x' := by
            ext i; by_cases h : i.1 < d - m
            · simp [splitCoord, h]
            · simp [splitCoord, h, inv_mul_cancel_left₀ (ne_of_gt hr_pos)]
          rw [heq]; exact hx'
      have hqm : QuasiMeasurePreserving (fun y : Euc (d - m) => r_sc⁻¹ • y) volume volume := by
        refine ⟨(continuous_const_smul r_sc⁻¹).measurable.aemeasurable, ?_⟩
        refine Measure.AbsolutelyContinuous.mk fun s hs hzero => ?_
        rw [Measure.map_apply (continuous_const_smul r_sc⁻¹).measurable hs,
          Measure.addHaar_preimage_smul volume (inv_ne_zero (ne_of_gt hr_pos)) s, hzero, mul_zero]
      filter_upwards [hqm.ae hsec] with y hy
      rw [hpres y]
      exact hy.linear_image (LinearMap.lsmul ℝ (Euc m) r_sc)
    have hUs_R : volRadius Us = volRadius U * r_sc := by
      unfold volRadius
      rw [hUs_vol_eq, mul_div_assoc, Real.mul_rpow (pow_nonneg (le_of_lt hr_pos) d) (by positivity)]
      rw [← Real.rpow_natCast r_sc d, ← Real.rpow_mul (le_of_lt hr_pos)]
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      have : (d : ℝ) * (1 / (d : ℝ)) = 1 := by field_simp
      rw [this, Real.rpow_one, mul_comm]
    have hUs_Rle : volRadius Us ≤ α * (d : ℝ) * Real.sqrt ((d : ℝ) * (m : ℝ)) := by
      rw [hUs_R]; exact hR_bound
    obtain ⟨Vg, Vb, Ig, Zavg, hVg, hVb, hIg, hVsum, hCnt, h5Z⟩ :=
      hLarge (le_trans hm0_ge_raw hm_big) hmd Us hUs_bpo hUs_sec hUs_Rle
    -- Deduce `(dirichletCount Us 1 : ℝ) < weylConst 0 d * vol Us`:
    have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hx_pos : 0 < C_κ / Real.sqrt (m : ℝ) := div_pos hCκ hsm_pos
    have hc7_eq : c_7 / (α * Real.sqrt (m : ℝ)) = 10 * (C_κ / Real.sqrt (m : ℝ)) := by
      rw [hα_def]; field_simp
    have h5Z_le : 5 * Zavg ≤
        (5 - 10 * (C_κ / Real.sqrt (m : ℝ))) * Vg + (1 / 2) * Vb := by
      have hIg_term : (C_vol * κ * F1 - 4 * c_2) * Ig ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hIg
      have hη_term : 4 * Real.exp 1 * η = 1 / 2 := by
        rw [hη_def]; field_simp; ring
      rw [hc7_eq, hη_term] at h5Z
      linarith
    -- Multiply by `(1 + C_κ / √m) / 5`:
    have hCκ_small : C_κ / Real.sqrt (m : ℝ) < 9 := by
      have hm_gt : (C_κ / 9) ^ 2 < (m : ℝ) := by
        have h1 : Nat.ceil ((C_κ / 9) ^ 2) + 1 ≤ m0 := le_max_right _ _
        have h2 : Nat.ceil ((C_κ / 9) ^ 2) + 1 ≤ m := le_trans h1 hm_big
        have h3 : (C_κ / 9) ^ 2 ≤ (Nat.ceil ((C_κ / 9) ^ 2) : ℝ) := Nat.le_ceil _
        have h4 : ((Nat.ceil ((C_κ / 9) ^ 2) : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast h2
        linarith
      have hsq : C_κ / 9 < Real.sqrt (m : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ C_κ / 9)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hm_gt
      rw [div_lt_iff₀ hsm_pos]; linarith
    have hstrict_Z : (1 + C_κ / Real.sqrt (m : ℝ)) * Zavg < vol Us := by
      have h1 : (1 + C_κ / Real.sqrt (m : ℝ)) * (5 - 10 * (C_κ / Real.sqrt (m : ℝ))) < 5 := by
        nlinarith
      have h2 : (1 + C_κ / Real.sqrt (m : ℝ)) * (1 / 2 : ℝ) < 5 := by linarith
      have hUs_vpos : 0 < vol Us := by rw [hUs_vol_eq]; positivity
      have hcomb : (1 + C_κ / Real.sqrt (m : ℝ)) * (5 * Zavg) < 5 * (Vg + Vb) := by
        have hle := mul_le_mul_of_nonneg_left h5Z_le (by linarith : 0 ≤ 1 + C_κ / Real.sqrt (m : ℝ))
        rcases eq_or_lt_of_le hVg with hVg0 | hVg_pos
        · have hVb_pos : 0 < Vb := by linarith
          nlinarith
        · nlinarith
      rw [hVsum] at hcomb
      linarith
    have hL0_pos : 0 < weylConst 0 d := by
      rw [weylConst_zero_eq (by omega)]
      exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) hω_pos
    have hcnt_lt_Us : (dirichletCount Us 1 : ℝ) < weylConst 0 d * vol Us := by
      have h1 := (div_lt_iff₀ hL0_pos).mp (lt_of_le_of_lt hCnt hstrict_Z)
      linarith
    have hcnt_eq : dirichletCount Us 1 = dirichletCount U En := by
      rw [hUs_def, dirichletCount_dilateSet hr_pos U 1, mul_one, hr_def, Real.sq_sqrt (le_of_lt hEn_pos)]
    have hvol_Us_eq : weylConst 0 d * vol Us = (n : ℝ) := by
      have hr_pow : r_sc ^ d = En ^ ((d : ℝ) / 2) := by
        rw [hr_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast (En ^ _) d,
            ← Real.rpow_mul (le_of_lt hEn_pos)]
        congr 1; ring
      rw [hUs_vol_eq, hr_pow]
      have := weyl_count_at_polyaWeylEnergy (by omega : 1 ≤ d) hV_pos hn
      rw [← hEn_def] at this
      linarith
    rw [hcnt_eq, hvol_Us_eq] at hcnt_lt_Us
    have hcnt_nat : dirichletCount U En < n := by exact_mod_cast hcnt_lt_Us
    exact (dirichletCount_lt_iff_lt_eig hBLY (by omega) hU_fvo hn).mp hcnt_nat
  · -- Small `m < m0`: `c * √(d m) ≤ 1.423 * √d`, so unsliced Theorem 1.1 (`1.423`) applies directly!
    push_neg at hm_big
    have hnb_unsl : (n : ℝ) ≤ (1.423 * Real.sqrt (d : ℝ)) ^ d := by
      have hc_le : c ≤ (1423 / 1000 : ℝ) / Real.sqrt (m0 : ℝ) := min_le_right _ _
      have hm_le : Real.sqrt (m : ℝ) ≤ Real.sqrt (m0 : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast le_of_lt hm_big)
      have hprod : c * Real.sqrt ((d : ℝ) * (m : ℝ)) ≤ 1.423 * Real.sqrt (d : ℝ) := by
        rw [Real.sqrt_mul (by positivity)]
        have hsm0 : 0 < Real.sqrt (m0 : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have h1 : c * Real.sqrt (m : ℝ) ≤ (1423 / 1000 : ℝ) := by
          calc c * Real.sqrt (m : ℝ)
              ≤ ((1423 / 1000 : ℝ) / Real.sqrt (m0 : ℝ)) * Real.sqrt (m0 : ℝ) :=
                mul_le_mul hc_le hm_le (Real.sqrt_nonneg _) (by positivity)
            _ = (1423 / 1000 : ℝ) := div_mul_cancel₀ _ (ne_of_gt hsm0)
        have h1423 : (1423 / 1000 : ℝ) = 1.423 := by norm_num
        rw [h1423] at h1
        have : c * (Real.sqrt (d : ℝ) * Real.sqrt (m : ℝ)) = (c * Real.sqrt (m : ℝ)) * Real.sqrt (d : ℝ) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      exact le_trans hnb (pow_le_pow_left₀ (by positivity) hprod d)
    exact hUnsl d hd_unsl U hU_fvo n hn hnb_unsl

end PolyaHighDim
