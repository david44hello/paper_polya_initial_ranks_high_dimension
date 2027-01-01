-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Weighted variational bound for the Dirichlet Riesz mean of order 3/2

Approximate each partial sum by a trace on an orthonormal family, with a
nonnegative weight and a cubic penalty for each function. If the series is
not summable, the real `tsum` is zero and the empty family suffices.
-/

@[expose] public noncomputable section

open MeasureTheory Filter

namespace PolyaHighDim

namespace LTWeighted

variable {d : ℕ} {U : Set (Euc d)}

/-- Rayleigh bounds admitted by the trial spaces in the min-max definition. -/
def bounds (U : Set (Euc d)) (k : ℕ) : Set ℝ :=
  {m | ∃ V : Submodule ℝ (Euc d → ℝ), V ≤ testFunctions U ∧
    Module.finrank ℝ V = k + 1 ∧ ∀ v ∈ V, energy v ≤ m * mass v}

theorem bounds_anti {k j : ℕ} (hkj : k ≤ j) : bounds U j ⊆ bounds U k := by
  rintro m ⟨V, hV, hdim, hbound⟩
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank
    (show k + 1 ≤ Module.finrank ℝ V by omega)
  let W := Submodule.span ℝ (Set.range (V.subtype ∘ f))
  have hWV : W ≤ V := Submodule.span_le.mpr <| by
    rintro _ ⟨i, rfl⟩
    exact (f i).property
  refine ⟨W, hWV.trans hV, ?_, fun v hv => hbound v (hWV hv)⟩
  exact (finrank_span_eq_card (hf.map' V.subtype (Submodule.ker_subtype V))).trans
    (Fintype.card_fin _)

/-- If a trial set is empty, every later one is empty as well. Since the real
infimum of the empty set is zero, a positive term there would give a constant
positive tail, contradicting summability. -/
theorem bounds_nonempty {T : ℝ}
    (hs : Summable fun j => (max (T - dirichletEig0 U j) 0) ^ (3 / 2 : ℝ))
    {k : ℕ} (hk : dirichletEig0 U k < T) : (bounds U k).Nonempty := by
  by_contra hempty
  have hzero (j : ℕ) (hj : k ≤ j) : dirichletEig0 U j = 0 := by
    change sInf (bounds U j) = 0
    rw [Set.not_nonempty_iff_eq_empty.mp (fun h => hempty (h.mono (bounds_anti hj))),
      Real.sInf_empty]
  rw [hzero k le_rfl] at hk
  have hT := Real.rpow_pos_of_pos hk (3 / 2 : ℝ)
  obtain ⟨j, hj, hlt⟩ := ((eventually_ge_atTop k).and
    (hs.tendsto_atTop_zero.eventually (gt_mem_nhds hT))).exists
  change (max (T - dirichletEig0 U j) 0) ^ (3 / 2 : ℝ) < T ^ (3 / 2 : ℝ) at hlt
  rw [hzero j hj, sub_zero, max_eq_left hk.le] at hlt
  exact lt_irrefl _ hlt

theorem inner_smul (a : ℝ) (v w : Euc d → ℝ) :
    l2Inner (a • v) w = a * l2Inner v w := by
  simp only [l2Inner, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- The previous functions impose at most `n` linear constraints on `V`.
Normalize a nonzero vector in the common kernel inside the same trial space. -/
theorem exists_unit_perp {n : ℕ} (u : Fin n → Euc d → ℝ)
    (hu : ∀ i, u i ∈ testFunctions U) {V : Submodule ℝ (Euc d → ℝ)}
    (hV : V ≤ testFunctions U) (hdim : n < Module.finrank ℝ V) :
    ∃ v ∈ V, mass v = 1 ∧ ∀ i, l2Inner v (u i) = 0 := by
  have hint (v : V) (i : Fin n) : Integrable (fun x => v.val x * u i x) volume :=
    ((hV v.property).1.continuous.mul (hu i).1.continuous).integrable_of_hasCompactSupport
      ((hV v.property).2.1.mul_right (f' := u i))
  let F : V →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v i => l2Inner v.val (u i)
      map_add' := fun v w => by
        funext i
        change l2Inner (v.val + w.val) (u i) = l2Inner v.val (u i) + l2Inner w.val (u i)
        simp only [l2Inner, Pi.add_apply, add_mul, integral_add (hint v i) (hint w i)]
      map_smul' := fun a v => funext fun i => inner_smul a v.val (u i) }
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (Nat.zero_lt_of_lt hdim)
  have hker : LinearMap.ker F ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simpa only [Module.finrank_pi, Fintype.card_fin] using hdim)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hpos : 0 < mass v.val := by
    have hne : v.val ≠ 0 := fun he => hv0 (Subtype.ext he)
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
    have hc : Continuous (fun y => v.val y ^ 2) := (hV v.property).1.continuous.pow 2
    have hs : HasCompactSupport (fun y => v.val y ^ 2) :=
      (hV v.property).2.1.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
    exact hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := x) hs
      (fun _ => sq_nonneg _) (pow_ne_zero 2 hx)
  refine ⟨(Real.sqrt (mass v.val))⁻¹ • v.val, V.smul_mem _ v.property, ?_, ?_⟩
  · suffices (Real.sqrt (mass v.val))⁻¹ ^ 2 * mass v.val = 1 by
      simpa only [mass, Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul] using this
    rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · intro i
    have hi : l2Inner v.val (u i) = 0 := congrFun (LinearMap.mem_ker.mp hv) i
    rw [inner_smul, hi, mul_zero]

theorem cons_orthonormal {n : ℕ} {u : Fin n → Euc d → ℝ}
    (ho : ∀ i j, l2Inner (u i) (u j) = if i = j then 1 else 0)
    {v : Euc d → ℝ} (hv : mass v = 1) (hp : ∀ i, l2Inner v (u i) = 0) :
    let w : Fin (n + 1) → Euc d → ℝ := Fin.cons v u
    ∀ i j, l2Inner (w i) (w j) = if i = j then 1 else 0 := by
  dsimp only
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · simpa [mass, l2Inner, sq] using hv
  · rename_i j
    simpa [Ne.symm (Fin.succ_ne_zero j)] using hp j
  · rename_i i
    simpa [l2Inner, mul_comm] using hp i
  · rename_i i j
    simpa using ho i j

/-- The weight attaining the cubic variational formula for a nonnegative gap. -/
theorem optimal_weight {x : ℝ} (hx : 0 ≤ x) :
    let w := 3 / 2 * Real.sqrt x
    x ^ (3 / 2 : ℝ) = w * x - (4 / 27 : ℝ) * w ^ 3 := by
  dsimp only
  have hpow : x ^ (3 / 2 : ℝ) = Real.sqrt x * x := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.rpow_add_one' hx (by norm_num), Real.sqrt_eq_rpow]
  rw [hpow, mul_pow, pow_succ (Real.sqrt x) 2, Real.sq_sqrt hx]
  ring

/-- Skip zero summands. For a positive gap, scale the trial-space tolerance
so that its contribution after weighting is at most half the available error. -/
theorem approx_trace {T : ℝ}
    (hs : Summable fun j => (max (T - dirichletEig0 U j) 0) ^ (3 / 2 : ℝ))
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (u : Fin n → Euc d → ℝ) (w : Fin n → ℝ), n ≤ k ∧
      (∀ i, u i ∈ testFunctions U) ∧
      (∀ i j, l2Inner (u i) (u j) = if i = j then 1 else 0) ∧
      (∀ i, 0 ≤ w i) ∧
      ∑ j ∈ Finset.range k, (max (T - dirichletEig0 U j) 0) ^ (3 / 2 : ℝ) ≤
        (∑ i, (w i * (T * mass (u i) - energy (u i)) - (4 / 27 : ℝ) * w i ^ 3)) + ε := by
  induction k generalizing ε with
  | zero =>
    exact ⟨0, Fin.elim0, Fin.elim0, le_rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, by simpa using hε.le⟩
  | succ k ih =>
    rw [Finset.sum_range_succ]
    by_cases hk : dirichletEig0 U k < T
    · have hgap := sub_nonneg.mpr hk.le
      rw [max_eq_left hgap]
      let a := 3 / 2 * Real.sqrt (T - dirichletEig0 U k)
      have ha : 0 ≤ a := by unfold a; positivity
      have hterm : (T - dirichletEig0 U k) ^ (3 / 2 : ℝ) =
          a * (T - dirichletEig0 U k) - (4 / 27 : ℝ) * a ^ 3 := optimal_weight hgap
      obtain ⟨n, u, w, hn, hu, ho, hw, hsum⟩ := ih (half_pos hε)
      obtain ⟨m, ⟨V, hV, hdim, hbound⟩, hm⟩ :=
        exists_lt_of_csInf_lt (bounds_nonempty hs hk)
          (show dirichletEig0 U k < dirichletEig0 U k + ε / (2 * (1 + a)) from
            lt_add_of_pos_right _ (by positivity))
      obtain ⟨v, hv, hmass, hp⟩ := exists_unit_perp u hu hV (by omega)
      have he := hbound v hv
      rw [hmass, mul_one] at he
      have hloss : a * (ε / (2 * (1 + a))) ≤ ε / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith
      refine ⟨n + 1, Fin.cons v u, Fin.cons a w, Nat.succ_le_succ hn, ?_,
        cons_orthonormal ho hmass hp, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa using hV hv
        | succ i => simpa using hu i
      · intro i
        cases i using Fin.cases with
        | zero => simpa using ha
        | succ i => simpa using hw i
      · rw [hterm, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hmass, mul_one]
        linarith only [hsum, hloss, mul_le_mul_of_nonneg_left (he.trans hm.le) ha]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hk)), Real.zero_rpow (by norm_num),
        add_zero]
      obtain ⟨n, u, w, hn, hu, ho, hw, hsum⟩ := ih hε
      exact ⟨n, u, w, hn.trans (Nat.le_succ k), hu, ho, hw, hsum⟩

end LTWeighted

/-- A uniform bound on the cubically penalized trace over finite orthonormal
families and nonnegative weights bounds the Riesz mean of order `3/2`. -/
theorem lt_weighted_variational {d : ℕ} (hd : 1 ≤ d) {U : Set (Euc d)}
    (hU : IsBoundedPosOpen U) (T C : ℝ)
    (h : ∀ (n : ℕ) (u : Fin n → Euc d → ℝ), (∀ i, u i ∈ testFunctions U) →
      (∀ i j, l2Inner (u i) (u j) = if i = j then 1 else 0) →
      ∀ (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
        (∑ i, (w i * (T * mass (u i) - energy (u i)) - (4 / 27 : ℝ) * w i ^ 3)) ≤ C) :
    rieszMean (3 / 2) U T ≤ C := by
  have _ := hd -- The argument works in every dimension.
  have hne : U ≠ ∅ := by
    rintro rfl
    simpa using hU.2.2
  rw [rieszMean, ite_eq_right hne]
  by_cases hs : Summable fun j => (max (T - dirichletEig0 U j) 0) ^ (3 / 2 : ℝ)
  · refine le_of_tendsto hs.tendsto_sum_tsum_nat (Eventually.of_forall fun k => ?_)
    by_contra! hlt
    obtain ⟨n, u, w, _, hu, ho, hw, hsum⟩ :=
      LTWeighted.approx_trace hs k (half_pos (sub_pos.mpr hlt))
    linarith [h n u hu ho w hw]
  · rw [tsum_eq_zero_of_not_summable hs]
    simpa using h 0 Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      Fin.elim0 (fun i => Fin.elim0 i)

end PolyaHighDim
