-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# An everywhere-continuous real Brownian motion

Adapted from The Formal Papers Authors, *Formal Papers: A Shared Lean 4 Library
and Formalized Paper Corpus* (2026), https://github.com/google-deepmind/formal-papers,
`PaperLib/Probability/BrownianMotion/Existence.lean`, released under Apache 2.0.

We retain the deterministic dyadic chaining and continuous extension from that file.
Here Mathlib's Kolmogorov extension theorem supplies a pre-Brownian motion on the
full product. Fourth moments and Borel–Cantelli control dyadic edges and identify
the extension as a modification at every fixed time.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd edition, Springer,
  1991, Chapter 2, §2.2, doi:10.1007/978-1-4612-0949-2.
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd edition, Springer, 1999,
  Chapter I, §2, doi:10.1007/978-3-662-06400-9.
* Xinyu Wu, *A Stochastic Calculus Approach to the Oracle Separation of BQP and PH*,
  doi:10.4086/toc.2022.v018a017 (2022) (source licensed under CC BY 3.0).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal ENNReal Nat

namespace PolyaHighDim

/-! ### Dyadic skeleton and deterministic dyadic chaining -/

/-- Nonnegative dyadic rationals in `ℝ≥0`. -/
private def dyadicSet : Set ℝ≥0 :=
  {t | ∃ (m n : ℕ), t = (m : ℝ≥0) / (2 : ℝ≥0) ^ n}

private lemma dyadicPoint_mem (m n : ℕ) : ((m : ℝ≥0) / (2 : ℝ≥0) ^ n) ∈ dyadicSet :=
  ⟨m, n, rfl⟩

private def dyadicPt (m n : ℕ) : dyadicSet :=
  ⟨(m : ℝ≥0) / (2 : ℝ≥0) ^ n, dyadicPoint_mem m n⟩

private lemma dyadicPt_mul_two (m n : ℕ) : dyadicPt (2 * m) (n + 1) = dyadicPt m n := by
  ext
  simp only [dyadicPt, Nat.cast_mul, Nat.cast_ofNat, pow_succ']
  rw [mul_div_mul_left _ _ (two_ne_zero)]

private lemma dyadicPt_mul_pow_two (m n k : ℕ) :
    dyadicPt (m * 2 ^ k) (n + k) = dyadicPt m n := by
  ext
  simp only [dyadicPt, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  rw [mul_div_mul_right _ _ (pow_ne_zero k two_ne_zero)]

/-- Floor dyadic approximation `⌊t · 2^n⌋ / 2^n` of `t : ℝ≥0`. -/
private def dyadicFloor (n : ℕ) (t : ℝ≥0) : dyadicSet :=
  dyadicPt ⌊(t : ℝ) * (2 : ℝ) ^ n⌋₊ n

private lemma dyadicFloor_zero (n : ℕ) : dyadicFloor n 0 = dyadicPt 0 0 := by
  ext
  simp [dyadicFloor, dyadicPt]

private lemma dyadicFloor_coe_le (n : ℕ) (t : ℝ≥0) : ((dyadicFloor n t).val : ℝ) ≤ t := by
  simp only [dyadicFloor, dyadicPt, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
    NNReal.coe_ofNat]
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

private lemma sub_dyadicFloor_lt (n : ℕ) (t : ℝ≥0) :
    (t : ℝ) - ((dyadicFloor n t).val : ℝ) < (1 / 2 : ℝ) ^ n := by
  simp only [dyadicFloor, dyadicPt, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
    NNReal.coe_ofNat, one_div, inv_pow]
  have h := Nat.lt_floor_add_one ((t : ℝ) * (2 : ℝ) ^ n)
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [← lt_div_iff₀ h2] at h
  rw [add_div, one_div] at h
  linarith

/-- Chaining step: if adjacent dyadic increments at level `j` up to `M` are bounded by `C * θ ^ j`,
then any two dyadic points `k / 2^(N + L)` and `m / 2^(N + L)` in `[0, M]` with `k ≤ m ≤ k + 2^L`
differ by at most `2 * C * ∑_{j=N}^{N+L} θ^j`. -/
private lemma dyadic_chaining_aux {f : dyadicSet → ℝ} {M : ℕ} {C θ : ℝ}
    (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hedge : ∀ n (i : ℕ), i < M * 2 ^ n →
      |f (dyadicPt (i + 1) n) - f (dyadicPt i n)| ≤ C * θ ^ n) :
    ∀ (L N k m : ℕ), k ≤ m → m ≤ k + 2 ^ L → m ≤ M * 2 ^ (N + L) →
      |f (dyadicPt m (N + L)) - f (dyadicPt k (N + L))| ≤
        2 * C * ∑ j ∈ Finset.Icc N (N + L), θ ^ j := by
  intro L
  induction L with
  | zero =>
    intro N k m hkm hmk hmM
    simp only [Nat.add_zero, pow_zero, Finset.Icc_self, Finset.sum_singleton] at *
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · simp only [sub_self, abs_zero]
      positivity
    · have hmeq : m = k + 1 := by omega
      subst hmeq
      have h1 := hedge N k (by omega)
      have hnn : 0 ≤ C * θ ^ N := by positivity
      linarith
  | succ L ih =>
    intro N k m hkm hmk hmM
    have hsum : ∑ j ∈ Finset.Icc N (N + (L + 1)), θ ^ j =
        (∑ j ∈ Finset.Icc N (N + L), θ ^ j) + θ ^ (N + L + 1) := by
      have h1 : Finset.Icc N (N + (L + 1)) = insert (N + L + 1) (Finset.Icc N (N + L)) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [h1, Finset.sum_insert (by simp), add_comm]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc N (N + L), θ ^ j :=
      Finset.sum_nonneg fun _ _ ↦ pow_nonneg hθ _
    by_cases hshort : m ≤ k + 1
    · rcases eq_or_lt_of_le hkm with rfl | hlt
      · simp only [sub_self, abs_zero]
        rw [hsum]
        positivity
      · have hmeq : m = k + 1 := by omega
        subst hmeq
        have h1 := hedge (N + L + 1) k (by rw [← Nat.add_assoc] at hmM; omega)
        rw [hsum, show N + (L + 1) = N + L + 1 by omega]
        have hnn : 0 ≤ C * θ ^ (N + L + 1) := by positivity
        nlinarith
    · -- General step: round `k` up to even `2 * k'` and `m` down to even `2 * m'`.
      set k' := (k + 1) / 2
      set m' := m / 2
      have hk'_lo : k ≤ 2 * k' := by omega
      have hk'_hi : 2 * k' ≤ k + 1 := by omega
      have hm'_lo : 2 * m' ≤ m := by omega
      have hm'_hi : m ≤ 2 * m' + 1 := by omega
      have hkm' : k' ≤ m' := by omega
      have hmk' : m' ≤ k' + 2 ^ L := by
        have : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
        omega
      have hm'M : m' ≤ M * 2 ^ (N + L) := by
        have h2 : M * 2 ^ (N + (L + 1)) = 2 * (M * 2 ^ (N + L)) := by
          rw [show N + (L + 1) = (N + L) + 1 by omega, pow_succ']
          ring
        omega
      have hmid := ih N k' m' hkm' hmk' hm'M
      have hleft : |f (dyadicPt (2 * k') (N + L + 1)) - f (dyadicPt k (N + L + 1))| ≤
          C * θ ^ (N + L + 1) := by
        by_cases heq : 2 * k' = k
        · simp only [heq, sub_self, abs_zero]
          positivity
        · have hstep : 2 * k' = k + 1 := by omega
          rw [hstep]
          exact hedge (N + L + 1) k (by rw [← Nat.add_assoc] at hmM; omega)
      have hright : |f (dyadicPt m (N + L + 1)) - f (dyadicPt (2 * m') (N + L + 1))| ≤
          C * θ ^ (N + L + 1) := by
        by_cases heq : m = 2 * m'
        · simp only [heq, sub_self, abs_zero]
          positivity
        · have hstep : m = 2 * m' + 1 := by omega
          rw [hstep]
          exact hedge (N + L + 1) (2 * m') (by rw [← Nat.add_assoc] at hmM; omega)
      have htri : |f (dyadicPt m (N + L + 1)) - f (dyadicPt k (N + L + 1))| ≤
          |f (dyadicPt m (N + L + 1)) - f (dyadicPt (2 * m') (N + L + 1))| +
          |f (dyadicPt (2 * m') (N + L + 1)) - f (dyadicPt (2 * k') (N + L + 1))| +
          |f (dyadicPt (2 * k') (N + L + 1)) - f (dyadicPt k (N + L + 1))| := by
        calc |f (dyadicPt m (N + L + 1)) - f (dyadicPt k (N + L + 1))|
            = |(f (dyadicPt m (N + L + 1)) - f (dyadicPt (2 * m') (N + L + 1))) +
                ((f (dyadicPt (2 * m') (N + L + 1)) - f (dyadicPt (2 * k') (N + L + 1))) +
                (f (dyadicPt (2 * k') (N + L + 1)) - f (dyadicPt k (N + L + 1))))| := by
              congr 1; ring
          _ ≤ |f (dyadicPt m (N + L + 1)) - f (dyadicPt (2 * m') (N + L + 1))| +
                |(f (dyadicPt (2 * m') (N + L + 1)) - f (dyadicPt (2 * k') (N + L + 1))) +
                (f (dyadicPt (2 * k') (N + L + 1)) - f (dyadicPt k (N + L + 1)))| :=
              abs_add_le _ _
          _ ≤ _ := by
              have h2 := abs_add_le
                (f (dyadicPt (2 * m') (N + L + 1)) - f (dyadicPt (2 * k') (N + L + 1)))
                (f (dyadicPt (2 * k') (N + L + 1)) - f (dyadicPt k (N + L + 1)))
              linarith
      rw [dyadicPt_mul_two m' (N + L), dyadicPt_mul_two k' (N + L)] at htri
      rw [dyadicPt_mul_two k' (N + L)] at hleft
      rw [dyadicPt_mul_two m' (N + L)] at hright
      rw [hsum, show N + (L + 1) = N + L + 1 by omega]
      linarith

private lemma dyadic_chaining_dist {f : dyadicSet → ℝ} {M : ℕ} {C θ : ℝ}
    (hC : 0 ≤ C) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hedge : ∀ n (i : ℕ), i < M * 2 ^ n →
      |f (dyadicPt (i + 1) n) - f (dyadicPt i n)| ≤ C * θ ^ n)
    {u v : dyadicSet} (huM : (u.val : ℝ) ≤ M) (hvM : (v.val : ℝ) ≤ M)
    {N : ℕ} (hdist : |(u.val : ℝ) - (v.val : ℝ)| ≤ (1 / 2 : ℝ) ^ N) :
    |f u - f v| ≤ (2 * C / (1 - θ)) * θ ^ N := by
  have hsum_bound (L : ℕ) :
      ∑ j ∈ Finset.Icc N (N + L), θ ^ j ≤ θ ^ N / (1 - θ) := by
    have hshift : ∑ j ∈ Finset.Icc N (N + L), θ ^ j =
        θ ^ N * ∑ r ∈ Finset.range (L + 1), θ ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ j - N) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        simp only [Finset.mem_range]
        omega
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_Icc] at hj₁ hj₂
        omega
      · intro r hr
        simp only [Finset.mem_range] at hr
        exact ⟨N + r, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        rw [← pow_add, Nat.add_sub_cancel' hj.1]
    rw [hshift, geom_sum_eq hθ1.ne]
    have h1 : (θ ^ (L + 1) - 1) / (θ - 1) = (1 - θ ^ (L + 1)) / (1 - θ) := by
      field_simp [sub_ne_zero.2 hθ1.ne, sub_ne_zero.2 hθ1.ne']
      ring
    rw [h1, mul_div_assoc', mul_div_right_comm]
    have hpos : 0 < 1 - θ := sub_pos.2 hθ1
    have hle : 1 - θ ^ (L + 1) ≤ 1 := by
      have : 0 ≤ θ ^ (L + 1) := pow_nonneg hθ0 _
      linarith
    have hθN : 0 ≤ θ ^ N / (1 - θ) := div_nonneg (pow_nonneg hθ0 _) hpos.le
    calc θ ^ N / (1 - θ) * (1 - θ ^ (L + 1)) ≤ θ ^ N / (1 - θ) * 1 :=
          mul_le_mul_of_nonneg_left hle hθN
      _ = θ ^ N / (1 - θ) := mul_one _
  -- Represent `u` and `v` at a common dyadic level `N + L`.
  rcases u with ⟨u, mu, nu, rfl⟩
  rcases v with ⟨v, mv, nv, rfl⟩
  set L := max nu nv
  set ku := mu * 2 ^ (N + L - nu)
  set kv := mv * 2 ^ (N + L - nv)
  have hu_eq : (⟨(mu : ℝ≥0) / (2 : ℝ≥0) ^ nu, dyadicPoint_mem mu nu⟩ : dyadicSet) =
      dyadicPt ku (N + L) := by
    have h := dyadicPt_mul_pow_two mu nu (N + L - nu)
    rw [Nat.add_sub_cancel' (by omega : nu ≤ N + L)] at h
    exact h.symm
  have hv_eq : (⟨(mv : ℝ≥0) / (2 : ℝ≥0) ^ nv, dyadicPoint_mem mv nv⟩ : dyadicSet) =
      dyadicPt kv (N + L) := by
    have h := dyadicPt_mul_pow_two mv nv (N + L - nv)
    rw [Nat.add_sub_cancel' (by omega : nv ≤ N + L)] at h
    exact h.symm
  rw [hu_eq] at huM hdist
  rw [hv_eq] at hvM hdist
  have hkuM : ku ≤ M * 2 ^ (N + L) := by
    have huR : (ku : ℝ) / (2 : ℝ) ^ (N + L) ≤ M := by
      simpa [dyadicPt] using huM
    have h' : (ku : ℝ) ≤ (M * 2 ^ (N + L) : ℕ) := by
      push_cast
      exact (div_le_iff₀ (by positivity)).1 huR
    exact_mod_cast h'
  have hkvM : kv ≤ M * 2 ^ (N + L) := by
    have hvR : (kv : ℝ) / (2 : ℝ) ^ (N + L) ≤ M := by
      simpa [dyadicPt] using hvM
    have h' : (kv : ℝ) ≤ (M * 2 ^ (N + L) : ℕ) := by
      push_cast
      exact (div_le_iff₀ (by positivity)).1 hvR
    exact_mod_cast h'
  have hdiff_nat : |(ku : ℝ) - (kv : ℝ)| ≤ (2 ^ L : ℕ) := by
    simp only [dyadicPt, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
      NNReal.coe_ofNat] at hdist
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (N + L)),
      div_le_iff₀ (by positivity)] at hdist
    have hpow : (1 / 2 : ℝ) ^ N * (2 : ℝ) ^ (N + L) = (2 : ℝ) ^ L := by
      rw [one_div, inv_pow, pow_add, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    rw [hpow] at hdist
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hdist
  rw [hu_eq, hv_eq]
  rcases le_total ku kv with hle | hle
  · have hbound : kv ≤ ku + 2 ^ L := by
      have h' : (kv : ℝ) - (ku : ℝ) ≤ (2 ^ L : ℕ) := by linarith [(abs_le.1 hdiff_nat).1]
      have h'' : (kv : ℝ) ≤ ((ku + 2 ^ L : ℕ) : ℝ) := by push_cast at h' ⊢; linarith
      exact_mod_cast h''
    rw [abs_sub_comm]
    calc |f (dyadicPt kv (N + L)) - f (dyadicPt ku (N + L))|
        ≤ 2 * C * ∑ j ∈ Finset.Icc N (N + L), θ ^ j :=
          dyadic_chaining_aux hC hθ0 hedge L N ku kv hle hbound hkvM
      _ ≤ 2 * C * (θ ^ N / (1 - θ)) := by gcongr; exact hsum_bound L
      _ = (2 * C / (1 - θ)) * θ ^ N := by ring
  · have hbound : ku ≤ kv + 2 ^ L := by
      have h' : (ku : ℝ) - (kv : ℝ) ≤ (2 ^ L : ℕ) := by linarith [(abs_le.1 hdiff_nat).2]
      have h'' : (ku : ℝ) ≤ ((kv + 2 ^ L : ℕ) : ℝ) := by push_cast at h' ⊢; linarith
      exact_mod_cast h''
    calc |f (dyadicPt ku (N + L)) - f (dyadicPt kv (N + L))|
        ≤ 2 * C * ∑ j ∈ Finset.Icc N (N + L), θ ^ j :=
          dyadic_chaining_aux hC hθ0 hedge L N kv ku hle hbound hkuM
      _ ≤ 2 * C * (θ ^ N / (1 - θ)) := by gcongr; exact hsum_bound L
      _ = (2 * C / (1 - θ)) * θ ^ N := by ring

/-! ### Existence of everywhere-continuous 1D Brownian motion -/

/-- A geometric rate with `1/2 < chainingTheta ^ 4` and `chainingTheta < 1`. -/
private def chainingTheta : ℝ := 9 / 10

private lemma chainingTheta_pos : 0 < chainingTheta := by norm_num [chainingTheta]

private lemma chainingTheta_lt_one : chainingTheta < 1 := by norm_num [chainingTheta]

/-- The good path event on `dyadicSet → ℝ`: starts at `0` and satisfies a dyadic Hölder edge
bound on `[0, M]` for every `M : ℕ`. -/
private def goodPathSet : Set (dyadicSet → ℝ) :=
  {ω | ω (dyadicPt 0 0) = 0 ∧
    ∀ M : ℕ, ∃ K : ℕ, ∀ n (i : ℕ), i < M * 2 ^ n →
      |ω (dyadicPt (i + 1) n) - ω (dyadicPt i n)| ≤ (K : ℝ) * chainingTheta ^ n}

private lemma measurableSet_goodPathSet : MeasurableSet goodPathSet := by
  have heq : goodPathSet =
      {ω : dyadicSet → ℝ | ω (dyadicPt 0 0) = 0} ∩
      ⋂ M : ℕ, ⋃ K : ℕ, ⋂ n : ℕ, ⋂ i : Fin (M * 2 ^ n),
        {ω : dyadicSet → ℝ |
          |ω (dyadicPt (i.val + 1) n) - ω (dyadicPt i.val n)| ≤ (K : ℝ) * chainingTheta ^ n} := by
    ext ω
    simp only [goodPathSet, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨h0, hM⟩
      refine ⟨h0, fun M ↦ ?_⟩
      obtain ⟨K, hK⟩ := hM M
      exact ⟨K, fun n i ↦ hK n i.val i.isLt⟩
    · rintro ⟨h0, hM⟩
      refine ⟨h0, fun M ↦ ?_⟩
      obtain ⟨K, hK⟩ := hM M
      exact ⟨K, fun n i hi ↦ hK n ⟨i, hi⟩⟩
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · exact (measurable_pi_apply (dyadicPt 0 0)) (measurableSet_singleton 0)
  · refine MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun K ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun i ↦ ?_
    have hm : Measurable (fun ω : dyadicSet → ℝ ↦
        |ω (dyadicPt (i.val + 1) n) - ω (dyadicPt i.val n)|) :=
      continuous_abs.measurable.comp
        ((measurable_pi_apply (dyadicPt (i.val +
            1) n)).sub (measurable_pi_apply (dyadicPt i.val n)))
    exact hm measurableSet_Iic

private lemma cauchySeq_dyadicFloor_of_mem_goodPathSet {ω : dyadicSet → ℝ}
    (hω : ω ∈ goodPathSet) (t : ℝ≥0) :
    CauchySeq (fun n ↦ ω (dyadicFloor n t)) := by
  set M : ℕ := ⌊(t : ℝ)⌋₊ + 1
  have htM : (t : ℝ) ≤ M := by
    push_cast [M]
    exact (Nat.lt_floor_add_one (t : ℝ)).le
  obtain ⟨K, hK⟩ := hω.2 M
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hlim : Tendsto (fun N : ℕ ↦ (2 * (K : ℝ) / (1 - chainingTheta)) * chainingTheta ^ N)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one chainingTheta_pos.le chainingTheta_lt_one).const_mul
        (2 * (K : ℝ) / (1 - chainingTheta))
  obtain ⟨N, hN⟩ := (tendsto_order.1 hlim).2 ε hε |>.exists
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have huM : ((dyadicFloor m t).val : ℝ) ≤ M := (dyadicFloor_coe_le m t).trans htM
  have hvM : ((dyadicFloor n t).val : ℝ) ≤ M := (dyadicFloor_coe_le n t).trans htM
  have hdist : |((dyadicFloor m t).val : ℝ) - ((dyadicFloor n t).val : ℝ)| ≤ (1 / 2 : ℝ) ^ N := by
    have hm1 := dyadicFloor_coe_le m t
    have hm2 := sub_dyadicFloor_lt m t
    have hn1 := dyadicFloor_coe_le n t
    have hn2 := sub_dyadicFloor_lt n t
    have hmN : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    have hnN : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    rw [abs_le]
    constructor <;> linarith
  exact (dyadic_chaining_dist (Nat.cast_nonneg K) chainingTheta_pos.le chainingTheta_lt_one
    hK huM hvM hdist).trans_lt hN

/-- Continuous extension of a path in `goodPathSet`, extended by `0` outside `goodPathSet`. -/
private def extendGoodPath (t : ℝ≥0) (ω : dyadicSet → ℝ) : ℝ :=
  @ite ℝ (ω ∈ goodPathSet) (Classical.propDecidable _)
    (limUnder atTop (fun n ↦ ω (dyadicFloor n t))) 0

private lemma tendsto_extendGoodPath {ω : dyadicSet → ℝ} (hω : ω ∈ goodPathSet) (t : ℝ≥0) :
    Tendsto (fun n ↦ ω (dyadicFloor n t)) atTop (𝓝 (extendGoodPath t ω)) := by
  have hc := cauchySeq_dyadicFloor_of_mem_goodPathSet hω t
  simpa [extendGoodPath, hω] using hc.tendsto_limUnder

private lemma extendGoodPath_zero (ω : dyadicSet → ℝ) : extendGoodPath 0 ω = 0 := by
  by_cases hω : ω ∈ goodPathSet
  · have ht := tendsto_extendGoodPath hω 0
    have hconst : (fun n ↦ ω (dyadicFloor n 0)) = fun _ ↦ 0 := by
      ext n
      rw [dyadicFloor_zero, hω.1]
    rw [hconst] at ht
    exact (tendsto_nhds_unique ht tendsto_const_nhds)
  · simp [extendGoodPath, hω]

private lemma extendGoodPath_continuous (ω : dyadicSet → ℝ) :
    Continuous (extendGoodPath · ω) := by
  by_cases hω : ω ∈ goodPathSet
  · rw [continuous_iff_continuousAt]
    intro t
    set M : ℕ := ⌊(t : ℝ)⌋₊ + 2
    obtain ⟨K, hK⟩ := hω.2 M
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hlim : Tendsto (fun N : ℕ ↦ (2 * (K : ℝ) / (1 - chainingTheta)) * chainingTheta ^ N)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one chainingTheta_pos.le chainingTheta_lt_one).const_mul
          (2 * (K : ℝ) / (1 - chainingTheta))
    obtain ⟨N, hN⟩ := (tendsto_order.1 hlim).2 ε hε |>.exists
    refine ⟨min 1 ((1 / 2 : ℝ) ^ (N + 1)), by positivity, fun s hs ↦ ?_⟩
    have hs1 : dist s t < 1 := lt_of_lt_of_le hs (min_le_left _ _)
    have hs2 : dist s t < (1 / 2 : ℝ) ^ (N + 1) := lt_of_lt_of_le hs (min_le_right _ _)
    have hsR : |(s : ℝ) - (t : ℝ)| < (1 / 2 : ℝ) ^ (N + 1) := by
      simpa [NNReal.dist_eq, Real.dist_eq] using hs2
    have htM : (t : ℝ) ≤ M := by
      have := Nat.lt_floor_add_one (t : ℝ)
      have hM : (M : ℝ) = (⌊(t : ℝ)⌋₊ : ℝ) + 2 := by push_cast [M]; ring
      linarith
    have hsM : (s : ℝ) ≤ M := by
      have hs1' : |(s : ℝ) - (t : ℝ)| < 1 := by
        simpa [NNReal.dist_eq, Real.dist_eq] using hs1
      have h1 := (abs_lt.1 hs1').2
      have := Nat.lt_floor_add_one (t : ℝ)
      have hM : (M : ℝ) = (⌊(t : ℝ)⌋₊ : ℝ) + 2 := by push_cast [M]; ring
      linarith
    have hbound : ∀ᶠ n in atTop,
        |ω (dyadicFloor n s) - ω (dyadicFloor n t)| ≤
          (2 * (K : ℝ) / (1 - chainingTheta)) * chainingTheta ^ N := by
      filter_upwards [Filter.eventually_ge_atTop (N + 1)] with n hn
      have h1 : ((dyadicFloor n s).val : ℝ) ≤ M := (dyadicFloor_coe_le n s).trans hsM
      have h2 : ((dyadicFloor n t).val : ℝ) ≤ M := (dyadicFloor_coe_le n t).trans htM
      have hdist : |((dyadicFloor n s).val : ℝ) - ((dyadicFloor n t).val : ℝ)| ≤
          (1 / 2 : ℝ) ^ N := by
        have hns1 := dyadicFloor_coe_le n s
        have hns2 := sub_dyadicFloor_lt n s
        have hnt1 := dyadicFloor_coe_le n t
        have hnt2 := sub_dyadicFloor_lt n t
        have hnN : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (N + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
        have hhalf : (1 / 2 : ℝ) ^ (N + 1) + (1 / 2 : ℝ) ^ (N + 1) = (1 / 2 : ℝ) ^ N := by
          rw [pow_succ]; ring
        have habs := abs_lt.1 hsR
        rw [abs_le]
        constructor <;> linarith
      exact dyadic_chaining_dist (Nat.cast_nonneg K) chainingTheta_pos.le chainingTheta_lt_one
        hK h1 h2 hdist
    have hlim_diff : Tendsto (fun n ↦ |ω (dyadicFloor n s) - ω (dyadicFloor n t)|) atTop
        (𝓝 |extendGoodPath s ω - extendGoodPath t ω|) :=
      ((tendsto_extendGoodPath hω s).sub (tendsto_extendGoodPath hω t)).abs
    rw [Real.dist_eq]
    exact (le_of_tendsto hlim_diff hbound).trans_lt hN
  · have hzero : (extendGoodPath · ω) = fun _ ↦ 0 := by
      ext t
      simp [extendGoodPath, hω]
    rw [hzero]
    exact continuous_const

private lemma measurable_extendGoodPath (t : ℝ≥0) : Measurable (extendGoodPath t) := by
  have hlim : ∀ ω, Tendsto (fun n ↦ goodPathSet.indicator (fun ω' ↦ ω' (dyadicFloor n t)) ω)
      atTop (𝓝 (extendGoodPath t ω)) := by
    intro ω
    by_cases hω : ω ∈ goodPathSet
    · simpa [Set.indicator_of_mem hω] using tendsto_extendGoodPath hω t
    · simp [extendGoodPath, hω]
  exact measurable_of_tendsto_metrizable
    (fun n ↦ (measurable_pi_apply (dyadicFloor n t)).indicator measurableSet_goodPathSet)
    (tendsto_pi_nhds.2 hlim)

/-! ### A fourth-moment estimate on families of short increments -/

private def normalFourthMoment : ℝ :=
  ∫ x : ℝ, |x| ^ 4 ∂gaussianReal 0 1

private lemma normalFourthMoment_nonneg : 0 ≤ normalFourthMoment :=
  integral_nonneg fun _ => by positivity

private lemma gaussian_fourth_moment (v : ℝ≥0) :
    ∫ x : ℝ, |x| ^ 4 ∂gaussianReal 0 v = (v : ℝ) ^ 2 * normalFourthMoment := by
  have hmap : (gaussianReal 0 1).map (√(v : ℝ) * ·) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt v.coe_nonneg)
  rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
  have hpow : |√(v : ℝ)| ^ 4 = (v : ℝ) ^ 2 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), show 4 = 2 * 2 by rfl, pow_mul,
      Real.sq_sqrt v.coe_nonneg]
  simp_rw [abs_mul, mul_pow, hpow]
  exact integral_const_mul _ _

section Increments

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ}

private lemma increment_tail (hW : IsPreBrownianReal W P) {s t : ℝ≥0} {n : ℕ}
    (hst : |(s : ℝ) - (t : ℝ)| ≤ (1 / 2 : ℝ) ^ n) :
    P.real {ω | chainingTheta ^ n < |W s ω - W t ω|} ≤
      normalFourthMoment * ((1 / 2 : ℝ) ^ 2 / chainingTheta ^ 4) ^ n := by
  let v := nnDist (s : ℝ) (t : ℝ)
  let X := W s - W t
  have hX : HasLaw X (gaussianReal 0 v) P := hW.hasLaw_sub s t
  have hmem : MemLp X ((4 : ℕ) : ℝ≥0∞) P := hX.memLp (memLp_id_gaussianReal' _ (by simp))
  have hint : Integrable (fun ω => |X ω| ^ 4) P := hmem.integrable_norm_pow'
  have hm : ∫ ω, |X ω| ^ 4 ∂P = (v : ℝ) ^ 2 * normalFourthMoment :=
    (hX.integral_comp (f := fun x => |x| ^ 4) (by fun_prop)).trans (gaussian_fourth_moment v)
  have hv : (v : ℝ) ≤ (1 / 2 : ℝ) ^ n := by
    unfold v
    rw [coe_nnDist, Real.dist_eq]
    exact hst
  have hθ := chainingTheta_pos
  rw [div_pow, ← mul_div_assoc, pow_right_comm chainingTheta 4 n,
    pow_right_comm (1 / 2 : ℝ) 2 n, le_div_iff₀' (by positivity)]
  calc
    _ ≤ (chainingTheta ^ n) ^ 4 * P.real {ω | (chainingTheta ^ n) ^ 4 ≤ |X ω| ^ 4} := by
      refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)
      intro ω hω
      change chainingTheta ^ n < |X ω| at hω
      exact pow_le_pow_left₀ (by positivity) hω.le 4
    _ ≤ ∫ ω, |X ω| ^ 4 ∂P :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => by positivity) hint _
    _ = _ := hm
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v.coe_nonneg hv 2)
        normalFourthMoment_nonneg

/-- At level `n` we allow `M * 2 ^ n` increments of length at most `2⁻ⁿ`.
The union bound leaves a geometric series with ratio `1 / (2 * chainingTheta ^ 4)`. -/
private lemma ae_increment_bound (hW : IsPreBrownianReal W P) (M : ℕ)
    (s t : (n : ℕ) → Fin (M * 2 ^ n) → ℝ≥0)
    (hst : ∀ n i, |(s n i : ℝ) - (t n i : ℝ)| ≤ (1 / 2 : ℝ) ^ n) :
    ∀ᵐ ω ∂P, ∃ K : ℕ, ∀ n i, |W (s n i) ω - W (t n i) ω| ≤ (K : ℝ) * chainingTheta ^ n := by
  let bad (n : ℕ) := ⋃ i, {ω | chainingTheta ^ n < |W (s n i) ω - W (t n i) ω|}
  let q : ℝ := (1 / 2 : ℝ) ^ 2 / chainingTheta ^ 4
  have hbound (n : ℕ) : P.real (bad n) ≤ (M : ℝ) * normalFourthMoment * (2 * q) ^ n := by
    calc
      _ ≤ ∑ i, P.real {ω | chainingTheta ^ n < |W (s n i) ω - W (t n i) ω|} :=
        measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin (M * 2 ^ n), normalFourthMoment * q ^ n :=
        Finset.sum_le_sum fun i _ => increment_tail hW (hst n i)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
        ring
  have hsum : Summable (fun n => P.real (bad n)) :=
    .of_nonneg_of_le (fun _ => measureReal_nonneg) hbound
      ((summable_geometric_of_lt_one (r := 2 * q) (by norm_num [q, chainingTheta])
        (by norm_num [q, chainingTheta])).mul_left _)
  have hfin : ∑' n, P (bad n) ≠ ∞ := by
    simpa only [ofReal_measureReal (measure_ne_top _ _)] using hsum.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  -- The finitely many earlier levels can be absorbed into the same bound.
  let ratio (p : Σ n : Fin N, Fin (M * 2 ^ n.val)) :=
    |W (s p.1 p.2) ω - W (t p.1 p.2) ω| / chainingTheta ^ p.1.val
  obtain ⟨C, hC⟩ := (Set.finite_range ratio).bddAbove
  refine ⟨⌈max 1 C⌉₊, fun n i => ?_⟩
  have hθ := chainingTheta_pos
  by_cases hn : N ≤ n
  · have hle : |W (s n i) ω - W (t n i) ω| ≤ chainingTheta ^ n :=
      le_of_not_gt fun h => hN n hn (mem_iUnion.2 ⟨i, h⟩)
    exact hle.trans (le_mul_of_one_le_left (by positivity)
      ((le_max_left _ _).trans (Nat.le_ceil _)))
  · rw [← div_le_iff₀ (by positivity)]
    exact (hC (mem_range_self (f := ratio) ⟨⟨n, lt_of_not_ge hn⟩, i⟩)).trans
      ((le_max_right _ _).trans (Nat.le_ceil _))

end Increments

/-! ### The continuous modification of the coordinate process -/

private def dyadicSample (ω : ℝ≥0 → ℝ) (d : dyadicSet) : ℝ := ω d.val

variable {P : Measure (ℝ≥0 → ℝ)} [IsProbabilityMeasure P]

private lemma ae_goodPath (hW : IsPreBrownianReal (fun t ω => ω t) P) :
    ∀ᵐ ω ∂P, dyadicSample ω ∈ goodPathSet := by
  have hedge (M : ℕ) : ∀ᵐ ω ∂P, ∃ K : ℕ, ∀ n (i : ℕ), i < M * 2 ^ n →
      |dyadicSample ω (dyadicPt (i + 1) n) - dyadicSample ω (dyadicPt i n)| ≤
        (K : ℝ) * chainingTheta ^ n := by
    have hdist (n : ℕ) (i : Fin (M * 2 ^ n)) :
        |((dyadicPt (i.val + 1) n).val : ℝ) - ((dyadicPt i.val n).val : ℝ)| ≤
          (1 / 2 : ℝ) ^ n := by
      simp only [dyadicPt, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
        NNReal.coe_ofNat, Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_one]
      rw [← sub_div, add_sub_cancel_left, abs_of_pos (by positivity), div_pow, one_pow]
    filter_upwards [ae_increment_bound hW M
      (fun n i => (dyadicPt (i.val + 1) n).val) (fun n i => (dyadicPt i.val n).val)
      hdist] with ω hω
    obtain ⟨K, hK⟩ := hω
    exact ⟨K, fun n i hi => hK n ⟨i, hi⟩⟩
  filter_upwards [hW.eval_zero_ae_eq_zero, ae_all_iff.2 hedge] with ω h0 hω
  exact ⟨by simpa [dyadicSample, dyadicPt] using h0, hω⟩

/-- For each fixed time the dyadic approximation converges to the original coordinate
almost surely. The exceptional set may depend on the time. -/
private lemma ae_eq_extension (hW : IsPreBrownianReal (fun t ω => ω t) P) (t : ℝ≥0) :
    (fun ω => ω t) =ᵐ[P] (fun ω => extendGoodPath t (dyadicSample ω)) := by
  have hdist (n : ℕ) :
      |(t : ℝ) - ((dyadicFloor n t).val : ℝ)| ≤ (1 / 2 : ℝ) ^ n := by
    rw [abs_of_nonneg (sub_nonneg.2 (dyadicFloor_coe_le n t))]
    exact (sub_dyadicFloor_lt n t).le
  filter_upwards [ae_goodPath hW, ae_increment_bound hW 1 (fun _ _ => t)
    (fun n _ => (dyadicFloor n t).val) (fun n _ => hdist n)] with ω hgood hω
  obtain ⟨K, hK⟩ := hω
  refine tendsto_nhds_unique ?_ (tendsto_extendGoodPath hgood t)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun n => (K : ℝ) * chainingTheta ^ n)
    (fun _ => norm_nonneg _) (fun n => ?_) ?_
  · rw [Real.norm_eq_abs, abs_sub_comm]
    exact hK n ⟨0, by positivity⟩
  · simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one chainingTheta_pos.le chainingTheta_lt_one).const_mul
        (K : ℝ)

open ProbabilityTheory.BrownianReal in
/-- **Existence of an everywhere-continuous standard one-dimensional Brownian motion** starting
identically at `0` on a probability space. -/
theorem exists_continuous_isBrownianReal :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsBrownianReal W P ∧
      (∀ t, Measurable (W t)) ∧ (∀ ω, W 0 ω = 0) ∧ (∀ ω, Continuous (W · ω)) := by
  let μ := projectiveLimit (α := fun _ : ℝ≥0 => ℝ) projectiveFamily
    isProjectiveMeasureFamily_projectiveFamily
  have hW : IsPreBrownianReal (fun t ω => ω t) μ := by
    refine ⟨fun I => ⟨I.measurable_restrict.aemeasurable, ?_⟩⟩
    exact isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_projectiveFamily I
  let B (t : ℝ≥0) (ω : ℝ≥0 → ℝ) := extendGoodPath t (dyadicSample ω)
  have hc (ω : ℝ≥0 → ℝ) : Continuous (B · ω) := extendGoodPath_continuous _
  have hm : Measurable dyadicSample := measurable_pi_iff.2 fun d => measurable_pi_apply d.val
  exact ⟨ℝ≥0 → ℝ, inferInstance, μ, B, inferInstance,
    ⟨hW.congr (ae_eq_extension hW), ae_of_all _ hc⟩,
    fun t => (measurable_extendGoodPath t).comp hm, fun _ => extendGoodPath_zero _, hc⟩

end PolyaHighDim
