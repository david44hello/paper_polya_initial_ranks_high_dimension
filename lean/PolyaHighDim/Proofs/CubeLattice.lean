-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.CubeDefs
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public noncomputable section

open MeasureTheory Set

namespace PolyaHighDim.Cubes

variable {d : ℕ}

/-- The half-open box with integer upper corner `z`. -/
private def latticeBox (z : Fin d → ℤ) : Set (Euc d) :=
  WithLp.ofLp ⁻¹' (Set.univ.pi fun i => Ioc ((z i : ℝ) - 1) (z i : ℝ))

private theorem latticeBox_measurable (z : Fin d → ℤ) : MeasurableSet (latticeBox z) :=
  (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioc)).preimage
    (PiLp.volume_preserving_ofLp (Fin d)).measurable

private theorem latticeBox_volume (z : Fin d → ℤ) : volume (latticeBox z) = 1 := by
  unfold latticeBox
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioc)).nullMeasurableSet,
    Real.volume_pi_Ioc]
  simp

/-- A positive index `n` gives the intervals `(n-1,n]` and `(-n,1-n]`. -/
private def boxTip (n : ℕ) (b : Bool) : ℤ := if b then n else 1 - (n : ℤ)

private theorem boxTip_unique {n m : ℕ} {b c : Bool} (hn : 0 < n) (hm : 0 < m)
    (h : boxTip n b = boxTip m c) : n = m ∧ b = c := by
  cases b <;> cases c <;> simp [boxTip] at h ⊢ <;> omega

private theorem boxTip_sq_le {n : ℕ} {b : Bool} {x : ℝ} (hn : 0 < n)
    (hx : x ∈ Ioc ((boxTip n b : ℝ) - 1) (boxTip n b : ℝ)) : x ^ 2 ≤ (n : ℝ) ^ 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [sq_le_sq, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), abs_le]
  cases b <;> simp [boxTip] at hx <;> constructor <;> linarith

/-- Pack all sign choices of the unit boxes into the closed ball. This also
covers the empty tuple in dimension zero. -/
private theorem orthant_count {A : Type} [Fintype A] {R : ℝ} (hR : 0 ≤ R)
    (k : A → Fin d → ℕ) (hinj : Function.Injective k) (hpos : ∀ a i, 0 < k a i)
    (hrad : ∀ a, ∑ i, (k a i : ℝ) ^ 2 ≤ R ^ 2) :
    (Fintype.card A : ℝ) ≤ R ^ d * unitBallVol d / 2 ^ d := by
  let z (p : A × (Fin d → Bool)) (i : Fin d) := boxTip (k p.1 i) (p.2 i)
  let B (p : A × (Fin d → Bool)) := latticeBox (z p)
  have hd : Pairwise (fun p q => Disjoint (B p) (B q)) := by
    intro p q hpq
    refine Set.disjoint_left.mpr fun x hxp hxq => hpq ?_
    have he (i : Fin d) : z p i = z q i :=
      (Int.ceil_eq_iff.mpr (Set.mem_univ_pi.mp hxp i)).symm.trans
        (Int.ceil_eq_iff.mpr (Set.mem_univ_pi.mp hxq i))
    have hu (i : Fin d) := boxTip_unique (hpos p.1 i) (hpos q.1 i) (he i)
    exact Prod.ext (hinj (funext fun i => (hu i).1)) (funext fun i => (hu i).2)
  have hsub : (⋃ p, B p) ⊆ Metric.closedBall (0 : Euc d) R := by
    refine iUnion_subset fun p x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg x) hR,
      EuclideanSpace.real_norm_sq_eq]
    exact le_trans (Finset.sum_le_sum fun i _ =>
      boxTip_sq_le (hpos p.1 i) (Set.mem_univ_pi.mp hx i)) (hrad p.1)
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ d)).mpr
  calc
    _ = volume.real (⋃ p, B p) := by
      rw [measureReal_iUnion_fintype (f := B) hd (fun p => latticeBox_measurable (z p))
        (fun p => by simp [B, latticeBox_volume])]
      simp [B, measureReal_def, latticeBox_volume, Fintype.card_prod]
    _ ≤ volume.real (Metric.closedBall (0 : Euc d) R) :=
      measureReal_mono hsub measure_closedBall_lt_top.ne
    _ = _ := by
      rw [Measure.addHaar_real_closedBall volume _ hR, finrank_euclideanSpace_fin]
      rfl

private def modeSupport (k : Mode) : Finset (Fin 4) := Finset.univ.filter fun i => 0 < k i

/-- On a single support, restriction gives an injective family of positive tuples. -/
private theorem support_count {R : ℝ} (hR : 0 ≤ R) (S : Finset Mode)
    (hs : ∀ k ∈ S, ∑ i, (k i : ℝ) ^ 2 ≤ R ^ 2) (I : Finset (Fin 4)) :
    ((S.filter fun k => modeSupport k = I).card : ℝ) ≤
      R ^ I.card * unitBallVol I.card / 2 ^ I.card := by
  let T := S.filter fun k => modeSupport k = I
  let e : Fin I.card ≃ I := I.equivFin.symm
  let k (a : T) (i : Fin I.card) := a.val (e i)
  have hsupp (a : T) (i : Fin 4) : i ∈ I ↔ 0 < a.val i := by
    have ha := (Finset.mem_filter.mp a.property).2
    rw [← ha]
    simp [modeSupport]
  have hinj : Function.Injective k := by
    intro a b hab
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ I
    · obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
      simpa [k, hj] using congrFun hab j
    · have ha := mt (hsupp a i).mpr hi
      have hb := mt (hsupp b i).mpr hi
      exact (Nat.eq_zero_of_not_pos ha).trans (Nat.eq_zero_of_not_pos hb).symm
  have hpos (a : T) (i : Fin I.card) : 0 < k a i := (hsupp a (e i)).mp (e i).property
  have hrad (a : T) : ∑ i, (k a i : ℝ) ^ 2 ≤ R ^ 2 := by
    calc
      _ = ∑ j : I, (a.val j : ℝ) ^ 2 := e.sum_comp (fun j => (a.val j : ℝ) ^ 2)
      _ = ∑ j ∈ I, (a.val j : ℝ) ^ 2 := I.sum_coe_sort (fun j => (a.val j : ℝ) ^ 2)
      _ ≤ ∑ j, (a.val j : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun _ _ _ => sq_nonneg _)
      _ ≤ R ^ 2 := hs a.val (Finset.mem_filter.mp a.property).1
  simpa only [Fintype.card_coe] using orthant_count hR k hinj hpos hrad

private def orthantVolume (L E : ℝ) (d : ℕ) : ℝ :=
  (√E / (Real.pi / L)) ^ d * unitBallVol d / 2 ^ d

private theorem orthantVolume_zero (L E : ℝ) : orthantVolume L E 0 = 1 := by
  unfold orthantVolume unitBallVol
  rw [volume_euclideanSpace_eq_dirac (Fin 0)]
  simp

private theorem orthantVolume_pos_dim (L E : ℝ) (hd : 1 ≤ d) :
    orthantVolume L E d = L ^ d * weylConst 0 d * (√E) ^ d := by
  rw [orthantVolume, weylConst_zero_eq hd, Real.rpow_neg (by positivity), Real.rpow_natCast]
  simp only [mul_pow, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- Summing over supports gives the binomial multiplicities 1, 4, 6, 4, 1. -/
private theorem sum_orthantVolume (L E : ℝ) (hE : 0 ≤ E) :
    ∑ I ∈ (Finset.univ : Finset (Fin 4)).powerset, orthantVolume L E I.card =
      latticeBound L E := by
  have hthree : (√E) ^ 3 = E ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hE]
    norm_num
  have hfour : (√E) ^ 4 = E ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hE]
  rw [Finset.sum_powerset_apply_card (orthantVolume L E), Finset.card_univ, Fintype.card_fin]
  norm_num [Finset.sum_range_succ, Nat.choose, nsmul_eq_mul]
  rw [orthantVolume_zero, orthantVolume_pos_dim L E (d := 1) (by decide),
    orthantVolume_pos_dim L E (d := 2) (by decide),
    orthantVolume_pos_dim L E (d := 3) (by decide),
    orthantVolume_pos_dim L E (d := 4) (by decide),
    hthree, hfour, Real.sq_sqrt hE, Real.sqrt_eq_rpow, latticeBound]
  ring

/-- The orthant lattice count for a four-dimensional Neumann cube. -/
theorem cube_lattice (L E : ℝ) (hL : 0 < L) (hE : 0 ≤ E) (S : Finset Mode)
    (hs : ∀ k ∈ S, freq L k ≤ E) : (S.card : ℝ) ≤ latticeBound L E := by
  have hπ : 0 < Real.pi / L := div_pos Real.pi_pos hL
  have hR : 0 ≤ √E / (Real.pi / L) := div_nonneg (Real.sqrt_nonneg E) hπ.le
  have hrad (k : Mode) (hk : k ∈ S) : ∑ i, (k i : ℝ) ^ 2 ≤ (√E / (Real.pi / L)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hE, le_div_iff₀ (pow_pos hπ 2), mul_comm]
    exact hs k hk
  have hmap : Set.MapsTo modeSupport (↑S : Set Mode)
      (↑(Finset.univ : Finset (Fin 4)).powerset : Set (Finset (Fin 4))) :=
    fun k _ => Finset.mem_powerset.mpr (Finset.subset_univ _)
  rw [Finset.card_eq_sum_card_fiberwise hmap, Nat.cast_sum, ← sum_orthantVolume L E hE]
  exact Finset.sum_le_sum fun I _ => support_count hR S hrad I

end PolyaHighDim.Cubes
