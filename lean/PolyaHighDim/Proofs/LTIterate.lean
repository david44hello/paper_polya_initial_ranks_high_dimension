-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
import HeatDomain.Slice
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public noncomputable section

open MeasureTheory

namespace PolyaHighDim

/- The outer slice fixes the last coordinate y. The next slice fixes z,
so the two-dimensional parameter has coordinates (z, y). -/
private lemma pairCoord_iterate {d p : ℕ} (h : p + 2 = d)
    (x : Euc p) (z y : Euc 1) :
    pairCoord (show p + 1 + 1 = d from h) (pairCoord rfl x z) y =
      pairCoord h x (pairCoord rfl z y) := by
  ext i
  by_cases hi : i.val < p
  · have hi' : i.val < p + 1 := by omega
    simp only [pairCoord, PiLp.toLp_apply, dite_eq_left hi', dite_eq_left hi]
  by_cases hi' : i.val < p + 1
  · have hz : i.val - p < 1 := by omega
    simp only [pairCoord, PiLp.toLp_apply, dite_eq_left hi', dite_eq_right hi, dite_eq_left hz]
  · have hy : ¬ i.val - p < 1 := by omega
    simp only [pairCoord, PiLp.toLp_apply, dite_eq_right hi', dite_eq_right hi,
      dite_eq_right hy, Nat.sub_sub]

private lemma affineSlice_iterate {d p : ℕ} (h : p + 2 = d)
    (O : OrthGroup d) (U : Set (Euc d)) (z y : Euc 1) :
    affineSlice (show p + 1 = p + 1 from rfl) 1
        (affineSlice (show p + 1 + 1 = d from h) O U y) z =
      affineSlice h O U (pairCoord rfl z y) := by
  have hid (v : Euc (p + 1)) : actOrth 1 v = v := by
    ext i
    simp [actOrth]
  ext x
  simp only [affineSlice, Set.mem_ofPred_eq, hid, pairCoord_iterate h]

private lemma integral_pairCoord_two (f : Euc 2 → ℝ) (hf : Integrable f) :
    Integrable (fun y : Euc 1 => ∫ z : Euc 1, f (pairCoord rfl z y)) ∧
    (∫ y : Euc 1, ∫ z : Euc 1, f (pairCoord rfl z y)) = ∫ w, f w := by
  have hpair : MeasurePreserving
      (fun w : Euc 1 × Euc 1 => pairCoord (d := 2) rfl w.1 w.2)
      (volume.prod volume) volume :=
    HeatDomain.measurePreserving_pairCoord (show 1 + 1 = 2 from rfl)
  have hg := hpair.integrable_comp_of_integrable hf
  refine ⟨hg.integral_prod_right, (integral_prod_symm _ hg).symm.trans ?_⟩
  have heq := integral_map hpair.measurable.aemeasurable (f := f)
    (by rw [hpair.map_eq]; exact hf.aestronglyMeasurable)
  rw [hpair.map_eq] at heq
  exact heq.symm

/-- Iterate the one-dimensional Riesz mean bounds at exponents 1 and 3/2
to obtain the two-dimensional slicing bound with constant C * D. -/
theorem lt_iterate {C D T : ℝ} (hC : 0 < C) (hD : 0 < D) (hT : 0 < T)
    (hBLY : BerezinLiYau)
    (hInt : ∀ (hBLY : BerezinLiYau) {d p k : ℕ} (hpk : p + k = d)
      (hp : 1 ≤ p) (O : OrthGroup d) {U : Set (Euc d)} (hU : IsBoundedPosOpen U)
      {q T : ℝ} (hq : 1 ≤ q) (hT : 0 < T),
      Integrable fun y : Euc k => rieszMean q (affineSlice hpk O U y) T)
    (h1 : ∀ {d p : ℕ} (h : p + 1 = d), 1 ≤ p →
      ∀ (O : OrthGroup d) {U : Set (Euc d)}, IsBoundedPosOpen U →
        rieszMean 1 U T ≤ C * ∫ y, rieszMean (3 / 2) (affineSlice h O U y) T)
    (h2 : ∀ {d p : ℕ} (h : p + 1 = d), 1 ≤ p →
      ∀ (O : OrthGroup d) {U : Set (Euc d)}, IsBoundedPosOpen U →
        rieszMean (3 / 2) U T ≤ D * ∫ y, rieszMean 2 (affineSlice h O U y) T) :
    ∀ {d p : ℕ} (h : p + 2 = d), 1 ≤ p →
      ∀ (O : OrthGroup d) {U : Set (Euc d)}, IsBoundedPosOpen U →
        rieszMean 1 U T ≤ (C * D) * ∫ y, rieszMean 2 (affineSlice h O U y) T := by
  intro d p h hp O U hU
  have h' : p + 1 + 1 = d := h
  have hp' : 1 ≤ p + 1 := Nat.succ_pos p
  let S := affineSlice h' O U
  let f := fun w : Euc 2 => rieszMean 2 (affineSlice h O U w) T
  have hS := hInt hBLY h' hp' O hU (by norm_num : (1 : ℝ) ≤ 3 / 2) hT
  obtain ⟨hint, heq⟩ := integral_pairCoord_two f
    (hInt hBLY h hp O hU (by norm_num : (1 : ℝ) ≤ 2) hT)
  have hstep (y : Euc 1) :
      rieszMean (3 / 2) (S y) T ≤ D * ∫ z : Euc 1, f (pairCoord rfl z y) := by
    rcases (S y).eq_empty_or_nonempty with hy | hy
    · rw [hy, rieszMean, ite_eq_left rfl]
      apply mul_nonneg hD.le
      apply integral_nonneg
      intro z
      change 0 ≤ rieszMean 2 (affineSlice h O U (pairCoord rfl z y)) T
      rw [rieszMean]
      split
      · exact le_rfl
      · exact tsum_nonneg fun _ => Real.rpow_nonneg (le_max_right _ _) _
    have hopen : IsOpen (S y) := HeatDomain.isOpen_affineSlice h' O hU.1 y
    have hb : Bornology.IsBounded (S y) := HeatDomain.isBounded_affineSlice h' O hU.2.1 y
    have hs : IsBoundedPosOpen (S y) := ⟨hopen, hb, hopen.measure_pos volume hy⟩
    have hbound := h2 (show p + 1 = p + 1 from rfl) hp 1 hs
    simp only [S, affineSlice_iterate h] at hbound
    exact hbound
  calc
    rieszMean 1 U T ≤ C * ∫ y, rieszMean (3 / 2) (S y) T := h1 h' hp' O hU
    _ ≤ C * ∫ y : Euc 1, D * ∫ z : Euc 1, f (pairCoord rfl z y) :=
      mul_le_mul_of_nonneg_left (integral_mono hS (hint.const_mul D) hstep) hC.le
    _ = (C * D) * ∫ w, f w := by rw [integral_const_mul, heq, mul_assoc]

end PolyaHighDim
