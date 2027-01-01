-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.GaussPair
public import PolyaHighDim.Proofs.GaussShift
public import PolyaHighDim.Proofs.SparseEnergy
public import PolyaHighDim.Proofs.ConjugateEnergy

/-! A uniform perturbation estimate on a bounded Gaussian Rayleigh sublevel.
We apply the ordinary translation estimate to the conjugated function.
The shift back into the lower half-space incorporates the density ratio. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Classical
namespace PolyaHighDim

namespace Perturb

def cost (B K C : ℝ) := 3 * B + 2 * C * K + 1 + B * K

theorem ratio_bound {B K b C M E T M' E' E'' : ℝ}
    (hB : 0 < B) (hK : 0 < K) (hC : 0 < C) (hb : 0 < b) (hb1 : b ≤ 1)
    (hk : K * b ≤ 1/2) (hm : 0 < M) (he : 0 ≤ E)
    (hr : E/M ≤ B) (ht : T ≤ K * b^4 * M)
    (hm' : M - T ≤ M') (hm'' : M' ≤ M)
    (he' : E' ≤ (1+b)*E + C / b^3 * T)
    (he'' : E'' ≤ (1+b)*E' + b*M') :
    0 < M' ∧ E'' / M' ≤ E/M + 2 * cost B K C * b := by
  have ht' : T ≤ K * b * M :=
    ht.trans (by gcongr; exact pow_le_of_le_one hb.le hb1 (by norm_num))
  have hhalf : M / 2 ≤ M' := by linarith [mul_le_mul_of_nonneg_right hk hm.le]
  have hmpos := (half_pos hm).trans_le hhalf
  have hpen : C / b^3 * T ≤ C * K * b * M := by
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ C / b^3)).trans_eq ?_
    field_simp
  have henergy : E'' ≤ E + (3 * B + 2 * C * K + 1) * b * M := by
    have ha : (1 + b)^2 ≤ 1 + 3 * b := by nlinarith
    have h1 := mul_le_mul_of_nonneg_right ha he
    have h2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hm).mp hr) hb.le
    have h3 := mul_le_mul_of_nonneg_right (show 1 + b ≤ 2 by linarith)
      (by positivity : 0 ≤ C * K * b * M)
    have h4 := mul_le_mul_of_nonneg_left (he'.trans (add_le_add le_rfl hpen))
      (by positivity : 0 ≤ 1+b)
    linarith only [he'', h1, h2, h3, h4, mul_le_mul_of_nonneg_left hm'' hb.le]
  have hdecr : E / M * (M - M') ≤ B * (K * b * M) :=
    mul_le_mul hr (by linarith) (by linarith) hB.le
  have hc : 0 ≤ cost B K C * b := by unfold cost; positivity
  have hdiff : E'' ≤ E/M*M' + cost B K C * b * M := by
    rw [mul_sub, div_mul_cancel₀ _ hm.ne'] at hdecr
    unfold cost
    linarith only [hdecr, henergy]
  exact ⟨hmpos, (div_le_iff₀ hmpos).mpr (by
    linarith only [hdiff, mul_le_mul_of_nonneg_left hhalf hc])⟩

variable {d : ℕ}

def tail (hd : 2 ≤ d) (g : Euc d → ℝ) : ℝ :=
  ∫ x in {x : Euc d | 0 < x ⟨0,Nat.le_of_succ_le hd⟩}, g x ^ 2 * gaussDensity x

theorem tail_bound (hd : 2 ≤ d) {a B : ℝ} (ha : 0 < a)
    (g : Euc d → ℝ) (hg : IsSmoothGaussTest g) (hm : 0 < gaussMass g)
    (hr : gaussRayleigh g ≤ B)
    (hs : ∀ p : Euc d, 0 < p ⟨0,Nat.le_of_succ_le hd⟩ →
      vol ({x | g x > 0} ∩ Metric.ball p a) ≤ (1/2)*vol (Metric.ball p a)) :
    tail hd g ≤ (2 * (B + (d:ℝ)/2)) * Real.sqrt a ^ 4 * gaussMass g := by
  let f := fun x => g x * Real.sqrt (gaussDensity x)
  obtain ⟨hc,hk,hE⟩ := conjugate_energy g hg
  have heq : {x | f x ≠ 0} = {x | g x > 0} := by
    ext x
    simp only [mem_ofPred, f, ne_eq, mul_eq_zero, (Real.sqrt_pos.mpr (gaussDensity_pos x)).ne',
      or_false]
    exact (hg.2.2 x).lt_iff_ne'.symm
  have hh := sparse_energy hd ha (f := f) hc hk (by rw [heq]; exact hs)
  have he : gaussEnergy g ≤ B * gaussMass g := (div_le_iff₀ hm).mp hr
  simp only [f, mul_pow, Real.sq_sqrt (gaussDensity_pos _).le] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left hE (by positivity)).trans ?_)
  rw [show Real.sqrt a ^ 4 = a^2 by rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt ha.le]]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg a)]

theorem adjust (hd : 2 ≤ d) {B C a : ℝ} (hB : 0 < B) (hC : 0 < C)
    (ha : 0 < a) (ha' : a ≤ 1)
    (hk : (2 * (B + (d:ℝ)/2)) * Real.sqrt a ≤ 1/2)
    (χ g : Euc d → ℝ) (hg : IsSmoothGaussTest g)
    (hm : 0 < gaussMass g) (hr : gaussRayleigh g ≤ B)
    (hs : ∀ p : Euc d, 0 < p ⟨0,Nat.le_of_succ_le hd⟩ →
      vol ({x | g x > 0} ∩ Metric.ball p a) ≤ (1/2)*vol (Metric.ball p a))
    (hvan : ∀ x : Euc d, Real.sqrt a ≤ x ⟨0,Nat.le_of_succ_le hd⟩ → χ x = 0)
    (hcut : IsSmoothGaussTest (χ * g) ∧ gaussMass g - tail hd g ≤ gaussMass (χ * g) ∧
      gaussMass (χ * g) ≤ gaussMass g ∧
      gaussEnergy (χ * g) ≤ (1 + Real.sqrt a)*gaussEnergy g +
        C / Real.sqrt a ^ 3 * tail hd g) :
    let h := shift hd (Real.sqrt a) (χ * g)
    IsSmoothGaussTest h ∧ (∀ x : Euc d, 0 ≤ x ⟨0,Nat.le_of_succ_le hd⟩ → h x = 0) ∧
    0 < gaussMass h ∧ gaussRayleigh h ≤ gaussRayleigh g +
      2 * cost B (2 * (B + (d:ℝ)/2)) C * Real.sqrt a := by
  intro h
  have hb := Real.sqrt_pos.mpr ha
  have hb1 := Real.sqrt_le_one.mpr ha'
  obtain ⟨hh,hM,hE⟩ := gauss_shift hd hb hb1 (χ * g) hcut.1
  refine ⟨hh,?_,?_⟩
  · intro x hx
    apply shift_zero
    rw [Pi.mul_apply, hvan _ (by simpa using hx), zero_mul]
  · unfold gaussRayleigh
    unfold h
    rw [hM]
    exact ratio_bound hB (by positivity) hC hb hb1 hk hm
      (integral_nonneg fun x => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (gaussDensity_pos x).le) hr (tail_bound hd ha g hg hm hr hs) hcut.2.1 hcut.2.2.1
      hcut.2.2.2 hE

end Perturb
end PolyaHighDim
