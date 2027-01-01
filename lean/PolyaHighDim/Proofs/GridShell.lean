-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A finite-dimensional bound by a radial shell. At a point with almost full
projected radius, the quadratic part of each displacement is bounded from below
outside a Gaussian exceptional set. The radial coordinate is integrated exactly. -/

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Matrix RealInnerProductSpace
open Classical
namespace PolyaHighDim

namespace Grid
variable {d p r : ℕ} {a η δ R : ℝ}

def score (a : ℝ) (s v : Fin r → ℝ) :=
  Finset.fold max 0 (fun i => a * v i + a ^ 2 / 2 * s i * (1 - s i)) Finset.univ

def loss (a η : ℝ) (s v : Fin r → ℝ) :=
  (1 - 2 * η) * score a s v - a ^ 2 / 2 * (3 * η)

def rad (hp : p ≤ d) (x : Euc d) :=
  Real.sqrt (∑ i : Fin p, x (Fin.castLE hp i) ^ 2)

def cutoff (d p : ℕ) (a η δ R : ℝ) (s v : Fin r → ℝ) (x : Euc d) : Prop :=
  ∀ j, a * Real.sqrt δ / R * v j +
    a ^ 2 / 2 * (δ * ((p:ℝ) / d)) * (s j * (1 - s j) - η) ≤
      d * (R ^ 2 - ‖x‖ ^ 2) / (2 * R ^ 2)

theorem rad_le (hp : p ≤ d) (x : Euc d) : rad hp x ≤ ‖x‖ := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨norm_nonneg _, ?_⟩
  rw [EuclideanSpace.real_norm_sq_eq]
  have h := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.image (Fin.castLE hp))
    (fun i => sq_nonneg (x i))
  rwa [Finset.sum_image (Fin.castLE_injective hp).injOn] at h

theorem norm_embed (hp : p ≤ d) (x : Euc p) : ‖embedFirst d p hp x‖ = ‖x‖ := by
  suffices ‖embedFirst d p hp x‖ ^ 2 = ‖x‖ ^ 2 by
    nlinarith [norm_nonneg x, norm_nonneg (embedFirst d p hp x)]
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  symm
  refine Fintype.sum_of_injective (Fin.castLE hp) (Fin.castLE_injective hp) _ _ ?_ ?_
  · intro i hi
    have h : ¬ i.val < p := fun h => hi ⟨⟨i.val, h⟩, rfl⟩
    simp [embedFirst, h]
  · intro i
    simp [embedFirst]

theorem score_nonneg (s v : Fin r → ℝ) : 0 ≤ score a s v :=
  ((Finset.fold_max_le _).mp (le_refl (score a s v))).1

theorem score_continuous (a : ℝ) (s : Fin r → ℝ) : Continuous (score a s) := by
  unfold score
  generalize (Finset.univ : Finset (Fin r)) = t
  induction t using Finset.induction_on with
  | empty => simp only [Finset.fold_empty]; exact continuous_const
  | @insert i t hi ih =>
    simp only [Finset.fold_insert hi]
    exact Continuous.max (by fun_prop) ih

private theorem product_le_one {u v : ℝ} (hu : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    u * v ≤ 1 :=
  (mul_le_of_le_one_left hv hu).trans hv'

private theorem reg_bound {q u z : ℝ} (hη : 0 < η) (hu : u ≤ 1)
    (hz : 1 - 2 * η ≤ z) (hz' : z ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    u * q ≤ z * (q - η) + 3 * η := by
  nlinarith [mul_le_mul_of_nonneg_right hu hq, mul_le_mul_of_nonneg_right hz hq,
    mul_le_mul_of_nonneg_left hq' hη.le, mul_le_mul_of_nonneg_right hz' hη.le]

theorem loss_le {s v : Fin r → ℝ} (hs : ∀ i, 0 < s i ∧ s i < 1)
    (hη : 0 < η) (hη' : η < 1 / 2) (hδ : 1 - η ≤ δ) (hδ' : δ ≤ 1)
    (hp : p ≤ d) (hpd : 1 - η ≤ (p:ℝ) / d) (hd : 1 ≤ d)
    (hR : 0 < R) {x : Euc d} (hx : ‖x‖ ≤ R) (hx' : (1 - η) * R ≤ rad hp x)
    (h : cutoff d p a η δ R s (fun j => rad hp x * v j) x) :
    loss a η s v ≤ (d:ℝ) * (R ^ 2 - ‖x‖ ^ 2) / (2 * R ^ 2) := by
  let u := Real.sqrt δ * (rad hp x / R)
  let z := δ * ((p:ℝ) / d)
  have hδ0 : 0 ≤ δ := by linarith
  have hc : 1 - η ≤ Real.sqrt δ := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hc' := Real.sqrt_le_one.mpr hδ'
  have hr := (le_div_iff₀ hR).mpr hx'
  have hr' := (div_le_one hR).mpr ((rad_le hp x).trans hx)
  have hu : 1 - 2 * η ≤ u := by
    have hprod := mul_le_mul hc hr (by linarith) (Real.sqrt_nonneg _)
    unfold u; nlinarith
  have hu' : u ≤ 1 := product_le_one hc' (by linarith) hr'
  have hu0 : 0 < u := by linarith
  have hz : 1 - 2 * η ≤ z := by
    have hprod := mul_le_mul hδ hpd (by linarith) hδ0
    unfold z; nlinarith
  have hz' : z ≤ 1 := product_le_one hδ' (by positivity)
    ((div_le_one (by positivity : (0:ℝ) < d)).mpr (by exact_mod_cast hp))
  have hs0 : 0 ≤ (d:ℝ) * (R ^ 2 - ‖x‖ ^ 2) / (2 * R ^ 2) :=
    div_nonneg (mul_nonneg (by positivity)
      (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg x) hx 2))) (by positivity)
  unfold loss
  rw [sub_le_iff_le_add]
  refine (mul_le_mul_of_nonneg_right hu (score_nonneg _ _)).trans ?_
  rw [mul_comm u, ← le_div_iff₀ hu0, score, Finset.fold_max_le]
  refine ⟨by positivity, fun i _ => (le_div_iff₀ hu0).mpr ?_⟩
  have hq := reg_bound hη hu' hz hz' (mul_nonneg (hs i).1.le (sub_nonneg.mpr (hs i).2.le))
    (product_le_one (hs i).2.le (sub_nonneg.mpr (hs i).2.le) (by linarith [(hs i).1]))
  have hh := h i
  have he : a * Real.sqrt δ / R * (rad hp x * v i) = a * v i * u := by unfold u; ring
  rw [he] at hh
  unfold z at hq
  linarith [mul_le_mul_of_nonneg_left hq (sq_nonneg a)]

theorem shell_mem {x : Euc d} {L : ℝ} (hd : 1 ≤ d) (hR : 0 < R)
    (h : L ≤ (d:ℝ) * (R ^ 2 - ‖x‖ ^ 2) / (2 * R ^ 2)) :
    x ∈ closedBall 0 (R * Real.exp (-L / d)) := by
  rw [mem_closedBall, dist_zero_right]
  have hd' : (0:ℝ) < d := by positivity
  have he : ‖x‖ ^ 2 ≤ R ^ 2 * ((-L / d + -L / d) + 1) := by
    rw [le_div_iff₀ (by positivity)] at h
    field_simp
    linarith
  have ht := he.trans (mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (-L / d + -L / d)) (sq_nonneg R))
  rw [Real.exp_add, ← sq, ← mul_pow] at ht
  nlinarith [show 0 < R * Real.exp (-L / d) by positivity]

theorem shell_vol (hd : 1 ≤ d) (hR : 0 < R) (L : ℝ) :
    volume.real (closedBall (0:Euc d) (R * Real.exp (-L / d))) =
      vol (ball (0:Euc d) R) * Real.exp (-L) := by
  have hd' : (d:ℝ) ≠ 0 := by positivity
  rw [measureReal_def, vol, Measure.addHaar_closedBall volume _ (by positivity),
      Measure.addHaar_ball_of_pos volume _ hR, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      mul_pow, ← Real.exp_natCast_mul, mul_div_cancel₀ _ hd']
  ring

end Grid
end PolyaHighDim
