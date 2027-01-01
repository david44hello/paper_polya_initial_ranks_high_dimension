-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.LTInputs
public import PolyaHighDim.Proofs.LTCoordinates
public import PolyaHighDim.Proofs.LTDiagonal
public import PolyaHighDim.Proofs.LTSelection
public import PolyaHighDim.Proofs.YangGammaTrace
import HeatDomain.Slice

/-! A simple-potential proof of Section 2.1. At fixed y we diagonalize the
Dirichlet form on the span of finitely many smooth slices. Only the payoff
of a *fixed* frame has to be continuous. The selection lemma passes to the
integral without requiring measurable eigenvectors. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Classical
namespace PolyaHighDim

namespace LT
variable {d p k n : ℕ} {q L T γ : ℝ}

private theorem finite_moment_le (hBLY : BerezinLiYau) (hp : 1 ≤ p)
    {S : Set (Euc p)} (hS : IsBoundedPosOpen S) (hq : 0 < q) (T : ℝ)
    {m : ℕ} {e : Fin m → ℝ} (he : ∀ i, dirichletEig0 S i.val ≤ e i) :
    ∑ i, (max (T - e i) 0) ^ q ≤ rieszMean q S T := by
  have hne := (nonempty_of_measure_ne_zero hS.2.2.ne').ne_empty
  obtain ⟨M,hM⟩ := eventually_atTop.1
    (tendsto_atTop.1 (dirichletEig0_tendsto_atTop hBLY hp hS.isFiniteVolOpen) T)
  let f := fun i => max (T - dirichletEig0 S i) 0 ^ q
  have heq : rieszMean q S T = ∑ i ∈ Finset.range (max m M), f i := by
    rw [rieszMean, ite_eq_right hne]
    apply tsum_eq_sum
    intro i hi
    have hi' : max m M ≤ i := not_lt.mp (mt Finset.mem_range.mpr hi)
    rw [max_eq_right (sub_nonpos.mpr (hM i (by omega))), Real.zero_rpow hq.ne']
  rw [heq]
  calc
    _ ≤ ∑ i : Fin m, f i.val :=
      Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (le_max_right _ _)
        (max_le_max (sub_le_sub_left (he i) _) le_rfl) hq.le
    _ = ∑ i ∈ Finset.range m, f i := Fin.sum_univ_eq_sum_range f m
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (le_max_left _ _)) (fun i _ _ => Real.rpow_nonneg (le_max_right _ _) _)

private theorem choose_frame (hBLY : BerezinLiYau) (hp : 1 ≤ p)
    {S : Set (Euc p)} (hS : IsOpen S) (hb : Bornology.IsBounded S) (hq : 0 < q)
    (T : ℝ) (u : Fin n → Euc p → ℝ) (hu : ∀ i, u i ∈ testFunctions S) :
    ∃ V : Frame p, V.moment q ≤ rieszMean q S T ∧
      ∀ i, T * mass (u i) - energy (u i) ≤ V.form (u i) := by
  rcases S.eq_empty_or_nonempty with hemp | hne
  · have hz (i : Fin n) (x : Euc p) : u i x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => by
        have ht := (hu i).2.2 h
        simp [hemp] at ht)
    refine ⟨zeroFrame p, by simp [Frame.moment, zeroFrame, rieszMean, hemp, Finset.sum_of_isEmpty], fun i => ?_⟩
    rw [show u i = 0 from funext (hz i)]
    simp [Frame.form, zeroFrame, mass, energy, gradSq, pd, Finset.sum_of_isEmpty]
  obtain ⟨m,φ,e,hφ,ho,hmass,henergy,he⟩ := lt_diagonal u hu
  let V : Frame p := ⟨m, φ, fun j => (hφ j).1, fun j => (hφ j).2.1, ho,
    fun j => max (T - e j) 0, fun _ => le_max_right _ _⟩
  refine ⟨V,finite_moment_le hBLY hp ⟨hS,hb,hS.measure_pos volume hne⟩ hq T he, fun i => ?_⟩
  rw [hmass i, henergy i, Finset.mul_sum, ← Finset.sum_sub_distrib]
  unfold Frame.form
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

theorem sliced_trials (hBLY : BerezinLiYau) (hLT : FiniteLT k γ q L)
    (hL : 0 < L) (hq : 1 ≤ q) (hT : 0 < T)
    (hpk : p + k = d) (hp : 1 ≤ p) (O : OrthGroup d)
    {U : Set (Euc d)} (hU : IsBoundedPosOpen U)
    (u : Fin n → Euc d → ℝ) (hu : ∀ i, u i ∈ testFunctions U)
    (ho : ∀ i j, l2Inner (u i) (u j) = if i = j then 1 else 0)
    (w c : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ i t, w i * t - c i ≤ max t 0 ^ γ) :
    ∑ i, (w i * (T * mass (u i) - energy (u i)) - c i) ≤
      L * ∫ y, rieszMean q (affineSlice hpk O U y) T := by
  let g := fun i => u i ∘ ltPair hpk O
  let v := fun y i x => g i (x,y)
  have hsec := fun i => lt_coords hpk O (hu i)
  have hg : trial g :=
    ⟨fun i => (hsec i).1, fun i => (hsec i).2.1,
      fun i j => (lt_inner_coords hpk O (hu i) (hu j)).trans (ho i j)⟩
  let R := fun y => rieszMean q (affineSlice hpk O U y) T
  let F := fun i y => w i * (T * mass (v y i) - energy (v y i))
  have hF (i) : Integrable (F i) :=
    (((hsec i).2.2.2.1.const_mul T).sub (hsec i).2.2.2.2.1).const_mul (w i)
  have hR : Integrable R := integrable_affineSlice_rieszMean hBLY hpk hp O hU hq hT
  let G := fun y => (∑ i, F i y) - L * R y
  have hG : Integrable G := (integrable_finsetSum _ (fun i _ => hF i)).sub (hR.const_mul L)
  have hpt (y) : ∃ V : Frame p, G y ≤ payoff q L g w V y := by
    have hop : IsOpen (affineSlice hpk O U y) := HeatDomain.isOpen_affineSlice hpk O hU.1 y
    have hb : Bornology.IsBounded (affineSlice hpk O U y) :=
      HeatDomain.isBounded_affineSlice hpk O hU.2.1 y
    obtain ⟨V,hV,hform⟩ := choose_frame hBLY hp hop hb (by linarith : 0 < q) T
      (v y) (fun i => (hsec i).2.2.1 y)
    exact ⟨V, sub_le_sub (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hform i) (hw i)) (mul_le_mul_of_nonneg_left hV hL.le)⟩
  have hz : ∃ V : Frame p, ∀ y, payoff q L g w V y = 0 :=
    ⟨zeroFrame p, fun _ => by simp [payoff, Frame.form, Frame.moment, zeroFrame, Finset.sum_of_isEmpty]⟩
  have h := lt_selection (payoff q L g w) G _ (continuous_payoff hg q L w)
    hG hpt hz (weighted_lt hLT hp hg w c hs)
  unfold G at h
  rw [integral_sub (integrable_finsetSum _ (fun i _ => hF i)) (hR.const_mul L),
    integral_finsetSum _ (fun i _ => hF i), integral_const_mul] at h
  have hterm (i) : (∫ y, F i y) - (w i * kinetic (g i) + c i) =
      w i * (T * mass (u i) - energy (u i)) - c i := by
    obtain ⟨_,_,_,hm,he,hM,hE⟩ := hsec i
    unfold F v kinetic g
    rw [integral_const_mul, integral_sub (hm.const_mul T) he, integral_const_mul, hM, hE]
    ring
  simp_rw [← hterm]
  rw [Finset.sum_sub_distrib]
  exact sub_le_comm.mp h

end LT
end PolyaHighDim
