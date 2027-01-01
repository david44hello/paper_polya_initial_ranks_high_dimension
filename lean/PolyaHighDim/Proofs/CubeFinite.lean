-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.CubeDefs
public import PolyaHighDim.Proofs.CoreSpectral
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Freeze a finite mode set and a slightly enlarged energy preserving all
closed counts occurring in the finite sum. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff Pointwise ENNReal InnerProductSpace
open Classical
namespace PolyaHighDim.Cubes
variable {d p : ℕ} {L : ℝ}

theorem freq_nonneg (L : ℝ) (k : Mode) : 0 ≤ freq L k := by
  unfold freq; positivity

theorem finite_modes (hL : 0 < L) :
    ∃ S : Finset Mode, ∀ k ∉ S, 2 ≤ freq L k := by
  let N := Nat.ceil (2 * L / Real.pi)
  let A := fun x : Fin 4 → Fin (N+1) => (fun i => (x i).val : Mode)
  refine ⟨Finset.univ.image A, fun k hk => le_of_not_gt fun h => hk ?_⟩
  have hi (i : Fin 4) : k i < N+1 := by
    have ht : (Real.pi / L * k i)^2 < 2 := by
      rw [mul_pow]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (s := Finset.univ)
          (f := fun j => (k j : ℝ)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
          (sq_nonneg _)) h
    have hlt : (k i : ℝ) ≤ 2*L/Real.pi := by
      rw [le_div_iff₀ Real.pi_pos, mul_comm, ← div_le_iff₀ hL, mul_div_right_comm]
      nlinarith
    exact Nat.lt_succ_of_le (by exact_mod_cast hlt.trans (Nat.le_ceil _))
  exact Finset.mem_image.mpr ⟨fun i => ⟨k i,hi i⟩, Finset.mem_univ _,rfl⟩

theorem next_cut (hBLY : BerezinLiYau) (hp : 1 ≤ p) (L : ℝ) {n : ℕ}
    {G : Fin n → Set (Euc p)} (hG : ∀ j, IsBoundedPosOpen (G j)) (S : Finset Mode) :
    ∃ T : ℝ, 1 < T ∧ T ≤ 2 ∧ ∀ j, ∀ k ∈ S,
      dirichletCount (G j) (T - freq L k) = dirichletCount (G j) (1 - freq L k) := by
  have he : ∀ᶠ T : ℝ in 𝓝[>] 1, ∀ j, ∀ k ∈ S,
      dirichletCount (G j) (T - freq L k) = dirichletCount (G j) (1 - freq L k) := by
    refine eventually_all.mpr fun j => (eventually_all_finset S).mpr fun k _ => ?_
    let N := dirichletCount (G j) (1 - freq L k)
    have h {E : ℝ} := dirichletCount_lt_iff_lt_eig (E := E) hBLY hp (hG j).isFiniteVolOpen (Nat.succ_pos N)
    have hlt := (h (E := 1 - freq L k)).mp (Nat.lt_succ_self N)
    have ht : ∀ᶠ T : ℝ in 𝓝[>] 1, T - freq L k < dirichletEig (G j) (N+1) :=
      ((continuous_id.sub continuous_const).continuousWithinAt (x := (1:ℝ)) (s := Ioi 1))
        (gt_mem_nhds hlt)
    filter_upwards [ht, self_mem_nhdsWithin] with T hT hT1
    have hle := (h (E := T - freq L k)).mpr hT
    refine le_antisymm (Nat.le_of_lt_succ hle) ?_
    by_contra! hN
    have hlt' := (dirichletCount_lt_iff_lt_eig hBLY hp (hG j).isFiniteVolOpen
      (Nat.zero_le _ |>.trans_lt hN)).mp hN
    exact not_lt_of_ge ((le_dirichletCount_iff_eig_le hBLY hp (hG j).isFiniteVolOpen
      (Nat.zero_le _ |>.trans_lt hN)).mp (le_refl _)) (lt_of_le_of_lt
        (sub_le_sub (le_of_lt (show 1 < T from hT1)) (le_refl _)) hlt')
  have h1 : ∀ᶠ T : ℝ in 𝓝[>] 1, 1 < T := self_mem_nhdsWithin
  have h2 : ∀ᶠ T : ℝ in 𝓝[>] 1, T < 2 := nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  obtain ⟨T,ht,hT,h⟩ := (h1.and (h2.and he)).exists
  exact ⟨T,ht,hT.le,h⟩

theorem open_box (a : Euc 4) (L : ℝ) : IsOpen (cube a L) := by
  unfold cube
  rw [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  exact (isOpen_Ioo (a := a i) (b := a i + L)).preimage
    (show Continuous (fun x : Euc 4 => x i) by fun_prop)

theorem bounded_box (a : Euc 4) (hL : 0 < L) : Bornology.IsBounded (cube a L) := by
  have hi : cube a L ⊆ Metric.closedBall a (2*L) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin 4, L^2 := Finset.sum_le_sum fun i _ => by
        rw [PiLp.sub_apply]
        have h := hx i
        exact sq_le_sq' (by linarith) (by linarith)
      _ = _ := by simp; ring
  exact Metric.isBounded_closedBall.subset hi

theorem integral_test {U : Set (Euc d)} {f : Euc d → ℝ} (hf : f ∈ testFunctions U) :
    Integrable (fun x => f x ^ 2) ∧ Integrable (gradSq f) := by
  refine ⟨(hf.1.continuous.pow 2).integrable_of_hasCompactSupport
    (show HasCompactSupport (fun x => f x ^ 2) from
      hf.2.1.comp_left (g := fun t : ℝ => t^2) (by norm_num)), ?_⟩
  unfold gradSq pd
  refine integrable_finsetSum _ fun i _ => ?_
  have hc := (hf.1.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := EuclideanSpace.single i (1:ℝ)))
  simp only [sq]
  exact (hc.mul hc).integrable_of_hasCompactSupport (hf.2.1.fderiv_apply ℝ _).mul_right

end PolyaHighDim.Cubes
