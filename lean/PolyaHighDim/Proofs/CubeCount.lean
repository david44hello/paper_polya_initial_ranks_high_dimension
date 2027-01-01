-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.CubeDefs
import PolyaHighDim.Proofs.CoreSpectral
import PolyaHighDim.Proofs.CubeLattice

@[expose] public noncomputable section

open MeasureTheory Filter Classical

namespace PolyaHighDim.Cubes

/-- Sum the cube lattice estimate over the closed transverse spectrum up to one. -/
theorem modes_bound (hBLY : BerezinLiYau) {p : ℕ} (hp : 1 ≤ p)
    {G : Set (Euc p)} (hG : IsBoundedPosOpen G) {L : ℝ} (hL : 0 < L) (S : Finset Mode) :
    (∑ k ∈ S, (dirichletCount G (1 - freq L k) : ℝ)) ≤ bound L G := by
  have hne := (nonempty_of_measure_ne_zero hG.2.2.ne').ne_empty
  have hdiv := dirichletEig0_tendsto_atTop hBLY hp hG.isFiniteVolOpen
  obtain ⟨N, hN⟩ := (hdiv.eventually_gt_atTop 1).exists_forall_of_atTop
  have hfin : {i : ℕ | dirichletEig0 G i ≤ 1}.Finite :=
    (Set.finite_lt_nat N).subset fun i hi => lt_of_not_ge fun h => (hN i h).not_ge hi
  let I := hfin.toFinset
  have hI (i : ℕ) : i ∈ I ↔ dirichletEig0 G i ≤ 1 := hfin.mem_toFinset
  have hcard : dirichletCount G 1 = I.card := by
    rw [dirichletCount, ite_eq_right hne]
    exact Set.ncard_eq_toFinset_card _ hfin
  have hfreq (k : Mode) : 0 ≤ freq L k :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hcount (k : Mode) :
      (dirichletCount G (1 - freq L k) : ℝ) =
        ∑ i ∈ I, if freq L k ≤ 1 - dirichletEig0 G i then (1 : ℝ) else 0 := by
    have heq : {i : ℕ | dirichletEig0 G i ≤ 1 - freq L k} =
        ↑(I.filter fun i => freq L k ≤ 1 - dirichletEig0 G i) := by
      ext i
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, hI]
      exact ⟨fun hi => ⟨hi.trans (sub_le_self _ (hfreq k)), le_sub_comm.mp hi⟩,
        fun hi => le_sub_comm.mpr hi.2⟩
    rw [dirichletCount, ite_eq_right hne, heq, Set.ncard_coe_finset, ← Finset.sum_filter]
    simp
  have hmean (q : ℝ) (hq : 0 < q) :
      rieszMean q G 1 = ∑ i ∈ I, (1 - dirichletEig0 G i) ^ q := by
    rw [rieszMean, ite_eq_right hne]
    calc
      _ = ∑ i ∈ I, (max (1 - dirichletEig0 G i) 0) ^ q := by
        apply tsum_eq_sum
        intro i hi
        have hgt := lt_of_not_ge (mt (hI i).mpr hi)
        rw [max_eq_right (sub_nonpos.mpr hgt.le), Real.zero_rpow hq.ne']
      _ = _ := Finset.sum_congr rfl fun i hi => by
        rw [max_eq_left (sub_nonneg.mpr ((hI i).mp hi))]
  calc
    _ = ∑ k ∈ S, ∑ i ∈ I, if freq L k ≤ 1 - dirichletEig0 G i then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun k _ => hcount k
    _ = ∑ i ∈ I, ∑ k ∈ S, if freq L k ≤ 1 - dirichletEig0 G i then (1 : ℝ) else 0 :=
      Finset.sum_comm
    _ ≤ ∑ i ∈ I, latticeBound L (1 - dirichletEig0 G i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← Finset.sum_filter]
      simpa using cube_lattice L (1 - dirichletEig0 G i) hL (sub_nonneg.mpr ((hI i).mp hi))
        (S.filter fun k => freq L k ≤ 1 - dirichletEig0 G i)
        (fun _ hk => (Finset.mem_filter.mp hk).2)
    _ = bound L G := by
      rw [bound, hcard, hmean (1 / 2) (by norm_num), hmean 1 one_pos,
        hmean (3 / 2) (by norm_num), hmean 2 (by norm_num)]
      simp only [latticeBound, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul, mul_one, Real.rpow_one, Real.rpow_two]

end PolyaHighDim.Cubes
