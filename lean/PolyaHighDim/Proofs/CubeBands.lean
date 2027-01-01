-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.CubeSections
public import PolyaHighDim.Proofs.CubeCoeff
import HeatDomain.Slice

/-! Sum over the disjoint cells and then integrate over the base.
All functions are smooth on the ambient coordinates. Only the original
domain carries a boundary condition in the four cut directions. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff Pointwise ENNReal InnerProductSpace
open Classical
namespace PolyaHighDim.Cubes
variable {d p : ℕ} {L : ℝ}

variable {U : Set (Euc d)} {h4 : 4+p=d} {O : OrthGroup d}
    {n : ℕ} {a : Fin n → Euc 4} {G : Fin n → Set (Euc p)}
    {ψ : Fin n → Mode → Euc 4 → ℝ} {S : Finset Mode} {T : ℝ}

theorem band_energy (hL : 0 < L) (hpack : Pack h4 O U L n a G)
    (hspec : ∀ j, Expansion (a j) L (ψ j)) (hT : ∀ k ∉ S, T ≤ freq L k)
    {u : Euc d → ℝ} (hu : u ∈ testFunctions U)
    (hbase : ∀ j, ∀ k ∈ S, (T - freq L k) * mass (project h4 O (a j) L (ψ j k) u) ≤
      energy (project h4 O (a j) L (ψ j k) u)) :
    T * mass u ≤ energy u := by
  let Z := ltPair h4 O
  let D := fun j => cube (a j) L
  let E := fun x => gradSq u (Z x)
  let M := fun x => u (Z x)^2
  let A := fun j k => project h4 O (a j) L (ψ j k) u
  let F := fun j k y => (T-freq L k) * (A j k y)^2 - gradSq (A j k) y
  have hf (j k) : A j k ∈ testFunctions (G j) :=
    coeff_ltPair_test h4 O (a j) hL ((hspec j).1 k) (hpack.inside j) hu
  have hi (j k) : Integrable (F j k) := by
    obtain ⟨h1,h2⟩ := integral_test (hf j k)
    exact (h1.const_mul _).sub h2
  have hFi (j) : Integrable (fun y => ∑ k ∈ S, F j k y) :=
    integrable_finsetSum _ fun k _ => hi j k
  have hsum : (∫ y, ∑ j, ∑ k ∈ S, F j k y) ≤ 0 := by
    rw [integral_finsetSum _ (fun j _ => hFi j)]
    refine Finset.sum_nonpos fun j _ => ?_
    rw [integral_finsetSum _ (fun k _ => hi j k)]
    refine Finset.sum_nonpos fun k hk => ?_
    obtain ⟨h1,h2⟩ := integral_test (hf j k)
    unfold F
    rw [integral_sub (h1.const_mul _) h2, integral_const_mul]
    exact sub_nonpos.mpr (hbase j k hk)
  have hZ : MeasurePreserving Z (volume.prod volume) volume :=
    HeatDomain.measurePreserving_actOrth_pairCoord h4 O
  have hmi : Integrable M (volume.prod volume) :=
    hZ.integrable_comp_of_integrable (integral_test hu).1
  have hei : Integrable E (volume.prod volume) :=
    hZ.integrable_comp_of_integrable (integral_test hu).2
  have hm (y : Euc p) (hiM : Integrable (fun x => M (x,y))) :
      ∑ j, (∫ x in D j, M (x,y)) = ∫ x, M (x,y) := by
    have hD (j) : MeasurableSet (D j) := (open_box _ _).measurableSet
    rw [← integral_iUnion_fintype hD hpack.disjoint (fun _ => hiM.integrableOn),
        ← integral_indicator (MeasurableSet.iUnion hD)]
    apply integral_congr_ae
    filter_upwards [hpack.cover] with x hx
    by_cases h : x ∈ ⋃ j, D j
    · rw [indicator_of_mem h]
    · have hz : u (Z (x,y)) = 0 := by
        by_contra hne
        exact h (mem_iUnion.mpr (hx y (hu.2.2 (subset_tsupport u hne))))
      rw [indicator_of_notMem h]
      simp only [M, hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have he (y : Euc p) (hiE : Integrable (fun x => E (x,y))) :
      ∑ j, (∫ x in D j, E (x,y)) ≤ ∫ x, E (x,y) := by
    have hD (j) : MeasurableSet (D j) := (open_box _ _).measurableSet
    rw [← integral_iUnion_fintype hD hpack.disjoint (fun _ => hiE.integrableOn)]
    exact setIntegral_le_integral hiE (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hpoint (y : Euc p) (hiM : Integrable (fun x => M (x,y)))
      (hiE : Integrable (fun x => E (x,y))) :
      T * (∫ x, M (x,y)) ≤ (∫ x, E (x,y)) + ∑ j, ∑ k ∈ S, F j k y := by
    rw [← hm y hiM, Finset.mul_sum]
    refine le_trans ?_ (add_le_add (he y hiE) (le_refl _))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => cell_estimate hu hL (hspec j) hT y ?_
    exact fun k i => coeff_pd (a j) hL ((hspec j).1 k) (lt_coords h4 O hu).1 i y
  have hfinal :
      (∫ y, T * ∫ x, M (x,y)) ≤ ∫ y, (∫ x, E (x,y)) + ∑ j, ∑ k ∈ S, F j k y := by
    refine integral_mono_ae (hmi.integral_prod_right.const_mul _)
      (hei.integral_prod_right.add (integrable_finsetSum _ fun j _ => hFi j)) ?_
    filter_upwards [hmi.prod_left_ae,hei.prod_left_ae] with y hyM hyE
    exact hpoint y hyM hyE
  have hm' : (∫ y, ∫ x, M (x,y)) = mass u := (lt_fubini h4 O (integral_test hu).1).2
  have he' : (∫ y, ∫ x, E (x,y)) = energy u := (lt_fubini h4 O (integral_test hu).2).2
  rw [integral_const_mul, hm', integral_add hei.integral_prod_right
    (integrable_finsetSum _ fun j _ => hFi j), he'] at hfinal
  exact hfinal.trans (add_le_of_nonpos_right hsum)

end PolyaHighDim.Cubes
