-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Compactness.Lindelof

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology

namespace PolyaHighDim

/-- A uniform integral bound for finite disjoint choices of continuous payoffs also
bounds every integrable function pointwise dominated by a choice of payoff. -/
theorem lt_selection {k : ℕ} {ι : Type} (pay : ι → Euc k → ℝ) (G : Euc k → ℝ) (C : ℝ)
    (hc : ∀ i, Continuous (pay i)) (hi : Integrable G) (hpt : ∀ y, ∃ i, G y ≤ pay i y)
    (hz : ∃ i, ∀ y, pay i y = 0)
    (hbound : ∀ (n : ℕ) (v : Fin n → ι) (D : Fin n → Set (Euc k)),
      (∀ j, MeasurableSet (D j)) → (∀ j, Bornology.IsBounded (D j)) →
      Pairwise (fun i j => Disjoint (D i) (D j)) →
      (∑ j, ∫ y in D j, pay (v j) y) ≤ C) :
    (∫ y, G y) ≤ C := by
  -- Truncate the strict subgraphs in the spatial variable before taking a countable cover.
  have : Nonempty ι := ⟨hz.choose⟩
  let U (p : ι × ℕ) : Set (Euc k × ℝ) :=
    {z | z.1 ∈ Metric.ball 0 (p.2 : ℝ) ∧ z.2 < pay p.1 z.1}
  have hU (p) : IsOpen (U p) :=
    (Metric.isOpen_ball.preimage continuous_fst).inter
      (isOpen_lt continuous_snd ((hc p.1).comp continuous_fst))
  obtain ⟨w, hw⟩ := eq_open_union_nat U hU
  -- Work with a measurable version of the positive part, and approach it from below.
  let F := hi.pos_part.aestronglyMeasurable.mk (fun y => max (G y) 0)
  have hEq : (fun y => max (G y) 0) =ᵐ[volume] F :=
    hi.pos_part.aestronglyMeasurable.ae_eq_mk
  have hF : Integrable F := hi.pos_part.congr hEq
  have hFm : Measurable F := hi.pos_part.aestronglyMeasurable.measurable_mk
  refine (integral_mono_ae hi hF ?_).trans ?_
  · filter_upwards [hEq] with y hy using (le_max_left (G y) 0).trans_eq hy
  have hlim : Tendsto (fun a : ℝ => a * ∫ y, F y) (𝓝[<] 1) (𝓝 (∫ y, F y)) := by
    have hid : Tendsto (fun a : ℝ => a) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa only [one_mul] using hid.mul_const (∫ y, F y)
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with a ha
  change a < (1 : ℝ) at ha
  rw [← integral_const_mul]
  let s (n : ℕ) := (fun y => (y, a * F y)) ⁻¹' U (w n)
  have hs (n) : MeasurableSet (s n) :=
    (hU (w n)).measurableSet.preimage (measurable_id.prodMk (measurable_const.mul hFm))
  let D := disjointed s
  have hm (n) : MeasurableSet (D n) := MeasurableSet.disjointed hs n
  have hb (n) : Bornology.IsBounded (D n) :=
    (Metric.isBounded_ball (x := (0 : Euc k)) (r := ((w n).2 : ℝ))).subset
      fun _ h => (disjointed_subset s n h).1
  have hd : Pairwise (fun i j => Disjoint (D i) (D j)) := disjoint_disjointed s
  -- Every positive value lies strictly below a payoff after scaling by a < 1.
  have hcover : (∫ y in ⋃ n, D n, a * F y) = ∫ y, a * F y := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hEq] with y hy hout
    change max (G y) 0 = F y at hy
    by_cases h : G y ≤ 0
    · rw [← hy, max_eq_right h, mul_zero]
    have hpos := lt_of_not_ge h
    obtain ⟨i, hi'⟩ := hpt y
    obtain ⟨r, hr⟩ := exists_nat_gt (dist y 0)
    have hmem : (y, a * F y) ∈ ⋃ n, U (w n) := by
      rw [hw]
      refine mem_iUnion.mpr ⟨(i, r), Metric.mem_ball.mpr hr, ?_⟩
      change a * F y < pay i y
      rw [← hy, max_eq_left hpos.le]
      exact (mul_lt_of_lt_one_left hpos ha).trans_le hi'
    obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
    exact (hout (by
      unfold D
      rw [iUnion_disjointed]
      exact mem_iUnion.mpr ⟨n, hn⟩)).elim
  -- Bound every partial sum by the assumed finite selection inequality.
  rw [← hcover]
  have hsum := hasSum_integral_iUnion hm hd (hF.const_mul a).integrableOn
  refine le_of_tendsto hsum.tendsto_sum_nat (Eventually.of_forall fun n => ?_)
  rw [← Fin.sum_univ_eq_sum_range]
  refine le_trans ?_ (hbound n (fun j => (w j).1) (fun j => D j)
    (fun j => hm j) (fun j => hb j) (fun _ _ hij => hd (Fin.val_injective.ne hij)))
  refine Finset.sum_le_sum fun j _ => ?_
  have hp : IntegrableOn (pay (w j).1) (D j) :=
    ((hc (w j).1).continuousOn.integrableOn_compact (hb j).isCompact_closure).mono_set
      subset_closure
  exact setIntegral_mono_on (hF.const_mul a).integrableOn hp (hm j)
    fun _ h => (disjointed_subset s j h).2.le

end PolyaHighDim
