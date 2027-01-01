-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.CubeDefs
import HeatDomain.Slice
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real

/-! The geometric part of the Neumann cube covering in Section 6. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped Pointwise ENNReal
open Classical

namespace PolyaHighDim.Cubes

variable {d p : ℕ} {L : ℝ}

private theorem open_cube (a : Euc 4) (L : ℝ) : IsOpen (cube a L) := by
  simp only [cube, ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  exact isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i)

private abbrev Grid := Fin 4 → ℤ

private def corner (L : ℝ) (k : Grid) : Euc 4 :=
  WithLp.toLp 2 fun i => (k i : ℝ) * L

private def cell (L : ℝ) (x : Euc 4) : Grid := fun i => ⌊x i / L⌋

private theorem cell_eq (hL : 0 < L) {k : Grid} {x : Euc 4}
    (hx : x ∈ cube (corner L k) L) : cell L x = k := by
  funext i
  have hi : (k i : ℝ) * L < x i ∧ x i < (k i : ℝ) * L + L := hx i
  exact Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hL).2 hi.1.le,
    (div_lt_iff₀ hL).2 (by simpa [add_mul] using hi.2)⟩

/-- The only points missed by the grid lie on countably many coordinate hyperplanes. -/
private theorem ae_cell (hL : 0 < L) :
    ∀ᵐ x : Euc 4, x ∈ cube (corner L (cell L x)) L := by
  have h : ∀ᵐ x : Euc 4, ∀ i : Fin 4, ∀ z : ℤ, x i ≠ (z : ℝ) * L := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun z => ?_
    exact (PiLp.volume_preserving_ofLp (Fin 4)).quasiMeasurePreserving.ae
      (Measure.ae_eval_ne (fun _ => (volume : Measure ℝ)) i ((z : ℝ) * L))
  filter_upwards [h] with x hx
  intro i
  change (⌊x i / L⌋ : ℝ) * L < x i ∧ x i < (⌊x i / L⌋ : ℝ) * L + L
  refine ⟨lt_of_le_of_ne ((le_div_iff₀ hL).mp (Int.floor_le _)) (hx i _).symm, ?_⟩
  simpa only [add_mul, one_mul] using (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (x i / L))

private def base (h4 : 4 + p = d) (O : OrthGroup d) (U : Set (Euc d)) (a : Euc 4)
    (L : ℝ) : Set (Euc p) :=
  {y | ∃ x ∈ cube a L, ltPair h4 O (x, y) ∈ U}

private theorem base_open (h4 : 4 + p = d) (O : OrthGroup d) {U : Set (Euc d)}
    (hU : IsOpen U) (a : Euc 4) (L : ℝ) : IsOpen (base h4 O U a L) := by
  have he : base h4 O U a L = Prod.snd ''
      (Prod.fst ⁻¹' cube a L ∩ ltPair h4 O ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨x, hx, hy⟩
      exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      exact ⟨x, hx, hy⟩
  rw [he]
  exact isOpenMap_snd _ (((open_cube a L).preimage continuous_fst).inter
    (hU.preimage (HeatDomain.continuous_actOrth_pairCoord h4 O)))

private theorem base_convex (h4 : 4 + p = d) (O : OrthGroup d) {U : Set (Euc d)}
    (hc : Convex ℝ U) (a : Euc 4) (L : ℝ) : Convex ℝ (base h4 O U a L) := by
  rintro y ⟨x, hx, hxy⟩ z ⟨w, hw, hwz⟩ b c hb hc' hbc
  refine ⟨b • x + c • w, fun i => ?_, ?_⟩
  · exact convex_Ioo (a i) (a i + L) (hx i) (hw i) hb hc' hbc
  · have he : pairCoord h4 (b • x + c • w) (b • y + c • z) =
        b • pairCoord h4 x y + c • pairCoord h4 w z := by
      ext i
      by_cases hi : i.val < 4 <;> simp [pairCoord, hi]
    have ht : ltPair h4 O (b • x + c • w, b • y + c • z) =
        b • ltPair h4 O (x, y) + c • ltPair h4 O (w, z) := by
      simp only [ltPair, he, actOrth, WithLp.ofLp_add, WithLp.ofLp_smul,
        Matrix.mulVec_add, Matrix.mulVec_smul]
      rfl
    rw [ht]
    exact hc hxy hwz hb hc' hbc

/-- Keep precisely the grid cells with nonempty projections. Boundedness in the
first block makes their index set finite, and in the second bounds each base. -/
private theorem projected_pack (h4 : 4 + p = d) (O : OrthGroup d) {U : Set (Euc d)}
    (hU : IsBoundedPosOpen U) (hc : Convex ℝ U) (hL : 0 < L) :
    ∃ (n : ℕ) (a : Fin n → Euc 4) (G : Fin n → Set (Euc p)),
      Pack h4 O U L n a G ∧ ∀ j, G j = base h4 O U (a j) L := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : Euc d)).mp hU.2.1
  have hnorm {x : Euc 4} {y : Euc p} (hxy : ltPair h4 O (x, y) ∈ U) :
      ‖x‖ < R ∧ ‖y‖ < R := by
    have hr := hR hxy
    rw [Metric.mem_ball, dist_zero_right] at hr
    have he : ‖ltPair h4 O (x, y)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 :=
      HeatDomain.norm_sq_actOrth_pairCoord h4 O x y
    constructor
    · refine lt_of_le_of_lt ?_ hr
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), he]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · refine lt_of_le_of_lt ?_ hr
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), he]
      exact le_add_of_nonneg_left (sq_nonneg _)
  let S := {k : Grid | (base h4 O U (corner L k) L).Nonempty}
  have hfin : S.Finite := by
    refine (Set.Finite.pi' (fun _ : Fin 4 => Set.finite_Icc ⌊-R / L⌋ ⌊R / L⌋)).subset ?_
    rintro k ⟨y, x, hx, hxy⟩ i
    have hi : |x i| < R := lt_of_le_of_lt (PiLp.norm_apply_le x i) (hnorm hxy).1
    rw [← cell_eq hL hx]
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right (abs_lt.mp hi).1.le hL.le),
      Int.floor_mono (div_le_div_of_nonneg_right (abs_lt.mp hi).2.le hL.le)⟩
  let _ := hfin.fintype
  let e := (Fintype.equivFin S).symm
  let a := fun j => corner L (e j).val
  refine ⟨Fintype.card S, a, fun j => base h4 O U (a j) L, ?_, fun j => rfl⟩
  constructor
  · intro j
    have ho := base_open h4 O hU.1 (a j) L
    refine ⟨⟨ho, ?_, ho.measure_pos volume (e j).property⟩, base_convex h4 O hc (a j) L⟩
    refine (Metric.isBounded_iff_subset_ball (0 : Euc p)).mpr ⟨R, ?_⟩
    rintro y ⟨x, _, hxy⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact (hnorm hxy).2
  · intro i j hij
    refine Set.disjoint_left.mpr fun x hi hj => hij (e.injective (Subtype.ext ?_))
    exact (cell_eq hL hi).symm.trans (cell_eq hL hj)
  · filter_upwards [ae_cell hL] with x hx
    intro y hxy
    have hk : cell L x ∈ S := ⟨y, x, hx, hxy⟩
    obtain ⟨j, hj⟩ := e.surjective ⟨cell L x, hk⟩
    refine ⟨j, ?_⟩
    simpa only [a, hj] using hx
  · intro j x hx y hxy
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.mp hx (affineSlice h4 O U y)
      (HeatDomain.isOpen_affineSlice h4 O hU.1 y) hxy
    exact ⟨z, hz', hz⟩

private theorem cube_volume_real (a : Euc 4) (hL : 0 < L) :
    volume.real (cube a L) = L ^ 4 := by
  let b := fun i => a i + L
  have he : WithLp.toLp 2 ⁻¹' cube a L = univ.pi (fun i => Ioo (a i) (b i)) := by
    ext x
    simp [cube, b]
  have hab : a.ofLp ≤ b := fun i => le_add_of_nonneg_right hL.le
  rw [measureReal_def, ← (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage
    (open_cube a L).measurableSet.nullMeasurableSet, he, Real.volume_pi_Ioo_toReal hab]
  simp [b]

/-- Add the volumes in product coordinates, where disjointness follows from
the first block alone, then use the measure-preserving change of coordinates. -/
private theorem products_le (h4 : 4 + p = d) (O : OrthGroup d) (hL : 0 < L)
    {n : ℕ} {a : Fin n → Euc 4} (B : Fin n → Set (Euc p))
    (ha : Pairwise fun i j => Disjoint (cube (a i) L) (cube (a j) L))
    (hm : ∀ j, MeasurableSet (B j)) {T : Set (Euc d)} (ht : volume T < ∞)
    (hs : ∀ j, ∀ x ∈ cube (a j) L, ∀ y ∈ B j, ltPair h4 O (x, y) ∈ T) :
    (∑ j, L ^ 4 * vol (B j)) ≤ vol T := by
  let D := fun j => cube (a j) L ×ˢ B j
  let μ : Measure (Euc 4 × Euc p) := volume.prod volume
  have hd : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun z hi hj => Set.disjoint_left.mp (ha hij) hi.1 hj.1
  have hD : ∀ j, MeasurableSet (D j) :=
    fun j => (open_cube (a j) L).measurableSet.prod (hm j)
  have hmp : MeasurePreserving (ltPair h4 O) μ volume :=
    HeatDomain.measurePreserving_actOrth_pairCoord h4 O
  have hle : μ (⋃ j, D j) ≤ volume T := by
    refine le_trans (measure_mono ?_) (hmp.measure_preimage_le T)
    intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    exact hs j z.1 hj.1 z.2 hj.2
  have hfin : ∀ j, μ (D j) ≠ ∞ := fun j =>
    (lt_of_le_of_lt (measure_mono (subset_iUnion D j)) (hle.trans_lt ht)).ne
  calc
    _ = ∑ j, μ.real (D j) := by
      simp only [D, μ, measureReal_prod_prod, cube_volume_real _ hL]
      rfl
    _ = μ.real (⋃ j, D j) := (measureReal_iUnion_fintype hd hD hfin).symm
    _ ≤ vol T := ENNReal.toReal_mono ht.ne hle

private theorem pair_add (h4 : 4 + p = d) (O : OrthGroup d)
    (x x' : Euc 4) (y y' : Euc p) :
    ltPair h4 O (x + x', y + y') =
      ltPair h4 O (x, y) + actOrth O (pairCoord h4 x' y') := by
  have he : pairCoord h4 (x + x') (y + y') = pairCoord h4 x y + pairCoord h4 x' y' := by
    ext i
    by_cases hi : i.val < 4 <;> simp [pairCoord, hi]
  simp only [ltPair, he, actOrth, WithLp.ofLp_add, Matrix.mulVec_add]
  rfl

private theorem transverse (hd : 5 ≤ d) (h4 : 4 + p = d) (v : Euc d)
    (hv : ∀ i : Fin 4, v ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt i.2) hd⟩ = 0) :
    ∃ w : Euc p, v = pairCoord h4 0 w ∧ ‖w‖ = ‖v‖ := by
  let w : Euc p := WithLp.toLp 2 fun i : Fin p => v ⟨4 + i.val, by omega⟩
  have he : v = pairCoord h4 0 w := by
    ext i
    by_cases hi : i.val < 4
    · simpa [pairCoord, hi] using hv ⟨i.val, hi⟩
    · simp only [pairCoord, WithLp.ofLp_toLp, dite_eq_right hi, w]
      exact congrArg v.ofLp (Fin.ext (by simp only; omega))
  refine ⟨w, he, ?_⟩
  have hn : ‖actOrth (1 : OrthGroup d) (pairCoord h4 0 w)‖ ^ 2 = ‖(0 : Euc 4)‖ ^ 2 + ‖w‖ ^ 2 :=
    HeatDomain.norm_sq_actOrth_pairCoord h4 1 0 w
  rw [← he] at hn
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simpa [actOrth] using hn.symm

/-- A ball avoiding the frontier stays in the open set containing its centre.
Taking the closure also handles displacements of norm exactly the depth. -/
private theorem depth_closedBall {G : Set (Euc p)} (ho : IsOpen G) {y : Euc p}
    (hy : y ∈ G) {h : ℝ} (hh : 0 ≤ h) (hd : h ≤ Metric.infDist y (frontier G)) :
    Metric.closedBall y h ⊆ closure G := by
  rcases hh.eq_or_lt with rfl | hp
  · simpa using (show y ∈ closure G from subset_closure hy)
  rw [← closure_ball y hp.ne']
  apply closure_mono
  have hcov : Metric.ball y h ⊆ G ∪ (closure G)ᶜ := by
    intro z hz
    by_cases hzg : z ∈ G
    · exact Or.inl hzg
    refine Or.inr fun hcl => ?_
    have hf : z ∈ frontier G := by
      rw [ho.frontier_eq]
      exact ⟨hcl, hzg⟩
    exact (hd.trans (Metric.infDist_le_dist_of_mem hf)).not_gt
      (by rw [dist_comm]; exact hz)
  intro z hz
  by_contra hzg
  obtain ⟨u, _, hu, hnu⟩ := (convex_ball y h).isPreconnected G (closure G)ᶜ ho
    isClosed_closure.isOpen_compl hcov ⟨y, Metric.mem_ball_self hp, hy⟩
      ⟨z, hz, (hcov hz).resolve_left hzg⟩
  exact hnu (subset_closure hu)

/-- A finite family of four-dimensional cubes with projected transverse bases,
controlled in volume both before and after taking the inner parallel sets. -/
theorem cube_cover {d : ℕ} (hd : 5 ≤ d) {U : Set (Euc d)}
    (hU : IsBoundedPosOpen U) (hc : Convex ℝ U) (O : OrthGroup d)
    {L h : ℝ} (hL : 0 < L) (hh : 0 ≤ h) :
    let Q := {v : Euc d | (∀ i : Fin 4, |v ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt i.2) hd⟩| ≤ L) ∧
                          (∀ i : Fin d, 4 ≤ i.1 → v i = 0)}
    let Pball := {v : Euc d | (∀ i : Fin 4, v ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt i.2) hd⟩ = 0) ∧ ‖v‖ ≤ h}
    let W := closure U + (actOrth O '' Q)
    let Kh := {x : Euc d | ∀ v ∈ Pball, x + actOrth O v ∈ W}
    ∃ (n : ℕ) (a : Fin n → Euc 4) (G : Fin n → Set (Euc (d - 4))),
      Pack (show 4 + (d - 4) = d by omega) O U L n a G ∧
      (∑ j : Fin n, L ^ 4 * vol (G j)) ≤ vol W ∧
      (∑ j : Fin n, L ^ 4 * vol {x ∈ G j | h ≤ Metric.infDist x (frontier (G j))}) ≤ vol Kh := by
  intro Q Pball W Kh
  have h4 : 4 + (d - 4) = d := by omega
  obtain ⟨n, a, G, hp, hb⟩ := projected_pack h4 O hU hc hL
  have hQ {t : Euc 4} (ht : ∀ i, |t i| ≤ L) : pairCoord h4 t 0 ∈ Q := by
    constructor
    · intro i
      simpa [pairCoord, i.isLt] using ht i
    · intro i hi
      simp [pairCoord, not_lt.mpr hi]
  have hW : IsCompact W := by
    let D : Set (Fin 4 → ℝ) := univ.pi fun _ => Icc (-L) L
    let f := fun t : Fin 4 → ℝ => pairCoord h4 (WithLp.toLp 2 t) 0
    have he : Q = f '' D := by
      ext v
      constructor
      · rintro ⟨hv, hz⟩
        let t := fun i : Fin 4 => v ⟨i.val, by omega⟩
        refine ⟨t, fun i _ => abs_le.mp (hv i), ?_⟩
        ext i
        by_cases hi : i.val < 4
        · simp [f, pairCoord, hi, t]
        · simp [f, pairCoord, hi, hz i (le_of_not_gt hi)]
      · rintro ⟨t, ht, rfl⟩
        exact hQ fun i => abs_le.mpr (ht i trivial)
    have hf : Continuous f := (HeatDomain.continuous_pairCoord h4).comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).prodMk continuous_const)
    have hD : IsCompact D := isCompact_univ_pi fun _ => isCompact_Icc
    have hcQ : IsCompact Q := he.symm ▸ hD.image hf
    exact hU.2.1.isCompact_closure.add (hcQ.image (HeatDomain.continuous_actOrth O))
  -- Two points of the same cube differ by an allowed displacement in Q.
  have hin (j : Fin n) (x : Euc 4) (hx : x ∈ cube (a j) L) (y : Euc (d - 4))
      (hy : y ∈ G j) : ltPair h4 O (x, y) ∈ W := by
    rw [hb] at hy
    obtain ⟨z, hz, hzy⟩ := hy
    have hdiff : pairCoord h4 (x - z) 0 ∈ Q := by
      refine hQ fun i => ?_
      change |x i - z i| ≤ L
      obtain ⟨hx₁, hx₂⟩ := hx i
      obtain ⟨hz₁, hz₂⟩ := hz i
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨_, subset_closure hzy, _, ⟨_, hdiff, rfl⟩, ?_⟩
    refine (pair_add h4 O z (x - z) y 0).symm.trans ?_
    rw [add_comm z, sub_add_cancel, add_zero]
  refine ⟨n, a, G, hp, ?_, ?_⟩
  · exact products_le h4 O hL G hp.disjoint (fun j => (hp.bounded j).1.1.measurableSet)
      hW.measure_lt_top hin
  · have hsub : Kh ⊆ W := by
      intro x hx
      have hz : (0 : Euc d) ∈ Pball := ⟨fun _ => rfl, by simpa using hh⟩
      simpa [actOrth] using hx 0 hz
    refine products_le h4 O hL
      (fun j => {x ∈ G j | h ≤ Metric.infDist x (frontier (G j))}) hp.disjoint
      (fun j => (hp.bounded j).1.1.measurableSet.inter
        (isClosed_le continuous_const (Metric.continuous_infDist_pt (frontier (G j)))).measurableSet)
      ((measure_mono hsub).trans_lt hW.measure_lt_top) ?_
    rintro j x hx y ⟨hy, hdepth⟩ v hv
    obtain ⟨w, hw, hn⟩ := transverse hd h4 v hv.1
    have hyw : y + w ∈ closure (G j) := by
      apply depth_closedBall (hp.bounded j).1.1 hy hh hdepth
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hn]
      exact hv.2
    have hcont : Continuous (fun z => ltPair h4 O (x, z)) :=
      (HeatDomain.continuous_actOrth_pairCoord h4 O).comp (continuous_const.prodMk continuous_id)
    have hcl : closure (G j) ⊆ (fun z => ltPair h4 O (x, z)) ⁻¹' W :=
      closure_minimal (fun z hz => hin j x hx z hz) (hW.isClosed.preimage hcont)
    rw [hw, ← pair_add, add_zero]
    exact hcl hyw

end PolyaHighDim.Cubes
