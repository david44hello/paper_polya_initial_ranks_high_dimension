-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.FrameTangent
public import PolyaHighDim.Proofs.InnerParallel
public import PolyaHighDim.Proofs.OuterDepth
public import PolyaHighDim.Proofs.CubeProduct

/-! The support comparison and the scalar expansion supply all the
geometric and spectral properties of the convex-domain calculation. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff Pointwise ENNReal InnerProductSpace
open Classical
namespace PolyaHighDim.ConvexBody
variable {d p : ℕ} {L : ℝ}

theorem outer_tangent (hM : MinkowskiFirst) :
    ∀ {d : ℕ} (hd : 5 ≤ d), ∀ {U : Set (Euc d)},
    IsBoundedPosOpen U → Convex ℝ U → ∀ (O : OrthGroup d) {L : ℝ}, 0 ≤ L →
      let M := ∑ i : Fin 4, projection hM U (actOrth O (EuclideanSpace.single ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt i.2) hd⟩ 1))
      let Q := {v : Euc d | (∀ i : Fin 4, |v ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt i.2) hd⟩| ≤ L) ∧
                            (∀ i : Fin d, 4 ≤ i.1 → v i = 0)}
      (vol (closure U + (actOrth O '' Q))) ^ ((1 : ℝ) / d) ≤
        (vol U) ^ ((1 : ℝ) / d) * (1 + L * M / ((d : ℝ) * vol U)) := by
  intro d hd U hU hc O L hL M Q
  obtain ⟨hb,hs⟩ := outer_support hd hU hc O hL
  let e := fun i : Fin 4 => actOrth O (EuclideanSpace.single ⟨i.val,by omega⟩ 1)
  have hn : (closure U + (actOrth O '' Q)).Nonempty := by
    have hz : (0 : Euc d) ∈ Q := ⟨fun i => by simpa using hL,fun _ _ => rfl⟩
    exact (nonempty_of_measure_ne_zero hU.2.2.ne').closure.add
      ((show Q.Nonempty from ⟨0,hz⟩).image _)
  have ht := tangent hM (by omega) hU hc e L 0 hb
    (fun ν hν x hx => by rw [sub_zero]; exact hs ν hν x hx) hn
  rw [zero_mul, sub_zero] at ht
  exact ht

theorem depth_tangent (hM : MinkowskiFirst) :
    ∀ {d : ℕ} (hd : 5 ≤ d), ∀ {U : Set (Euc d)},
    IsBoundedPosOpen U → Convex ℝ U → ∀ (O : OrthGroup d) {L h : ℝ}, 0 ≤ L → 0 ≤ h →
      let M := ∑ i : Fin 4, projection hM U (actOrth O (EuclideanSpace.single ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt i.2) hd⟩ 1))
      let Q := {v : Euc d | (∀ i : Fin 4, |v ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt i.2) hd⟩| ≤ L) ∧
                            (∀ i : Fin d, 4 ≤ i.1 → v i = 0)}
      let Pball := {v : Euc d | (∀ i : Fin 4, v ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt i.2) hd⟩ = 0) ∧ ‖v‖ ≤ h}
      let Kh := {x : Euc d | ∀ v ∈ Pball, x + actOrth O v ∈ closure U + (actOrth O '' Q)}
      (vol Kh) ^ ((1 : ℝ) / d) ≤
        (vol U) ^ ((1 : ℝ) / d) *
          max (1 + ((L + h) * M - h * surfaceArea U) / ((d : ℝ) * vol U)) 0 := by
  intro d hd U hU hc O L h hL hh M Q Pball Kh
  obtain ⟨hb,hs⟩ := depth_support hd hU hc O hL hh
  let e := fun i : Fin 4 => actOrth O (EuclideanSpace.single ⟨i.val,by omega⟩ 1)
  have hv : 0 ≤ vol U ^ ((1:ℝ)/d) := Real.rpow_nonneg hU.isFiniteVolOpen.vol_pos.le _
  rcases Kh.eq_empty_or_nonempty with he|hn
  · rw [he, show vol (∅ : Set (Euc d)) = 0 by simp [vol],
      Real.zero_rpow (by positivity : (1:ℝ)/d ≠ 0)]
    exact mul_nonneg hv (le_max_right _ _)
  have ht := tangent hM (by omega) hU hc e (L+h) h hb (fun ν hν x hx => hs ν hν x hx) hn
  exact ht.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hv)

def geometry (hBLY : BerezinLiYau) (hM : MinkowskiFirst)
    (hCos : Cubes.CosineExpansion) : ConvexGeometryStandard where
  isoperimetric := fun {_} hd {_} hU hc => iso hd hU hc (normal_spec hM hd hU hc)
  inner_parallel_root_tangent := fun {_} hd {_} hU hc {_} hh =>
    parallel hd hU hc (normal_spec hM hd hU hc) hh
  projArea := @projection hM
  projArea_nonneg := fun {_} U e => area_nonneg (normalMeasure hM U) e
  projArea_continuous := by
    intro d U hU hc
    obtain ⟨hm,hs⟩ := normal_unit hM hU hc
    exact area_continuous _ hs
  projArea_rot_avg_le := fun {_} hd {_} hU hc i => projection_average hM hd hU hc i
  outer_cube_root_tangent := @outer_tangent hM
  inner_depth_root_tangent := @depth_tangent hM
  neumann_cube_dirichlet_base := @Cubes.product_bound hBLY hCos

end PolyaHighDim.ConvexBody
