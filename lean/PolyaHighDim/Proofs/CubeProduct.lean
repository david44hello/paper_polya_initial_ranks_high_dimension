-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.CubeBands
public import PolyaHighDim.Proofs.CubeConstraints
public import PolyaHighDim.Proofs.CubeCount
public import PolyaHighDim.Proofs.CubeCover
import HeatDomain.Identification

/-! The mixed-boundary count. First freeze a small strict enlargement
of the cutoff preserving each closed count. A subspace of larger dimension
would then contain a nonzero trial orthogonal to all the selected modes.
The finite-cell energy inequality rules this out. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff Pointwise ENNReal InnerProductSpace
open Classical
namespace PolyaHighDim.Cubes
variable {d p : ℕ} {L : ℝ}

theorem pack_count (hBLY : BerezinLiYau) (hCos : CosineExpansion)
    (hp : 1 ≤ p) (hL : 0 < L)
    {U : Set (Euc d)} (hU : IsBoundedPosOpen U) {h4 : 4+p=d} {O : OrthGroup d}
    {n : ℕ} {a : Fin n → Euc 4} {G : Fin n → Set (Euc p)}
    (hpack : Pack h4 O U L n a G) :
    (dirichletCount U 1 : ℝ) ≤ ∑ j, bound L (G j) := by
  obtain ⟨S,hS⟩ := finite_modes hL
  obtain ⟨T,hT,hT',hstable⟩ := next_cut hBLY hp L (G := G) (fun j => (hpack.bounded j).1) S
  let N := ∑ j, ∑ k ∈ S, dirichletCount (G j) (T-freq L k)
  have hN : (N:ℝ) ≤ ∑ j, bound L (G j) := by
    unfold N
    simp only [Nat.cast_sum]
    refine Finset.sum_le_sum fun j _ => le_trans ?_
      (modes_bound hBLY hp (hpack.bounded j).1 hL S)
    exact Finset.sum_le_sum fun k hk => by rw [hstable j k hk]
  refine le_trans (b := (N:ℝ)) ?_ hN
  norm_cast
  by_contra! hlt
  have hd : 1 ≤ d := by omega
  have hne := nonempty_of_measure_ne_zero hU.2.2.ne'
  have hreg : HeatDomain.RegularData U := ⟨hd,hU.1,hU.2.1,hne⟩
  have heig := (le_dirichletCount_iff_eig_le hBLY hd hU.isFiniteVolOpen (Nat.succ_pos N)).mp hlt
  rw [dirichletEig,Nat.succ_sub_one] at heig
  have heig' : sInf (HeatDomain.dirichletUpperBounds U N) < T := heig.trans_lt hT
  obtain ⟨m,⟨V,hV,hdim,htrial⟩,hm⟩ :=
    exists_lt_of_csInf_lt ((HeatDomain.bounded_identification hreg).1 N) heig'
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos
    (show 0 < Module.finrank ℝ V by rw [hdim]; exact Nat.succ_pos _)
  choose ψ hψ using fun j => hCos (a j) L hL
  have hspec : ∀ j, Expansion (a j) L (ψ j) := hψ
  obtain ⟨u,hu,hu0,hbase⟩ := project_constraints hBLY hp hL hpack hspec S T V hV
    (by rw [hdim]; exact Nat.lt_succ_self N)
  have hTbound : ∀ k ∉ S, T ≤ freq L k := fun k hk => hT'.trans (hS k hk)
  have hle := band_energy hL hpack hspec hTbound (hV hu) hbase
  have hmass : 0 < mass u := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hu0
    have hs : HasCompactSupport (fun x => u x ^ 2) :=
      (hV hu).2.1.comp_left (g := fun t : ℝ => t^2) (by norm_num)
    have hc : Continuous (fun x => u x ^ 2) := (hV hu).1.continuous.pow 2
    exact hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs
      (fun _ => sq_nonneg _) (pow_ne_zero 2 hx)
  exact not_lt_of_ge (hle.trans (htrial u hu)) (mul_lt_mul_of_pos_right hm hmass)

theorem product_bound (hBLY : BerezinLiYau) (hCos : CosineExpansion) :
    ∀ {d : ℕ} (hd : 5 ≤ d), ∀ {U : Set (Euc d)},
    IsBoundedPosOpen U → Convex ℝ U → ∀ (O : OrthGroup d) {L h : ℝ}, 0 < L → 0 ≤ h →
      let Q := {v : Euc d | (∀ i : Fin 4, |v ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt i.2) hd⟩| ≤ L) ∧
                            (∀ i : Fin d, 4 ≤ i.1 → v i = 0)}
      let Pball := {v : Euc d | (∀ i : Fin 4, v ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt i.2) hd⟩ = 0) ∧ ‖v‖ ≤ h}
      let W := closure U + (actOrth O '' Q)
      let Kh := {x : Euc d | ∀ v ∈ Pball, x + actOrth O v ∈ W}
      ∃ (n : ℕ) (G : Fin n → Set (Euc (d - 4))),
        (∀ j, IsBoundedPosOpen (G j) ∧ Convex ℝ (G j)) ∧
        (∑ j : Fin n, L ^ 4 * vol (G j)) ≤ vol W ∧
        (∑ j : Fin n, L ^ 4 * vol {x ∈ G j | h ≤ Metric.infDist x (frontier (G j))}) ≤ vol Kh ∧
        (dirichletCount U 1 : ℝ) ≤
          ∑ j : Fin n,
            ((dirichletCount (G j) 1 : ℝ) +
             4 * L * weylConst 0 1 * rieszMean (1 / 2) (G j) 1 +
             6 * L ^ 2 * weylConst 0 2 * rieszMean 1 (G j) 1 +
             4 * L ^ 3 * weylConst 0 3 * rieszMean (3 / 2) (G j) 1 +
             L ^ 4 * weylConst 0 4 * rieszMean 2 (G j) 1) := by
  intro d hd U hU hc O L h hL hh Q Pball W Kh
  obtain ⟨n,a,G,hpack,hW,hKh⟩ := cube_cover hd hU hc O hL hh
  exact ⟨n,G,hpack.bounded,hW,hKh,pack_count hBLY hCos (by omega) hL hU hpack⟩

end PolyaHighDim.Cubes
