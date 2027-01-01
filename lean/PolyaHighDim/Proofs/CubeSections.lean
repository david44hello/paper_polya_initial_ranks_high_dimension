-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.CubeFinite

/-! Tensorization with smooth transverse variables, using only scalar
Neumann expansions on four-dimensional cubes. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff Pointwise ENNReal InnerProductSpace
open Classical
namespace PolyaHighDim.Cubes
variable {d p : ℕ} {L : ℝ}

def Expansion (a : Euc 4) (L : ℝ) (ψ : Mode → Euc 4 → ℝ) :=
  (∀ k, Continuous (ψ k)) ∧
  ∀ f : Euc 4 → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) f →
    ∀ S : Finset Mode,
    (∑ k ∈ S, (coeff (cube a L) (ψ k) f)^2) ≤ (∫ x in cube a L, f x ^2) ∧
    ∀ T : ℝ, (∀ k ∉ S, T ≤ freq L k) →
      T * (∫ x in cube a L, f x ^2) ≤
        (∫ x in cube a L, gradSq f x) +
        ∑ k ∈ S, (T - freq L k) * (coeff (cube a L) (ψ k) f)^2

theorem pd_smooth {g : Euc 4 × Euc p → ℝ}
    (hg : ContDiff ℝ ∞ g) (i : Fin p) (y : Euc p) :
    ContDiff ℝ ∞ (fun x => pd i (fun z => g (x,z)) y) := by
  have heq (x : Euc 4) : pd i (fun z => g (x,z)) y =
      fderiv ℝ g (x,y) (0, EuclideanSpace.single i 1) := by
    unfold pd
    erw [((hg.differentiable (by simp) (x,y)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right x y)).fderiv]
    rfl
  simp_rw [heq]
  exact ((hg.fderiv_right (m := ∞) (by simp)).comp
    (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const

theorem int_box {a : Euc 4} (hL : 0 < L) {f : Euc 4 → ℝ} (hf : Continuous f) :
    IntegrableOn f (cube a L) volume :=
  (hf.continuousOn.integrableOn_compact (bounded_box a hL).isCompact_closure).mono_set
    subset_closure

theorem section_energy {a : Euc 4} {ψ : Mode → Euc 4 → ℝ}
    (hL : 0 < L) (hψ : Expansion a L ψ) {g : Euc 4 × Euc p → ℝ}
    (hg : ContDiff ℝ ∞ g) (S : Finset Mode) (y : Euc p)
    (hpd : ∀ k i, pd i (sliceCoeff (cube a L) (ψ k) g) y =
      coeff (cube a L) (ψ k) (fun x => pd i (fun z => g (x,z)) y)) :
    ∑ k ∈ S, gradSq (sliceCoeff (cube a L) (ψ k) g) y ≤
      ∫ x in cube a L, gradSq (fun z => g (x,z)) y := by
  unfold gradSq
  rw [Finset.sum_comm, integral_finsetSum]
  · refine Finset.sum_le_sum fun i _ => ?_
    simp_rw [hpd]
    exact (hψ.2 _ (pd_smooth hg i y) S).1
  · intro i _
    exact int_box hL ((pd_smooth hg i y).continuous.pow 2)

variable {U : Set (Euc d)} {h4 : 4+p=d} {O : OrthGroup d}
    {n : ℕ} {a : Fin n → Euc 4} {G : Fin n → Set (Euc p)}
    {ψ : Fin n → Mode → Euc 4 → ℝ} {S : Finset Mode} {T : ℝ}

def project (h4 : 4+p=d) (O : OrthGroup d) (a : Euc 4) (L : ℝ)
    (ψ : Euc 4 → ℝ) (v : Euc d → ℝ) := sliceCoeff (cube a L) ψ (v ∘ ltPair h4 O)

theorem cell_estimate {u : Euc d → ℝ} (hu : u ∈ testFunctions U)
    (hL : 0 < L) {c : Euc 4} {b : Mode → Euc 4 → ℝ} (hb : Expansion c L b)
    (hT : ∀ k ∉ S, T ≤ freq L k) (y : Euc p)
    (hpd : ∀ k i, pd i (project h4 O c L (b k) u) y =
      coeff (cube c L) (b k) (fun x => pd i (fun z => u (ltPair h4 O (x,z))) y)) :
    T * (∫ x in cube c L, (u (ltPair h4 O (x,y)))^2) ≤
      (∫ x in cube c L, gradSq u (ltPair h4 O (x,y))) +
      ∑ k ∈ S, ((T-freq L k) * (project h4 O c L (b k) u y)^2 -
        gradSq (project h4 O c L (b k) u) y) := by
  let g := u ∘ ltPair h4 O
  have hg : ContDiff ℝ ∞ g := (lt_coords h4 O hu).1
  have hg' : ContDiff ℝ ∞ (fun x => g (x,y)) := hg.comp (contDiff_id.prodMk contDiff_const)
  have h₁ := (hb.2 _ hg' S).2 T hT
  have h₂ := section_energy hL hb hg S y hpd
  have hleft : IntegrableOn (fun x => gradSq (fun x => g (x,y)) x) (cube c L) volume := by
    apply int_box hL
    unfold gradSq pd
    exact continuous_finsetSum _ fun i _ =>
      ((hg'.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
  have hright : IntegrableOn (fun x => gradSq (fun z => g (x,z)) y) (cube c L) volume :=
    int_box hL (continuous_finsetSum _ fun i _ => (pd_smooth hg i y).continuous.pow 2)
  have he : (∫ x in cube c L, gradSq u (ltPair h4 O (x,y))) =
      (∫ x in cube c L, gradSq (fun x => g (x,y)) x) +
      (∫ x in cube c L, gradSq (fun z => g (x,z)) y) := by
    rw [← integral_add hleft hright]
    exact integral_congr_ae (ae_of_all _ fun x =>
      lt_gradSq_split h4 O (hu.1.differentiable (by simp)) (x,y))
  rw [he, Finset.sum_sub_distrib]
  unfold project sliceCoeff
  unfold sliceCoeff at h₂
  simp only [g, Function.comp_apply] at *
  linarith only [h₁,h₂]

end PolyaHighDim.Cubes
