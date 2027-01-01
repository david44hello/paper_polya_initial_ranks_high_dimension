-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import HeatDomain.GaussianMass
public import HeatDomain.Content
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public noncomputable section
open Bundle Bornology Filter MeasureTheory TopologicalSpace TauCeti TauCeti.Manifold
open PaperLib.RiemannianGeometry
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology ENNReal
namespace HeatDomain
variable {d : ℕ} {U V : Set (Space d)} {x y z : Space d} {s t : ℝ}

/-- A weak basis and bounded continuous representatives of all of its eigenvectors. -/
structure Modes (h : RegularData U) where
  b : HilbertBasis ℕ ℝ (HilbertOn U)
  u : ℕ → DomainH10 (𝓡 d) h.opens
  φ : ℕ → Space d → ℝ
  values : ∀ i, DomainH10.toLpRestrict (𝓡 d) h.opens (u i) = b i
  weak : ∀ i v, DomainH10.dirichletForm (u i) v =
    eigenvalue U i * ⟪b i, DomainH10.toLpRestrict (𝓡 d) h.opens v⟫_ℝ
  smooth : ∀ i, ContMDiffOn (𝓡 d) 𝓘(ℝ) ∞ (φ i) U
  represents : ∀ i, (b i : Space d → ℝ) =ᵐ[baseMeasure U] φ i
  bounded : ∀ i, ∃ B, ∀ x ∈ U, |φ i x| ≤ B

theorem modes_exist (h : RegularData U) : Nonempty (Modes h) := by
  obtain ⟨b, eig, u, φ, hm, _, _, hj, he, _, hc, hb, _, hk, _⟩ :=
    exists_eigenbasis_domainHeatKernel (𝓡 d) h.rank h.opens h.nonempty h.compact
  have hid : eigenvalue U = eig :=
    funext fun i => (identify h b eig u hm hj he i).2
  refine ⟨⟨b, u, φ, hj, ?_, hc, hb, ?_⟩⟩
  · rw [hid]; exact he
  intro i
  let C := (4 * Real.pi * 1) ^ (-(d:ℝ)/2)
  refine ⟨Real.sqrt (C / Real.exp (-eig i * 1)), fun x hx => ?_⟩
  obtain ⟨hs, heq⟩ := hk x hx x hx one_pos
  have hp := kernel_le_peak U one_pos x x
  rw [kernel_eq_domain h, heq] at hp
  have ht := (hs.le_tsum i fun k _ => by
    rw [mul_assoc]
    exact mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)).trans hp
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, le_div_iff₀ (Real.exp_pos _), sq, mul_comm _ (Real.exp _)]
  rwa [← mul_assoc]

namespace Modes
variable {h : RegularData U} (M : Modes h) (S : Finset ℕ) (c : ℕ → ℝ)

/-- The coefficients c may include a sign for either of the two phases. -/
def coeff (s : ℝ) (i : ℕ) := Real.exp (s * eigenvalue U i) * c i

def field (s : ℝ) (x : Space d) :=
  ∑ i ∈ S, coeff (U := U) c s i * M.φ i x

def velocity (s : ℝ) (x : Space d) :=
  ∑ i ∈ S, eigenvalue U i * coeff (U := U) c s i * M.φ i x

theorem continuous_field (s : ℝ) : ContinuousOn (M.field S c s) U :=
  continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (M.smooth i).continuousOn

theorem deriv_field (s : ℝ) (x : Space d) :
    HasDerivAt (fun a => M.field S c a x) (M.velocity S c s x) s := by
  unfold field velocity
  refine HasDerivAt.fun_sum fun i _ => ?_
  unfold coeff
  have he := (((hasDerivAt_id' s).mul_const (eigenvalue U i)).exp.mul_const (c i)).mul_const
    (M.φ i x)
  convert he using 1
  ring

theorem local_bound (s : ℝ) :
    ∃ B : ℝ, ∀ a ∈ Set.Icc (s-1) (s+1), ∀ x ∈ U,
      |M.field S c a x| ≤ B ∧ |M.velocity S c a x| ≤ B := by
  choose C hC using M.bounded
  let b := fun a i => (|coeff (U := U) c a i| +
    |eigenvalue U i * coeff (U := U) c a i|) * C i
  have hc : Continuous (fun a => ∑ i ∈ S, b a i) := by
    unfold b coeff
    fun_prop
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := s-1) (b := s+1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨B, ?_⟩
  intro a ha x hx
  have hbound : (∑ i ∈ S, b a i) ≤ B := (le_abs_self _).trans (hB a ha)
  constructor
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hbound)
    refine Finset.sum_le_sum fun i _ => ?_
    unfold b
    rw [abs_mul]
    exact mul_le_mul (le_add_of_nonneg_right (abs_nonneg _)) (hC i x hx) (abs_nonneg _)
      (add_nonneg (abs_nonneg _) (abs_nonneg _))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hbound)
    refine Finset.sum_le_sum fun i _ => ?_
    unfold b
    rw [abs_mul]
    exact mul_le_mul (le_add_of_nonneg_left (abs_nonneg _)) (hC i x hx) (abs_nonneg _)
      (add_nonneg (abs_nonneg _) (abs_nonneg _))

theorem gaussian_mass_deriv (hs : 0 < s) (p : Space d) :
    HasDerivAt (fun a => ∫ x in U, heatKernel a (x-p) * (max (M.field S c a x) 0)^2)
      (∫ x in U, heatKernelDt s (x-p) * (max (M.field S c s x) 0)^2 +
        heatKernel s (x-p) * (2 * max (M.field S c s x) 0 * M.velocity S c s x)) s := by
  obtain ⟨B,hB⟩ := M.local_bound S c s
  exact hasDerivAt_gaussian_posPart_mass h.isOpen h.bounded hs p
    (Icc_mem_nhds (by linarith : s-1 < s) (by linarith : s < s+1))
    (fun a _ => M.continuous_field S c a)
    (fun a _ x _ => M.deriv_field S c a x) hB

end Modes
end HeatDomain
