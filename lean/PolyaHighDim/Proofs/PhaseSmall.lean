-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.PhaseODE
public import PolyaHighDim.Proofs.PhaseDensity
public import PolyaHighDim.Proofs.PhaseOne
public import PolyaHighDim.Proofs.PhaseKernel
public import PolyaHighDim.Proofs.PhaseSubspace
public import PolyaHighDim.Proofs.VolumeSaving

/-! Lemma 9.2. One linear equation suffices. The local bound is
stated in squared form, with the essential supremum expressed as an
almost everywhere inequality on the restricted volume measure. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE HeatDomain
open scoped ContDiff Gradient InnerProductSpace
namespace PolyaHighDim
namespace Cutting
variable {d : ℕ} {U : Set (Euc d)}

open HeatDomain.LowModes

def localMass (U : Set (Euc d)) (p : Euc d) (f : Euc d → ℝ) :=
  ∫ x in U, (f x)^2 / (1 + ‖x-p‖)^4

def scaleSq (F : SpectralFlow volume U) (S : Finset ℕ) (p : Euc d)
    (f : L2On volume U) :=
  localMass U p f + ‖f - diag F.basis S (dirichletEig0 U) f‖ ^ 2

theorem scaleSq_nonneg (F : SpectralFlow volume U) (S : Finset ℕ) (p : Euc d)
    (f : L2On volume U) : 0 ≤ scaleSq F S p f :=
  add_nonneg (integral_nonneg fun _ => by positivity) (sq_nonneg _)

private theorem small_sq {x a b A B C h K L M : ℝ}
    (hx : 0 ≤ x) (hK : 0 < K) (hL : 0 < L) (hM : 0 ≤ M)
    (ha : x ≤ K * a) (hb : x ≤ K * b)
    (hA : A ≤ L * M) (hB : B ≤ L * M) (hA0 : 0 ≤ A)
    (he : a * b ≤ Real.exp (4*C) * h ^ 8 * (A * B)) :
    x ≤ K * L * Real.exp (2*C) * h ^ 4 * M := by
  have hs : x ^ 2 ≤ (K * L * Real.exp (2*C) * h ^ 4 * M) ^ 2 := by
    calc
      _ ≤ K ^ 2 * (a*b) := by
        rw [sq, sq, mul_mul_mul_comm K K]
        exact mul_le_mul ha hb hx (hx.trans ha)
      _ ≤ K ^ 2 * (Real.exp (4*C) * h^8 * (L*M * (L*M))) := by
        exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
          (by rw [mul_comm A B]; exact mul_le_mul hB hA hA0 (by positivity))
            (by positivity))) (sq_nonneg _)
      _ = _ := by
        rw [show 4*C = 2*C + 2*C by ring, Real.exp_add]
        ring
  exact le_of_sq_le_sq hs (by positivity)

theorem small_on_band (d : ℕ) (hd : 2 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ {C : ℝ}, 0 < C → Almost d hd C →
      ∀ {U : Set (Euc d)} {F : SpectralFlow volume U} {S : Finset ℕ},
        SharedEvolution U F S → ∀ p : Euc d, ∀ {h : ℝ}, 0 < h → h ≤ 1/4 →
          Sparse hd U p h →
          ∃ V : Submodule ℝ (L2On volume U),
            V ≤ modeSpan F.basis S ∧ dirichletCount U 1 - 1 ≤ Module.finrank ℝ V ∧
            ∀ f ∈ V, ∀ᵐ x ∂volume.restrict U, ‖x-p‖ ≤ 2*h →
              (f x)^2 ≤ K * Real.exp (2*C) * h^4 * scaleSq F S p f := by
  obtain ⟨K,hK,hkern⟩ := phase_kernel_bound d hd
  obtain ⟨L,hL,hone⟩ := phase_at_one d hd
  refine ⟨K*L,mul_pos hK hL,?_⟩
  intro C hC h91 U F S hF p h hh hh4 hsp
  obtain ⟨V,hV,hcod,hzero⟩ := phase_subspace hF p hh
  refine ⟨V,hV,hcod,fun f hf => ?_⟩
  let u := fun s x => evol F.basis (dirichletEig0 U) S s f x
  let P := phase U p u
  let N := phase U p (fun s x => -u s x)
  have happ : Approx hF.regular := phase_density hF.regular
  have hprod : P (h^2) * N (h^2) ≤ Real.exp (4*C) * h^8 * (P 1 * N 1) :=
    product_bound hd hC h91 hh hh4 hsp happ u (fun _ hs => hF.phases f hs p)
  have h1 : P 1 ≤ L * scaleSq F S p f := by
    simpa only [one_mul] using! hone hF p f (hV hf) 1 (.inl rfl)
  have h2 : N 1 ≤ L * scaleSq F S p f := by
    simpa only [neg_one_mul] using! hone hF p f (hV hf) (-1) (.inr rfl)
  let g := evol F.basis (dirichletEig0 U) S (h^2) f
  have hre := F.toFlow.represents (sq_pos_of_pos hh) g
  rw [show F.heat (h^2) g = f from hF.heat_cancel (sq_nonneg _) (hV hf)] at hre
  filter_upwards [hre, ae_restrict_mem hF.regular.isOpen.measurableSet] with x hx hxu
  intro hxp
  have hk := hkern hF.regular p hh g (hzero f hf) x hxu hxp
  have hpos : (f x)^2 ≤ K * P (h^2) := by
    rw [hx]
    simpa only [one_mul, sq_abs] using! hk 1 (.inl rfl)
  have hneg : (f x)^2 ≤ K * N (h^2) := by
    rw [hx]
    simpa only [neg_one_mul, sq_abs] using! hk (-1) (.inr rfl)
  exact small_sq (sq_nonneg _) hK hL (scaleSq_nonneg _ _ _ _) hpos hneg h1 h2
    (phase_nonneg _ _ one_pos) hprod

end Cutting
end PolyaHighDim
