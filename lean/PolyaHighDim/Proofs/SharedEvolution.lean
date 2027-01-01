-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import HeatDomain.LowBound
public import HeatDomain.PhaseEvolution

/-!
# A common low spectral subspace for backward evolution and phase energy

The semigroup and the continuous eigenfunction representatives are constructed
from one spectral decomposition. This keeps the smoothing and differentiation
statements on the same evolution even when eigenvalues have multiplicity.
-/

@[expose] public noncomputable section

open Filter MeasureTheory TauCeti TauCeti.Manifold PaperLib.RiemannianGeometry
open HeatDomain HeatDomain.LowModes
open scoped Manifold InnerProductSpace RealInnerProductSpace

namespace PolyaHighDim

variable {d : ℕ} {U : Set (Euc d)}

/-- The positive part of a time-dependent field has a zero-boundary Sobolev
representative at time `s`, and its Gaussian mass has the stated derivative. -/
def GaussianPhaseEnergy (h : RegularData U) (u : ℝ → Euc d → ℝ) (s : ℝ) (p : Euc d) : Prop :=
  ∃ v : W1p0 volume h.opens 2,
    ((W1p.value (v : W1p volume h.opens 2) : Euc d → ℝ) =ᵐ[volume.restrict U]
      fun x => max (u s x) 0) ∧
    HasDerivAt (fun a => ∫ x in U, heatKernel a (x - p) * (max (u a x) 0) ^ 2)
      (2 * ∫ x in U, heatKernel s (x - p) *
        ‖W1p.gradient (v : W1p volume h.opens 2) x‖ ^ 2) s

/-- Choose the spectral flow together with the phase identity for its own basis.
Only the measure of the underlying Hilbert space changes in the transport. -/
private theorem sharedSpectralFlow (h : RegularData U) :
    ∃ F : SpectralFlow volume U, ∀ (S : Finset ℕ) (f : L2On volume U) {s : ℝ},
      0 < s → ∀ p : Euc d,
      GaussianPhaseEnergy h (fun a x => evol F.basis (eigenvalue U) S a f x) s p := by
  rw [← flat_volume d]
  obtain ⟨b, eig, u, φ, hm, hn, _, hj, he, hr, hc, hb, _, hk, _⟩ :=
    exists_eigenbasis_domainHeatKernel (𝓡 d) h.rank h.opens h.nonempty h.compact
  have hid : eigenvalue U = eig :=
    funext fun k => (identify h b eig u hm hj he k).2
  have hbounded : ∀ i, ∃ B, ∀ x ∈ U, |φ i x| ≤ B := by
    intro i
    let C := (4 * Real.pi * 1) ^ (-(d : ℝ) / 2)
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
  let M : Modes h := ⟨b, u, φ, hj, by rw [hid]; exact he, hc, hb, hbounded⟩
  refine ⟨⟨modelFlow h, b, ?_, ?_⟩, ?_⟩
  · intro t ht k
    rw [hid]
    exact dirichletHeatSemigroup_apply_eigenbasis (𝓡 d) h.rank h.opens h.nonempty h.compact
      b eig hn hr ht k
  · intro a ha k
    rw [hid]
    exact hr k ha
  · intro S f s hs p
    exact M.evolution_phase_energy S f hs p

private theorem phaseEnergy_congr {h : RegularData U} {u w : ℝ → Euc d → ℝ}
    {s : ℝ} {p : Euc d} (hu : GaussianPhaseEnergy h u s p)
    (heq : ∀ a, u a =ᵐ[volume.restrict U] w a) : GaussianPhaseEnergy h w s p := by
  obtain ⟨v, hv, hd⟩ := hu
  refine ⟨v, ?_, ?_⟩
  · filter_upwards [hv, heq s] with x hx hx'
    exact hx.trans (congrArg (fun r => max r 0) hx')
  have hm : (fun a => ∫ x in U, heatKernel a (x - p) * (max (u a x) 0) ^ 2) =
      (fun a => ∫ x in U, heatKernel a (x - p) * (max (w a x) 0) ^ 2) := by
    funext a
    refine integral_congr_ae ?_
    filter_upwards [heq a] with x hx
    rw [hx]
  rw [← hm]
  exact hd

/-- All statements use the same spectral flow `F` and its basis restricted to
the closed band `S`. The initial datum must lie in the band for reconstruction
and the time-one residual. The other bounds also hold for projected data. -/
structure SharedEvolution (U : Set (Euc d)) (F : SpectralFlow volume U) (S : Finset ℕ) : Prop where
  regular : RegularData U
  cutoff : ∀ k, k ∈ S ↔ dirichletEig0 U k ≤ 1
  orthonormal : Orthonormal ℝ (fun k : S => F.basis k.val)
  card : S.card = dirichletCount U 1
  span_eq : modeSpan F.basis S = lowSpan F.basis (dirichletEig0 U)
  finite : FiniteDimensional ℝ (modeSpan F.basis S)
  finrank : Module.finrank ℝ (modeSpan F.basis S) = dirichletCount U 1
  smoothing : ∀ {t : ℝ}, 0 < t → ∀ f : L2On volume U,
    ∀ᵐ x ∂volume.restrict U, |F.heat t f x| ≤
      Real.sqrt ((4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2)) * ‖f‖
  mem : ∀ s f, evol F.basis (dirichletEig0 U) S s f ∈ modeSpan F.basis S
  initial : ∀ {f}, f ∈ modeSpan F.basis S → evol F.basis (dirichletEig0 U) S 0 f = f
  heat_cancel : ∀ {s : ℝ}, 0 ≤ s → ∀ {f}, f ∈ modeSpan F.basis S →
    F.heat s (evol F.basis (dirichletEig0 U) S s f) = f
  derivative : ∀ s f, HasDerivAt (fun a => evol F.basis (dirichletEig0 U) S a f)
    (diag F.basis S (dirichletEig0 U) (evol F.basis (dirichletEig0 U) S s f)) s
  norm_le : ∀ {s : ℝ}, 0 ≤ s → ∀ f, ‖evol F.basis (dirichletEig0 U) S s f‖ ≤
    Real.exp s * ‖f‖
  residual : ∀ {f}, f ∈ modeSpan F.basis S →
    ‖evol F.basis (dirichletEig0 U) S 1 f - Real.exp 1 • f‖ ≤
      Real.exp 1 * ‖f - diag F.basis S (dirichletEig0 U) f‖
  essential_bound : ∀ {s t : ℝ}, 0 ≤ s → 0 < t → ∀ f : L2On volume U,
    ∀ᵐ x ∂volume.restrict U, |evol F.basis (dirichletEig0 U) S s f x| ≤
      Real.sqrt ((4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2)) * (Real.exp (s + t) * ‖f‖)
  phases : ∀ (f : L2On volume U) {s : ℝ}, 0 < s → ∀ p : Euc d,
    let u := fun a x => evol F.basis (dirichletEig0 U) S a f x
    GaussianPhaseEnergy regular u s p ∧ GaussianPhaseEnergy regular (fun a x => -u a x) s p

/-- A single low spectral subspace of the variationally defined dimension
supports backward heat evolution, smoothing, and both phase derivatives. -/
theorem shared_evolution {d : ℕ} (hd : 2 ≤ d) {U : Set (Euc d)} (hU : IsBoundedPosOpen U) :
    ∃ (F : SpectralFlow volume U) (S : Finset ℕ), SharedEvolution U F S := by
  have h : RegularData U :=
    ⟨by omega, hU.1, hU.2.1, nonempty_of_measure_ne_zero hU.2.2.ne'⟩
  obtain ⟨F, hphase⟩ := sharedSpectralFlow h
  have htop : Tendsto (dirichletEig0 U) atTop atTop := (bounded_identification h).2.2.2.1
  let S := lowModes (dirichletEig0 U) htop
  have hS : ∀ k ∈ S, dirichletEig0 U k ≤ 1 :=
    fun _ hk => (mem_lowModes _ htop).mp hk
  have hspan : modeSpan F.basis S = lowSpan F.basis (dirichletEig0 U) :=
    modeSpan_lowModes _ _ htop
  have hdim : Module.finrank ℝ (modeSpan F.basis S) = dirichletCount U 1 := by
    rw [hspan, finrank_lowSpan, dirichletCount, ite_eq_right h.nonempty.ne_empty]
  refine ⟨F, S, {
    regular := h
    cutoff := fun _ => mem_lowModes _ htop
    orthonormal := F.basis.orthonormal.comp ((↑) : S → ℕ) Subtype.val_injective
    card := (finrank_modeSpan F.basis S).symm.trans hdim
    span_eq := hspan
    finite := hspan.symm ▸ finiteDimensional_lowSpan F.basis _ htop
    finrank := hdim
    smoothing := fun ht => F.toFlow.smoothing h ht
    mem := evol_mem _ _ _
    initial := fun hf => evol_zero _ _ _ hf
    heat_cancel := fun {_} hs {_} hf => heat_evol F S hs hf
    derivative := hasDerivAt_evol _ _ _
    norm_le := fun hs => norm_evol _ _ _ hS hs
    residual := fun hf => norm_evol_one_sub _ _ _ hS hf
    essential_bound := fun hs ht => evol_essential_bound F h S hS hs ht
    phases := ?_
  }⟩
  intro f s hs p u
  refine ⟨hphase S f hs p, phaseEnergy_congr (hphase S (-f) hs p) ?_⟩
  intro a
  have hneg : evol F.basis (eigenvalue U) S a (-f) = -evol F.basis (eigenvalue U) S a f := by
    simp only [evol, diag, inner_neg_right, neg_smul, smul_neg, Finset.sum_neg_distrib]
  simp only [hneg]
  exact Lp.coeFn_neg (evol F.basis (eigenvalue U) S a f)

end PolyaHighDim
