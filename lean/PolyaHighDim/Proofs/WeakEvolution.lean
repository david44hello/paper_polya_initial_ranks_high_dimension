-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.SharedEvolution

/-!
# The weak Dirichlet equation on the shared spectral band

Retain the Sobolev equation at time zero for the same modes that give the
Gaussian phase identities. On the closed unit band the generator has
nonnegative pairing with the residual.
-/

@[expose] public noncomputable section

open Filter MeasureTheory TauCeti TauCeti.Manifold PaperLib.RiemannianGeometry
open HeatDomain HeatDomain.LowModes
open scoped Manifold InnerProductSpace RealInnerProductSpace

namespace PolyaHighDim

variable {d : ℕ} {U : Set (Euc d)}

/-- Use almost-everywhere representatives to change the measure of the spectral
basis while keeping the Sobolev equation in Euclidean volume. -/
private def WeakPair (h : RegularData U) (f g : Euc d → ℝ) : Prop :=
  ∃ (v : W1p0 volume h.opens 2) (w : L2On volume U),
    ((W1p.value v.val : Euc d → ℝ) =ᵐ[volume.restrict U] f) ∧
    ((w : Euc d → ℝ) =ᵐ[volume.restrict U] g) ∧
    ∀ z : W1p0 volume h.opens 2,
      ⟪W1p.gradient v.val, W1p.gradient z.val⟫_ℝ = ⟪w, W1p.value z.val⟫_ℝ

private theorem weakPair_zero {h : RegularData U} (M : Modes h) (S : Finset ℕ)
    (f : HilbertOn U) (hf : f ∈ modeSpan M.b S) :
    WeakPair h f (diag M.b S (eigenvalue U) f : HilbertOn U) := by
  let c := fun i => ⟪M.b i, f⟫_ℝ
  obtain ⟨v, w, hv, hw, he⟩ := M.sobolev_phase S c 0
  have hfield := M.evolution_field S f 0
  rw [evol_zero M.b _ S hf] at hfield
  refine ⟨v, w, hv.trans hfield.symm, hw.trans ?_, he⟩
  have hm : baseMeasure U = volume.restrict U := by rw [baseMeasure, flat_volume]
  symm
  unfold Modes.velocity
  simpa only [diag, smul_smul, Modes.coeff, zero_mul, Real.exp_zero, one_mul]
    using (M.linear_combination_ae S (fun i => eigenvalue U i * c i)).filter_mono (ae_mono hm.ge)

/-- Keep the time-zero equation and the phase identities on one eigenbasis,
including when a Dirichlet eigenvalue has multiplicity. -/
private theorem weakSpectralFlow (h : RegularData U) :
    ∃ F : SpectralFlow volume U,
      (∀ (S : Finset ℕ) (f : L2On volume U) {s : ℝ}, 0 < s → ∀ p : Euc d,
        GaussianPhaseEnergy h (fun a x => evol F.basis (eigenvalue U) S a f x) s p) ∧
      ∀ (S : Finset ℕ) (f : L2On volume U), f ∈ modeSpan F.basis S →
        WeakPair h f (diag F.basis S (eigenvalue U) f : L2On volume U) := by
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
  refine ⟨⟨modelFlow h, b, ?_, ?_⟩, ?_, ?_⟩
  · intro t ht k
    rw [hid]
    exact dirichletHeatSemigroup_apply_eigenbasis (𝓡 d) h.rank h.opens h.nonempty h.compact
      b eig hn hr ht k
  · intro a ha k
    rw [hid]
    exact hr k ha
  · intro S f s hs p
    exact M.evolution_phase_energy S f hs p
  · exact fun S f hf => weakPair_zero M S f hf

private theorem weakPhaseEnergy_congr {h : RegularData U} {u w : ℝ → Euc d → ℝ}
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

/-- Each mode contributes a nonnegative term λ(1−λ) times its squared
coefficient to the pairing of the generator with the residual. -/
private theorem diag_residual_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ℕ ℝ H) (S : Finset ℕ) (a : ℕ → ℝ)
    (hn : ∀ k, 0 ≤ a k) (hS : ∀ k ∈ S, a k ≤ 1) (f : H) :
    ⟪diag b S a f, f⟫_ℝ - ‖f‖ ^ 2 ≤ -‖f - diag b S a f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq f, ← neg_sub, ← inner_sub_left,
    ← real_inner_self_eq_norm_sq, neg_le_neg_iff, inner_sub_right]
  apply sub_le_self
  rw [real_inner_comm]
  generalize hr : f - diag b S a f = r
  rw [diag, sum_inner]
  refine Finset.sum_nonneg fun k hk => ?_
  rw [real_inner_smul_left, real_inner_smul_left, ← hr, inner_sub_right,
    inner_diag b S a f hk, ← one_sub_mul, mul_left_comm ⟪b k, f⟫_ℝ]
  exact mul_nonneg (hn k) (mul_nonneg (sub_nonneg.mpr (hS k hk)) (mul_self_nonneg _))

/-- The shared low spectral evolution also realizes its generator in the weak
Dirichlet equation, with the squared residual controlled by the energy deficit. -/
theorem weak_evolution {d : ℕ} (hd : 2 ≤ d) {U : Set (Euc d)} (hU : IsBoundedPosOpen U) :
    ∃ (F : SpectralFlow volume U) (S : Finset ℕ) (hF : SharedEvolution U F S),
      ∀ f ∈ modeSpan F.basis S, ∃ v : W1p0 volume hF.regular.opens 2,
        W1p.value v.val = f ∧
        (∀ z : W1p0 volume hF.regular.opens 2,
          inner ℝ (W1p.gradient v.val) (W1p.gradient z.val) =
            inner ℝ (diag F.basis S (dirichletEig0 U) f) (W1p.value z.val)) ∧
        inner ℝ (diag F.basis S (dirichletEig0 U) f) f - ‖f‖ ^ 2 ≤
          -‖f - diag F.basis S (dirichletEig0 U) f‖ ^ 2 := by
  have h : RegularData U :=
    ⟨by omega, hU.1, hU.2.1, nonempty_of_measure_ne_zero hU.2.2.ne'⟩
  obtain ⟨F, hphase, hweak⟩ := weakSpectralFlow h
  have htop : Tendsto (dirichletEig0 U) atTop atTop := (bounded_identification h).2.2.2.1
  let S := lowModes (dirichletEig0 U) htop
  have hS : ∀ k ∈ S, dirichletEig0 U k ≤ 1 :=
    fun _ hk => (mem_lowModes _ htop).mp hk
  have hspan : modeSpan F.basis S = lowSpan F.basis (dirichletEig0 U) :=
    modeSpan_lowModes _ _ htop
  have hdim : Module.finrank ℝ (modeSpan F.basis S) = dirichletCount U 1 := by
    rw [hspan, finrank_lowSpan, dirichletCount, ite_eq_right h.nonempty.ne_empty]
  have hF : SharedEvolution U F S := by
    refine {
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
    }
    intro f s hs p u
    refine ⟨hphase S f hs p, weakPhaseEnergy_congr (hphase S (-f) hs p) ?_⟩
    intro a
    have hneg : evol F.basis (eigenvalue U) S a (-f) = -evol F.basis (eigenvalue U) S a f := by
      simp only [evol, diag, inner_neg_right, neg_smul, smul_neg, Finset.sum_neg_distrib]
    simp only [hneg]
    exact Lp.coeFn_neg (evol F.basis (eigenvalue U) S a f)
  refine ⟨F, S, hF, ?_⟩
  intro f hf
  obtain ⟨v, w, hv, hw, he⟩ := hweak S f hf
  have hw' : w = diag F.basis S (dirichletEig0 U) f := Lp.ext hw
  subst w
  exact ⟨v, Lp.ext hv, he,
    diag_residual_le F.basis S (dirichletEig0 U) (bounded_identification h).2.2.1 hS f⟩

end PolyaHighDim
