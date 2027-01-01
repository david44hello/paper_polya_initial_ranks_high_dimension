-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.CutBand
public import PolyaHighDim.Proofs.DenseBall
public import HeatDomain.FiniteVolume

/-! The only remaining input in this reduction is the smooth-test
deformation estimate of Lemma 10.1. No operator or eigenvalue occurs
in that input. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE HeatDomain
open scoped ContDiff Gradient InnerProductSpace
namespace PolyaHighDim
namespace Cutting
variable {d : ℕ} {U : Set (Euc d)}

open Classical

/-- Smooth-test form of the radial estimate, with the half-volume
sparsity condition available in every dimension. -/
def StretchEstimate : Prop :=
  ∀ d : ℕ, ∀ hd : 2 ≤ d, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (U : Set (Euc d)), IsBoundedPosOpen U →
    ∀ (p : Euc d) {h : ℝ}, 0 < h → h ≤ 1/4 → Sparse hd U p h →
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1/20 →
      let G := U \ Metric.closedBall p h
      G.Nonempty →
      ∃ (W : Set (Euc d)) (L : (Euc d → ℝ) →ₗ[ℝ] (Euc d → ℝ)),
        IsBoundedPosOpen W ∧ vol W ≤ vol G + C * ε * vol U ^ (1 - 1 / (d:ℝ)) ∧
        ∀ v ∈ testFunctions G, L v ∈ testFunctions W ∧ mass (L v) = mass v ∧
          energy (L v) ≤ energy v - c * ε * weight p v

private theorem nonzero_mass {v : Euc d → ℝ} (hv : v ∈ testFunctions U) (h : v ≠ 0) :
    0 < mass v := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  have hs : HasCompactSupport (fun y => v y ^ 2) :=
    hv.2.1.comp_left (g := fun t : ℝ => t^2) (by norm_num)
  have hc : Continuous (fun y => v y ^ 2) := hv.1.continuous.pow 2
  exact hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs
    (fun _ => sq_nonneg _) (pow_ne_zero 2 hx)

theorem trial_nonempty {n : ℕ} {p : Euc d} {a : ℝ} (hn : 1 ≤ n)
    (ht : TrialSpace U p a n) : U.Nonempty := by
  obtain ⟨V,hV,hr,-⟩ := ht
  have hv : V ≠ ⊥ := by
    intro h; rw [h] at hr; simp at hr; omega
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
  exact ⟨x, (hV hv).2.2 (subset_tsupport v hx)⟩

theorem transport_trial (hd : 2 ≤ d) {W : Set (Euc d)} (hW : IsBoundedPosOpen W)
    {n : ℕ} {p : Euc d} {a b : ℝ} (hn : 1 ≤ n) (ht : TrialSpace U p a n)
    (hab : a ≤ b) (L : (Euc d → ℝ) →ₗ[ℝ] (Euc d → ℝ))
    (hL : ∀ v ∈ testFunctions U, L v ∈ testFunctions W ∧ mass (L v) = mass v ∧
          energy (L v) ≤ energy v - b * weight p v) :
    n ≤ dirichletCount W 1 := by
  obtain ⟨V,hV,hcount,hE⟩ := ht
  let B := L.comp V.subtype
  have hinj : Function.Injective B := by
    refine (injective_iff_map_eq_zero B).mpr fun v hv => ?_
    by_contra hne
    have h0 := nonzero_mass (hV v.property) (fun he => hne (Subtype.ext he))
    rw [← (hL _ (hV v.property)).2.1, show L v.val = 0 from hv] at h0
    simp [mass] at h0
  let m := Module.finrank ℝ V
  have heig : dirichletEig0 W (m-1) ≤ 1 := by
    apply HeatDomain.eigenvalue_le_of_mem _ (fun _ hi => HeatDomain.bound_nonneg hi)
    refine ⟨LinearMap.range B, ?_, ?_, ?_⟩
    · rintro _ ⟨v,rfl⟩
      exact (hL v.val (hV v.property)).1
    · rw [LinearMap.finrank_range_of_inj hinj]
      unfold m
      omega
    · rintro _ ⟨v,rfl⟩
      change energy (L v.val) ≤ 1 * mass (L v.val)
      by_cases hz : v.val = 0
      · simp [hz, energy, mass, gradSq, pd]
      obtain ⟨-,hm,he⟩ := hL _ (hV v.property)
      have hw : 0 ≤ weight p v.val := integral_nonneg fun _ => by positivity
      rw [one_mul,hm]
      linarith only [he, hE _ v.property hz, mul_le_mul_of_nonneg_right hab hw]
  have hd' : 1 ≤ d := by omega
  have hne := nonempty_of_measure_ne_zero hW.2.2.ne'
  have htop : Tendsto (dirichletEig0 W) atTop atTop :=
    eigenvalue_atTop hd' hW.1 hne hW.2.1.measure_lt_top.ne
  obtain ⟨M,hM⟩ := eventually_atTop.1 (htop.eventually (eventually_gt_atTop 1))
  have hfin : {k | dirichletEig0 W k ≤ 1}.Finite :=
    (Set.finite_lt_nat M).subset fun k hk => lt_of_not_ge fun h => not_le_of_gt (hM k h) hk
  have hsub : (Finset.range n : Set ℕ) ⊆ {k | dirichletEig0 W k ≤ 1} := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact (dirichletEig0_mono hd' hW.1 hne (show i ≤ m-1 by unfold m; omega)).trans heig
  rw [dirichletCount, ite_eq_right hne.ne_empty]
  simpa only [Set.ncard_coe_finset,Finset.card_range] using Set.ncard_le_ncard hsub hfin

theorem transport_of_stretch (hstretch : StretchEstimate) :
    ∀ (d : ℕ) (hd : 2 ≤ d),
    ∃ (δ_max C_ev C_cut c_rad C_vol : ℝ),
      0 < δ_max ∧ δ_max < (1 / 2) * unitBallVol d ∧
      0 < C_ev ∧ 0 < C_cut ∧ 0 < c_rad ∧ 0 < C_vol ∧
      ∀ (U : Set (Euc d)), IsBoundedPosOpen U → 2 ≤ dirichletCount U 1 →
        ∀ (p : Euc d) {h : ℝ}, 0 < h → h ≤ 1 / 4 →
          δ_max * h ^ d ≤ vol (U ∩ Metric.ball p h) →
          (∀ q : Euc d, p ⟨0, Nat.le_of_succ_le hd⟩ < q ⟨0, Nat.le_of_succ_le hd⟩ →
            vol (U ∩ Metric.ball q h) ≤ δ_max * h ^ d) →
          ∀ (C_a : ℝ), 0 < C_a →
            (∀ {a : ℝ}, 0 < a → a ≤ 1 →
              ∀ (g1 g2 : Euc d → ℝ),
                IsSmoothGaussTest g1 → IsSmoothGaussTest g2 →
                (∀ x, g1 x * g2 x = 0) →
                0 < gaussMass g1 → 0 < gaussMass g2 →
                (∀ q : Euc d, 0 < q ⟨0, Nat.le_of_succ_le hd⟩ →
                  vol ({x | g1 x > 0 ∨ g2 x > 0} ∩ Metric.ball q a) ≤
                    (1 / 2) * vol (Metric.ball q a)) →
                4 - C_a * Real.sqrt a ≤ gaussRayleigh g1 + gaussRayleigh g2) →
            let θ := C_cut * Real.exp (C_ev * C_a) * h ^ (d + 2)
            θ ≤ 1 / 8 →
            ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 20 → 4 * θ ≤ c_rad * ε →
              ∃ G_tilde : Set (Euc d),
                IsBoundedPosOpen G_tilde ∧
                dirichletCount U 1 - 1 ≤ dirichletCount G_tilde 1 ∧
                vol G_tilde ≤
                  vol (U \ Metric.closedBall p h) + C_vol * ε * (vol U) ^ (1 - 1 / (d : ℝ)) := by
  intro d hd
  obtain ⟨c,C,hc,hC,hmove⟩ := hstretch d hd
  obtain ⟨K,hK,hband⟩ := cut_band d hd
  have hv := unitBallVol_pos (d := d) (by omega)
  refine ⟨unitBallVol d / 4, 2, K, c, C, by positivity, by linarith, by norm_num, hK,
    hc, hC, ?_⟩
  intro U hU hcount p h hh hh' _hdense hhigh A hA h91 θ hθ ε hε hε' hsmall
  have hsp : Sparse hd U p h := by
    intro q hq
    refine (hhigh q hq).trans ?_
    rw [vol, Measure.addHaar_ball_of_pos volume _ hh, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hh.le _)]
    unfold unitBallVol at *
    nlinarith [mul_pos hv (pow_pos hh d)]
  have ht := hband hA h91 hU p hh hh' hsp hθ
  have hn : 1 ≤ dirichletCount U 1 - 1 := by omega
  obtain ⟨W,L,hW,hvol,hL⟩ := hmove U hU p hh hh' hsp hε hε' (trial_nonempty hn ht)
  exact ⟨W,hW,transport_trial hd hW hn ht hsmall L hL,hvol⟩

theorem sobolev_of_stretch (h : StretchEstimate) : TwoPhaseSobolevStandard :=
  { sphere_to_gauss_limit := @sphere_to_gauss_limit
    radial_lift_gauss := @radial_lift_gauss
    conjugate_cutoff_poincare := conjugate_cutoff_poincare
    highest_dense_ball := highest_dense_ball
    spectral_evolution_and_radial_transport := transport_of_stretch h }

end Cutting
end PolyaHighDim
