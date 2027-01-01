-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.CutTrials
public import PolyaHighDim.Proofs.CutStrict
public import PolyaHighDim.Proofs.CutForm
public import PolyaHighDim.Proofs.WeakEvolution

/-! Section 11. Cut a subspace of codimension at most one and transfer
the strict shifted form bound to smooth tests. The choice of θ is uniform
in U and in the center. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE HeatDomain
open scoped ContDiff Gradient InnerProductSpace
namespace PolyaHighDim
namespace Cutting
variable {d : ℕ} {U : Set (Euc d)}

open HeatDomain.LowModes

theorem cut_band (d : ℕ) (hd : 2 ≤ d) :
    ∃ K : ℝ, 0 < K ∧ ∀ {C : ℝ}, 0 < C → Almost d hd C →
      ∀ {U : Set (Euc d)}, IsBoundedPosOpen U → ∀ (p : Euc d) {h : ℝ},
        0 < h → h ≤ 1/4 → Sparse hd U p h →
        let θ := K * Real.exp (2*C) * h^(d+2)
        θ ≤ 1/8 → TrialSpace (U \ Metric.closedBall p h) p (4*θ) (dirichletCount U 1 - 1) := by
  obtain ⟨K,hK,hsmall⟩ := small_on_band d hd
  obtain ⟨A,hA,hprofile⟩ := cut_profile d hd
  have hpos : 0 < cutCost A K d := by
    have hv := unitBallVol_pos (show 1 ≤ d by omega)
    unfold cutCost
    positivity
  refine ⟨cutCost A K d,hpos,?_⟩
  intro C hC h91 U hU p h hh hh' hsp θ hθ'
  have hθ : 0 < θ := by unfold θ; positivity
  obtain ⟨F,S,hF,hweak⟩ := weak_evolution hd hU
  obtain ⟨V,hV,hcod,hlocal⟩ := hsmall hC h91 hF p hh hh' hsp
  obtain ⟨χ,hχ,hdis,hc,hgrad,hout⟩ := hprofile p h hh
  obtain ⟨D,hD,hform⟩ := cut_form hF.regular χ hχ
  let H := hF.regular
  let _ : FiniteDimensional ℝ (modeSpan F.basis S) := hF.finite
  let _ : FiniteDimensional ℝ V := Submodule.finiteDimensional_of_le hV
  choose L hval hlin hres using fun x : V => hweak x.val (hV x.property)
  have hL (x : V) : W1p0.valueL (L x) = x.val := by rw [W1p0.valueL_apply]; exact hval x
  let P : V →ₗ[ℝ] W1p0 volume H.opens 2 :=
    { toFun := L
      map_add' := fun x y => W1p0.valueL_injective (by rw [map_add, hL, hL, hL]; rfl)
      map_smul' := fun r x => W1p0.valueL_injective (by rw [map_smul, hL, hL]; rfl) }
  refine trial_space H hcod p h θ χ hχ hdis D hD P ?_
  intro x hx
  have hv : x.val ≠ 0 := fun he => hx (Subtype.ext he)
  have herr :
      (∫ z in U, ((1 - χ z^2) + ‖∇ χ z‖^2) * (x.val z)^2) ≤
        θ * scaleSq F S p x.val := by
    have hm : 0 ≤ K * Real.exp (2*C) * scaleSq F S p x.val :=
      mul_nonneg (by positivity) (scaleSq_nonneg _ _ _ _)
    refine (cut_error p hh hh' hA hm x.val χ hc hgrad hout ?_).trans_eq ?_
    · filter_upwards [hlocal _ x.property] with z hz
      intro hdist
      exact (hz hdist).trans_eq (by ring)
    · unfold θ cutCost
      ring
  have hmul := hD (L x)
  have hQ := hform (L x) _ (hlin x)
  rw [hval x] at hmul hQ
  change shiftedQ H p θ (D (L x)) < 0
  unfold shiftedQ
  rw [hQ]
  exact strict_cut H _ _ _ p χ hχ hc hθ hθ' hv hmul (hres x) herr

end Cutting
end PolyaHighDim
