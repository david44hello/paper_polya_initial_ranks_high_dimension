-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.RadialDefs

/-! The radial stretch and transport of compactly supported smooth functions. -/

@[expose] public noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace PolyaHighDim.Radial

variable {d : ℕ} {R ε r s : ℝ}

/-- Nonnegative solution of `s = r + ε * r / (R + r)` for nonnegative `s`. -/
def sourceRadius (R ε s : ℝ) : ℝ :=
  (s - (R + ε) + Real.sqrt ((s - (R + ε)) ^ 2 + 4 * R * s)) / 2

private theorem discr_pos (hR : 0 < R) (he : 0 < ε) (hs : 0 ≤ s) :
    0 < (s - (R + ε)) ^ 2 + 4 * R * s := by
  rcases hs.eq_or_lt with h | h
  · subst s
    simp only [zero_sub, neg_sq, mul_zero, add_zero]
    positivity
  · positivity

private theorem sourceRadius_nonneg (hR : 0 < R) (hs : 0 ≤ s) :
    0 ≤ sourceRadius R ε s := by
  have h : -(s - (R + ε)) ≤ Real.sqrt ((s - (R + ε)) ^ 2 + 4 * R * s) := by
    apply Real.le_sqrt_of_sq_le
    rw [neg_sq]
    exact le_add_of_nonneg_right (by positivity)
  exact div_nonneg (neg_le_iff_add_nonneg'.mp h) (by norm_num)

private theorem tau_mul_sourceRadius (hR : 0 < R) (he : 0 < ε) (hs : 0 ≤ s) :
    tau R ε (sourceRadius R ε s) * sourceRadius R ε s = s := by
  have hr := sourceRadius_nonneg (ε := ε) hR hs
  have hquad : sourceRadius R ε s ^ 2 - (s - (R + ε)) * sourceRadius R ε s = R * s := by
    unfold sourceRadius
    linear_combination (Real.sq_sqrt (discr_pos hR he hs).le) / 4
  unfold tau w
  field_simp
  linarith only [hquad]

private theorem sourceRadius_tau_mul (hR : 0 < R) (he : 0 < ε) (hr : 0 ≤ r) :
    sourceRadius R ε (tau R ε r * r) = r := by
  have hs := mul_nonneg (tau_pos hR he hr).le hr
  let a := sourceRadius R ε (tau R ε r * r)
  have ha : 0 ≤ a := sourceRadius_nonneg hR hs
  have h : tau R ε a * a = tau R ε r * r := tau_mul_sourceRadius hR he hs
  have hid : (tau R ε a * a - tau R ε r * r) * ((R + a) * (R + r)) =
      (a - r) * ((R + a) * (R + r) + ε * R) := by
    unfold tau w
    field_simp
    ring
  rw [h, sub_self, zero_mul] at hid
  exact sub_eq_zero.mp ((mul_eq_zero.mp hid.symm).resolve_right (by positivity))

private theorem w_smoothAt (hR : 0 < R) (hr : 0 ≤ r) :
    ContDiffAt ℝ ∞ (w R) r := by
  have h : ContDiffAt ℝ ∞ (fun t : ℝ => R + t) r := contDiffAt_const.add contDiffAt_id
  exact h.inv (by dsimp; positivity)

private theorem tau_smoothAt (hR : 0 < R) (hr : 0 ≤ r) :
    ContDiffAt ℝ ∞ (tau R ε) r :=
  contDiffAt_const.add (contDiffAt_const.mul (w_smoothAt hR hr))

private theorem sourceRadius_smoothAt (hR : 0 < R) (he : 0 < ε) (hs : 0 ≤ s) :
    ContDiffAt ℝ ∞ (sourceRadius R ε) s := by
  have hb : ContDiffAt ℝ ∞ (fun t : ℝ => t - (R + ε)) s := contDiffAt_id.sub contDiffAt_const
  have hc : ContDiffAt ℝ ∞ (fun t : ℝ => 4 * R * t) s := contDiffAt_const.mul contDiffAt_id
  have hd := ((hb.pow 2).add hc).sqrt (discr_pos hR he hs).ne'
  exact (hb.add hd).div contDiffAt_const (by norm_num)

def invScale (R ε s : ℝ) : ℝ := (tau R ε (sourceRadius R ε s))⁻¹

private theorem invScale_smoothAt (hR : 0 < R) (he : 0 < ε) (hs : 0 ≤ s) :
    ContDiffAt ℝ ∞ (invScale R ε) s := by
  have hr := sourceRadius_nonneg (ε := ε) hR hs
  exact ((tau_smoothAt hR hr).comp s (sourceRadius_smoothAt hR he hs)).inv
    (tau_pos hR he hr).ne'

private theorem radial_continuous (p : Euc d) {f : ℝ → ℝ}
    (hf : ∀ r, 0 ≤ r → ContDiffAt ℝ ∞ f r) :
    Continuous (fun x => p + f ‖x - p‖ • (x - p)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hd : ContinuousAt (fun z => z - p) x := continuousAt_id.sub continuousAt_const
  have hc := (hf _ (norm_nonneg (x - p))).continuousAt.comp
    (f := fun z => ‖z - p‖) (x := x) hd.norm
  exact continuousAt_const.add (hc.smul hd)

private theorem radial_smooth (p : Euc d) {f : ℝ → ℝ}
    (hf : ∀ r, 0 ≤ r → ContDiffAt ℝ ∞ f r) :
    ContDiffOn ℝ ∞ (fun x => p + f ‖x - p‖ • (x - p)) ({p}ᶜ) := by
  intro x hx
  have hd : ContDiffAt ℝ ∞ (fun z => z - p) x := contDiffAt_id.sub contDiffAt_const
  have hn := hd.norm ℝ (sub_ne_zero.mpr (show x ≠ p from hx))
  have hc := (hf _ (norm_nonneg (x - p))).comp (f := fun z => ‖z - p‖) x hn
  exact (contDiffAt_const.add (hc.smul hd)).contDiffWithinAt

/-- The inverse rescales by the reciprocal of the stretch at the source radius.
This formula also works at the center. -/
def stretch (p : Euc d) {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) : Euc d ≃ₜ Euc d where
  toFun := phi p R ε
  invFun y := p + invScale R ε ‖y - p‖ • (y - p)
  left_inv x := by
    have ht := tau_pos hR he (norm_nonneg (x - p))
    simp only [phi, add_sub_cancel_left]
    rw [norm_smul, Real.norm_of_nonneg ht.le, invScale,
      sourceRadius_tau_mul hR he (norm_nonneg _), inv_smul_smul₀ ht.ne', add_comm, sub_add_cancel]
  right_inv y := by
    have hs := norm_nonneg (y - p)
    have ht := tau_pos hR he (sourceRadius_nonneg (ε := ε) hR hs)
    have hn : invScale R ε ‖y - p‖ * ‖y - p‖ = sourceRadius R ε ‖y - p‖ := by
      unfold invScale
      rw [inv_mul_eq_iff_eq_mul₀ ht.ne', tau_mul_sourceRadius hR he hs]
    have hi : 0 ≤ invScale R ε ‖y - p‖ := (inv_pos.mpr ht).le
    rw [phi, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hi, hn,
      invScale, smul_inv_smul₀ ht.ne', add_comm, sub_add_cancel]
  continuous_toFun := by
    exact radial_continuous p (f := tau R ε) (fun _ => tau_smoothAt hR)
  continuous_invFun := by
    exact radial_continuous p (f := invScale R ε) (fun _ => invScale_smoothAt hR he)

theorem stretch_apply (p : Euc d) {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) (x : Euc d) :
    stretch p hR he x = phi p R ε x := rfl

theorem inv_smooth (p : Euc d) {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) :
    ContDiffOn ℝ ∞ (stretch p hR he).symm ({p}ᶜ) :=
  radial_smooth p (f := invScale R ε) (fun _ => invScale_smoothAt hR he)

theorem phi_smooth (p : Euc d) {R ε : ℝ} (hR : 0 < R) (he : 0 < ε) :
    ContDiffOn ℝ ∞ (phi p R ε) ({p}ᶜ) := by
  rw [← funext (stretch_apply p hR he)]
  exact radial_smooth p (f := tau R ε) (fun _ => tau_smoothAt hR)

/-- Transport with the square-root Jacobian correction at the source point. -/
def move (p : Euc d) {R ε : ℝ} (hR : 0 < R) (he : 0 < ε)
    (v : Euc d → ℝ) (y : Euc d) : ℝ :=
  let x := (stretch p hR he).symm y
  v x / Real.sqrt (J d R ε ‖x - p‖)

private theorem sqrt_J_smoothAt (d : ℕ) (hR : 0 < R) (he : 0 < ε) (hr : 0 ≤ r) :
    ContDiffAt ℝ ∞ (fun t => Real.sqrt (J d R ε t)) r := by
  have hl : ContDiffAt ℝ ∞ (lam R ε) r :=
    contDiffAt_const.add (contDiffAt_const.mul ((w_smoothAt hR hr).pow 2))
  have hj : ContDiffAt ℝ ∞ (J d R ε) r :=
    hl.mul ((tau_smoothAt hR hr).pow (d - 1))
  exact hj.sqrt (J_pos d hR he hr).ne'

theorem move_test (p : Euc d) {R ε : ℝ} (hR : 0 < R) (he : 0 < ε)
    {G : Set (Euc d)} {v : Euc d → ℝ} (hv : v ∈ testFunctions G) (hp : p ∉ G) :
    move p hR he v ∈ testFunctions (phi p R ε '' G) := by
  let e := stretch p hR he
  obtain ⟨hvs, hvc, hvg⟩ := hv
  have hsup : tsupport (move p hR he v) ⊆ e '' tsupport v := by
    rw [e.image_eq_preimage_symm, ← tsupport_comp_eq_preimage]
    unfold move
    simp only [div_eq_mul_inv]
    exact tsupport_mul_subset_left (f := v ∘ e.symm)
  have hc : IsCompact (tsupport v) := hvc
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,
    (hc.image e.continuous).of_isClosed_subset (isClosed_tsupport _) hsup,
    hsup.trans (image_mono hvg)⟩
  intro y
  by_cases hy : y ∈ tsupport (move p hR he v)
  · obtain ⟨x, hx, rfl⟩ := hsup hy
    have hxp : x ≠ p := by
      rintro rfl
      exact hp (hvg hx)
    have hep : e p = p := by simp [e, stretch_apply, phi]
    have hyp : e x ≠ p := fun h => hxp (e.injective (h.trans hep.symm))
    have hi : ContDiffAt ℝ ∞ e.symm (e x) :=
      (inv_smooth p hR he).contDiffAt (isOpen_compl_singleton.mem_nhds hyp)
    have hn := (hi.sub (contDiffAt_const (c := p))).norm ℝ
      (sub_ne_zero.mpr (show e.symm (e x) ≠ p by simpa using hxp))
    have hr := norm_nonneg (e.symm (e x) - p)
    have hj := (sqrt_J_smoothAt d hR he hr).comp (f := fun z => ‖e.symm z - p‖) (e x) hn
    exact (hvs.contDiffAt.comp (e x) hi).div hj (Real.sqrt_pos.mpr (J_pos d hR he hr)).ne'
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hy)

end PolyaHighDim.Radial
