-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.PhaseLimits
public import PolyaHighDim.Proofs.PhaseScale
public import PolyaHighDim.Proofs.PhaseDecay

/-! Section 9.2. Pass to the limit in the two weighted quotients.
Only positive denominator limits enter this step. When either phase
has zero initial mass, the product estimate is immediate. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE HeatDomain
open scoped ContDiff Gradient InnerProductSpace
namespace PolyaHighDim
namespace Cutting
variable {d : ℕ} {U : Set (Euc d)}

def Sparse (hd : 2 ≤ d) (U : Set (Euc d)) (p : Euc d) (h : ℝ) : Prop :=
  ∀ y : Euc d, p ⟨0, by omega⟩ < y ⟨0, by omega⟩ →
    vol (U ∩ Metric.ball y h) ≤ (1 / 2) * vol (Metric.ball y h)

def Almost (d : ℕ) (hd : 2 ≤ d) (C : ℝ) : Prop :=
  ∀ {a : ℝ}, 0 < a → a ≤ 1 →
    ∀ (g1 g2 : Euc d → ℝ),
      IsSmoothGaussTest g1 → IsSmoothGaussTest g2 →
      (∀ x, g1 x * g2 x = 0) →
      0 < gaussMass g1 → 0 < gaussMass g2 →
      (∀ q : Euc d, 0 < q ⟨0, by omega⟩ →
        vol ({x | g1 x > 0 ∨ g2 x > 0} ∩ Metric.ball q a) ≤
          (1 / 2) * vol (Metric.ball q a)) →
      4 - C * Real.sqrt a ≤ gaussRayleigh g1 + gaussRayleigh g2

variable {H : RegularData U} {p : Euc d} {h s C : ℝ}
local notation "H₁" => W1p volume H.opens 2
local notation "H₀" => W1p0 volume H.opens 2

def Approx (H : RegularData U) : Prop :=
  ∀ v w : W1p0 volume H.opens 2,
    (∀ᵐ x ∂volume.restrict U,
      0 ≤ W1p.value (v : W1p volume H.opens 2) x ∧
      0 ≤ W1p.value (w : W1p volume H.opens 2) x ∧
      W1p.value (v : W1p volume H.opens 2) x * W1p.value (w : W1p volume H.opens 2) x = 0) →
    ∃ (V W : ℕ → W1p0 volume H.opens 2) (f g : ℕ → Euc d → ℝ),
      Tendsto V atTop (𝓝 v) ∧ Tendsto W atTop (𝓝 w) ∧ ∀ n,
      IsSmoothGaussTest (f n) ∧ IsSmoothGaussTest (g n) ∧
      tsupport (f n) ⊆ U ∧ tsupport (g n) ⊆ U ∧ (∀ x, f n x * g n x = 0) ∧
      (W1p.value (V n : W1p volume H.opens 2) =ᵐ[volume.restrict U] f n) ∧
      (W1p.value (W n : W1p volume H.opens 2) =ᵐ[volume.restrict U] g n)

theorem scaled_limit (hd : 2 ≤ d) (h91 : Almost d hd C)
    (hh : 0 < h) (hs : h^2 ≤ s) (hsp : Sparse hd U p h)
    (happ : Approx H) (v w : H₀)
    (hvw : ∀ᵐ x ∂volume.restrict U, 0 ≤ W1p.value (v : H₁) x ∧
      0 ≤ W1p.value (w : H₁) x ∧ W1p.value (v : H₁) x * W1p.value (w : H₁) x = 0)
    (hv : 0 < wm H p s v) (hw : 0 < wm H p s w) :
    4 - C * Real.sqrt (h / Real.sqrt (2 * s)) ≤
      (2 * s) * (we H p s v / wm H p s v + we H p s w / wm H p s w) := by
  obtain ⟨V,W,f,g,hV,hW,ht⟩ := happ v w hvw
  have mv := ((cont_wm H p s).tendsto v).comp hV
  have mw := ((cont_wm H p s).tendsto w).comp hW
  have ev := ((cont_we H p s).tendsto v).comp hV
  have ew := ((cont_we H p s).tendsto w).comp hW
  apply ge_of_tendsto (((ev.div mv hv.ne').add (ew.div mw hw.ne')).const_mul (2*s))
  filter_upwards [mv.eventually (lt_mem_nhds hv), mw.eventually (lt_mem_nhds hw)] with n h1 h2
  obtain ⟨hf,hg,hfu,hgu,hfg,hfv,hgw⟩ := ht n
  simp only [Pi.div_apply, Function.comp_apply,
    wm_eq H p s _ hfv, wm_eq H p s _ hgw, we_eq H p s _ hf hfv, we_eq H p s _ hg hgw] at *
  exact phase_scale hd h91 p U hh hs hsp _ _ hf hg hfu hgu hfg h1 h2

def phase (U : Set (Euc d)) (p : Euc d) (u : ℝ → Euc d → ℝ) (s : ℝ) :=
  ∫ x in U, heatKernel s (x - p) * (max (u s x) 0)^2

theorem phase_nonneg (p : Euc d) (u : ℝ → Euc d → ℝ) (hs : 0 < s) :
    0 ≤ phase U p u s :=
  integral_nonneg fun _ => mul_nonneg (heatKernel_pos hs _).le (sq_nonneg _)

theorem phase_deriv {u : ℝ → Euc d → ℝ}
    (hplus : GaussianPhaseEnergy H u s p) :
    ∃ v : H₀, (W1p.value (v : H₁) =ᵐ[volume.restrict U] fun x => max (u s x) 0) ∧
      wm H p s v = phase U p u s ∧
      HasDerivAt (phase U p u) (2 * we H p s v) s :=
  let ⟨v,hv,hder⟩ := hplus
  ⟨v,hv,wm_eq H p s v hv,hder⟩

theorem product_bound (hd : 2 ≤ d) (hC : 0 < C) (h91 : Almost d hd C)
    (hh : 0 < h) (hh4 : h ≤ 1/4) (hsp : Sparse hd U p h)
    (happ : Approx H) (u : ℝ → Euc d → ℝ)
    (hphase : ∀ s, 0 < s → GaussianPhaseEnergy H u s p ∧
      GaussianPhaseEnergy H (fun t x => -u t x) s p) :
    let P := phase U p u
    let N := phase U p (fun t x => -u t x)
    P (h^2) * N (h^2) ≤ Real.exp (4*C) * h^8 * (P 1 * N 1) := by
  intro P N
  let m := deriv P
  let n := deriv N
  have dh (s : ℝ) (hs : 0 < s) :
      (HasDerivAt P (m s) s ∧ HasDerivAt N (n s) s) ∧ (0 ≤ m s ∧ 0 ≤ n s) := by
    obtain ⟨hp,hn⟩ := hphase s hs
    obtain ⟨v,_,_,hv⟩ := phase_deriv hp
    obtain ⟨w,_,_,hw⟩ := phase_deriv hn
    have hnn (v : H₀) : 0 ≤ 2 * we H p s v :=
      mul_nonneg zero_le_two (integral_nonneg fun x =>
        mul_nonneg (heatKernel_pos hs _).le (sq_nonneg _))
    exact ⟨⟨hv.differentiableAt.hasDerivAt,hw.differentiableAt.hasDerivAt⟩,
      (hnn v).trans_eq hv.deriv.symm, (hnn w).trans_eq hw.deriv.symm⟩
  refine phase_decay P N m n h C hh hh4 hC
    (fun s hs => (dh s hs.1).1.1) (fun s hs => (dh s hs.1).1.2)
    (fun s hs => (dh s hs.1).2.1) (fun s hs => (dh s hs.1).2.2)
    (fun _ hs => phase_nonneg _ _ hs.1) (fun _ hs => phase_nonneg _ _ hs.1) ?_
  intro s hs hP hN
  obtain ⟨hp,hn⟩ := hphase s ((sq_pos_of_pos hh).trans_le hs.1)
  obtain ⟨v,hv,hv',dv⟩ := phase_deriv hp
  obtain ⟨w,hw,hw',dw⟩ := phase_deriv hn
  have hvw : ∀ᵐ x ∂volume.restrict U, 0 ≤ W1p.value (v : H₁) x ∧
      0 ≤ W1p.value (w : H₁) x ∧ W1p.value (v : H₁) x * W1p.value (w : H₁) x = 0 := by
    filter_upwards [hv,hw] with x hx hy
    rw [hx,hy]
    refine ⟨le_max_right _ _,le_max_right _ _,?_⟩
    rcases le_total (u s x) 0 with h0|h0
    · rw [max_eq_right h0, zero_mul]
    · rw [max_eq_right (neg_nonpos.mpr h0), mul_zero]
  have a := scaled_limit hd h91 hh hs.1 hsp happ v w hvw
    (by rw [hv']; exact hP) (by rw [hw']; exact hN)
  rw [hv', hw'] at a
  unfold m n P N
  rw [dv.deriv,dw.deriv]
  exact a.trans_eq (by ring)

end Cutting
end PolyaHighDim
