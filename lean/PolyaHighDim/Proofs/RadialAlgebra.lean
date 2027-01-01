-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.RadialDefs

/-! Separate the normal and tangential components after transport.
The mixed term is kept for the radial integration by parts. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff Gradient InnerProductSpace
namespace PolyaHighDim.Radial
variable {d : ℕ} {p x : Euc d} {R ε r : ℝ}

theorem norm_split (hx : x ≠ p) (g : Euc d) :
    ‖tangent p x g‖^2 + inner ℝ (unit p x) g ^ 2 = ‖g‖^2 := by
  rw [tangent, norm_sub_sq_real, real_inner_smul_right, real_inner_comm g,
    norm_smul, unit_norm hx, Real.norm_eq_abs, mul_one, sq_abs]
  ring

theorem tangent_bound (hx : x ≠ p) (g : Euc d) : ‖tangent p x g‖^2 ≤ ‖g‖^2 := by
  linarith only [norm_split hx g, sq_nonneg (inner ℝ (unit p x) g)]

theorem derivative_split (hx : x ≠ p) (g f : Euc d) {a b c t : ℝ}
    (h : ∀ z, inner ℝ g z = a * inner ℝ (unit p x) z +
      b * (t * inner ℝ f z + (c-t) * inner ℝ (unit p x) z * inner ℝ f (unit p x))) :
    inner ℝ (unit p x) g - a = b * c * inner ℝ (unit p x) f ∧
      tangent p x g = (b * t) • tangent p x f := by
  have h1 := h (unit p x)
  rw [real_inner_self_eq_norm_sq, unit_norm hx, real_inner_comm (unit p x) g, real_inner_comm (unit p x) f] at h1
  have hn : inner ℝ (unit p x) g - a = b * c * inner ℝ (unit p x) f := by
    linarith
  refine ⟨hn, ?_⟩
  apply ext_inner_right ℝ
  intro z
  rw [tangent, tangent, inner_sub_left, h z, real_inner_smul_left, real_inner_smul_left,
    inner_sub_left, real_inner_smul_left, real_inner_comm (unit p x) f,
    show inner ℝ (unit p x) g = _ from (sub_eq_iff_eq_add.mp hn)]
  ring

private theorem stretch_cost {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/20) :
    17/10 * u ≤ 1 - 1 / (1+u)^2 := by
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  have h0 := mul_le_mul_of_nonneg_left hu' hu
  have h1 := mul_le_mul_of_nonneg_left hu' (sq_nonneg u)
  nlinarith only [hu,h0,h1,sq_nonneg u]

theorem stretch_pair (hR : 1 ≤ R) (he : 0 < ε) (he' : ε ≤ 1/20) (hr : 0 ≤ r) :
    (17/10:ℝ) * (ε * R * w R r^2) ≤ 1 - 1 / lam R ε r^2 ∧
    (17/10:ℝ) * (ε * w R r) ≤ 1 - 1 / tau R ε r^2 ∧ R*w R r^2 ≤ w R r := by
  have hR0 := zero_lt_one.trans_le hR
  have hw := w_pos hR0 hr
  have hw1 : w R r ≤ 1 := inv_le_one_of_one_le₀ (by linarith : 1 ≤ R+r)
  have hwR : R * w R r ≤ 1 := (mul_inv_le_one_of_le₀ (by linarith : R ≤ R+r) (by positivity))
  have h2 : R * w R r ^ 2 ≤ w R r := by linarith [mul_le_mul_of_nonneg_right hwR hw.le]
  have h3 : ε * w R r ≤ 1/20 := (mul_le_of_le_one_right he.le hw1).trans he'
  exact ⟨stretch_cost (by positivity) (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left h2 he.le).trans h3),
    stretch_cost (by positivity) h3, h2⟩

def loss (p : Euc d) (R : ℝ) (x g : Euc d) :=
  (8/5 : ℝ) * (w R ‖x-p‖ * ‖tangent p x g‖^2) +
    1/10 * (R * w R ‖x-p‖ ^ 2 * ‖g‖^2)

private theorem scaled_energy {L T J₀ a c b ell₀ : ℝ}
    (hL : 0 < L) (hT : 0 < T)
    (hL' : (17/10:ℝ)*a ≤ 1 - 1/L^2)
    (hT' : (17/10:ℝ)*b ≤ 1 - 1/T^2) (ha : 0 ≤ a) (hab : a ≤ b)
    (hJ : 0 < J₀)
    {A B A' B' : ℝ} (hA : A - (ε/2 * ell₀ * c) = Real.sqrt J₀ * L * A')
    (hB : B = Real.sqrt J₀ * T * B') :
    J₀ * (B'^2+A'^2) ≤ B^2 + A^2 - (8/5*(b*B^2) + 1/10*(a*(B^2+A^2))) -
      ε*(ell₀/L^2*c*A) + ε^2/4 * (ell₀^2/L^2) * c^2 := by
  have hr := congrArg (fun x : ℝ => x^2) hA
  have ht := congrArg (fun x : ℝ => x^2) hB
  simp only [mul_pow, Real.sq_sqrt hJ.le] at hr ht
  have he : J₀ * (B'^2 + A'^2) = (1/T^2) * B^2 + (1/L^2) * (A - ε/2*ell₀*c)^2 := by
    rw [hr,ht]; field_simp
  rw [he, show 1/L^2 * (A - ε/2*ell₀*c)^2 =
    1/L^2*A^2 - ε*(ell₀/L^2*c*A) + ε^2/4 * (ell₀^2/L^2) * c^2 by ring]
  linarith only [mul_le_mul_of_nonneg_right hL' (sq_nonneg A),
    mul_le_mul_of_nonneg_right hT' (sq_nonneg B),
    mul_le_mul_of_nonneg_right hab (sq_nonneg B), mul_nonneg ha (sq_nonneg A)]

theorem energy_algebra (hR : 1 ≤ R) (he : 0 < ε) (he' : ε ≤ 1/20)
    (hx : x ≠ p) (g f : Euc d) (c : ℝ)
    (h : ∀ z, inner ℝ g z = (ε/2 * ell d R ε ‖x-p‖ * c) * inner ℝ (unit p x) z +
      Real.sqrt (J d R ε ‖x-p‖) *
        (tau R ε ‖x-p‖ * inner ℝ f z + (lam R ε ‖x-p‖ - tau R ε ‖x-p‖) *
          inner ℝ (unit p x) z * inner ℝ f (unit p x))) :
    J d R ε ‖x-p‖ * ‖f‖^2 ≤ ‖g‖^2 - ε * loss p R x g -
      ε * (drip d R ε ‖x-p‖ * c * inner ℝ (unit p x) g) +
      ε^2/4 * (ell d R ε ‖x-p‖ ^ 2 / lam R ε ‖x-p‖ ^ 2) * c^2 := by
  obtain ⟨ha,hb⟩ := derivative_split hx g f h
  have ht := congrArg norm hb
  have hR' := zero_lt_one.trans_le hR
  have hτ := tau_pos hR' he (norm_nonneg (x-p))
  have hlam := lam_pos hR' he (norm_nonneg (x-p))
  have hJ := J_pos d hR' he (norm_nonneg (x-p))
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at ht
  obtain ⟨hl,htau,hcomp⟩ := stretch_pair hR he he' (norm_nonneg (x-p))
  have hh := scaled_energy hlam hτ hl htau (by positivity) (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcomp he.le) hJ ha ht
  rw [norm_split hx f, norm_split hx g] at hh
  unfold loss drip
  exact hh.trans_eq (by ring)

end PolyaHighDim.Radial
