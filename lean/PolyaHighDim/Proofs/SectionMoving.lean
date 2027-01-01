-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Moving Yang inequality (§7.1)

The outer sum runs over any finite set containing all levels below the cutoff.
Both commutator moments are sums over the entire spectrum. The eigenvalues need
not be ordered or positive.
-/

@[expose] public noncomputable section

open Filter Set Topology

namespace PolyaHighDim

variable {ι : Type*}

private lemma movingYang_term {x y z w : ℝ} (hw : 0 ≤ w) :
    (max (z - x) 0) ^ 2 * ((y - x) * w) ≤
      max (z - x) 0 * ((y - x) ^ 2 * w) +
        max (z - x) 0 * max (z - y) 0 * (y - x) * w := by
  rcases le_total z x with hx | hx
  · simp [max_eq_right (sub_nonpos.mpr hx)]
  rw [max_eq_left (sub_nonneg.mpr hx)]
  rcases le_total y z with hy | hy
  · rw [max_eq_left (sub_nonneg.mpr hy)]
    exact le_of_eq (by ring)
  rw [max_eq_right (sub_nonpos.mpr hy)]
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hx)
    (sub_nonneg.mpr hy)) (sub_nonneg.mpr (hx.trans hy))) hw]

/-- Yang pairing with separate bounds on each row's first and second moments.
The correction supported on the finite square is antisymmetric. -/
theorem movingYang_pairing (F : Finset ι) (lam w₁ w₂ r : ι → ℝ) (w : ι → ι → ℝ) (z : ℝ)
    (hcut : ∀ i ∉ F, z ≤ lam i) (hr : ∀ i, r i = max (z - lam i) 0)
    (hw : ∀ i j, 0 ≤ w i j) (hsymm : ∀ i j, w i j = w j i)
    (hfirst : ∀ i ∈ F, ∃ u, HasSum (fun j => (lam j - lam i) * w i j) u ∧ w₁ i ≤ u)
    (hsecond : ∀ i ∈ F, ∃ v, HasSum (fun j => (lam j - lam i) ^ 2 * w i j) v ∧ v ≤ w₂ i) :
    ∑ i ∈ F, r i ^ 2 * w₁ i ≤ ∑ i ∈ F, r i * w₂ i := by
  let c := fun i j => r i * r j * (lam j - lam i) * w i j
  have cancel : ∑ i ∈ F, ∑ j ∈ F, c i j = 0 := by
    have flip : ∑ i ∈ F, ∑ j ∈ F, c i j = -(∑ i ∈ F, ∑ j ∈ F, c i j) := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [c]
      rw [hsymm j i]
      ring
    linarith
  calc
    _ ≤ ∑ i ∈ F, (r i * w₂ i + ∑ j ∈ F, c i j) := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨u, hu, hu'⟩ := hfirst i hi
      obtain ⟨v, hv, hv'⟩ := hsecond i hi
      have hc : HasSum (c i) (∑ j ∈ F, c i j) := by
        apply hasSum_sum_of_ne_finset_zero
        intro j hj
        simp [c, hr j, max_eq_right (sub_nonpos.mpr (hcut j hj))]
      have hri : 0 ≤ r i := by rw [hr]; exact le_max_right _ _
      refine (mul_le_mul_of_nonneg_left hu' (sq_nonneg (r i))).trans
        (le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left hv' hri) _))
      refine hasSum_le (fun j => ?_) (hu.mul_left (r i ^ 2)) ((hv.mul_left (r i)).add hc)
      dsimp only [c]
      rw [hr i, hr j]
      exact movingYang_term (hw i j)
    _ = _ := by rw [Finset.sum_add_distrib, cancel, add_zero]

/-- The moving commutator inequality of Lemma 7.2 at a single energy. -/
theorem movingYang (F : Finset ι) (lam m r : ι → ℝ) (w : ι → ι → ℝ) (p s z : ℝ)
    (hcut : ∀ i ∉ F, z ≤ lam i) (hr : ∀ i, r i = max (z - lam i) 0)
    (hw : ∀ i j, 0 ≤ w i j) (hsymm : ∀ i j, w i j = w j i)
    (hfirst : ∀ i ∈ F, HasSum (fun j => (lam j - lam i) * w i j) (p - m i / 2))
    (hsecond : ∀ i ∈ F, ∃ v, HasSum (fun j => (lam j - lam i) ^ 2 * w i j) v ∧
      v ≤ 4 * (lam i + s * m i)) :
    (p + 4) * (∑ i ∈ F, r i ^ 2) ≤ 4 * z * (∑ i ∈ F, r i) +
      4 * s * (∑ i ∈ F, m i * r i) + 1 / 2 * (∑ i ∈ F, m i * r i ^ 2) := by
  have hp := movingYang_pairing F lam (fun i => p - m i / 2)
    (fun i => 4 * (lam i + s * m i)) r w z hcut hr hw hsymm
    (fun i hi => ⟨_, hfirst i hi, le_rfl⟩) hsecond
  have hlin : ∑ i ∈ F, r i * (4 * (lam i + s * m i)) =
      4 * z * (∑ i ∈ F, r i) + 4 * s * (∑ i ∈ F, m i * r i) -
        4 * (∑ i ∈ F, r i ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hr i]
    rcases le_total (lam i) z with h | h
    · rw [max_eq_left (sub_nonneg.mpr h)]
      ring
    · simp [max_eq_right (sub_nonpos.mpr h)]
  have hquad : ∑ i ∈ F, r i ^ 2 * (p - m i / 2) =
      p * (∑ i ∈ F, r i ^ 2) - 1 / 2 * (∑ i ∈ F, m i * r i ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hlin, hquad] at hp
  linarith only [hp]

/-- The motion cancels the term involving the shift `s = a (z - T)`.
The slope used here is the one given by the maximizing density at `z`. -/
theorem movingYang_slope (F : Finset ι) (m r : ι → ℝ) (p a T z : ℝ)
    (hy : (p + 4) * (∑ i ∈ F, r i ^ 2) ≤ 4 * z * (∑ i ∈ F, r i) +
      4 * (a * (z - T)) * (∑ i ∈ F, m i * r i) + 1 / 2 * (∑ i ∈ F, m i * r i ^ 2)) :
    2 * a * T * (∑ i ∈ F, m i * r i) - 1 / 4 * (∑ i ∈ F, m i * r i ^ 2) ≤
      z * (2 * ∑ i ∈ F, r i * (1 + a * m i)) - (2 + p / 2) * (∑ i ∈ F, r i ^ 2) := by
  have heq : ∑ i ∈ F, r i * (1 + a * m i) =
      (∑ i ∈ F, r i) + a * (∑ i ∈ F, m i * r i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [heq]
  linarith only [hy]

/-- Loss from the exceptional levels `r i > 4 a`, bounded by the shifted sum. -/
theorem movingYang_tail (F : Finset ι) (m r : ι → ℝ) {a T : ℝ}
    (ha : 0 ≤ a) (hT : 1 ≤ T) (hm : ∀ i ∈ F, m i ∈ Icc (0 : ℝ) 1)
    (hr : ∀ i ∈ F, 0 ≤ r i) :
    -(∑ i ∈ F, max (r i - 2 * a) 0 ^ 2) ≤
      -(1 / 4) * (∑ i ∈ F with 4 * a < r i, r i ^ 2) ∧
    -(1 / 4) * (∑ i ∈ F with 4 * a < r i, r i ^ 2) ≤
      2 * a * T * (∑ i ∈ F, m i * r i) - 1 / 4 * (∑ i ∈ F, m i * r i ^ 2) := by
  rw [Finset.sum_filter]
  constructor
  · rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    split_ifs with h
    · have hle : r i / 2 ≤ max (r i - 2 * a) 0 :=
        le_trans (by linarith) (le_max_left _ _)
      linarith only [pow_le_pow_left₀ (div_nonneg (hr i hi) zero_le_two) hle 2]
    · simp
  · simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hmr := mul_nonneg (hm i hi).1 (hr i hi)
    have hat := mul_le_mul_of_nonneg_left hT ha
    split_ifs with h
    · have hq := mul_le_mul_of_nonneg_right (hm i hi).2 (sq_nonneg (r i))
      linarith only [hq, mul_nonneg (ha.trans (by simpa using hat)) hmr]
    · have hle : r i ≤ 8 * (a * T) := by linarith
      linarith only [mul_le_mul_of_nonneg_right hle hmr]

/-- The moving differential inequality directly from the two row moments. -/
theorem movingYang_deriv (F : Finset ι) (lam m r : ι → ℝ) (w : ι → ι → ℝ)
    (p a T z : ℝ) (ha : 0 ≤ a) (hT : 1 ≤ T) (hm : ∀ i ∈ F, m i ∈ Icc (0 : ℝ) 1)
    (hcut : ∀ i ∉ F, z ≤ lam i) (hr : ∀ i, r i = max (z - lam i) 0)
    (hw : ∀ i j, 0 ≤ w i j) (hsymm : ∀ i j, w i j = w j i)
    (hfirst : ∀ i ∈ F, HasSum (fun j => (lam j - lam i) * w i j) (p - m i / 2))
    (hsecond : ∀ i ∈ F, ∃ v, HasSum (fun j => (lam j - lam i) ^ 2 * w i j) v ∧
      v ≤ 4 * (lam i + a * (z - T) * m i)) :
    -(∑ i ∈ F, max (r i - 2 * a) 0 ^ 2) ≤
      z * (2 * ∑ i ∈ F, r i * (1 + a * m i)) - (2 + p / 2) * (∑ i ∈ F, r i ^ 2) := by
  have hy := movingYang F lam m r w p (a * (z - T)) z hcut hr hw hsymm hfirst hsecond
  have ht := movingYang_tail F m r ha hT hm (fun i _ => by rw [hr]; exact le_max_right _ _)
  exact ht.1.trans (ht.2.trans (movingYang_slope F m r p a T z hy))

/-! ### Comparison using right slopes -/

/-- A maximizing trial density supplies an affine lower support on the right. -/
theorem movingRiesz_slope_of_support {R : ℝ → ℝ} {x U D : ℝ} (hx : x < U)
    (hs : ∀ y ∈ Ioc x U, R x + (y - x) * D ≤ R y) :
    ∀ c < D, ∃ᶠ y in 𝓝[>] x, c < slope R x y := by
  intro c hc
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)]
    with y hxy hy
  change x < y at hxy
  rw [slope_def_field]
  apply hc.trans_le
  rw [le_div_iff₀ (sub_pos.mpr hxy)]
  linarith only [hs y ⟨hxy, le_of_lt hy⟩]

/-- The same right-slope hypothesis follows from a lower bound on a right derivative. -/
theorem movingRiesz_slope_of_deriv {R : ℝ → ℝ} {x D v : ℝ}
    (hd : HasDerivWithinAt R v (Ici x) x) (hv : D ≤ v) :
    ∀ c < D, ∃ᶠ y in 𝓝[>] x, c < slope R x y := by
  intro c hc
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (show x ∉ Ioi x from lt_irrefl x)).mp
    hd.Ioi_of_Ici
  exact (ht.eventually (lt_mem_nhds (hc.trans_le hv))).frequently

private lemma movingRiesz_neg_slope {R d : ℝ → ℝ} {x D d' : ℝ}
    (hd : HasDerivAt d d' x) (hdx : 0 < d x) (hle : R x / d x * d' ≤ D)
    (hs : ∀ c < D, ∃ᶠ y in 𝓝[>] x, c < slope R x y) :
    ∀ r > (0 : ℝ), ∃ᶠ y in 𝓝[>] x, slope (fun t => -(R t / d t)) x y < r := by
  intro r hr
  obtain ⟨c, hc, hc'⟩ := exists_between
    (show R x / d x * d' - r * d x < D from
      (sub_lt_self _ (mul_pos hr hdx)).trans_le hle)
  have ht : Tendsto (fun y => R x / d x * slope d x y - r * d y) (𝓝[>] x)
      (𝓝 (R x / d x * d' - r * d x)) :=
    (tendsto_const_nhds.mul (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2).sub
      (tendsto_const_nhds.mul (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  have hev : ∀ᶠ y in 𝓝[>] x, x < y ∧ 0 < d y ∧ R x / d x * slope d x y - r * d y < c :=
    (show ∀ᶠ y in 𝓝[>] x, x < y from self_mem_nhdsWithin).and
      (((hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (lt_mem_nhds hdx)).and (ht.eventually (gt_mem_nhds hc)))
  refine ((hs c hc').and_eventually hev).mono fun y ⟨hy, hxy, hdy, hcy⟩ => ?_
  have h := hcy.trans hy
  have hyx := sub_pos.mpr hxy
  rw [slope_def_field, slope_def_field] at h
  rw [slope_def_field]
  field_simp at h ⊢
  linarith only [h]

/-- One-sided comparison for the Riesz quotient. Only arbitrarily close
right secants are needed, so eigenvalue crossings cause no difficulty. -/
theorem movingRiesz_quotient_mono {R : ℝ → ℝ} {L U s q : ℝ}
    (hL : 0 < L + s) (hc : ContinuousOn R (Icc L U))
    (hs : ∀ x ∈ Ico L U, ∃ D : ℝ, q * R x ≤ (x + s) * D ∧
      ∀ c < D, ∃ᶠ y in 𝓝[>] x, c < slope R x y) :
    MonotoneOn (fun x => R x / (x + s) ^ q) (Icc L U) := by
  let d := fun x : ℝ => (x + s) ^ q
  have hd : ∀ x ∈ Icc L U, HasDerivAt d (q * (x + s) ^ (q - 1)) x := by
    intro x hx
    have hx' : 0 < x + s := hL.trans_le (by gcongr; exact hx.1)
    simpa [d] using ((hasDerivAt_id' x).add_const s).rpow_const
      (p := q) (Or.inl hx'.ne')
  have hpos : ∀ x ∈ Icc L U, 0 < d x := fun x hx =>
    Real.rpow_pos_of_pos (hL.trans_le (by gcongr; exact hx.1)) q
  have hcont : ContinuousOn (fun x => -(R x / d x)) (Icc L U) :=
    (hc.div (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hpos x hx).ne')).neg
  intro u hu v hv huv
  have hsub : Icc u v ⊆ Icc L U := Icc_subset_Icc hu.1 hv.2
  have hcomp := image_le_of_liminf_slope_right_le_deriv_boundary (hcont.mono hsub)
    (B := fun _ => -(R u / d u)) (B' := fun _ => 0) le_rfl continuousOn_const
    (fun x _ => (hasDerivAt_const x _).hasDerivWithinAt)
  suffices h : -(R v / d v) ≤ -(R u / d u) from neg_le_neg_iff.mp h
  apply hcomp _ (show v ∈ Icc u v from ⟨huv, le_rfl⟩)
  intro x hx
  have hx' : x ∈ Ico L U := ⟨hu.1.trans hx.1, hx.2.trans_le hv.2⟩
  have hx'' := Ico_subset_Icc_self hx'
  obtain ⟨D, hD, hslope⟩ := hs x hx'
  refine movingRiesz_neg_slope (hd x hx'') (hpos x hx'') ?_ hslope
  have hxs : 0 < x + s := hL.trans_le (by gcongr; exact hx'.1)
  have hp := Real.rpow_pos_of_pos hxs q
  dsimp only [d]
  rw [Real.rpow_sub_one hxs.ne']
  calc
    _ = q * R x / (x + s) := by field_simp
    _ ≤ D := (div_le_iff₀ hxs).mpr (by rwa [mul_comm D])

/-! ### Freezing the operator -/

/-- Order-two Riesz sum over a finite set of levels. -/
def movingRieszSum (F : Finset ι) (lam : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ F, max (x - lam i) 0 ^ 2

/-- Freeze the shift `s`. The quotient for the translated operator has
exponent `b - 1/2` and energy `x + s`. -/
theorem movingYang_fixed_mono (F : Finset ι) (lam m : ι → ℝ) (w : ι → ι → ℝ)
    (p s L U : ℝ) (hs : 0 ≤ s) (hL : 0 < L + s) (hm : ∀ i ∈ F, m i ≤ 1)
    (hcut : ∀ i ∉ F, U ≤ lam i)
    (hw : ∀ i j, 0 ≤ w i j) (hsymm : ∀ i j, w i j = w j i)
    (hfirst : ∀ i ∈ F, HasSum (fun j => (lam j - lam i) * w i j) (p - m i / 2))
    (hsecond : ∀ i ∈ F, ∃ v, HasSum (fun j => (lam j - lam i) ^ 2 * w i j) v ∧
      v ≤ 4 * (lam i + s * m i)) :
    MonotoneOn (fun x => movingRieszSum F lam x / (x + s) ^ (2 + p / 2 - 1 / 2))
      (Icc L U) := by
  apply movingRiesz_quotient_mono hL
  · unfold movingRieszSum
    fun_prop
  intro x hx
  let r := fun i => max (x - lam i) 0
  refine ⟨2 * ∑ i ∈ F, r i, ?_, movingRiesz_slope_of_support hx.2 ?_⟩
  · have h := movingYang F lam m r w p s x (fun i hi => hx.2.le.trans (hcut i hi))
      (fun i => rfl) hw hsymm hfirst hsecond
    have hlin : ∑ i ∈ F, m i * r i ≤ ∑ i ∈ F, r i := Finset.sum_le_sum fun i hi =>
      mul_le_of_le_one_left (le_max_right _ _) (hm i hi)
    have hquad : ∑ i ∈ F, m i * r i ^ 2 ≤ ∑ i ∈ F, r i ^ 2 :=
      Finset.sum_le_sum fun i hi => mul_le_of_le_one_left (sq_nonneg _) (hm i hi)
    have hnn : 0 ≤ ∑ i ∈ F, r i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    change (2 + p / 2 - 1 / 2) * (∑ i ∈ F, r i ^ 2) ≤ _
    linarith only [h, hquad, hnn, mul_le_mul_of_nonneg_left hlin hs]
  · intro y hy
    simp only [movingRieszSum, r, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases le_total x (lam i) with h | h
    · simp [max_eq_right (sub_nonpos.mpr h)]
    rw [max_eq_left (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr (h.trans hy.1.le))]
    linarith only [sq_nonneg (y - x)]

/-- The frozen comparison at the two energies `z - 2a` and `z`. -/
theorem movingYang_shift (F : Finset ι) (lam m r : ι → ℝ) (w : ι → ι → ℝ)
    (p a s z : ℝ) (ha : 0 ≤ a) (hs : 0 ≤ s) (hz : 2 * a < z + s)
    (hm : ∀ i ∈ F, m i ≤ 1) (hcut : ∀ i ∉ F, z ≤ lam i)
    (hr : ∀ i, r i = max (z - lam i) 0)
    (hw : ∀ i j, 0 ≤ w i j) (hsymm : ∀ i j, w i j = w j i)
    (hfirst : ∀ i ∈ F, HasSum (fun j => (lam j - lam i) * w i j) (p - m i / 2))
    (hsecond : ∀ i ∈ F, ∃ v, HasSum (fun j => (lam j - lam i) ^ 2 * w i j) v ∧
      v ≤ 4 * (lam i + s * m i)) :
    ∑ i ∈ F, max (r i - 2 * a) 0 ^ 2 ≤
      (1 - 2 * a / (z + s)) ^ (2 + p / 2 - 1 / 2) * (∑ i ∈ F, r i ^ 2) := by
  have hL : 0 < z - 2 * a + s := by linarith
  have hU : 0 < z + s := by linarith
  have hle : z - 2 * a ≤ z := by linarith
  have hmono := movingYang_fixed_mono F lam m w p s (z - 2 * a) z hs hL hm hcut
    hw hsymm hfirst hsecond
  have h := hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  have heq : ∑ i ∈ F, max (r i - 2 * a) 0 ^ 2 = movingRieszSum F lam (z - 2 * a) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hr]
    rcases le_total (lam i) z with h' | h'
    · rw [max_eq_left (sub_nonneg.mpr h'), sub_right_comm z (lam i)]
    · rw [max_eq_right (sub_nonpos.mpr h'), max_eq_right (by linarith : 0 - 2 * a ≤ 0),
        max_eq_right (sub_nonpos.mpr (hle.trans h'))]
  rw [heq, show (∑ i ∈ F, r i ^ 2) = movingRieszSum F lam z from
    Finset.sum_congr rfl fun i _ => by rw [hr]]
  rw [show 1 - 2 * a / (z + s) = (z - 2 * a + s) / (z + s) by field_simp; ring,
    Real.div_rpow hL.le hU.le, div_mul_eq_mul_div, mul_comm _ (movingRieszSum F lam z),
    ← div_mul_eq_mul_div]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hL _)).mp h

/-! ### Integrating the moving inequality -/

/-- Given the shifted loss `S` and a right-slope bound `D`, absorb a relative
loss `ε` by changing the power of the energy. -/
theorem movingRiesz_corrected_mono {R S D : ℝ → ℝ} {T U b ε : ℝ}
    (hT : 0 < T) (hc : ContinuousOn R (Icc T U))
    (hshift : ∀ z ∈ Ico T U, S z ≤ ε * R z)
    (hdiff : ∀ z ∈ Ico T U, -S z ≤ z * D z - b * R z)
    (hslope : ∀ z ∈ Ico T U, ∀ c < D z, ∃ᶠ y in 𝓝[>] z, c < slope R z y) :
    MonotoneOn (fun z => R z / z ^ (b - ε)) (Icc T U) := by
  have hs : ∀ z ∈ Ico T U, ∃ v : ℝ, (b - ε) * R z ≤ (z + 0) * v ∧
      ∀ c < v, ∃ᶠ y in 𝓝[>] z, c < slope R z y := by
    intro z hz
    exact ⟨D z, by linarith only [hdiff z hz, hshift z hz], hslope z hz⟩
  simpa only [add_zero] using movingRiesz_quotient_mono (by simpa using hT : 0 < T + 0) hc hs

/-- Moving comparison from the two commutator moments along the path.
Only the scalar estimate on the frozen power factor remains dimension dependent.
The right-slope input can come from `movingRiesz_slope_of_support` or
`movingRiesz_slope_of_deriv`. -/
theorem movingYang_corrected_mono (F : ℝ → Finset ι) (lam m : ℝ → ι → ℝ)
    (w : ℝ → ι → ι → ℝ) (R : ℝ → ℝ) (p a T U ε : ℝ)
    (ha : 0 ≤ a) (hT : 1 ≤ T) (hsmall : 2 * a < T)
    (hc : ContinuousOn R (Icc T U))
    (hR : ∀ z ∈ Ico T U, R z = movingRieszSum (F z) (lam z) z)
    (hm : ∀ z ∈ Ico T U, ∀ i ∈ F z, m z i ∈ Icc (0 : ℝ) 1)
    (hcut : ∀ z ∈ Ico T U, ∀ i ∉ F z, z ≤ lam z i)
    (hw : ∀ z ∈ Ico T U, ∀ i j, 0 ≤ w z i j)
    (hsymm : ∀ z ∈ Ico T U, ∀ i j, w z i j = w z j i)
    (hfirst : ∀ z ∈ Ico T U, ∀ i ∈ F z,
      HasSum (fun j => (lam z j - lam z i) * w z i j) (p - m z i / 2))
    (hsecond : ∀ z ∈ Ico T U, ∀ i ∈ F z,
      ∃ v, HasSum (fun j => (lam z j - lam z i) ^ 2 * w z i j) v ∧
        v ≤ 4 * (lam z i + a * (z - T) * m z i))
    (hslope : ∀ z ∈ Ico T U,
      ∀ c < 2 * ∑ i ∈ F z, max (z - lam z i) 0 * (1 + a * m z i),
        ∃ᶠ y in 𝓝[>] z, c < slope R z y)
    (hfactor : ∀ z ∈ Ico T U,
      (1 - 2 * a / (z + a * (z - T))) ^ (2 + p / 2 - 1 / 2) ≤ ε) :
    MonotoneOn (fun z => R z / z ^ (2 + p / 2 - ε)) (Icc T U) := by
  let r := fun z i => max (z - lam z i) 0
  let S := fun z => ∑ i ∈ F z, max (r z i - 2 * a) 0 ^ 2
  let D := fun z => 2 * ∑ i ∈ F z, r z i * (1 + a * m z i)
  refine movingRiesz_corrected_mono (S := S) (D := D) (zero_lt_one.trans_le hT)
    hc ?_ ?_ hslope
  · intro z hz
    have hs := mul_nonneg ha (sub_nonneg.mpr hz.1)
    have hz' : 2 * a < z + a * (z - T) := hsmall.trans_le (hz.1.trans (le_add_of_nonneg_right hs))
    rw [hR z hz]
    refine (movingYang_shift (F z) (lam z) (m z) (r z) (w z) p a _ z ha hs hz'
      (fun i hi => (hm z hz i hi).2) (hcut z hz) (fun _ => rfl)
      (hw z hz) (hsymm z hz) (hfirst z hz) (hsecond z hz)).trans ?_
    exact mul_le_mul_of_nonneg_right (hfactor z hz) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · intro z hz
    rw [hR z hz]
    exact movingYang_deriv (F z) (lam z) (m z) (r z) (w z) p a T z ha hT (hm z hz)
      (hcut z hz) (fun _ => rfl) (hw z hz) (hsymm z hz) (hfirst z hz) (hsecond z hz)

/-- Return to the original exponent on a short interval. The coefficient
`1 - ε` is uniform for `T ≤ z ≤ 2T`. -/
theorem movingRiesz_lower_bound {R : ℝ → ℝ} {T U z b ε : ℝ}
    (hT : 0 < T) (hR : 0 ≤ R T) (he : 0 ≤ ε)
    (hmono : MonotoneOn (fun x => R x / x ^ (b - ε)) (Icc T U))
    (hz : z ∈ Icc T U) (hzT : z ≤ 2 * T) :
    (1 - ε) * (R T / T ^ b) ≤ R z / z ^ b := by
  have hzp := hT.trans_le hz.1
  have hlog : Real.log (z / T) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hzp hT)
    linarith only [h, (div_le_iff₀ hT).mpr hzT]
  rw [Real.log_div hzp.ne' hT.ne'] at hlog
  have hpow : 1 - ε ≤ (T / z) ^ ε := by
    rw [Real.rpow_def_of_pos (div_pos hT hzp), Real.log_div hT.ne' hzp.ne']
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_right hlog he])
      (Real.add_one_le_exp _)
  have h := hmono (show T ∈ Icc T U from ⟨le_rfl, hz.1.trans hz.2⟩) hz hz.1
  change R T / T ^ (b - ε) ≤ R z / z ^ (b - ε) at h
  calc
    _ ≤ (T / z) ^ ε * (R T / T ^ b) :=
      mul_le_mul_of_nonneg_right hpow (div_nonneg hR (Real.rpow_nonneg hT.le _))
    _ = R T / T ^ (b - ε) / z ^ ε := by
      rw [Real.div_rpow hT.le hzp.le, Real.rpow_sub hT, div_div_eq_mul_div]
      ring
    _ ≤ R z / z ^ (b - ε) / z ^ ε := div_le_div_of_nonneg_right h (Real.rpow_nonneg hzp.le _)
    _ = _ := by rw [Real.rpow_sub hzp, div_div_eq_mul_div]; field_simp

/-- Uniform scalar estimate for the parameters of §7.1, with `d = p + 4`.
The logarithmic condition comes from `log d = o(d^(1/4))`. -/
theorem movingYang_factor_eventually :
    ∀ᶠ d : ℝ in atTop,
      let a := d ^ (-(3 / 4 : ℝ))
      let h := d ^ (-(1 / 4 : ℝ))
      ∀ T ∈ Icc 1 (1 + 1 / d), 2 * a < T ∧ ∀ z ∈ Icc T (T + h),
        z ≤ 2 * T ∧
        (1 - 2 * a / (z + a * (z - T))) ^ (d / 2 - 1 / 2) ≤ d ^ (-(3 : ℝ)) := by
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 4 : ℝ))).def
    (by norm_num : 0 < (1 / 24 : ℝ))
  have ha := (tendsto_rpow_neg_atTop (by norm_num : 0 < (3 / 4 : ℝ))).eventually
    (gt_mem_nhds (by norm_num : 0 < (1 / 2 : ℝ)))
  have hh := (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 4 : ℝ))).eventually
    (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  filter_upwards [eventually_ge_atTop (2 : ℝ), hlog, ha, hh] with d hd hlog ha hh
  let a := d ^ (-(3 / 4 : ℝ))
  let h := d ^ (-(1 / 4 : ℝ))
  change a < 1 / 2 at ha
  change h < 1 at hh
  have hd' : 0 < d := by linarith
  have ha' : 0 < a := Real.rpow_pos_of_pos hd' _
  have hpow : d ^ (1 / 4 : ℝ) = a * d := by
    dsimp only [a]
    rw [← Real.rpow_add_one hd'.ne']
    norm_num
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (show 1 ≤ d by linarith)),
    abs_of_pos (mul_pos ha' hd'), hpow] at hlog
  intro _ _ T hT
  have hsmall : 2 * a < T := by linarith only [ha, hT.1]
  refine ⟨hsmall, fun z hz => ?_⟩
  change z ∈ Icc T (T + h) at hz
  refine ⟨by linarith only [hz.2, hh, hT.1], ?_⟩
  let u := z + a * (z - T)
  have hu : 2 * a < u := hsmall.trans_le (hz.1.trans
    (le_add_of_nonneg_right (mul_nonneg ha'.le (sub_nonneg.mpr hz.1))))
  have hu' : 0 < u := by linarith only [hu, ha']
  have hu4 : u ≤ 4 := by
    have hd1 : 1 / d ≤ 1 := (div_le_iff₀ hd').mpr (by linarith)
    have hs : a * (z - T) ≤ a * 1 := mul_le_mul_of_nonneg_left (by linarith [hz.2]) ha'.le
    dsimp only [u]
    linarith only [hs, hz.2, ha, hh, hT.2, hd1]
  have hb : 0 ≤ d / 2 - 1 / 2 := by linarith
  have hbase := sub_pos.mpr ((div_lt_one hu').mpr hu)
  have hdecay : 3 * Real.log d ≤ 2 * a / u * (d / 2 - 1 / 2) := by
    have hfrac : a / 2 ≤ 2 * a / u := (le_div_iff₀ hu').mpr (by
      linarith only [mul_le_mul_of_nonneg_left hu4 ha'.le])
    linarith only [hlog, mul_le_mul_of_nonneg_left hd ha'.le,
      mul_le_mul_of_nonneg_right hfrac hb]
  rw [Real.rpow_def_of_pos hbase, Real.rpow_def_of_pos hd', Real.exp_le_exp]
  linarith only [hdecay, mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hbase) hb]

end PolyaHighDim
