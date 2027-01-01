-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The cited Lieb–Thirring inequalities in variational form, restricted
to real smooth compactly supported trials, and nonnegative simple finite-rank
operator potentials. The fiber Hilbert space is L²(ℝᵖ). No domain, section,
eigenvalue or paper conclusion occurs in these hypotheses. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Classical
namespace PolyaHighDim

namespace LT
/-- Spectral data of a single positive finite-rank operator. Different cells
may use different orthonormal families. Zero is the empty family. -/
structure Frame (p : ℕ) where
  m : ℕ
  φ : Fin m → Euc p → ℝ
  smooth : ∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (φ j)
  compact : ∀ j, HasCompactSupport (φ j)
  orth : ∀ i j, l2Inner (φ i) (φ j) = if i = j then 1 else 0
  val : Fin m → ℝ
  nonneg : ∀ j, 0 ≤ val j

variable {p k n : ℕ}

def zeroFrame (p : ℕ) : Frame p where
  m := 0
  φ := Fin.elim0
  smooth := fun i => Fin.elim0 i
  compact := fun i => Fin.elim0 i
  orth := fun i => Fin.elim0 i
  val := Fin.elim0
  nonneg := fun i => Fin.elim0 i

def Frame.form (V : Frame p) (u : Euc p → ℝ) : ℝ :=
  ∑ j, V.val j * l2Inner u (V.φ j) ^ 2

def Frame.moment (V : Frame p) (q : ℝ) : ℝ :=
  ∑ j, (V.val j) ^ q

def trial (g : Fin n → Euc p × Euc k → ℝ) : Prop :=
  (∀ i, ContDiff ℝ (∞ : WithTop ℕ∞) (g i)) ∧
  (∀ i, HasCompactSupport (g i)) ∧
  ∀ i j, (∫ y, l2Inner (fun x => g i (x,y)) (fun x => g j (x,y))) =
    if i = j then 1 else 0

def kinetic (f : Euc p × Euc k → ℝ) : ℝ :=
  ∫ x, energy (fun y => f (x,y))

/-- Restriction of the operator-valued Lieb–Thirring bound to orthonormal
trials. The left hand side sums powers of the positive parts of the
expectations of V + Δ. By the variational principle (or scalar Jensen for
the spectral measures), this is bounded by the corresponding trace for
orders at least one. The sets D give a simple potential, zero elsewhere. -/
def FiniteLT (k : ℕ) (γ q L : ℝ) : Prop :=
  ∀ {p n : ℕ}, 1 ≤ p → ∀ (g : Fin n → Euc p × Euc k → ℝ), trial g →
    ∀ (N : ℕ) (V : Fin N → Frame p) (D : Fin N → Set (Euc k)),
    (∀ j, MeasurableSet (D j)) → (∀ j, Bornology.IsBounded (D j)) →
    Pairwise (fun i j => Disjoint (D i) (D j)) →
    (∑ i, (max ((∑ j, ∫ y in D j, (V j).form (fun x => g i (x,y))) -
      kinetic (g i)) 0) ^ γ) ≤ L * ∑ j, volume.real (D j) * (V j).moment q

/-- Peteranderl, arXiv:2612.37724, (1.2) and Theorem 1(ii), γ = 1. -/
def Peteranderl : Prop :=
  ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → FiniteLT k 1 (1 + (k:ℝ)/2) (weylConst 1 k)

/-- Read and Schulz, arXiv:2609.10478, (2.1). -/
def ReadSchulz : Prop :=
  FiniteLT 1 1 (3/2) (4 / (3 * Real.sqrt 3 * Real.pi))

/-- Laptev and Weidl, arXiv:math-ph/9903007, Theorem 2.1 (2.6), the line
case of Theorem 3.1, applied to the potential −V with γ = 3/2. -/
def LaptevWeidl : Prop :=
  FiniteLT 1 (3/2) 2 (weylConst (3/2) 1)

def payoff (q L : ℝ) (g : Fin n → Euc p × Euc k → ℝ) (w : Fin n → ℝ)
    (V : Frame p) (y : Euc k) : ℝ :=
  (∑ i, w i * V.form (fun x => g i (x,y))) - L * V.moment q

theorem continuous_form (V : Frame p) {g : Euc p × Euc k → ℝ} (hg : Continuous g) :
    Continuous (fun y => V.form (fun x => g (x,y))) := by
  unfold Frame.form
  refine continuous_finsetSum _ fun j _ => continuous_const.mul (Continuous.pow ?_ _)
  unfold l2Inner
  apply continuousOn_univ.mp
  refine continuousOn_integral_of_compact_support (V.compact j) ?_ ?_
  · exact ((hg.comp continuous_swap).mul ((V.smooth j).continuous.comp continuous_snd)).continuousOn
  · intro y x _ hx
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

theorem continuous_payoff {g : Fin n → Euc p × Euc k → ℝ} (hg : trial g)
    (q L : ℝ) (w : Fin n → ℝ) (V : Frame p) :
    Continuous (payoff q L g w V) :=
  (continuous_finsetSum _ fun i _ => continuous_const.mul
    (continuous_form V (hg.1 i).continuous)).sub continuous_const

theorem payoff_integral {g : Fin n → Euc p × Euc k → ℝ} (hg : trial g)
    (q L : ℝ) (w : Fin n → ℝ) (V : Frame p) (D : Set (Euc k)) (hb : Bornology.IsBounded D) :
    (∫ y in D, payoff q L g w V y) =
      (∑ i, w i * ∫ y in D, V.form (fun x => g i (x,y))) - L * (volume.real D * V.moment q) := by
  have hi (i : Fin n) : IntegrableOn (fun y => w i * V.form (fun x => g i (x,y))) D volume :=
    ((continuous_const.mul (continuous_form V (hg.1 i).continuous)).continuousOn.integrableOn_compact
      hb.isCompact_closure).mono_set subset_closure
  have hC : IntegrableOn (fun _ => L * V.moment q) D volume :=
    integrableOn_const hb.measure_lt_top.ne
  unfold payoff
  rw [integral_sub (integrable_finsetSum _ (fun i _ => hi i)) hC,
    integral_finsetSum _ (fun i _ => hi i), setIntegral_const, smul_eq_mul]
  simp_rw [integral_const_mul]
  ring

theorem weighted_lt {q L γ : ℝ} (hLT : FiniteLT k γ q L) (hp : 1 ≤ p)
    {g : Fin n → Euc p × Euc k → ℝ} (hg : trial g) (w c : Fin n → ℝ)
    (hw : ∀ i t, w i * t - c i ≤ (max t 0) ^ γ)
    (N : ℕ) (V : Fin N → Frame p) (D : Fin N → Set (Euc k))
    (hm : ∀ j, MeasurableSet (D j)) (hb : ∀ j, Bornology.IsBounded (D j))
    (hd : Pairwise (fun i j => Disjoint (D i) (D j))) :
    (∑ j, ∫ y in D j, payoff q L g w (V j) y) ≤
      ∑ i, (w i * kinetic (g i) + c i) := by
  have h := hLT hp g hg N V D hm hb hd
  have h' := (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    hw i ((∑ j, ∫ y in D j, (V j).form (fun x => g i (x,y))) - kinetic (g i)))).trans h
  simp_rw [fun j => payoff_integral hg q L w (V j) (D j) (hb j)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
  simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib] at h'
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  linarith only [h']

end LT
end PolyaHighDim
