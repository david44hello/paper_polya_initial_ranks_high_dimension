-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PolyaHighDim.Defs.Core
public import PolyaHighDim.Proofs.CubeDefs
public import PolyaHighDim.Proofs.CoreSpectral
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Order.Interval.Finset.Fin

/-! Suppression of low Dirichlet modes in a projected family of test functions. -/

@[expose] public noncomputable section

open MeasureTheory

namespace PolyaHighDim.Cubes

-- The finite-dimensional diagonalization from LTDiagonal, keeping the coordinates
-- as linear maps on the entire subspace of test functions.
variable {p : ℕ} {U : Set (Euc p)}

private lemma memL2 (u : testFunctions U) : MemLp u.val 2 (volume : Measure (Euc p)) :=
  u.property.1.continuous.memLp_of_hasCompactSupport u.property.2.1

private def toL2 (U : Set (Euc p)) : testFunctions U →ₗ[ℝ] Lp ℝ 2 (volume : Measure (Euc p)) where
  toFun u := (memL2 u).toLp u.val
  map_add' u v := by rw [← MemLp.toLp_add (memL2 u) (memL2 v)]; rfl
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul c (memL2 u)]
    rfl

private lemma toL2_injective (U : Set (Euc p)) : Function.Injective (toL2 U) := by
  intro u v h
  apply Subtype.ext
  apply (u.property.1.continuous.ae_eq_iff_eq volume v.property.1.continuous).mp
  exact (MemLp.toLp_eq_toLp_iff (memL2 u) (memL2 v)).mp h

private lemma inner_toL2 (u v : testFunctions U) :
    inner ℝ (toL2 U u) (toL2 U v) = l2Inner u.val v.val := by
  rw [L2.inner_def, l2Inner]
  refine integral_congr_ae ?_
  filter_upwards [(memL2 u).coeFn_toLp, (memL2 v).coeFn_toLp] with x hu hv
  change inner ℝ ((memL2 u).toLp u.val x) ((memL2 v).toLp v.val x) = _
  rw [hu, hv, RCLike.inner_apply']
  rfl

private lemma mass_eq_inner (u : testFunctions U) :
    mass u.val = inner ℝ (toL2 U u) (toL2 U u) := by
  simp only [inner_toL2, l2Inner, mass, sq]

private def derivMap (U : Set (Euc p)) (i : Fin p) : testFunctions U →ₗ[ℝ] testFunctions U where
  toFun u := ⟨pd i u.val, (u.property.1.fderiv_right (by simp)).clm_apply contDiff_const,
    u.property.2.1.fderiv_apply ℝ (EuclideanSpace.single i 1),
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans u.property.2.2⟩
  map_add' u v := by
    apply Subtype.ext
    funext x
    change pd i (u.val + v.val) x = pd i u.val x + pd i v.val x
    unfold pd
    rw [fderiv_add (u.property.1.differentiable (by simp) x)
      (v.property.1.differentiable (by simp) x)]
    rfl
  map_smul' c u := by
    apply Subtype.ext
    funext x
    change pd i (c • u.val) x = c • pd i u.val x
    unfold pd
    rw [fderiv_const_smul (u.property.1.differentiable (by simp) x)]
    rfl

private lemma energy_eq_sum (u : testFunctions U) :
    energy u.val = ∑ i, inner ℝ (toL2 U (derivMap U i u)) (toL2 U (derivMap U i u)) := by
  unfold energy gradSq
  have hint (i : Fin p) : Integrable fun x => (pd i u.val x) ^ 2 :=
    (memL2 (derivMap U i u)).integrable_sq
  rw [integral_finsetSum _ fun i _ => hint i]
  exact Finset.sum_congr rfl fun i _ => mass_eq_inner (derivMap U i u)

-- Using the negative operator puts the lowest energies first, since the
-- spectral theorem enumerates eigenvalues in decreasing order.
private lemma diagonalize {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (D : Fin p → E →ₗ[ℝ] F) :
    ∃ (m : ℕ) (b : OrthonormalBasis (Fin m) ℝ E) (e : Fin m → ℝ), Monotone e ∧
      ∀ x, (∑ i, inner ℝ (D i x) (D i x)) = ∑ j, e j * (inner ℝ x (b j)) ^ 2 := by
  let := FiniteDimensional.completeSpace ℝ E
  let C i := (D i).toContinuousLinearMap
  let A : E →ₗ[ℝ] E := -∑ i, (ContinuousLinearMap.adjoint (C i)).toLinearMap.comp (D i)
  have pair (x y : E) : inner ℝ (A x) y = -∑ i, inner ℝ (D i x) (D i y) := by
    simp only [A, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, inner_neg_left, sum_inner, ContinuousLinearMap.adjoint_inner_left]
    rfl
  have hA : A.IsSymmetric := by
    intro x y
    rw [pair, real_inner_comm (A y), pair]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => real_inner_comm _ _)
  let b := hA.eigenvectorBasis rfl
  refine ⟨_, b, fun j => -hA.eigenvalues rfl j,
    fun _ _ h => neg_le_neg (hA.eigenvalues_antitone rfl h), ?_⟩
  intro x
  rw [← neg_neg (∑ i, inner ℝ (D i x) (D i x)), ← pair, ← b.sum_inner_mul_inner,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hA x (b j), show A (b j) = hA.eigenvalues rfl j • b j from hA.apply_eigenvectorBasis rfl j,
    real_inner_smul_right, real_inner_comm x (b j)]
  ring

-- Coordinates above i vanish on the span of the first i.val + 1 vectors.
private lemma initial_span {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ E) {e : Fin m → ℝ} (he : Monotone e)
    (i : Fin m) :
    ∃ W : Submodule ℝ E, Module.finrank ℝ W = i.val + 1 ∧
      ∀ x ∈ W, (∑ j, e j * (inner ℝ x (b j)) ^ 2) ≤ e i * ∑ j, (inner ℝ x (b j)) ^ 2 := by
  refine ⟨Submodule.span ℝ (b.toBasis '' Set.Iic i), ?_, ?_⟩
  · rw [Set.image_eq_range]
    have hLI : LinearIndependent ℝ (fun j : Set.Iic i => b.toBasis j) :=
      b.toBasis.linearIndependent.linearIndepOn _
    rw [finrank_span_eq_card hLI]
    simp
  · intro x hx
    have hs := b.toBasis.mem_span_image.mp hx
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hji : j ≤ i
    · exact mul_le_mul_of_nonneg_right (he hji) (sq_nonneg _)
    · have hz : b.toBasis.repr x j = 0 := by
        by_contra h
        exact hji (hs (Finsupp.mem_support_iff.mpr h))
      rw [b.coe_toBasis_repr_apply, b.repr_apply_apply, real_inner_comm x] at hz
      simp [hz]

private lemma variational_le {k : ℕ} {a : ℝ} {V : Submodule ℝ (Euc p → ℝ)}
    (hV : V ≤ testFunctions U) (hdim : Module.finrank ℝ V = k + 1)
    (hbound : ∀ u ∈ V, energy u ≤ a * mass u) : dirichletEig0 U k ≤ a := by
  unfold dirichletEig0
  refine csInf_le ?_ ⟨V, hV, hdim, hbound⟩
  refine ⟨0, ?_⟩
  rintro c ⟨W, hW, hdimW, hc⟩
  have hne : W ≠ ⊥ := by
    rintro rfl
    simp at hdimW
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hpos : 0 < mass u := by
    let v : testFunctions U := ⟨u, hW hu⟩
    change 0 < mass v.val
    rw [mass_eq_inner, real_inner_self_pos]
    intro h
    exact hu0 (congrArg Subtype.val (toL2_injective U (h.trans (map_zero (toL2 U)).symm)))
  have hnn : 0 ≤ energy u := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact nonneg_of_mul_nonneg_left (hnn.trans (hc u hu)) hpos

private lemma diagonalize_subspace (V : Submodule ℝ (Euc p → ℝ)) [FiniteDimensional ℝ V]
    (hV : V ≤ testFunctions U) :
    ∃ (m : ℕ) (c : Fin m → V →ₗ[ℝ] ℝ) (e : Fin m → ℝ),
      (∀ x : V, mass x.val = ∑ j, (c j x) ^ 2) ∧
      (∀ x : V, energy x.val = ∑ j, e j * (c j x) ^ 2) ∧
      (∀ j, dirichletEig0 U j.val ≤ e j) := by
  -- Pull back the L² inner product, retaining the actual smooth representatives in V.
  let ι := Submodule.inclusion hV
  let T := (toL2 U).comp ι
  let : NormedAddCommGroup V := NormedAddCommGroup.induced _ _ T
    ((toL2_injective U).comp (Submodule.inclusion_injective hV))
  let : InnerProductSpace ℝ V := InnerProductSpace.induced T
  let D (i : Fin p) := (toL2 U).comp ((derivMap U i).comp ι)
  obtain ⟨m, b, e, he, hdiag⟩ := diagonalize D
  have hm (x : V) : mass x.val = ∑ j, (inner ℝ x (b j)) ^ 2 :=
    (mass_eq_inner (ι x)).trans ((real_inner_self_eq_norm_sq x).trans (b.sum_sq_inner_left x).symm)
  have hen (x : V) : energy x.val = ∑ j, e j * (inner ℝ x (b j)) ^ 2 :=
    (energy_eq_sum (ι x)).trans (hdiag x)
  refine ⟨m, fun j => (innerₗ V).flip (b j), e, hm, hen, ?_⟩
  intro i
  obtain ⟨W, hdim, hbound⟩ := initial_span b he i
  refine variational_le (V := W.map V.subtype) ?_ ?_ ?_
  · rintro _ ⟨x, _, rfl⟩
    exact hV x.property
  · exact (Submodule.finrank_map_subtype_eq V W).trans hdim
  · rintro _ ⟨x, hx, rfl⟩
    change energy x.val ≤ e i * mass x.val
    rw [hen, hm]
    exact hbound x hx

/-- Killing the first `dirichletCount G E` coordinates of the projected family
leaves only modes of energy at least `E` per unit mass. -/
theorem cube_constraint (hBLY : BerezinLiYau)
    {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {p : ℕ} (hp : 1 ≤ p) {G : Set (Euc p)} (hG : IsBoundedPosOpen G) (E : ℝ)
    (F : V →ₗ[ℝ] (Euc p → ℝ)) (ht : ∀ v, F v ∈ testFunctions G) :
    ∃ L : V →ₗ[ℝ] (Fin (dirichletCount G E) → ℝ),
      ∀ v, L v = 0 → E * mass (F v) ≤ energy (F v) := by
  have hF : LinearMap.range F ≤ testFunctions G := by
    rintro _ ⟨v, rfl⟩
    exact ht v
  obtain ⟨m, c, e, hm, hen, he⟩ := diagonalize_subspace (LinearMap.range F) hF
  -- Pad with zero functionals if the count exceeds the dimension of the range.
  let low (i : Fin (dirichletCount G E)) : V →ₗ[ℝ] ℝ :=
    if h : i.val < m then (c ⟨i.val, h⟩).comp F.rangeRestrict else 0
  refine ⟨LinearMap.pi low, ?_⟩
  intro v hv
  change E * mass (F.rangeRestrict v).val ≤ energy (F.rangeRestrict v).val
  rw [hm, hen, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j.val < dirichletCount G E
  · have hz : low ⟨j.val, hj⟩ v = 0 := congrFun hv ⟨j.val, hj⟩
    have hzero : c j (F.rangeRestrict v) = 0 := by
      simpa only [low, dite_eq_left j.isLt, LinearMap.comp_apply] using hz
    simp [hzero]
  · have hcount : dirichletCount G E < j.val + 1 := Nat.lt_succ_of_le (not_lt.mp hj)
    have hlt : E < dirichletEig0 G j.val :=
      (dirichletCount_lt_iff_lt_eig hBLY hp hG.isFiniteVolOpen (Nat.succ_pos j.val)).mp hcount
    exact mul_le_mul_of_nonneg_right (hlt.le.trans (he j)) (sq_nonneg _)

end PolyaHighDim.Cubes
