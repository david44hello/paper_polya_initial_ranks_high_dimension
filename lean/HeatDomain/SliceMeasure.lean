-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HeatDomain.FiniteVolume
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Compactness.Compact

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped Matrix Topology

namespace HeatDomain

variable {d k : ℕ} {U : Set (Space d × Space k)}

/-- The coordinate slice at parameter `y`. -/
abbrev coordSlice (U : Set (Space d × Space k))
    (y : Space k) : Set (Space d) :=
  {x | (x, y) ∈ U}

/-- Parameters with nonempty coordinate slices. -/
abbrev sliceParams (U : Set (Space d × Space k)) :
    Set (Space k) :=
  {y | (coordSlice U y).Nonempty}

/-- A compactly supported test function remains admissible
on every sufficiently nearby slice. -/
theorem eventually_mem_testFunctions_coordSlice
    (hU : IsOpen U)
    {y : Space k} {u : Space d → ℝ}
    (hu : u ∈ testFunctions (coordSlice U y)) :
    ∀ᶠ z in 𝓝 y, u ∈ testFunctions (coordSlice U z) := by
  rcases hu with ⟨hs, hc, ht⟩
  have hsub : tsupport u ×ˢ ({y} : Set (Space k)) ⊆ U := by
    rintro ⟨x, z⟩ ⟨hx, hz⟩
    change z = y at hz
    subst z
    exact ht hx
  obtain ⟨A, B, _, hB, hA, hy, hAB⟩ :=
    generalized_tube_lemma hc.isCompact isCompact_singleton hU hsub
  have hyB : y ∈ B := hy (by simp)
  filter_upwards [hB.mem_nhds hyB] with z hz
  refine ⟨hs, hc, ?_⟩
  intro x hx
  change (x, z) ∈ U
  exact hAB ⟨hA hx, hz⟩

/-- A finite-dimensional test space remains admissible
on every sufficiently nearby slice. -/
theorem eventually_le_testFunctions_coordSlice
    (hU : IsOpen U)
    {y : Space k}
    {V : Submodule ℝ (Space d → ℝ)}
    [FiniteDimensional ℝ V]
    (hV : V ≤ testFunctions (coordSlice U y)) :
    ∀ᶠ z in 𝓝 y, V ≤ testFunctions (coordSlice U z) := by
  let e := Module.finBasis ℝ V
  have he :
      ∀ i : Fin (Module.finrank ℝ V),
        ∀ᶠ z in 𝓝 y,
          (e i : Space d → ℝ) ∈
            testFunctions (coordSlice U z) :=
    fun i =>
      eventually_mem_testFunctions_coordSlice hU
        (hV (e i).property)
  filter_upwards [Filter.eventually_all.mpr he] with z hz
  let T := testFunctions (coordSlice U z)
  have htop : (⊤ : Submodule ℝ V) ≤ T.comap V.subtype := by
    rw [← e.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hz i
  intro u hu
  exact htop
    (show (⟨u, hu⟩ : V) ∈ (⊤ : Submodule ℝ V) by simp)

/-- Existence of an admissible strict upper bound is open
in the slice parameter. -/
theorem isOpen_coordSlice_upperBounds
    (hU : IsOpen U) (n : ℕ) (b : ℝ) :
    IsOpen {y | ∃ m ∈ dirichletUpperBounds (coordSlice U y) n,
      m < b} := by
  apply isOpen_iff_mem_nhds.2
  rintro y ⟨m, ⟨V, hV, hdim, hE⟩, hmb⟩
  have hpos : 0 < Module.finrank ℝ V := by
    rw [hdim]
    exact Nat.succ_pos n
  let : FiniteDimensional ℝ V :=
    Module.finite_of_finrank_pos hpos
  change ∀ᶠ z in 𝓝 y,
    ∃ a ∈ dirichletUpperBounds (coordSlice U z) n, a < b
  filter_upwards
    [eventually_le_testFunctions_coordSlice hU hV] with z hz
  exact ⟨m, ⟨V, hz, hdim, hE⟩, hmb⟩

/-- The projection of the open domain onto parameter space is open. -/
theorem isOpen_sliceParams (hU : IsOpen U) :
    IsOpen (sliceParams U) := by
  apply isOpen_iff_forall_mem_open.2
  rintro y ⟨x, hx⟩
  obtain ⟨A, B, _, hB, hxA, hyB, hAB⟩ :=
    isOpen_prod_iff.1 hU x y hx
  refine ⟨B, ?_, hB, hyB⟩
  intro z hz
  refine ⟨x, ?_⟩
  change (x, z) ∈ U
  exact hAB ⟨hxA, hz⟩

/-- On nonempty slices, the strict eigenvalue sublevel
condition is equivalent to existence of a strict test bound. -/
theorem eigenvalue_coordSlice_lt_iff
    (hd : 1 ≤ d) (hU : IsOpen U)
    {y : Space k} (hy : (coordSlice U y).Nonempty)
    (n : ℕ) (b : ℝ) :
    eigenvalue (coordSlice U y) n < b ↔
      ∃ m ∈ dirichletUpperBounds (coordSlice U y) n,
        m < b := by
  have ho : IsOpen (coordSlice U y) :=
    hU.preimage (continuous_id.prodMk (continuous_const (y := y)))
  constructor
  · intro h
    unfold eigenvalue at h
    exact exists_lt_of_csInf_lt (tests_available hd ho hy n) h
  · rintro ⟨m, hm, hmb⟩
    exact (eigenvalue_le_of_mem hm
      (fun _ ha => bound_nonneg ha)).trans_lt hmb

/-- Each variational eigenvalue is measurable on the
subtype of parameters with nonempty slices. -/
theorem measurable_eigenvalue_coordSlice
    (hd : 1 ≤ d) (hU : IsOpen U) (n : ℕ) :
    Measurable (fun y : sliceParams U =>
      eigenvalue (coordSlice U y.val) n) := by
  apply measurable_of_Iio
  intro b
  let A : Set (Space k) :=
    {y | ∃ m ∈ dirichletUpperBounds (coordSlice U y) n,
      m < b}
  have hA : IsOpen A :=
    isOpen_coordSlice_upperBounds hU n b
  have he :
      (fun y : sliceParams U =>
        eigenvalue (coordSlice U y.val) n) ⁻¹' Iio b =
      (Subtype.val : sliceParams U → Space k) ⁻¹' A := by
    apply Set.ext
    intro y
    change eigenvalue (coordSlice U y.val) n < b ↔
      ∃ m ∈ dirichletUpperBounds (coordSlice U y.val) n,
        m < b
    exact eigenvalue_coordSlice_lt_iff hd hU y.property n b
  rw [he]
  exact hA.measurableSet.preimage measurable_subtypeVal

/-- Measurability of the sectional heat trace for an open domain.
The statement holds for every real time under the `tsum`
convention in the definition of `heatTrace`. -/
theorem measurable_heatTrace_slice_of_isOpen
    (hd : 1 ≤ d) (hU : IsOpen U) (t : ℝ) :
    Measurable (fun y : Space k =>
      heatTrace (coordSlice U y) t) := by
  let P := sliceParams U
  have hP : IsOpen P := isOpen_sliceParams hU
  refine measurable_of_restrict_of_restrict_compl
    hP.measurableSet ?_ ?_
  · change Measurable (fun y : P =>
      heatTrace (coordSlice U y.val) t)
    let f (n : ℕ) (y : P) : ℝ :=
      Real.exp (-t * eigenvalue (coordSlice U y.val) n)
    have hf (n : ℕ) : Measurable (f n) :=
      Real.continuous_exp.measurable.comp
        ((measurable_const (a := -t)).mul
          (measurable_eigenvalue_coordSlice hd hU n))
    have he :
        (fun y : P => heatTrace (coordSlice U y.val) t) =
        (fun y : P => ∑' n : ℕ, f n y) := by
      funext y
      have hne : coordSlice U y.val ≠ ∅ :=
        Set.ne_empty_iff_nonempty.mpr y.property
      rw [heatTrace, ite_eq_right hne]
    rw [he]
    exact Measurable.tsum hf
  · change Measurable (fun y : ↥(Pᶜ) =>
      heatTrace (coordSlice U y.val) t)
    have he :
        (fun y : ↥(Pᶜ) => heatTrace (coordSlice U y.val) t) =
        (fun _ : ↥(Pᶜ) => (0 : ℝ)) := by
      funext y
      have hy : ¬ (coordSlice U y.val).Nonempty := y.property
      have hempty : coordSlice U y.val = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hy
      rw [heatTrace, ite_eq_left hempty]
    rw [he]
    exact measurable_const

/-- Measurability on bounded open sets at positive times. -/
theorem measurable_heatTrace_slice
    (hd : 1 ≤ d) (hU : IsOpen U)
    (_hb : Bornology.IsBounded U)
    {t : ℝ} (_ht : 0 < t) :
    Measurable (fun y : Space k =>
      heatTrace {x : Space d | (x, y) ∈ U} t) :=
  measurable_heatTrace_slice_of_isOpen hd hU t

/-- Continuous pullback version, useful for rotated sections. -/
theorem measurable_heatTrace_preimage_slice
    {X : Type*} [TopologicalSpace X]
    {S : Set X} {F : Space d × Space k → X}
    (hd : 1 ≤ d) (hS : IsOpen S)
    (hF : Continuous F) (t : ℝ) :
    Measurable (fun y : Space k =>
      heatTrace {x : Space d | F (x, y) ∈ S} t) :=
  measurable_heatTrace_slice_of_isOpen hd (hS.preimage hF) t

end HeatDomain
