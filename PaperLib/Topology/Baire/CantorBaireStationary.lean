/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Baire.BaireClassOne
public import Mathlib.SetTheory.Cardinal.Aleph

import Mathlib.Algebra.Group.Indicator
import Mathlib.NumberTheory.Real.Irrational

/-!
# Cantor–Baire Stationary Principle and Discontinuity Loci

This module develops foundational structural results in descriptive set theory and Baire
category:

1. **Cantor–Baire Stationary Principle (`TopologicalSpace`)**: in any second-countable topological
   space `X`, every antitone transfinite family `E : Ordinal → Set X` of closed subsets stabilizes
   strictly below the first uncountable ordinal `ω₁ = Ordinal.omega 1` (there exists `α < ω₁` such
   that `E β = E α` for all `α ≤ β < ω₁`), and dually every monotone transfinite family of open
   subsets stabilizes below `ω₁`. Full-ordinal (`Antitone` / `Monotone`), bounded-ordinal
   (`< ω₁`), subtype (`{α : Ordinal // α < ω₁}`), and one-step (`α + 1`) formulations are
   provided.
2. **Metric Discontinuity Locus and Oscillation Stratification (`Metric`)**: for any map
   `f : X → Y` between pseudometric spaces, the discontinuity set `Metric.discontinuitySet f`
   coincides with `{x : X | ¬ ContinuousAt f x}` and decomposes as the monotone countable union
   `⋃ n : ℕ, Metric.oscillationGeSet f n` of closed oscillation threshold sets
   `Metric.oscillationGeSet f n`, showing that `Metric.discontinuitySet f` is $F_\sigma$ and its
   complement is $G_\delta$.
3. **Baire Class One Discontinuity Structure (`IsBaireClassOne`)**: for any Baire class one map
   `f : X → Y` between pseudometric spaces, `Metric.discontinuitySet f` and every threshold set
   `Metric.oscillationGeSet f n` are unconditionally meagre; when `X` is a Baire space,
   `interior (Metric.discontinuitySet f) = ∅` and every `Metric.oscillationGeSet f n` has empty
   interior and is closed nowhere dense.
4. **Examples and Hypothesis Sharpness**: explicit computation of
   `Metric.discontinuitySet` and `Metric.oscillationGeSet` for constant maps, the `{0}`-indicator
   on `ℝ`, and Dirichlet's rational indicator on `ℝ`, together with sharpness witnesses on `ℚ`
   (failing `[BaireSpace X]`) and on discrete `Set.Iio (Ordinal.omega 1)` (failing
   `[SecondCountableTopology X]`).

## Main definitions

- `Metric.discontinuitySet`: the metric discontinuity locus of `f : X → Y`, together with
  `Metric.discontinuitySet_def` and `Metric.mem_discontinuitySet_iff`.
- `Metric.oscillationGeSet`: the `n`-th metric oscillation threshold set of `f : X → Y`, together
  with `Metric.oscillationGeSet_def` and `Metric.mem_oscillationGeSet_iff`.

## Main results

- `TopologicalSpace.exists_ordinal_lt_omega1_eq_of_antitoneOn_isClosed`,
  `TopologicalSpace.exists_ordinal_lt_omega1_eq_of_antitone_isClosed`,
  `TopologicalSpace.exists_ordinal_lt_omega1_eq_of_monotoneOn_isOpen`,
  `TopologicalSpace.exists_ordinal_lt_omega1_eq_of_monotone_isOpen`,
  `TopologicalSpace.exists_lt_omega1_eq_of_antitone_isClosed`,
  `TopologicalSpace.exists_lt_omega1_eq_of_monotone_isOpen`,
  `TopologicalSpace.exists_add_one_eq_of_antitone_isClosed`,
  `TopologicalSpace.exists_add_one_eq_of_monotone_isOpen`: Cantor–Baire stationary principles on
  second-countable topological spaces.
- `Metric.mem_discontinuitySet_iff_not_continuousAt`,
  `Metric.discontinuitySet_eq_compl_continuousAt`, `Metric.compl_discontinuitySet_eq_continuousAt`,
  `Metric.isClosed_oscillationGeSet`, `Metric.monotone_oscillationGeSet`,
  `Metric.iUnion_oscillationGeSet_eq_discontinuitySet`,
  `Metric.oscillationGeSet_subset_discontinuitySet`,
  `Metric.exists_isClosed_iUnion_eq_discontinuitySet`, `Metric.isGδ_compl_discontinuitySet`:
  metric discontinuity locus and its closed oscillation threshold stratification.
- `IsBaireClassOne.compl_discontinuitySet_mem_residual`,
  `IsBaireClassOne.isMeagre_discontinuitySet`, `IsBaireClassOne.isMeagre_oscillationGeSet`,
  `IsBaireClassOne.interior_discontinuitySet_eq_empty`,
  `IsBaireClassOne.interior_oscillationGeSet_eq_empty`,
  `IsBaireClassOne.isNowhereDense_oscillationGeSet`,
  `IsBaireClassOne.dense_compl_discontinuitySet`,
  `IsBaireClassOne.dense_compl_oscillationGeSet`: category and nowhere-dense structure of
  discontinuity loci of Baire class one maps.
- `Metric.discontinuitySet_const`, `Metric.oscillationGeSet_const`,
  `Continuous.discontinuitySet_eq_empty`, `Metric.discontinuitySet_indicator_singleton_zero`,
  `Metric.oscillationGeSet_indicator_singleton_zero`, `Metric.discontinuitySet_indicator_rat_range`,
  `Metric.exists_isBaireClassOne_rat_real_discontinuitySet_univ`,
  `TopologicalSpace.exists_antitone_isClosed_not_stabilizing_lt_omega1`: benchmark discontinuity
  loci and sharpness witnesses.

## References

- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics **156**,
  Springer-Verlag, New York, 1995, `doi:10.1007/978-1-4612-4190-4`, ISBN 0-387-94374-9,
  MR1321597.
- S. M. Srivastava, *A Course on Borel Sets*, Graduate Texts in Mathematics **180**,
  Springer-Verlag, New York, 1998, `doi:10.1007/b98956`.
- J. C. Oxtoby, *Measure and Category*, 2nd ed., Graduate Texts in Mathematics **2**,
  Springer-Verlag, New York, 1980, `doi:10.1007/978-1-4684-9339-9`.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989,
  ISBN 3-88538-006-4, MR1039321.

## Tags

Cantor-Baire stationary principle, Baire class one, discontinuity set, oscillation, meagre,
nowhere dense
-/

public section

open Filter Function Metric Set TopologicalSpace
open scoped Cardinal Ordinal Topology

/-! ### Cantor–Baire stationary principle -/

namespace TopologicalSpace

section StationaryPrinciple

universe u

/-- **Cantor–Baire Stationary Principle (bounded-ordinal closed form)**: in a second-countable
topological space `X`, any transfinite family `E : Ordinal → Set X` of closed sets on `< ω₁` that is
antitone on `< ω₁` stabilizes at some countable ordinal `α < ω₁`. -/
theorem exists_ordinal_lt_omega1_eq_of_antitoneOn_isClosed
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (E : Ordinal.{u} → Set X) (hEc : ∀ α < Ordinal.omega 1, IsClosed (E α))
    (hEa : ∀ ⦃α β : Ordinal.{u}⦄, α ≤ β → β < Ordinal.omega 1 → E β ⊆ E α) :
    ∃ α < Ordinal.omega 1, ∀ β < Ordinal.omega 1, α ≤ β → E β = E α := by
  obtain ⟨B, hBc, -, hBb⟩ := TopologicalSpace.exists_countable_basis X
  let A : B → Set Ordinal.{u} :=
    fun U ↦ {α : Ordinal.{u} | α < Ordinal.omega 1 ∧ Disjoint U.1 (E α)}
  let γ : B → Ordinal.{u} := fun U ↦ sInf (A U)
  have hγ_lt : ∀ U : B, γ U < Ordinal.omega 1 := by
    intro U
    by_cases hne : (A U).Nonempty
    · exact (csInf_mem hne).1
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp only [γ, hne, Ordinal.sInf_empty]
      exact Ordinal.omega_pos 1
  have : Countable B := hBc.to_subtype
  let α₀ : Ordinal.{u} := ⨆ U : B, γ U
  have hα₀_lt : α₀ < Ordinal.omega 1 := Ordinal.iSup_lt_omega_one hγ_lt
  refine ⟨α₀, hα₀_lt, fun β hβ hαβ ↦ Subset.antisymm (hEa hαβ hβ) fun x hxα₀ ↦ ?_⟩
  by_contra hxβ
  obtain ⟨U, hUB, hxU, hUsub⟩ :=
    hBb.exists_subset_of_mem_open hxβ (hEc β hβ).isOpen_compl
  have hUdisj : Disjoint U (E β) := Set.disjoint_left.2 fun _ hzU hzE ↦ hUsub hzU hzE
  let U' : B := ⟨U, hUB⟩
  have hγ_mem : γ U' ∈ A U' := csInf_mem ⟨β, hβ, hUdisj⟩
  have hγ_le : γ U' ≤ α₀ := Ordinal.le_iSup γ U'
  exact Set.disjoint_left.1 hγ_mem.2 hxU (hEa hγ_le hα₀_lt hxα₀)

/-- **Cantor–Baire Stationary Principle (antitone closed form)**: in a second-countable topological
space `X`, any antitone transfinite sequence `E : Ordinal → Set X` of closed subsets stabilizes at
some countable ordinal `α < Ordinal.omega 1`. -/
theorem exists_ordinal_lt_omega1_eq_of_antitone_isClosed
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (E : Ordinal.{u} → Set X) (hEc : ∀ α, IsClosed (E α)) (hEa : Antitone E) :
    ∃ α < Ordinal.omega 1, ∀ β < Ordinal.omega 1, α ≤ β → E β = E α :=
  exists_ordinal_lt_omega1_eq_of_antitoneOn_isClosed E (fun α _ ↦ hEc α)
    (fun _ _ hle _ ↦ hEa hle)

/-- **Cantor–Baire Stationary Principle (bounded-ordinal open form)**: in a second-countable
topological space `X`, any transfinite family `U : Ordinal → Set X` of open sets on `< ω₁` that is
monotone on `< ω₁` stabilizes at some countable ordinal `α < Ordinal.omega 1`. -/
theorem exists_ordinal_lt_omega1_eq_of_monotoneOn_isOpen
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (U : Ordinal.{u} → Set X) (hUo : ∀ α < Ordinal.omega 1, IsOpen (U α))
    (hUm : ∀ ⦃α β : Ordinal.{u}⦄, α ≤ β → β < Ordinal.omega 1 → U α ⊆ U β) :
    ∃ α < Ordinal.omega 1, ∀ β < Ordinal.omega 1, α ≤ β → U β = U α := by
  obtain ⟨α, hα, hstab⟩ := exists_ordinal_lt_omega1_eq_of_antitoneOn_isClosed
    (fun ξ ↦ (U ξ)ᶜ) (fun ξ hξ ↦ (hUo ξ hξ).isClosed_compl)
    (fun _ _ hle hlt ↦ Set.compl_subset_compl.2 (hUm hle hlt))
  exact ⟨α, hα, fun β hβ hle ↦ compl_inj_iff.1 (hstab β hβ hle)⟩

/-- **Cantor–Baire Stationary Principle (monotone open form)**: in a second-countable topological
space `X`, any monotone transfinite sequence `U : Ordinal → Set X` of open subsets stabilizes at
some countable ordinal `α < Ordinal.omega 1`. -/
theorem exists_ordinal_lt_omega1_eq_of_monotone_isOpen
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (U : Ordinal.{u} → Set X) (hUo : ∀ α, IsOpen (U α)) (hUm : Monotone U) :
    ∃ α < Ordinal.omega 1, ∀ β < Ordinal.omega 1, α ≤ β → U β = U α :=
  exists_ordinal_lt_omega1_eq_of_monotoneOn_isOpen U (fun α _ ↦ hUo α)
    (fun _ _ hle _ ↦ hUm hle)

/-- **Cantor–Baire Stationary Principle (subtype antitone closed form)**: for a family of closed
subsets indexed by `{α : Ordinal // α < Ordinal.omega 1}`, antitone families stabilize at some
`α < Ordinal.omega 1`. -/
theorem exists_lt_omega1_eq_of_antitone_isClosed
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (E : {α : Ordinal.{u} // α < Ordinal.omega 1} → Set X)
    (hEc : ∀ α, IsClosed (E α)) (hEa : Antitone E) :
    ∃ α : {α : Ordinal.{u} // α < Ordinal.omega 1}, ∀ β, α ≤ β → E β = E α := by
  classical
  let E' : Ordinal.{u} → Set X := fun α ↦ if h : α < Ordinal.omega 1 then E ⟨α, h⟩ else ∅
  have hE' (α : Ordinal.{u}) (hα : α < Ordinal.omega 1) : E' α = E ⟨α, hα⟩ := dite_eq_left hα
  obtain ⟨α, hα, hstab⟩ := exists_ordinal_lt_omega1_eq_of_antitoneOn_isClosed E'
    (fun α hα ↦ hE' α hα ▸ hEc ⟨α, hα⟩)
    (fun α β hle hβ ↦ by rw [hE' α (hle.trans_lt hβ), hE' β hβ]; exact hEa hle)
  exact ⟨⟨α, hα⟩, fun β hle ↦ by simpa only [hE' β.1 β.2, hE' α hα] using hstab β.1 β.2 hle⟩

/-- **Cantor–Baire Stationary Principle (subtype monotone open form)**: for a family of open
subsets indexed by `{α : Ordinal // α < Ordinal.omega 1}`, monotone families stabilize at some
`α < Ordinal.omega 1`. -/
theorem exists_lt_omega1_eq_of_monotone_isOpen
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (U : {α : Ordinal.{u} // α < Ordinal.omega 1} → Set X)
    (hUo : ∀ α, IsOpen (U α)) (hUm : Monotone U) :
    ∃ α : {α : Ordinal.{u} // α < Ordinal.omega 1}, ∀ β, α ≤ β → U β = U α := by
  obtain ⟨α, hstab⟩ := exists_lt_omega1_eq_of_antitone_isClosed
    (fun ξ ↦ (U ξ)ᶜ) (fun ξ ↦ (hUo ξ).isClosed_compl) (fun _ _ hle ↦ compl_subset_compl.2 (hUm hle))
  exact ⟨α, fun β hle ↦ compl_inj_iff.1 (hstab β hle)⟩

/-- One-step successor stabilization for antitone closed transfinite families in second-countable
spaces: `∃ α < Ordinal.omega 1, E (α + 1) = E α`. -/
theorem exists_add_one_eq_of_antitone_isClosed
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (E : Ordinal.{u} → Set X) (hEc : ∀ α, IsClosed (E α)) (hEa : Antitone E) :
    ∃ α < Ordinal.omega 1, E (α + 1) = E α := by
  obtain ⟨α, hα, hstab⟩ := exists_ordinal_lt_omega1_eq_of_antitone_isClosed E hEc hEa
  exact ⟨α, hα, hstab (α + 1) ((Cardinal.isSuccLimit_omega 1).succ_lt hα) (Order.le_succ α)⟩

/-- One-step successor stabilization for monotone open transfinite families in second-countable
spaces: `∃ α < Ordinal.omega 1, U (α + 1) = U α`. -/
theorem exists_add_one_eq_of_monotone_isOpen
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (U : Ordinal.{u} → Set X) (hUo : ∀ α, IsOpen (U α)) (hUm : Monotone U) :
    ∃ α < Ordinal.omega 1, U (α + 1) = U α := by
  obtain ⟨α, hα, hstab⟩ := exists_ordinal_lt_omega1_eq_of_monotone_isOpen U hUo hUm
  exact ⟨α, hα, hstab (α + 1) ((Cardinal.isSuccLimit_omega 1).succ_lt hα) (Order.le_succ α)⟩

end StationaryPrinciple

end TopologicalSpace

/-! ### Metric discontinuity set and oscillation threshold stratification -/

namespace Metric

section DiscontinuityLocus

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The **metric discontinuity set** of a map `f : X → Y` between pseudometric spaces, defined as
the set of points `x : X` admitting `ε > 0` such that every open ball `Metric.ball x δ` (`δ > 0`)
contains two points `y, z` with `ε < dist (f y) (f z)`. -/
@[expose]
def discontinuitySet (f : X → Y) : Set X :=
  {x : X | ∃ ε > 0, ∀ δ > 0, ∃ y ∈ ball x δ, ∃ z ∈ ball x δ, ε < dist (f y) (f z)}

/-- Unfolds `Metric.discontinuitySet f` to its metric oscillation definition. -/
theorem discontinuitySet_def (f : X → Y) :
    discontinuitySet f =
      {x : X | ∃ ε > 0, ∀ δ > 0, ∃ y ∈ ball x δ, ∃ z ∈ ball x δ, ε < dist (f y) (f z)} :=
  rfl

/-- Membership characterization of `Metric.discontinuitySet f`. -/
theorem mem_discontinuitySet_iff (f : X → Y) (x : X) :
    x ∈ discontinuitySet f ↔
      ∃ ε > 0, ∀ δ > 0, ∃ y ∈ ball x δ, ∃ z ∈ ball x δ, ε < dist (f y) (f z) :=
  Iff.rfl

/-- A point `x : X` lies in `Metric.discontinuitySet f` if and only if `f` is not continuous at
`x`. -/
theorem mem_discontinuitySet_iff_not_continuousAt (f : X → Y) (x : X) :
    x ∈ discontinuitySet f ↔ ¬ ContinuousAt f x := by
  rw [mem_discontinuitySet_iff, Metric.continuousAt_iff]
  push Not
  refine ⟨fun ⟨ε, hε, hosc⟩ ↦ ⟨ε / 2, half_pos hε, fun δ hδ ↦ ?_⟩,
    fun ⟨ε, hε, hnot⟩ ↦ ⟨ε / 2, half_pos hε, fun δ hδ ↦ ?_⟩⟩
  · obtain ⟨y, hy, z, hz, hyz⟩ := hosc δ hδ
    by_contra! hboth
    have hy' : dist (f y) (f x) < ε / 2 := hboth y hy
    have hz' : dist (f z) (f x) < ε / 2 := hboth z hz
    have htri : dist (f y) (f z) ≤ dist (f y) (f x) + dist (f z) (f x) :=
      dist_triangle_right (f y) (f z) (f x)
    linarith
  · obtain ⟨y, hy, hyε⟩ := hnot δ hδ
    exact ⟨y, hy, x, mem_ball_self hδ, by linarith⟩

/-- `Metric.discontinuitySet f` equals the complement of `{x : X | ContinuousAt f x}`. -/
theorem discontinuitySet_eq_compl_continuousAt (f : X → Y) :
    discontinuitySet f = {x : X | ContinuousAt f x}ᶜ := by
  ext x
  exact mem_discontinuitySet_iff_not_continuousAt f x

/-- The complement of `Metric.discontinuitySet f` is `{x : X | ContinuousAt f x}`. -/
theorem compl_discontinuitySet_eq_continuousAt (f : X → Y) :
    (discontinuitySet f)ᶜ = {x : X | ContinuousAt f x} := by
  rw [discontinuitySet_eq_compl_continuousAt, compl_compl]

/-- The **`n`-th metric oscillation threshold set** `Metric.oscillationGeSet f n`, consisting of
points `x : X` such that every open ball `Metric.ball x δ` (`δ > 0`) contains points `y, z` with
`(1 : ℝ) / (n + 1) ≤ dist (f y) (f z)`. -/
@[expose]
def oscillationGeSet (f : X → Y) (n : ℕ) : Set X :=
  {x : X | ∀ δ > 0, ∃ y ∈ ball x δ, ∃ z ∈ ball x δ, (1 : ℝ) / (n + 1) ≤ dist (f y) (f z)}

/-- Unfolds `Metric.oscillationGeSet f n`. -/
theorem oscillationGeSet_def (f : X → Y) (n : ℕ) :
    oscillationGeSet f n =
      {x : X | ∀ δ > 0, ∃ y ∈ ball x δ, ∃ z ∈ ball x δ, (1 : ℝ) / (n + 1) ≤ dist (f y) (f z)} :=
  rfl

/-- Membership characterization of `Metric.oscillationGeSet f n`. -/
theorem mem_oscillationGeSet_iff (f : X → Y) (n : ℕ) (x : X) :
    x ∈ oscillationGeSet f n ↔
      ∀ δ > 0, ∃ y ∈ ball x δ, ∃ z ∈ ball x δ, (1 : ℝ) / (n + 1) ≤ dist (f y) (f z) :=
  Iff.rfl

/-- Each oscillation threshold set `Metric.oscillationGeSet f n` is closed in `X`. -/
theorem isClosed_oscillationGeSet (f : X → Y) (n : ℕ) :
    IsClosed (oscillationGeSet f n) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  simp only [mem_compl_iff, mem_oscillationGeSet_iff] at hx
  push Not at hx
  obtain ⟨δ, hδ, hlt⟩ := hx
  refine ⟨δ, hδ, fun w hw ↦ ?_⟩
  simp only [mem_compl_iff, mem_oscillationGeSet_iff]
  push Not
  refine ⟨δ - dist w x, sub_pos.2 hw, fun y hy z hz ↦ ?_⟩
  have hyx : y ∈ ball x δ := by
    rw [mem_ball] at hy ⊢
    exact (dist_triangle y w x).trans_lt (by linarith)
  have hzx : z ∈ ball x δ := by
    rw [mem_ball] at hz ⊢
    exact (dist_triangle z w x).trans_lt (by linarith)
  exact hlt y hyx z hzx

/-- The oscillation threshold sets `Metric.oscillationGeSet f n` are monotone increasing in
`n : ℕ`. -/
theorem monotone_oscillationGeSet (f : X → Y) :
    Monotone (oscillationGeSet f) := by
  intro m n hmn x hx δ hδ
  obtain ⟨y, hy, z, hz, hdist⟩ := hx δ hδ
  have hle : (1 : ℝ) / (n + 1) ≤ (1 : ℝ) / (m + 1) := by
    gcongr
  exact ⟨y, hy, z, hz, hle.trans hdist⟩

/-- `Metric.discontinuitySet f` is the countable union `⋃ n : ℕ, Metric.oscillationGeSet f n`. -/
theorem iUnion_oscillationGeSet_eq_discontinuitySet (f : X → Y) :
    (⋃ n : ℕ, oscillationGeSet f n) = discontinuitySet f := by
  ext x
  simp only [mem_iUnion, mem_oscillationGeSet_iff, mem_discontinuitySet_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨(1 : ℝ) / (2 * (n + 1)), by positivity, fun δ hδ ↦ ?_⟩,
    fun ⟨ε, hε, hosc⟩ ↦ ?_⟩
  · obtain ⟨y, hy, z, hz, hdist⟩ := hn δ hδ
    have hlt : (1 : ℝ) / (2 * ((n : ℝ) + 1)) < (1 : ℝ) / ((n : ℝ) + 1) := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [one_div_lt_one_div (by positivity) hpos]
      linarith
    exact ⟨y, hy, z, hz, hlt.trans_le hdist⟩
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨n, fun δ hδ ↦ ?_⟩
    obtain ⟨y, hy, z, hz, hdist⟩ := hosc δ hδ
    exact ⟨y, hy, z, hz, (hn.trans hdist).le⟩

/-- Every oscillation threshold set `Metric.oscillationGeSet f n` is contained in
`Metric.discontinuitySet f`. -/
theorem oscillationGeSet_subset_discontinuitySet (f : X → Y) (n : ℕ) :
    oscillationGeSet f n ⊆ discontinuitySet f := by
  rw [← iUnion_oscillationGeSet_eq_discontinuitySet]
  exact subset_iUnion _ n

/-- For any map `f : X → Y` between pseudometric spaces, `Metric.discontinuitySet f` is an
$F_\sigma$ subset of `X`. -/
theorem exists_isClosed_iUnion_eq_discontinuitySet (f : X → Y) :
    ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ (⋃ n, F n) = discontinuitySet f :=
  ⟨oscillationGeSet f, isClosed_oscillationGeSet f, iUnion_oscillationGeSet_eq_discontinuitySet f⟩

/-- For any map `f : X → Y` between pseudometric spaces, `(Metric.discontinuitySet f)ᶜ` is a
$G_\delta$ subset of `X`. -/
theorem isGδ_compl_discontinuitySet (f : X → Y) :
    IsGδ (discontinuitySet f)ᶜ := by
  rw [← iUnion_oscillationGeSet_eq_discontinuitySet, compl_iUnion]
  exact .iInter_of_isOpen fun n ↦ (isClosed_oscillationGeSet f n).isOpen_compl

end DiscontinuityLocus

end Metric

/-! ### Category and nowhere-dense structure of Baire class one discontinuity loci -/

section BaireClassOneDiscontinuity

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- For any Baire class one map `f : X → Y` between pseudometric spaces, the continuity locus
`(Metric.discontinuitySet f)ᶜ` belongs to `residual X`. -/
theorem IsBaireClassOne.compl_discontinuitySet_mem_residual
    {f : X → Y} (hf : IsBaireClassOne f) :
    (Metric.discontinuitySet f)ᶜ ∈ residual X := by
  let _ : PseudoMetrizableSpace Y := UniformSpace.pseudoMetrizableSpace
  rw [Metric.compl_discontinuitySet_eq_continuousAt]
  exact hf.mem_residual_continuousAt

/-- For any Baire class one map `f : X → Y` between pseudometric spaces, `Metric.discontinuitySet f`
is meagre in `X` (without requiring `[BaireSpace X]`). -/
theorem IsBaireClassOne.isMeagre_discontinuitySet
    {f : X → Y} (hf : IsBaireClassOne f) :
    IsMeagre (Metric.discontinuitySet f) :=
  hf.compl_discontinuitySet_mem_residual

/-- For any Baire class one map `f : X → Y` between pseudometric spaces and any `n : ℕ`, the
oscillation threshold set `Metric.oscillationGeSet f n` is meagre in `X`. -/
theorem IsBaireClassOne.isMeagre_oscillationGeSet
    {f : X → Y} (hf : IsBaireClassOne f) (n : ℕ) :
    IsMeagre (Metric.oscillationGeSet f n) :=
  hf.isMeagre_discontinuitySet.mono (Metric.oscillationGeSet_subset_discontinuitySet f n)

/-- On a Baire pseudometric space `X`, the discontinuity locus `Metric.discontinuitySet f` of any
Baire class one map `f : X → Y` has empty interior. -/
theorem IsBaireClassOne.interior_discontinuitySet_eq_empty
    [BaireSpace X] {f : X → Y} (hf : IsBaireClassOne f) :
    interior (Metric.discontinuitySet f) = ∅ := by
  by_contra! hne
  have hm : IsMeagre (interior (Metric.discontinuitySet f)) :=
    hf.isMeagre_discontinuitySet.mono interior_subset
  exact not_isMeagre_of_isOpen isOpen_interior hne hm

/-- On a Baire pseudometric space `X`, every oscillation threshold set `Metric.oscillationGeSet f n`
of a Baire class one map `f : X → Y` has empty interior. -/
theorem IsBaireClassOne.interior_oscillationGeSet_eq_empty
    [BaireSpace X] {f : X → Y} (hf : IsBaireClassOne f) (n : ℕ) :
    interior (Metric.oscillationGeSet f n) = ∅ := by
  rw [← subset_empty_iff, ← hf.interior_discontinuitySet_eq_empty]
  exact interior_mono (Metric.oscillationGeSet_subset_discontinuitySet f n)

/-- On a Baire pseudometric space `X`, every oscillation threshold set `Metric.oscillationGeSet f n`
of a Baire class one map `f : X → Y` is closed and nowhere dense. -/
theorem IsBaireClassOne.isNowhereDense_oscillationGeSet
    [BaireSpace X] {f : X → Y} (hf : IsBaireClassOne f) (n : ℕ) :
    IsNowhereDense (Metric.oscillationGeSet f n) := by
  rw [IsNowhereDense, (Metric.isClosed_oscillationGeSet f n).closure_eq]
  exact hf.interior_oscillationGeSet_eq_empty n

/-- On a Baire pseudometric space `X`, the continuity locus `(Metric.discontinuitySet f)ᶜ` of any
Baire class one map `f : X → Y` is dense in `X`. -/
theorem IsBaireClassOne.dense_compl_discontinuitySet
    [BaireSpace X] {f : X → Y} (hf : IsBaireClassOne f) :
    Dense (Metric.discontinuitySet f)ᶜ :=
  dense_of_mem_residual hf.compl_discontinuitySet_mem_residual

/-- On a Baire pseudometric space `X`, the complement `(Metric.oscillationGeSet f n)ᶜ` of each
oscillation threshold set of a Baire class one map `f : X → Y` is dense in `X`. -/
theorem IsBaireClassOne.dense_compl_oscillationGeSet
    [BaireSpace X] {f : X → Y} (hf : IsBaireClassOne f) (n : ℕ) :
    Dense (Metric.oscillationGeSet f n)ᶜ :=
  interior_eq_empty_iff_dense_compl.1 (hf.interior_oscillationGeSet_eq_empty n)

end BaireClassOneDiscontinuity

/-! ### Benchmark discontinuity loci and hypothesis sharpness -/

section Witnesses

/-- Every continuous map between pseudometric spaces has empty discontinuity set. -/
theorem Continuous.discontinuitySet_eq_empty
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} (hf : Continuous f) :
    Metric.discontinuitySet f = ∅ := by
  ext x
  rw [Metric.mem_discontinuitySet_iff_not_continuousAt]
  simp [hf.continuousAt]

/-- Every constant map between pseudometric spaces has empty discontinuity set. -/
@[simp]
theorem Metric.discontinuitySet_const
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (y : Y) :
    Metric.discontinuitySet (fun _ : X ↦ y) = ∅ :=
  continuous_const.discontinuitySet_eq_empty

/-- Every constant map between pseudometric spaces has empty oscillation threshold sets. -/
@[simp]
theorem Metric.oscillationGeSet_const
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (y : Y) (n : ℕ) :
    Metric.oscillationGeSet (fun _ : X ↦ y) n = ∅ := by
  rw [← subset_empty_iff, ← Metric.discontinuitySet_const (X := X) y]
  exact Metric.oscillationGeSet_subset_discontinuitySet (fun _ : X ↦ y) n

/-- Positive Baire class one benchmark on `ℝ`: the `{0}`-indicator `Set.indicator {(0 : ℝ)} 1`
has discontinuity locus `{(0 : ℝ)}`, which is closed, meagre, and nowhere dense with empty
interior. -/
theorem Metric.discontinuitySet_indicator_singleton_zero :
    Metric.discontinuitySet (indicator {(0 : ℝ)} (1 : ℝ → ℝ)) = {(0 : ℝ)} := by
  ext x
  rw [Metric.mem_discontinuitySet_iff_not_continuousAt, mem_singleton_iff]
  refine ⟨fun hnot ↦ ?_, fun hx ↦ hx ▸ not_continuousAt_indicator_singleton_zero⟩
  by_contra hx0
  have hcont : ContinuousAt (indicator {(0 : ℝ)} (1 : ℝ → ℝ)) x := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨|x|, abs_pos.2 hx0, fun {y} hy ↦ ?_⟩
    have hy0 : y ≠ 0 := by
      intro hy_eq
      subst hy_eq
      rw [Real.dist_eq, zero_sub, abs_neg] at hy
      exact lt_irrefl _ hy
    simp [hx0, hy0, hε]
  exact hnot hcont

/-- For every `n : ℕ`, the `n`-th oscillation threshold set of `Set.indicator {(0 : ℝ)} 1` on `ℝ`
is the closed nowhere-dense singleton `{(0 : ℝ)}`. -/
theorem Metric.oscillationGeSet_indicator_singleton_zero (n : ℕ) :
    Metric.oscillationGeSet (indicator {(0 : ℝ)} (1 : ℝ → ℝ)) n = {(0 : ℝ)} := by
  refine Subset.antisymm ?_ ?_
  · have hsub := Metric.oscillationGeSet_subset_discontinuitySet
      (indicator {(0 : ℝ)} (1 : ℝ → ℝ)) n
    rwa [Metric.discontinuitySet_indicator_singleton_zero] at hsub
  · rintro x rfl δ hδ
    refine ⟨0, mem_ball_self hδ, δ / 2, ?_, ?_⟩
    · rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    · have hne : δ / 2 ≠ 0 := (half_pos hδ).ne'
      simp only [mem_singleton_iff, indicator_of_mem, Pi.one_apply, hne,
        not_false_eq_true, indicator_of_notMem, Real.dist_eq, sub_zero, abs_one]
      exact div_le_self zero_le_one (by linarith : (1 : ℝ) ≤ n + 1)

/-- Negative Baire class one benchmark on `ℝ`: Dirichlet's rational indicator
`Set.indicator (Set.range ((↑) : ℚ → ℝ)) 1` has discontinuity locus `Set.univ` (which is non-meagre
and has interior `Set.univ`), witnessing that it cannot be of Baire class one. -/
theorem Metric.discontinuitySet_indicator_rat_range :
    Metric.discontinuitySet (indicator (range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ)) = Set.univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  rw [Metric.mem_discontinuitySet_iff_not_continuousAt]
  intro hcont
  by_cases hxq : x ∈ range ((↑) : ℚ → ℝ)
  · have hfx : indicator (range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ) x = 1 := indicator_of_mem hxq _
    have hev := hcont.eventually (Ioi_mem_nhds (by simp [hfx] : (0 : ℝ) < _))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨z, hz_irr, hxz, hzε⟩ := exists_irrational_btwn (by linarith : x < x + ε)
    have hz_dist : dist z x < ε := by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
    have hfz : indicator (range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ) z = 0 :=
      indicator_of_notMem hz_irr _
    have hpos : (0 : ℝ) < indicator (range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ) z := hball hz_dist
    linarith
  · have hfx : indicator (range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ) x = 0 := indicator_of_notMem hxq _
    have hev := hcont.eventually (Iio_mem_nhds (by simp [hfx] : _ < (1 : ℝ)))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨q, hqx, hqε⟩ := exists_rat_btwn (by linarith : x < x + ε)
    have hq_dist : dist (q : ℝ) x < ε := by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
    have hfq : indicator (range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ) q = 1 :=
      indicator_of_mem (mem_range_self q) _
    have hlt : indicator (range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ) q < 1 := hball hq_dist
    linarith

/-- **Sharpness of `[BaireSpace X]` for empty interior of discontinuity loci**: on the non-Baire
metric space `ℚ`, there exists a Baire class one map `f : ℚ → ℝ` whose discontinuity set is all of
`ℚ` (with nonempty interior `Set.univ`). -/
theorem Metric.exists_isBaireClassOne_rat_real_discontinuitySet_univ :
    ∃ f : ℚ → ℝ, IsBaireClassOne f ∧
      Metric.discontinuitySet f = Set.univ ∧ interior (Metric.discontinuitySet f) = Set.univ := by
  obtain ⟨f, hf, hempty⟩ := exists_isBaireClassOne_rat_real_continuousAt_empty
  have huniv : Metric.discontinuitySet f = Set.univ := by
    rw [Metric.discontinuitySet_eq_compl_continuousAt, hempty, compl_empty]
  exact ⟨f, hf, huniv, by rw [huniv, interior_univ]⟩

universe u in
/-- **Sharpness of `[SecondCountableTopology X]` in the Cantor–Baire Stationary Principle**: on the
uncountable set `Set.Iio (Ordinal.omega 1)` equipped with the discrete topology, the antitone family
of closed sets `E α := {y | α ≤ y.1}` fails to stabilize below `Ordinal.omega 1` (indeed
`E (α + 1) ≠ E α` for every `α < Ordinal.omega 1`). -/
theorem TopologicalSpace.exists_antitone_isClosed_not_stabilizing_lt_omega1 :
    ∃ (Y : Type (u + 1)) (_ : TopologicalSpace Y) (E : Ordinal.{u} → Set Y),
      (∀ α, IsClosed (E α)) ∧ Antitone E ∧
      ∀ α < Ordinal.omega.{u} 1, ∃ β < Ordinal.omega.{u} 1, α ≤ β ∧ E β ≠ E α := by
  let Y : Type (u + 1) := Set.Iio (Ordinal.omega.{u} 1)
  let tY : TopologicalSpace Y := ⊥
  have : DiscreteTopology Y := ⟨rfl⟩
  let E : Ordinal.{u} → Set Y := fun α ↦ {y : Y | α ≤ y.1}
  refine ⟨Y, tY, E, fun α ↦ isClosed_discrete (E α), fun α β hαβ y hy ↦ hαβ.trans hy, ?_⟩
  intro α hα
  refine ⟨α + 1, (Cardinal.isSuccLimit_omega 1).succ_lt hα, Order.le_succ α, fun heq ↦ ?_⟩
  exact (Order.lt_succ α).not_ge ((Set.ext_iff.1 heq ⟨α, hα⟩).2 (le_rfl : α ≤ α))

end Witnesses

end
