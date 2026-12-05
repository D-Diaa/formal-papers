/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Amenable.VariationalDensity
public import PaperLib.Dynamics.Topological.SmallBoundary

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.GDelta.MetrizableSpace
import TauCeti.GroupTheory.Amenable.Int

/-!
# Orbit Capacity, Small Boundary Property, and Small-Boundary Open Covers

This module provides the foundational definitions and topological lemmas for the Kerr–Szabó theorem
under standard Lean axioms: group-action orbit capacity `PaperLib.Dynamics.orbitCapacity`,
dynamically small sets, the small boundary property (SBP), open small-boundary Rokhlin castles,
the uniform Rokhlin property (URP), finite-group and `Multiplicative ℤ` comparisons, closed inner
approximation of small-boundary open sets, and small-boundary disjointifying open covers.

## Main definitions

* `PaperLib.Dynamics.orbitCapacity`: orbit capacity `ocap_G(E)` of a subset `E ⊆ X`.
* `PaperLib.Dynamics.IsSmallSet`: dynamically small sets (`orbitCapacity G E = 0`).
* `PaperLib.Dynamics.HasSmallBoundaryProperty`: the small boundary property (SBP).
* `PaperLib.Dynamics.OpenSmallBoundaryCastle`: finite `(K, ε)`-invariant open small-boundary
  castles in `X`.
* `PaperLib.Dynamics.HasUniformRokhlinProperty`: the uniform Rokhlin property (URP).

## Main results

* `PaperLib.Dynamics.hasSmallBoundaryProperty_iff_isOpen`,
  `PaperLib.Dynamics.HasSmallBoundaryProperty.of_zeroDimensionalSpace`,
  `PaperLib.Dynamics.hasSmallBoundaryProperty_iff_zeroDimensionalSpace_of_finite`,
  `PaperLib.Dynamics.orbitCapacity_multiplicative_int_eq_orbitCap`,
  `PaperLib.Dynamics.hasSmallBoundaryProperty_multiplicative_int_iff`: basic properties of small
  sets and SBP, finite-group characterization, and comparison with single-map orbit capacity.
* `PaperLib.Dynamics.exists_isClosed_subset_orbitCapacity_lt`: closed inner approximation of
  small-boundary open sets on compact metrizable spaces.
* `PaperLib.Dynamics.exists_isOpen_cover_isSmallSet_frontier_pairwiseDisjoint`: small-boundary
  disjointifying open covers on compact Hausdorff spaces.

## References

* D. Kerr and G. Szabó, *Almost finiteness and the small boundary property*, Communications in
  Mathematical Physics **374** (2020), 1–31, `doi:10.1007/s00220-019-03519-z`.
* D. Kerr, *Dimension, comparison, and almost finiteness*, Journal of the European Mathematical
  Society **22** (2020), 3697–3745, `doi:10.4171/jems/995`.
* E. Lindenstrauss and B. Weiss, *Mean topological dimension*, Israel Journal of Mathematics
  **115**(1) (2000), 1–24, `doi:10.1007/bf02810577`.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators ENNReal Pointwise Topology symmDiff

namespace PaperLib.Dynamics

/-! ### 1. Orbit capacity, small boundary property, and uniform Rokhlin property -/

section Definitions

variable (G : Type*) {X : Type*} [Group G] [MulAction G X]

/-- Orbit capacity `ocap_G(E)` of a subset `E : Set X` under `G ↷ X`, defined as
`MulAction.upperBanachDensity G E`. -/
@[expose]
noncomputable def orbitCapacity (E : Set X) : ℝ :=
  MulAction.upperBanachDensity G E

/-- Definitional unfolding of `PaperLib.Dynamics.orbitCapacity`. -/
theorem orbitCapacity_def (E : Set X) :
    orbitCapacity G E = MulAction.upperBanachDensity G E := rfl

/-- `orbitCapacity` agrees with `MulAction.upperBanachDensity`. -/
theorem orbitCapacity_eq_upperBanachDensity (E : Set X) :
    orbitCapacity G E = MulAction.upperBanachDensity G E := rfl

/-- A subset `E : Set X` is **small** for `G ↷ X` if `orbitCapacity G E = 0`. -/
@[expose]
def IsSmallSet (E : Set X) : Prop :=
  orbitCapacity G E = 0

/-- Definitional unfolding of `PaperLib.Dynamics.IsSmallSet`. -/
theorem isSmallSet_def (E : Set X) :
    IsSmallSet G E = (orbitCapacity G E = 0) := rfl

/-- Equivalence characterization of `PaperLib.Dynamics.IsSmallSet`. -/
theorem isSmallSet_iff {E : Set X} :
    IsSmallSet G E ↔ orbitCapacity G E = 0 := Iff.rfl

variable (X) [TopologicalSpace X]

/-- A continuous action `G ↷ X` has the **small boundary property** (SBP) if every point `x : X`
and every open neighborhood `U` of `x` admit a neighborhood `V ∈ 𝓝 x` with `V ⊆ U` whose
frontier `frontier V` is small for `G ↷ X`. -/
@[expose]
def HasSmallBoundaryProperty : Prop :=
  ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
    ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsSmallSet G (frontier V)

/-- Definitional unfolding of `PaperLib.Dynamics.HasSmallBoundaryProperty`. -/
theorem hasSmallBoundaryProperty_def :
    HasSmallBoundaryProperty G X =
      (∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
        ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsSmallSet G (frontier V)) := rfl

/-- Equivalence characterization of `PaperLib.Dynamics.HasSmallBoundaryProperty`. -/
theorem hasSmallBoundaryProperty_iff :
    HasSmallBoundaryProperty G X ↔
      ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
        ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsSmallSet G (frontier V) := Iff.rfl

/-- An open `(K, ε)`-invariant small-boundary castle in `X`: finitely many pairs `(shape i, base i)`
where each `shape i` is `(K, ε)`-invariant, each `base i` is open with small frontier, and all
translated levels `s • base i` (`s ∈ shape i`) are pairwise disjoint. -/
@[ext]
structure OpenSmallBoundaryCastle (K : Finset G) (ε : ℝ) where
  /-- Number of towers in the castle. -/
  numTowers : ℕ
  /-- Finite `(K, ε)`-invariant shape of each tower. -/
  shape : Fin numTowers → Finset G
  /-- Open small-boundary base of each tower. -/
  base : Fin numTowers → Set X
  /-- Every tower shape is `(K, ε)`-invariant. -/
  isFolnerInvariant : ∀ i, Group.IsFolnerInvariant K ε (shape i)
  /-- Every tower base is open. -/
  isOpen_base : ∀ i, IsOpen (base i)
  /-- Every tower base has small frontier. -/
  isSmallSet_frontier_base : ∀ i, IsSmallSet G (frontier (base i))
  /-- All translated tower levels are pairwise disjoint. -/
  pairwiseDisjoint :
    ∀ ⦃i₁ i₂ : Fin numTowers⦄ ⦃s₁ s₂ : G⦄,
      s₁ ∈ shape i₁ → s₂ ∈ shape i₂ → (i₁, s₁) ≠ (i₂, s₂) →
        Disjoint (s₁ • base i₁) (s₂ • base i₂)

variable {G X}

/-- Total support `⋃ i, ⋃ s ∈ shape i, s • base i` of an `OpenSmallBoundaryCastle`. -/
@[expose]
def OpenSmallBoundaryCastle.support {K : Finset G} {ε : ℝ}
    (C : OpenSmallBoundaryCastle G X K ε) : Set X :=
  ⋃ i, ⋃ s ∈ C.shape i, s • C.base i

/-- Definitional unfolding of `OpenSmallBoundaryCastle.support`. -/
theorem OpenSmallBoundaryCastle.support_def {K : Finset G} {ε : ℝ}
    (C : OpenSmallBoundaryCastle G X K ε) :
    C.support = ⋃ i, ⋃ s ∈ C.shape i, s • C.base i := rfl

/-- Membership characterization for `OpenSmallBoundaryCastle.support`. -/
theorem OpenSmallBoundaryCastle.mem_support_iff {K : Finset G} {ε : ℝ}
    (C : OpenSmallBoundaryCastle G X K ε) {x : X} :
    x ∈ C.support ↔ ∃ i, ∃ s ∈ C.shape i, x ∈ s • C.base i := by
  simp [OpenSmallBoundaryCastle.support]

/-- The support of an `OpenSmallBoundaryCastle` is open when `G` acts continuously. -/
theorem OpenSmallBoundaryCastle.isOpen_support [ContinuousConstSMul G X]
    {K : Finset G} {ε : ℝ} (C : OpenSmallBoundaryCastle G X K ε) : IsOpen C.support :=
  isOpen_iUnion fun i ↦ isOpen_biUnion fun s _ ↦ (C.isOpen_base i).smul s

variable (G X)

/-- The **uniform Rokhlin property** (URP) for `G ↷ X`: for every finite `K : Finset G` and
`ε > 0`, there exist `S : ℕ`, closed sets `B : Fin S → Set X`, and `(K, ε)`-invariant finite
subsets `Γ : Fin S → Finset G` whose translates `γ • B s` (`γ ∈ Γ s`) are pairwise disjoint and
leave a remainder of orbit capacity strictly less than `ε`. -/
@[expose]
def HasUniformRokhlinProperty : Prop :=
  ∀ (K : Finset G) {ε : ℝ}, 0 < ε →
    ∃ (S : ℕ) (B : Fin S → Set X) (Γ : Fin S → Finset G),
      (∀ s, IsClosed (B s)) ∧
      (∀ s, Group.IsFolnerInvariant K ε (Γ s)) ∧
      (∀ ⦃s₁ s₂ : Fin S⦄ ⦃γ₁ γ₂ : G⦄,
        γ₁ ∈ Γ s₁ → γ₂ ∈ Γ s₂ → (s₁, γ₁) ≠ (s₂, γ₂) →
          Disjoint (γ₁ • B s₁) (γ₂ • B s₂)) ∧
      orbitCapacity G (⋃ s, ⋃ γ ∈ Γ s, γ • B s)ᶜ < ε

/-- Definitional unfolding of `PaperLib.Dynamics.HasUniformRokhlinProperty`. -/
theorem hasUniformRokhlinProperty_def :
    HasUniformRokhlinProperty G X =
      (∀ (K : Finset G) {ε : ℝ}, 0 < ε →
        ∃ (S : ℕ) (B : Fin S → Set X) (Γ : Fin S → Finset G),
          (∀ s, IsClosed (B s)) ∧
          (∀ s, Group.IsFolnerInvariant K ε (Γ s)) ∧
          (∀ ⦃s₁ s₂ : Fin S⦄ ⦃γ₁ γ₂ : G⦄,
            γ₁ ∈ Γ s₁ → γ₂ ∈ Γ s₂ → (s₁, γ₁) ≠ (s₂, γ₂) →
              Disjoint (γ₁ • B s₁) (γ₂ • B s₂)) ∧
          orbitCapacity G (⋃ s, ⋃ γ ∈ Γ s, γ • B s)ᶜ < ε) := rfl

/-- Equivalence characterization of `PaperLib.Dynamics.HasUniformRokhlinProperty`. -/
theorem hasUniformRokhlinProperty_iff :
    HasUniformRokhlinProperty G X ↔
      ∀ (K : Finset G) {ε : ℝ}, 0 < ε →
        ∃ (S : ℕ) (B : Fin S → Set X) (Γ : Fin S → Finset G),
          (∀ s, IsClosed (B s)) ∧
          (∀ s, Group.IsFolnerInvariant K ε (Γ s)) ∧
          (∀ ⦃s₁ s₂ : Fin S⦄ ⦃γ₁ γ₂ : G⦄,
            γ₁ ∈ Γ s₁ → γ₂ ∈ Γ s₂ → (s₁, γ₁) ≠ (s₂, γ₂) →
              Disjoint (γ₁ • B s₁) (γ₂ • B s₂)) ∧
          orbitCapacity G (⋃ s, ⋃ γ ∈ Γ s, γ • B s)ᶜ < ε := Iff.rfl

end Definitions

/-! ### 2. Basic properties of orbit capacity, small sets, SBP, finite groups, and `ℤ`-actions -/

section OrbitCapacityAndSBP

section GeneralOrbitCapacity

variable {G X : Type*} [Group G] [MulAction G X]

/-- Orbit capacity is nonnegative. -/
theorem orbitCapacity_nonneg (E : Set X) : 0 ≤ orbitCapacity G E :=
  MulAction.upperBanachDensity_nonneg E

/-- Orbit capacity is at most `1`. -/
theorem orbitCapacity_le_one (E : Set X) : orbitCapacity G E ≤ 1 :=
  MulAction.upperBanachDensity_le_one E

/-- The empty set has orbit capacity `0`. -/
@[simp]
theorem orbitCapacity_empty : orbitCapacity G (∅ : Set X) = 0 :=
  MulAction.upperBanachDensity_empty

/-- On an empty space, every subset has orbit capacity `0`. -/
theorem orbitCapacity_of_isEmpty [IsEmpty X] (E : Set X) : orbitCapacity G E = 0 := by
  rw [Subsingleton.elim E ∅, orbitCapacity_empty]

/-- Orbit capacity is monotone under set inclusion (without requiring `[Nonempty X]`). -/
@[gcongr]
theorem orbitCapacity_mono {A B : Set X} (hAB : A ⊆ B) :
    orbitCapacity G A ≤ orbitCapacity G B := by
  by_cases hne : Nonempty X
  · exact MulAction.upperBanachDensity_mono hAB
  · have : IsEmpty X := not_nonempty_iff.mp hne
    simp [orbitCapacity_of_isEmpty]

/-- Orbit capacity is invariant under left translation `g • E`. -/
theorem orbitCapacity_smul_set (g : G) (E : Set X) :
    orbitCapacity G (g • E) = orbitCapacity G E :=
  MulAction.upperBanachDensity_smul_set g E

/-- Finite subadditivity of orbit capacity for discrete amenable groups. -/
theorem orbitCapacity_union_le [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G]
    (A B : Set X) :
    orbitCapacity G (A ∪ B) ≤ orbitCapacity G A + orbitCapacity G B := by
  by_cases hne : Nonempty X
  · exact MulAction.upperBanachDensity_union_le A B
  · have : IsEmpty X := not_nonempty_iff.mp hne
    simp [orbitCapacity_of_isEmpty]

/-- Finite `Finset`-indexed subadditivity of orbit capacity for discrete amenable groups. -/
theorem orbitCapacity_biUnion_finset_le {ι : Type*} [TopologicalSpace G] [DiscreteTopology G]
    [TauCeti.Amenable G] (s : Finset ι) (A : ι → Set X) :
    orbitCapacity G (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, orbitCapacity G (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, Finset.sum_insert ha]
      exact (orbitCapacity_union_le _ _).trans (add_le_add_right ih _)

/-- The empty set is small. -/
@[simp]
theorem isSmallSet_empty : IsSmallSet G (∅ : Set X) :=
  orbitCapacity_empty

/-- On an empty space, every set is small. -/
theorem isSmallSet_of_isEmpty [IsEmpty X] (E : Set X) : IsSmallSet G E :=
  orbitCapacity_of_isEmpty E

/-- Subsets of small sets are small. -/
theorem IsSmallSet.mono {A B : Set X} (hAB : A ⊆ B) (hB : IsSmallSet G B) :
    IsSmallSet G A :=
  le_antisymm ((orbitCapacity_mono hAB).trans_eq hB) (orbitCapacity_nonneg A)

/-- Left translates of small sets are small. -/
theorem IsSmallSet.smul (g : G) {E : Set X} (hE : IsSmallSet G E) :
    IsSmallSet G (g • E) := by
  rw [isSmallSet_iff, orbitCapacity_smul_set, ← isSmallSet_iff]; exact hE

/-- Finite binary unions of small sets are small for discrete amenable groups. -/
theorem IsSmallSet.union [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G]
    {A B : Set X} (hA : IsSmallSet G A) (hB : IsSmallSet G B) :
    IsSmallSet G (A ∪ B) := by
  refine le_antisymm ?_ (orbitCapacity_nonneg _)
  calc
    orbitCapacity G (A ∪ B) ≤ orbitCapacity G A + orbitCapacity G B :=
      orbitCapacity_union_le A B
    _ = 0 := by rw [hA, hB, add_zero]

/-- Finite `Finset`-indexed unions of small sets are small for discrete amenable groups. -/
theorem IsSmallSet.biUnion_finset {ι : Type*} [TopologicalSpace G] [DiscreteTopology G]
    [TauCeti.Amenable G] (s : Finset ι) {A : ι → Set X}
    (hA : ∀ i ∈ s, IsSmallSet G (A i)) :
    IsSmallSet G (⋃ i ∈ s, A i) := by
  refine le_antisymm ?_ (orbitCapacity_nonneg _)
  calc
    orbitCapacity G (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, orbitCapacity G (A i) :=
      orbitCapacity_biUnion_finset_le s A
    _ = 0 := Finset.sum_eq_zero fun i hi ↦ hA i hi

end GeneralOrbitCapacity

section TopologicalProperties

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]

/-- Open-neighborhood characterization of the small boundary property. -/
theorem hasSmallBoundaryProperty_iff_isOpen :
    HasSmallBoundaryProperty G X ↔
      ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
        ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsSmallSet G (frontier V) := by
  constructor
  · intro hsbp x U hU hxU
    obtain ⟨V, hVnhds, hVU, hVsmall⟩ := hsbp x U hU hxU
    exact ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.mpr hVnhds,
      interior_subset.trans hVU, hVsmall.mono frontier_interior_subset⟩
  · intro h x U hU hxU
    obtain ⟨V, hVo, hxV, hVU, hVsmall⟩ := h x U hU hxU
    exact ⟨V, hVo.mem_nhds hxV, hVU, hVsmall⟩

/-- The frontier of `(closure A)ᶜ` is contained in `frontier A`. -/
theorem frontier_compl_closure_subset (A : Set X) :
    frontier (closure A)ᶜ ⊆ frontier A := by
  rw [frontier_compl]
  exact frontier_closure_subset

/-- Continuous left translation commutes with topological frontier. -/
theorem frontier_smul_eq [ContinuousConstSMul G X] (g : G) (A : Set X) :
    frontier (g • A) = g • frontier A := by
  have h := (Homeomorph.smul g : X ≃ₜ X).image_frontier A
  simpa [Homeomorph.smul_apply, Set.image_smul] using h.symm

/-- If `A` has a small frontier, then `interior A` has a small frontier. -/
theorem IsSmallSet.frontier_interior {A : Set X} (hA : IsSmallSet G (frontier A)) :
    IsSmallSet G (frontier (interior A)) :=
  hA.mono frontier_interior_subset

/-- If `A` has a small frontier, then `closure A` has a small frontier. -/
theorem IsSmallSet.frontier_closure {A : Set X} (hA : IsSmallSet G (frontier A)) :
    IsSmallSet G (frontier (closure A)) :=
  hA.mono frontier_closure_subset

/-- If `A` has a small frontier, then `(closure A)ᶜ` has a small frontier. -/
theorem IsSmallSet.frontier_compl_closure {A : Set X} (hA : IsSmallSet G (frontier A)) :
    IsSmallSet G (frontier (closure A)ᶜ) :=
  hA.mono (frontier_compl_closure_subset A)

/-- If `A` has a small frontier, then `g • A` has a small frontier. -/
theorem IsSmallSet.frontier_smul [ContinuousConstSMul G X] (g : G) {A : Set X}
    (hA : IsSmallSet G (frontier A)) :
    IsSmallSet G (frontier (g • A)) := by
  rw [frontier_smul_eq]; exact hA.smul g

private lemma frontier_finset_biUnion_subset {ι : Type*} (s : Finset ι) (A : ι → Set X) :
    frontier (⋃ i ∈ s, A i) ⊆ ⋃ i ∈ s, frontier (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
      simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
      intro x hx
      rcases frontier_union_subset _ _ hx with h | h
      · exact Or.inl h.1
      · exact Or.inr (ih h.2)

section AmenableFrontier

variable [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G]

/-- If `A` and `B` have small frontiers, then `A ∩ B` has a small frontier. -/
theorem IsSmallSet.frontier_inter {A B : Set X}
    (hA : IsSmallSet G (frontier A)) (hB : IsSmallSet G (frontier B)) :
    IsSmallSet G (frontier (A ∩ B)) := by
  refine (hA.union hB).mono ?_
  intro x hx
  rcases frontier_inter_subset A B hx with h | h
  · exact Or.inl h.1
  · exact Or.inr h.2

/-- If `A` and `B` have small frontiers, then `A ∪ B` has a small frontier. -/
theorem IsSmallSet.frontier_union {A B : Set X}
    (hA : IsSmallSet G (frontier A)) (hB : IsSmallSet G (frontier B)) :
    IsSmallSet G (frontier (A ∪ B)) := by
  refine (hA.union hB).mono ?_
  intro x hx
  rcases frontier_union_subset A B hx with h | h
  · exact Or.inl h.1
  · exact Or.inr h.2

/-- The support of an `OpenSmallBoundaryCastle` has a small frontier. -/
theorem OpenSmallBoundaryCastle.isSmallSet_frontier_support [ContinuousConstSMul G X]
    {K : Finset G} {ε : ℝ} (C : OpenSmallBoundaryCastle G X K ε) :
    IsSmallSet G (frontier C.support) := by
  have hfr_sub : frontier C.support ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin C.numTowers)),
        ⋃ s ∈ C.shape i, frontier (s • C.base i) := by
    calc
      frontier C.support = frontier (⋃ i ∈ (Finset.univ : Finset (Fin C.numTowers)),
          ⋃ s ∈ C.shape i, s • C.base i) := by
        simp [OpenSmallBoundaryCastle.support]
      _ ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin C.numTowers)),
            frontier (⋃ s ∈ C.shape i, s • C.base i) :=
        frontier_finset_biUnion_subset _ _
      _ ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin C.numTowers)),
            ⋃ s ∈ C.shape i, frontier (s • C.base i) :=
        Set.iUnion₂_mono fun i _ ↦ frontier_finset_biUnion_subset (C.shape i) _
  refine IsSmallSet.mono hfr_sub ?_
  refine IsSmallSet.biUnion_finset (G := G) Finset.univ fun i _ ↦ ?_
  exact IsSmallSet.biUnion_finset (G := G) (C.shape i) fun s _ ↦
    (C.isSmallSet_frontier_base i).frontier_smul s

end AmenableFrontier

/-- Every zero-dimensional topological space has the small boundary property for every action. -/
theorem HasSmallBoundaryProperty.of_zeroDimensionalSpace [ZeroDimensionalSpace X] :
    HasSmallBoundaryProperty G X := by
  intro x U hUo hxU
  obtain ⟨V, hVc, hxV, hVU⟩ := exists_isClopen_mem_of_isOpen hUo hxU
  refine ⟨V, hVc.isOpen.mem_nhds hxV, hVU, ?_⟩
  rw [hVc.frontier_eq]
  exact isSmallSet_empty

end TopologicalProperties

section FiniteGroup

variable {G X : Type*} [Group G] [MulAction G X]

/-- For a finite group `G`, every nonempty subset `E : Set X` has orbit capacity at least
`1 / Nat.card G`. -/
theorem one_div_card_le_orbitCapacity_of_finite [Finite G] {E : Set X} (hE : E.Nonempty) :
    (1 : ℝ) / (Nat.card G : ℝ) ≤ orbitCapacity G E := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [orbitCapacity_def, MulAction.upperBanachDensity_def]
  refine le_csInf ⟨_, {1}, Finset.singleton_nonempty 1, rfl⟩ ?_
  rintro _ ⟨F, hF, rfl⟩
  obtain ⟨x₀, hx₀⟩ := hE
  have ⟨g₀, hg₀⟩ := hF
  have hle_orb : (1 : ℝ) / (F.card : ℝ) ≤ MulAction.orbitDensity G E F (g₀⁻¹ • x₀) := by
    rw [MulAction.orbitDensity_def]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hmem : g₀ ∈ {g : G | g ∈ F ∧ g • (g₀⁻¹ • x₀) ∈ E} :=
      ⟨hg₀, by simpa [smul_smul] using hx₀⟩
    have hfin : ({g : G | g ∈ F ∧ g • (g₀⁻¹ • x₀) ∈ E} : Set G).Finite :=
      (F.finite_toSet).subset fun _ h ↦ h.1
    exact_mod_cast (Set.ncard_pos hfin).2 ⟨g₀, hmem⟩
  have hbdd : BddAbove (Set.range (MulAction.orbitDensity G E F)) :=
    ⟨1, fun _ ⟨y, hy⟩ ↦ hy ▸ MulAction.orbitDensity_le_one E F y⟩
  have hle_on : (1 : ℝ) / (F.card : ℝ) ≤ MulAction.upperBanachDensityOn G E F := by
    rw [MulAction.upperBanachDensityOn_def]
    exact hle_orb.trans (le_csSup hbdd ⟨g₀⁻¹ • x₀, rfl⟩)
  have hcard : (F.card : ℝ) ≤ (Nat.card G : ℝ) := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Finset.card_le_univ F
  have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.2 hF.card_pos
  exact (div_le_div_of_nonneg_left zero_le_one hFpos hcard).trans hle_on

/-- For a finite group `G`, the only small subset of `X` is `∅`. -/
theorem eq_empty_of_isSmallSet_of_finite [Finite G] {E : Set X} (hE : IsSmallSet G E) :
    E = ∅ := by
  by_contra hne
  have h1 := one_div_card_le_orbitCapacity_of_finite (G := G) (Set.nonempty_iff_ne_empty.2 hne)
  rw [isSmallSet_iff] at hE
  have hpos : (0 : ℝ) < (1 : ℝ) / (Nat.card G : ℝ) := by
    have : 0 < Nat.card G := Nat.card_pos
    positivity
  linarith

/-- For a finite group `G`, `(X, G)` has the small boundary property if and only if `X` is
zero-dimensional (`ZeroDimensionalSpace X`). -/
theorem hasSmallBoundaryProperty_iff_zeroDimensionalSpace_of_finite [Finite G]
    [TopologicalSpace X] :
    HasSmallBoundaryProperty G X ↔ ZeroDimensionalSpace X := by
  constructor
  · intro hsbp
    have hbasis : TopologicalSpace.IsTopologicalBasis {V : Set X | IsClopen V} := by
      refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
        (fun _ hV ↦ hV.isOpen) fun x U hxU hUo ↦ ?_
      obtain ⟨V, hVo, hxV, hVU, hVsmall⟩ :=
        hasSmallBoundaryProperty_iff_isOpen.1 hsbp x U hUo hxU
      have hfr_empty : frontier V = ∅ := eq_empty_of_isSmallSet_of_finite hVsmall
      have hVclopen : IsClopen V := by
        have hcl : closure V ⊆ interior V := Set.sdiff_eq_empty.mp hfr_empty
        exact ⟨closure_subset_iff_isClosed.mp (hcl.trans interior_subset), hVo⟩
      exact ⟨V, hVclopen, hxV, hVU⟩
    refine HasSmallInductiveDimensionLT.succ 0 {V : Set X | IsClopen V} hbasis fun V hV ↦ ?_
    have hemp : IsEmpty (frontier V) := by
      rw [hV.frontier_eq]; exact Set.isEmpty_coe_sort.mpr rfl
    exact HasSmallInductiveDimensionLT.zero
  · intro _
    exact HasSmallBoundaryProperty.of_zeroDimensionalSpace

end FiniteGroup

section ZActionComparison

/-- Every `Multiplicative ℤ` action has orbit capacity equal to the single-map orbit capacity
`_root_.Dynamics.orbitCap` of `x ↦ (Multiplicative.ofAdd 1) • x`. -/
theorem orbitCapacity_multiplicative_int_eq_orbitCap {X : Type*}
    [MulAction (Multiplicative ℤ) X] (E : Set X) :
    orbitCapacity (Multiplicative ℤ) E =
      _root_.Dynamics.orbitCap (fun x : X ↦ (Multiplicative.ofAdd (1 : ℤ)) • x) E := by
  classical
  let T : X → X := fun x ↦ (Multiplicative.ofAdd (1 : ℤ)) • x
  let F : ℕ → Finset (Multiplicative ℤ) :=
    fun n ↦ (Finset.range n).image (fun i : ℕ ↦ Multiplicative.ofAdd (i : ℤ))
  have hT_pow : ∀ (i : ℕ) (x : X), T^[i] x = (Multiplicative.ofAdd (i : ℤ)) • x := by
    intro i x
    induction i with
    | zero => simp [T]
    | succ i ih =>
        dsimp only [T] at ih ⊢
        rw [Function.iterate_succ_apply', ih, ← mul_smul, ← ofAdd_add]
        congr 1
        simp only [Nat.cast_add, Nat.cast_one, add_comm]
  have hF_inj : Function.Injective (fun i : ℕ ↦ Multiplicative.ofAdd (i : ℤ)) :=
    fun i j hij ↦ by simpa using congrArg Multiplicative.toAdd hij
  have hF_card : ∀ n : ℕ, (F n).card = n := fun n ↦ by
    dsimp [F]; rw [Finset.card_image_of_injective _ hF_inj, Finset.card_range]
  have h_orb_eq : ∀ (n : ℕ) (x : X),
      MulAction.orbitDensity (Multiplicative ℤ) E (F n) x =
        _root_.Dynamics.orbitCapSum T E n x / n := by
    intro n x
    rw [MulAction.orbitDensity_def, _root_.Dynamics.orbitCapSum_eq_sum_ite, Finset.sum_boole,
      hF_card n]
    congr 1
    have himg : ((Finset.range n).filter fun i ↦ T^[i] x ∈ E).image
        (fun i : ℕ ↦ Multiplicative.ofAdd (i : ℤ)) =
        (F n).filter (fun g ↦ g • x ∈ E) := by
      ext g
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, F]
      constructor
      · rintro ⟨i, ⟨hi, hTi⟩, rfl⟩
        exact ⟨⟨i, hi, rfl⟩, by simpa [hT_pow i x] using hTi⟩
      · rintro ⟨⟨i, hi, rfl⟩, hg⟩
        exact ⟨i, ⟨hi, by simpa [hT_pow i x] using hg⟩, rfl⟩
    have hcard_filter :
        ((Finset.range n).filter fun i ↦ T^[i] x ∈ E).card =
          ((F n).filter (fun g ↦ g • x ∈ E)).card := by
      rw [← himg, Finset.card_image_of_injective _ hF_inj]
    have hset : {g : Multiplicative ℤ | g ∈ F n ∧ g • x ∈ E} =
        ↑((F n).filter (fun g ↦ g • x ∈ E)) := by
      ext g; simp
    rw [hset, Set.ncard_coe_finset, hcard_filter]
  have h_seq_eq : ∀ n : ℕ,
      MulAction.upperBanachDensityOn (Multiplicative ℤ) E (F n) =
        _root_.Dynamics.orbitCapSeq T E n / n := by
    intro n
    rw [MulAction.upperBanachDensityOn_def, _root_.Dynamics.orbitCapSeq_def]
    by_cases hn0 : n = 0
    · subst hn0
      have horb : ∀ x, MulAction.orbitDensity (Multiplicative ℤ) E (F 0) x = 0 := fun x ↦ by
        simp [MulAction.orbitDensity_def, F]
      simp only [Nat.cast_zero, div_zero, _root_.Dynamics.orbitCapSum_zero]
      by_cases hne : Nonempty X
      · rw [show MulAction.orbitDensity (Multiplicative ℤ) E (F 0) = fun _ ↦ 0 from funext horb,
          Set.range_const, csSup_singleton]
      · have : IsEmpty X := not_nonempty_iff.mp hne
        simp [Set.range_eq_empty]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
      by_cases hne : Nonempty X
      · have hne_rng : (Set.range fun x : X ↦ _root_.Dynamics.orbitCapSum T E n x).Nonempty :=
          ⟨_, Classical.arbitrary X, rfl⟩
        have hbdd : BddAbove (Set.range fun x : X ↦ _root_.Dynamics.orbitCapSum T E n x) :=
          ⟨n, by rintro _ ⟨x, rfl⟩; exact _root_.Dynamics.orbitCapSum_le T E n x⟩
        have hbdd' : BddAbove
            (Set.range fun x : X ↦ MulAction.orbitDensity (Multiplicative ℤ) E (F n) x) :=
          ⟨1, by rintro _ ⟨x, rfl⟩; exact MulAction.orbitDensity_le_one E (F n) x⟩
        refine le_antisymm ?_ ?_
        · refine csSup_le ⟨_, Classical.arbitrary X, rfl⟩ ?_
          rintro _ ⟨x, rfl⟩
          rw [h_orb_eq n x]
          exact div_le_div_of_nonneg_right (le_csSup hbdd ⟨x, rfl⟩) hn_pos.le
        · rw [div_le_iff₀ hn_pos]
          refine csSup_le hne_rng ?_
          rintro _ ⟨x, rfl⟩
          rw [← div_le_iff₀ hn_pos, ← h_orb_eq n x]
          exact le_csSup hbdd' ⟨x, rfl⟩
      · have : IsEmpty X := not_nonempty_iff.mp hne
        simp [Set.range_eq_empty]
  have h_tend := _root_.Dynamics.tendsto_orbitCapSeq_div T E
  rw [show (fun n : ℕ ↦ _root_.Dynamics.orbitCapSeq T E n / n) =
      fun n : ℕ ↦ MulAction.upperBanachDensityOn (Multiplicative ℤ) E (F n) from
      funext (fun n ↦ (h_seq_eq n).symm)] at h_tend
  have h_le : orbitCapacity (Multiplicative ℤ) E ≤ _root_.Dynamics.orbitCap T E := by
    refine ge_of_tendsto h_tend ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [orbitCapacity_def]
    exact MulAction.upperBanachDensity_le_upperBanachDensityOn E
      ⟨Multiplicative.ofAdd (0 : ℤ), Finset.mem_image.2 ⟨0, Finset.mem_range.2 hn, rfl⟩⟩
  have h_ge : _root_.Dynamics.orbitCap T E ≤ orbitCapacity (Multiplicative ℤ) E := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [orbitCapacity_def, MulAction.upperBanachDensity_def]
    have hinf : ∀ F₁ : Finset (Multiplicative ℤ), F₁.Nonempty →
        _root_.Dynamics.orbitCap T E ≤
          MulAction.upperBanachDensityOn (Multiplicative ℤ) E F₁ + δ := by
      intro F₁ hF₁
      let K : Finset (Multiplicative ℤ) := insert 1 F₁
      let M : ℕ := ∑ k ∈ K, k.toAdd.natAbs
      obtain ⟨N, hN⟩ := exists_nat_gt ((M : ℝ) / δ)
      have hN1 : ∀ n ≥ max N 1, Group.IsFolnerInvariant K δ (F n) := by
        intro n hn
        have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_of_max_le_right hn)
        have hnN : N ≤ n := le_of_max_le_left hn
        have hFn_ne : (F n).Nonempty :=
          ⟨Multiplicative.ofAdd (0 : ℤ), Finset.mem_image.2 ⟨0, Finset.mem_range.2 hn_pos, rfl⟩⟩
        rw [Group.isFolnerInvariant_iff]
        refine ⟨hFn_ne, fun _ ↦ ?_⟩
        have h_sub_sdiff : ∀ k ∈ K,
            ((F n \ (k • F n)).card : ℝ) ≤ (k.toAdd.natAbs : ℝ) := by
          intro k _
          let a : ℤ := k.toAdd
          have h_card_le : (F n \ (k • F n)).card ≤ a.natAbs := by
            by_cases ha0 : 0 ≤ a
            · have ha_eq : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha0
              have hsub : (F n \ (k • F n)) ⊆
                  (Finset.range a.natAbs).image (fun i : ℕ ↦ Multiplicative.ofAdd (i : ℤ)) := by
                intro g hg
                rcases Finset.mem_sdiff.1 hg with ⟨hgF, hgnk⟩
                rcases Finset.mem_image.1 hgF with ⟨i, hi, rfl⟩
                rw [Finset.mem_range] at hi
                refine Finset.mem_image.2 ⟨i, Finset.mem_range.2 ?_, rfl⟩
                by_contra hge
                rw [not_lt] at hge
                apply hgnk
                rw [Finset.mem_smul_finset]
                have hja : i - a.natAbs < n := lt_of_le_of_lt (Nat.sub_le i _) hi
                refine ⟨Multiplicative.ofAdd ((i - a.natAbs : ℕ) : ℤ),
                  Finset.mem_image.2 ⟨i - a.natAbs, Finset.mem_range.2 hja, rfl⟩, ?_⟩
                simp only [smul_eq_mul]
                apply Multiplicative.toAdd.injective
                simp only [toAdd_mul, toAdd_ofAdd]
                change a + ↑(i - a.natAbs) = ↑i
                rw [Int.ofNat_sub hge, ha_eq]
                omega
              exact (Finset.card_le_card hsub).trans Finset.card_image_le |>.trans
                (by rw [Finset.card_range])
            · have ha_neg : a < 0 := lt_of_not_ge ha0
              have ha_eq : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos ha_neg.le
              have hsub : (F n \ (k • F n)) ⊆ (Finset.range a.natAbs).image
                  (fun j : ℕ ↦ Multiplicative.ofAdd ((n : ℤ) - 1 - (j : ℤ))) := by
                intro g hg
                rcases Finset.mem_sdiff.1 hg with ⟨hgF, hgnk⟩
                rcases Finset.mem_image.1 hgF with ⟨i, hi, rfl⟩
                rw [Finset.mem_range] at hi
                have hi_ge : n ≤ i + a.natAbs := by
                  by_contra hlt
                  rw [not_le] at hlt
                  apply hgnk
                  rw [Finset.mem_smul_finset]
                  refine ⟨Multiplicative.ofAdd ((i + a.natAbs : ℕ) : ℤ),
                    Finset.mem_image.2 ⟨i + a.natAbs, Finset.mem_range.2 hlt, rfl⟩, ?_⟩
                  simp only [smul_eq_mul]
                  apply Multiplicative.toAdd.injective
                  simp only [toAdd_mul, toAdd_ofAdd]
                  change a + ↑(i + a.natAbs) = ↑i
                  rw [Nat.cast_add, ha_eq]
                  omega
                refine Finset.mem_image.2 ⟨n - 1 - i, Finset.mem_range.2 (by omega), ?_⟩
                congr 1
                have hle : i ≤ n - 1 := Nat.le_pred_of_lt hi
                rw [Int.ofNat_sub hle, Int.ofNat_sub (by omega)]
                omega
              exact (Finset.card_le_card hsub).trans Finset.card_image_le |>.trans
                (by rw [Finset.card_range])
          exact_mod_cast h_card_le
        have h1K : (1 : Multiplicative ℤ) ∈ K := Finset.mem_insert_self 1 F₁
        have hK_ne : K.Nonempty := ⟨1, h1K⟩
        have h_inter_eq : ((⋂ k ∈ K, k • (F n : Set (Multiplicative ℤ))) :
            Set (Multiplicative ℤ)) = ↑(K.inf' hK_ne (fun k ↦ k • F n)) := by
          ext g; simp [Finset.mem_inf', Finset.mem_smul_finset, Set.mem_smul_set]
        have h_sdiff_sub : F n \ K.inf' hK_ne (fun k ↦ k • F n) ⊆
            K.biUnion (fun k ↦ F n \ (k • F n)) := by
          intro g hg
          rw [Finset.mem_sdiff, Finset.mem_inf'] at hg
          push Not at hg
          rcases hg with ⟨hgF, k, hkK, hgnk⟩
          exact Finset.mem_biUnion.2 ⟨k, hkK, Finset.mem_sdiff.2 ⟨hgF, hgnk⟩⟩
        have h_sdiff_card :
            ((F n \ K.inf' hK_ne (fun k ↦ k • F n)).card : ℝ) ≤ (M : ℝ) := by
          have h1 : (F n \ K.inf' hK_ne (fun k ↦ k • F n)).card ≤
              ∑ k ∈ K, (F n \ (k • F n)).card :=
            (Finset.card_le_card h_sdiff_sub).trans Finset.card_biUnion_le
          calc
            ((F n \ K.inf' hK_ne (fun k ↦ k • F n)).card : ℝ)
                ≤ ∑ k ∈ K, ((F n \ (k • F n)).card : ℝ) := by exact_mod_cast h1
            _ ≤ ∑ k ∈ K, (k.toAdd.natAbs : ℝ) := Finset.sum_le_sum h_sub_sdiff
            _ = (M : ℝ) := by simp [M]
        have h_inf_sub : K.inf' hK_ne (fun k ↦ k • F n) ⊆ F n := by
          intro g hg
          rw [Finset.mem_inf'] at hg
          simpa using hg 1 h1K
        have h_card_split :
            ((K.inf' hK_ne (fun k ↦ k • F n)).card : ℝ) +
              ((F n \ K.inf' hK_ne (fun k ↦ k • F n)).card : ℝ) = ((F n).card : ℝ) := by
          have := Finset.card_sdiff_add_card_inter (F n) (K.inf' hK_ne (fun k ↦ k • F n))
          rw [Finset.inter_eq_right.2 h_inf_sub] at this
          have h' : ((F n \ K.inf' hK_ne (fun k ↦ k • F n)).card +
              (K.inf' hK_ne (fun k ↦ k • F n)).card : ℝ) = ((F n).card : ℝ) := by
            exact_mod_cast this
          linarith
        have hM_lt : (M : ℝ) < δ * ((F n).card : ℝ) := by
          rw [hF_card n]
          have hN_lt : (M : ℝ) / δ < (N : ℝ) := hN
          have hn_ge : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
          have hlt : (M : ℝ) / δ < (n : ℝ) := lt_of_lt_of_le hN_lt hn_ge
          linarith [(div_lt_iff₀ hδ).1 hlt]
        rw [h_inter_eq, Set.ncard_coe_finset]
        linarith
      by_cases hne : Nonempty X
      · refine le_of_tendsto h_tend ?_
        filter_upwards [eventually_ge_atTop (max N 1)] with n hn
        exact MulAction.upperBanachDensityOn_le_add_of_isFolnerInvariant E hF₁ (hN1 n hn)
      · have : IsEmpty X := not_nonempty_iff.mp hne
        simp only [_root_.Dynamics.orbitCap_of_isEmpty, MulAction.upperBanachDensityOn_def,
          Set.range_eq_empty, Real.sSup_empty, zero_add]
        exact hδ.le
    rw [← sub_le_iff_le_add]
    refine le_csInf ⟨_, {1}, Finset.singleton_nonempty 1, rfl⟩ ?_
    rintro _ ⟨F₁, hF₁, rfl⟩
    exact sub_le_iff_le_add.2 (hinf F₁ hF₁)
  exact le_antisymm h_le h_ge

/-- Convergence of the Cesàro orbit-capacity averages of `x ↦ (Multiplicative.ofAdd 1) • x` to
`orbitCapacity (Multiplicative ℤ) E`. -/
theorem tendsto_orbitCapSeq_div_eq_orbitCapacity {X : Type*} [MulAction (Multiplicative ℤ) X]
    (E : Set X) :
    Tendsto
      (fun n : ℕ ↦
        _root_.Dynamics.orbitCapSeq (fun x : X ↦ (Multiplicative.ofAdd (1 : ℤ)) • x) E n / n)
      atTop (𝓝 (orbitCapacity (Multiplicative ℤ) E)) := by
  rw [orbitCapacity_multiplicative_int_eq_orbitCap]
  exact _root_.Dynamics.tendsto_orbitCapSeq_div _ E

/-- For a continuous `Multiplicative ℤ` action, the group-action small boundary property
coincides with the single-map small boundary property of `x ↦ (Multiplicative.ofAdd 1) • x`. -/
theorem hasSmallBoundaryProperty_multiplicative_int_iff {X : Type*} [TopologicalSpace X]
    [MulAction (Multiplicative ℤ) X] :
    HasSmallBoundaryProperty (Multiplicative ℤ) X ↔
      _root_.Dynamics.HasSmallBoundaryProperty
        (fun x : X ↦ (Multiplicative.ofAdd (1 : ℤ)) • x) := by
  simp only [hasSmallBoundaryProperty_iff, _root_.Dynamics.hasSmallBoundaryProperty_iff,
    isSmallSet_iff, _root_.Dynamics.isSmallSet_iff,
    orbitCapacity_multiplicative_int_eq_orbitCap]

end ZActionComparison

end OrbitCapacityAndSBP

/-! ### 3. Metric shrinking and small-boundary disjointifying open covers -/

section ShrinkingAndCovers

private lemma isClosed_smulInvariantMeasure {G X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [Group G] [MulAction G X] [ContinuousConstSMul G X] :
    IsClosed {μ : ProbabilityMeasure X | SMulInvariantMeasure G X (μ : Measure X)} := by
  have heq : {μ : ProbabilityMeasure X | SMulInvariantMeasure G X (μ : Measure X)} =
      ⋂ g : G, {μ : ProbabilityMeasure X | ProbabilityMeasure.map μ (g • ·) = μ} := by
    ext μ; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h g ↦ ?_, fun h ↦ ⟨fun g s hs ↦ ?_⟩⟩
    · apply ProbabilityMeasure.toMeasure_injective; rw [ProbabilityMeasure.toMeasure_map]
      ext s hs; rw [Measure.map_apply (continuous_const_smul g).measurable hs]
      exact SMulInvariantMeasure.measure_preimage_smul g hs
    · have hmap := congrArg (fun ρ : ProbabilityMeasure X ↦ (ρ : Measure X) s) (h g)
      rwa [ProbabilityMeasure.toMeasure_map,
        Measure.map_apply (continuous_const_smul g).measurable hs] at hmap
  rw [heq]; exact isClosed_iInter fun g ↦
    isClosed_eq (ProbabilityMeasure.continuous_map (continuous_const_smul g)) continuous_id

/-- **Closed inner approximation of small-boundary open sets**: on a nonempty compact metrizable
space `X`, for any open subset `U ⊆ X` with `IsSmallSet G (frontier U)` and any `δ > 0`, there
exists a closed subset `B ⊆ U` with `orbitCapacity G (U \ B) < δ`. -/
theorem exists_isClosed_subset_orbitCapacity_lt {G X : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [TauCeti.Amenable G] [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [Nonempty X]
    [MulAction G X] [ContinuousConstSMul G X] {U : Set X} (hU : IsOpen U)
    (hfr : IsSmallSet G (frontier U)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : Set X, IsClosed B ∧ B ⊆ U ∧ orbitCapacity G (U \ B) < δ := by
  by_cases hU_univ : U = Set.univ
  · subst hU_univ
    exact ⟨Set.univ, isClosed_univ, Set.Subset.rfl, by simpa using hδ⟩
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  let B : ℕ → Set X := fun n ↦ {x : X | ∀ y ∈ Uᶜ, 1 / ((n : ℝ) + 1) ≤ dist x y}
  have hB_closed : ∀ n, IsClosed (B n) := fun n ↦ by
    have heq : B n = (⋃ y ∈ Uᶜ, Metric.ball y (1 / ((n : ℝ) + 1)))ᶜ := by
      ext x
      simp only [B, Set.mem_compl_iff, Set.mem_iUnion, Metric.mem_ball, Set.mem_ofPred_eq,
        not_exists, not_lt]
    rw [heq]
    exact (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).isClosed_compl
  have hB_sub : ∀ n, B n ⊆ U := fun n x hx ↦ by
    by_contra hxU
    have hle := hx x hxU
    rw [dist_self] at hle
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have hB_mono : Monotone B := fun m n hmn x hx y hy ↦ by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact h1.trans (hx y hy)
  let C : ℕ → Set X := fun n ↦ closure (U \ B n)
  have hC_closed : ∀ n, IsClosed (C n) := fun _ ↦ isClosed_closure
  have hC_anti : Antitone C := fun m n hmn ↦
    closure_mono (Set.sdiff_subset_sdiff_right (hB_mono hmn))
  have hC_iInter : (⋂ n, C n) ⊆ frontier U := by
    intro z hz
    rw [Set.mem_iInter] at hz
    have hz_cl : z ∈ closure U := closure_mono Set.sdiff_subset (hz 0)
    by_contra hz_fr
    have hz_U : z ∈ U := by
      by_contra hznU
      exact hz_fr ⟨hz_cl, by rwa [hU.interior_eq]⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU z hz_U
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hr)
    have hdisj : Disjoint (Metric.ball z (1 / ((n : ℝ) + 1))) (U \ B n) := by
      rw [Set.disjoint_left]
      intro w hw_ball hw_diff
      apply hw_diff.2
      intro y hy
      have hy_dist : r ≤ dist z y := by
        by_contra hlt
        exact hy (hball (by simpa [Metric.mem_ball, dist_comm] using hlt))
      have hzw : dist z w < 1 / ((n : ℝ) + 1) := by
        simpa [Metric.mem_ball, dist_comm] using hw_ball
      have htri : dist z y ≤ dist z w + dist w y := dist_triangle z w y
      have h2n : 2 / ((n : ℝ) + 1) < r := by
        have h1n : 1 / ((n : ℝ) + 1) < r / 2 := by simpa [one_div] using hn
        rw [show (2 : ℝ) / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) by ring]
        linarith
      linarith
    have hzn : z ∉ closure (U \ B n) := by
      rw [Metric.mem_closure_iff]
      push Not
      refine ⟨1 / ((n : ℝ) + 1), by positivity, fun y hy ↦ ?_⟩
      by_contra hlt
      exact Set.disjoint_left.1 hdisj (by simpa [Metric.mem_ball, dist_comm] using hlt) hy
    exact hzn (hz n)
  have h_exists_n : ∃ n : ℕ, ∀ μ : Measure X, IsProbabilityMeasure μ →
      SMulInvariantMeasure G X μ → (μ (C n)).toReal < δ := by
    by_contra hall
    push Not at hall
    choose μ_raw hprob_raw hinv_raw hδ_raw using hall
    let μ : ℕ → ProbabilityMeasure X := fun n ↦ ⟨μ_raw n, hprob_raw n⟩
    obtain ⟨μ₀, -, hcl⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := μ) (by simp)
    have hinv₀ : SMulInvariantMeasure G X (μ₀ : Measure X) :=
      isClosed_smulInvariantMeasure.mem_of_mapClusterPt hcl (Eventually.of_forall hinv_raw)
    let L : Filter ℕ := Filter.comap μ (𝓝 μ₀) ⊓ atTop
    have hL_ne : L.NeBot := Filter.neBot_inf_comap_iff_map'.2 hcl
    have hL_tend : Tendsto μ L (𝓝 μ₀) := tendsto_comap.mono_left inf_le_left
    have hμ₀_ge : ∀ m : ℕ, ENNReal.ofReal δ ≤ (μ₀ : Measure X) (C m) := fun m ↦ by
      have hev : ∀ᶠ n in L, ENNReal.ofReal δ ≤ (μ n : Measure X) (C m) := by
        filter_upwards [tendsto_atTop.1 inf_le_right m] with n hn
        have h1 : ENNReal.ofReal δ ≤ ENNReal.ofReal ((μ_raw n (C n)).toReal) :=
          ENNReal.ofReal_le_ofReal (hδ_raw n)
        rw [ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1
        exact h1.trans (measure_mono (hC_anti hn))
      exact (Filter.limsup_le_limsup hev).trans'
        (le_of_eq (Filter.limsup_const (ENNReal.ofReal δ)).symm)
        |>.trans (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hL_tend (hC_closed m))
    have htend_iInter := MeasureTheory.tendsto_measure_iInter_atTop (μ := (μ₀ : Measure X))
      (fun m ↦ (hC_closed m).measurableSet.nullMeasurableSet) hC_anti
      ⟨0, measure_ne_top _ _⟩
    have h_iInter_ge : ENNReal.ofReal δ ≤ (μ₀ : Measure X) (⋂ m, C m) :=
      ge_of_tendsto htend_iInter (Eventually.of_forall hμ₀_ge)
    have h_fr_zero : (μ₀ : Measure X) (frontier U) = 0 := by
      have hle := MulAction.measure_toReal_le_upperBanachDensity (G := G) (μ₀ : Measure X)
        (isClosed_frontier (s := U)).measurableSet
      rw [← orbitCapacity_def, hfr] at hle
      have h0 : ((μ₀ : Measure X) (frontier U)).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right (measure_ne_top _ _)
    have h_pos : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.2 hδ
    have h_le_zero : (μ₀ : Measure X) (⋂ m, C m) ≤ 0 :=
      (measure_mono hC_iInter).trans_eq h_fr_zero
    exact absurd (h_pos.trans_le (h_iInter_ge.trans h_le_zero)) (lt_irrefl 0)
  obtain ⟨n, hn⟩ := h_exists_n
  obtain ⟨μ, hprob, hinv, heq⟩ :=
    MulAction.exists_smulInvariant_measure_toReal_eq_upperBanachDensity (G := G) (hC_closed n)
  refine ⟨B n, hB_closed n, hB_sub n, ?_⟩
  have hlt_C : orbitCapacity G (C n) < δ := by
    rw [orbitCapacity_def, ← heq]
    exact hn μ hprob hinv
  exact (orbitCapacity_mono (subset_closure : U \ B n ⊆ C n)).trans_lt hlt_C

/-- **Small-boundary disjointifying open covers**: for a free continuous action of a group `G`
on a compact Hausdorff space `X` with SBP, every finite `T : Finset G` admits a finite open
cover `D : Fin M → Set X` with small frontiers such that `{t • D n | t ∈ T}` are pairwise
disjoint for each `n`. -/
theorem exists_isOpen_cover_isSmallSet_frontier_pairwiseDisjoint {G X : Type*} [Group G]
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1)
    (hsbp : HasSmallBoundaryProperty G X) (T : Finset G) :
    ∃ (M : ℕ) (D : Fin M → Set X),
      (∀ n, IsOpen (D n)) ∧
      (⋃ n, D n) = Set.univ ∧
      (∀ n, IsSmallSet G (frontier (D n))) ∧
      ∀ n, (T : Set G).PairwiseDisjoint (fun t ↦ t • D n) := by
  classical
  by_cases hemp : IsEmpty X
  · exact ⟨0, Fin.elim0, fun n ↦ n.elim0, by simp [Set.eq_empty_of_isEmpty],
      fun n ↦ n.elim0, fun n ↦ n.elim0⟩
  by_cases hT1 : T.card ≤ 1
  · refine ⟨1, fun _ ↦ Set.univ, fun _ ↦ isOpen_univ, Set.iUnion_const _,
      fun _ ↦ by simp, fun _ t₁ ht₁ t₂ ht₂ hne ↦ ?_⟩
    exfalso
    exact hne (Finset.card_le_one.1 hT1 t₁ ht₁ t₂ ht₂)
  let pairs : Finset (G × G) := (T ×ˢ T).filter (fun p ↦ p.1 ≠ p.2)
  have hnbhd : ∀ x : X, ∃ D : Set X,
      IsOpen D ∧ x ∈ D ∧ IsSmallSet G (frontier D) ∧
        (T : Set G).PairwiseDisjoint (fun t ↦ t • D) := by
    intro x
    have hsep : ∀ p : G × G, p ∈ pairs →
        ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ p.1 • x ∈ U ∧ p.2 • x ∈ V ∧ Disjoint U V := by
      intro ⟨t₁, t₂⟩ hp
      have hne : t₁ ≠ t₂ := (Finset.mem_filter.1 hp).2
      have hpt : t₁ • x ≠ t₂ • x := by
        intro heq
        apply hne
        have hfix : (t₂⁻¹ * t₁) • x = x := by rw [mul_smul, heq, inv_smul_smul]
        exact eq_of_inv_mul_eq_one (hfree _ x hfix) |>.symm
      exact t2_separation hpt
    choose U V hUo hVo hxU hxV hdisj using hsep
    let O : Set X := ⋂ p : {p : G × G // p ∈ pairs},
      ((p.1.1)⁻¹ • U p.1 p.2) ∩ ((p.1.2)⁻¹ • V p.1 p.2)
    have hOo : IsOpen O :=
      isOpen_iInter_of_finite fun p ↦
        ((hUo p.1 p.2).smul _).inter ((hVo p.1 p.2).smul _)
    have hxO : x ∈ O := by
      rw [Set.mem_iInter]
      rintro ⟨⟨t₁, t₂⟩, hp⟩
      exact ⟨⟨t₁ • x, hxU (t₁, t₂) hp, by simp⟩, ⟨t₂ • x, hxV (t₁, t₂) hp, by simp⟩⟩
    obtain ⟨D, hDo, hxD, hDO, hDsmall⟩ :=
      hasSmallBoundaryProperty_iff_isOpen.1 hsbp x O hOo hxO
    refine ⟨D, hDo, hxD, hDsmall, fun t₁ ht₁ t₂ ht₂ hne ↦ ?_⟩
    have hp : (t₁, t₂) ∈ pairs :=
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ht₁, ht₂⟩, hne⟩
    refine (hdisj (t₁, t₂) hp).mono ?_ ?_
    · rintro y ⟨z, hz, rfl⟩
      have hzO := Set.mem_iInter.1 (hDO hz) ⟨(t₁, t₂), hp⟩
      rcases hzO.1 with ⟨u, hu, hzu⟩
      simpa [← hzu] using hu
    · rintro y ⟨z, hz, rfl⟩
      have hzO := Set.mem_iInter.1 (hDO hz) ⟨(t₁, t₂), hp⟩
      rcases hzO.2 with ⟨v, hv, hzv⟩
      simpa [← hzv] using hv
  choose D_pt hDo_pt hxD_pt hDsmall_pt hDdisj_pt using hnbhd
  obtain ⟨S, hScov⟩ := isCompact_univ.elim_finite_subcover D_pt hDo_pt
    fun x _ ↦ Set.mem_iUnion.2 ⟨x, hxD_pt x⟩
  let e := S.equivFin
  refine ⟨S.card, fun n ↦ D_pt (e.symm n).1, fun n ↦ hDo_pt _, ?_,
    fun n ↦ hDsmall_pt _, fun n ↦ hDdisj_pt _⟩
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨y, hyS, hyD⟩ := Set.mem_iUnion₂.1 (hScov (Set.mem_univ x))
  exact ⟨e ⟨y, hyS⟩, by simpa using hyD⟩

end ShrinkingAndCovers

end PaperLib.Dynamics
