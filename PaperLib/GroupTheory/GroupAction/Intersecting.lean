/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Intersecting Sets and the Erdős–Ko–Rado Property for Group Actions

This module develops intersecting subsets of groups acting on sets, together with maximum
intersecting sets, the Erdős–Ko–Rado (EKR) property, the strict EKR property, and concrete
positive and negative permutation-group witnesses.

1. **Intersecting sets, translations, stabilizer cosets, and equivariant transport**:
   For a group `G` acting on a type `Ω`, a subset `A : Set G` satisfies
   `MulAction.IsIntersecting G Ω A` if every pair `g, h ∈ A` agrees on at least one point of `Ω`,
   equivalently `g⁻¹ * h ∈ MulAction.stabilizer G x` for some `x : Ω`
   (`MulAction.isIntersecting_iff_inv_mul_mem_stabilizer`). Intersecting sets are closed downward
   under inclusion, invariant under both left coset shifts `g • A` and right shifts `(· * g) '' A`
   (or `A * {g}`), and contain every point stabilizer coset; right stabilizer cosets coincide with
   left cosets of shifted stabilizers (`MulAction.image_mul_right_stabilizer_eq_smul`,
   `MulAction.isLeftCoset_stabilizer_iff_isRightCoset_stabilizer`).
2. **Maximum intersecting sets, the EKR property, and the strict EKR property**:
   When `G` is finite, maximum intersecting subsets exist (`MulAction.exists_isMaxIntersecting`) and
   are preserved by left and right translations. We formalize `MulAction.HasEKRProperty` and
   `MulAction.HasStrictEKRProperty`, prove that the strict EKR property implies the EKR property
   (`MulAction.HasStrictEKRProperty.hasEKRProperty`), establish uniform stabilizer cardinality
   bounds and characterizations under `MulAction.IsPretransitive G Ω`
   (`MulAction.hasEKRProperty_iff_forall_stabilizer`,
   `MulAction.HasEKRProperty.card_le_stabilizer`,
   `MulAction.HasStrictEKRProperty.card_eq_stabilizer_of_isMaxIntersecting`,
   `MulAction.hasStrictEKRProperty_iff_of_isPretransitive`), and transport all four predicates
   across equivariant equivalences (`MulAction.IsIntersecting.congr`,
   `MulAction.IsMaxIntersecting.congr`, `MulAction.HasEKRProperty.congr`,
   `MulAction.HasStrictEKRProperty.congr`).
3. **Positive and negative permutation-group witnesses**:
   The natural action of `Equiv.Perm (Fin 3)` on `Fin 3` satisfies the strict EKR property and EKR
   property (`MulAction.hasStrictEKRProperty_perm_fin_three`,
   `MulAction.hasEKRProperty_perm_fin_three`), whereas the intransitive Klein four-subgroup
   `MulAction.kleinFourPermFinSixSubgroup = ⟨(0 1)(2 3), (0 1)(4 5)⟩ ≤ Equiv.Perm (Fin 6)` of order
   `4` acting on `Fin 6` has point stabilizers of order `2` and `Set.univ` intersecting, refuting
   both the EKR and strict EKR properties
   (`MulAction.not_hasEKRProperty_kleinFourPermFinSixSubgroup`,
   `MulAction.not_hasStrictEKRProperty_kleinFourPermFinSixSubgroup`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `MulAction.IsIntersecting`: intersecting subsets of a group `G` acting on `Ω`.
- `MulAction.IsMaxIntersecting`: maximum intersecting subsets over a finite group `G`.
- `MulAction.HasEKRProperty`: the Erdős–Ko–Rado property for a finite group action.
- `MulAction.HasStrictEKRProperty`: the strict Erdős–Ko–Rado property for a finite group action.
- `MulAction.kleinFourPermFinSixSubgroup`: the intransitive Klein four-subgroup
  `⟨(0 1)(2 3), (0 1)(4 5)⟩ ≤ Equiv.Perm (Fin 6)` serving as a non-EKR witness.

## Main results

- `MulAction.isIntersecting_iff_inv_mul_mem_stabilizer`,
  `MulAction.exists_smul_eq_self_of_isIntersecting`, `MulAction.isIntersecting_smul_left_iff`,
  `MulAction.isIntersecting_image_mul_right_iff`, `MulAction.isIntersecting_mul_singleton_iff`,
  `MulAction.IsIntersecting.exists_left_shift_one_mem`: stabilizer-ratio characterization, left
  and right translation invariance, and identity normalization.
- `MulAction.image_mul_right_stabilizer_eq_smul`, `MulAction.stabilizer_mul_singleton_eq_smul`,
  `MulAction.isLeftCoset_stabilizer_iff_isRightCoset_stabilizer`, `MulAction.IsIntersecting.congr`:
  stabilizer coset symmetry and equivariant transport.
- `MulAction.exists_isMaxIntersecting`, `MulAction.hasStrictEKRProperty_iff_rightCoset`,
  `MulAction.HasStrictEKRProperty.hasEKRProperty`, `MulAction.hasEKRProperty_iff_forall_stabilizer`,
  `MulAction.HasEKRProperty.isMaxIntersecting_stabilizer`,
  `MulAction.HasStrictEKRProperty.card_eq_stabilizer_of_isMaxIntersecting`,
  `MulAction.hasStrictEKRProperty_iff_of_isPretransitive`,
  `MulAction.hasStrictEKRProperty_of_forall_one_mem_subset_stabilizer`,
  `MulAction.IsMaxIntersecting.congr`, `MulAction.HasEKRProperty.congr`,
  `MulAction.HasStrictEKRProperty.congr`: existence of maximum intersecting sets, strict-to-EKR
  implication, transitive characterizations, and equivariant invariance.
- `MulAction.hasStrictEKRProperty_perm_fin_three`, `MulAction.hasEKRProperty_perm_fin_three`,
  `MulAction.card_kleinFourPermFinSixSubgroup`,
  `MulAction.isIntersecting_univ_kleinFourPermFinSixSubgroup`,
  `MulAction.card_stabilizer_kleinFourPermFinSixSubgroup`,
  `MulAction.not_hasEKRProperty_kleinFourPermFinSixSubgroup`,
  `MulAction.not_hasStrictEKRProperty_kleinFourPermFinSixSubgroup`: positive and negative witnesses.

## References

- C. Godsil and K. Meagher, *Erdős–Ko–Rado Theorems: Algebraic Approaches*, Cambridge Studies in
  Advanced Mathematics 149, Cambridge University Press (2016), Chapters 1, 13, and 14.
- P. J. Cameron and C. Y. Ku, "Intersecting families of permutations", *European Journal of
  Combinatorics* **24** (2003), no. 7, 881–890.
- P. Erdős, C. Ko, and R. Rado, "Intersection theorems for systems of finite sets", *Quarterly
  Journal of Mathematics* **12** (1961), 313–320.

## Tags

intersecting set, group action, Erdős-Ko-Rado property, strict EKR property, permutation group
-/

public section

open scoped Pointwise

namespace MulAction

/-! ### Intersecting subsets, translation invariance, and stabilizer cosets -/

/-- A subset `A : Set G` is intersecting with respect to the action of `G` on `Ω` if every pair of
elements `g, h ∈ A` agrees on at least one point `x : Ω`. -/
def IsIntersecting (G Ω : Type*) [Group G] [MulAction G Ω] (A : Set G) : Prop :=
  ∀ g ∈ A, ∀ h ∈ A, ∃ x : Ω, g • x = h • x

/-- Definitional unfolding of `MulAction.IsIntersecting`. -/
theorem isIntersecting_def (G Ω : Type*) [Group G] [MulAction G Ω] (A : Set G) :
    IsIntersecting G Ω A = (∀ g ∈ A, ∀ h ∈ A, ∃ x : Ω, g • x = h • x) := by
  rfl

section Intersecting

variable {G Ω : Type*} [Group G] [MulAction G Ω]

/-- Characterization of `MulAction.IsIntersecting` via pairwise point agreement. -/
@[grind =]
theorem isIntersecting_iff {A : Set G} :
    IsIntersecting G Ω A ↔ ∀ g ∈ A, ∀ h ∈ A, ∃ x : Ω, g • x = h • x := by
  rfl

/-- `A : Set G` is intersecting if and only if for all `g, h ∈ A`, the ratio `g⁻¹ * h` lies in some
point stabilizer `stabilizer G x`. -/
theorem isIntersecting_iff_inv_mul_mem_stabilizer {A : Set G} :
    IsIntersecting G Ω A ↔ ∀ g ∈ A, ∀ h ∈ A, ∃ x : Ω, g⁻¹ * h ∈ stabilizer G x := by
  refine ⟨fun hA g hg h hh ↦ ?_, fun hA g hg h hh ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hA g hg h hh
    refine ⟨x, ?_⟩
    rw [mem_stabilizer_iff, mul_smul, ← hx, inv_smul_smul]
  · obtain ⟨x, hx⟩ := hA g hg h hh
    refine ⟨x, ?_⟩
    rw [mem_stabilizer_iff, mul_smul] at hx
    calc
      g • x = g • (g⁻¹ • (h • x)) := by rw [hx]
      _ = h • x := smul_inv_smul g (h • x)

/-- In an intersecting subset `A : Set G` containing `1`, every element `g ∈ A` fixes at least one
point of `Ω`. -/
theorem exists_smul_eq_self_of_isIntersecting {A : Set G} (hA : IsIntersecting G Ω A)
    (h1 : (1 : G) ∈ A) {g : G} (hg : g ∈ A) : ∃ x : Ω, g • x = x := by
  obtain ⟨x, hx⟩ := hA g hg 1 h1
  exact ⟨x, by simpa using hx⟩

/-- Any nonempty intersecting subset `A : Set G` witnesses that `Ω` is nonempty. -/
theorem IsIntersecting.nonempty_of_nonempty {A : Set G} (hA : IsIntersecting G Ω A)
    (hne : A.Nonempty) : Nonempty Ω := by
  obtain ⟨g, hg⟩ := hne
  obtain ⟨x, -⟩ := hA g hg g hg
  exact ⟨x⟩

/-- The empty subset of `G` is always intersecting. -/
@[simp]
theorem isIntersecting_empty : IsIntersecting G Ω (∅ : Set G) := by
  simp [IsIntersecting]

/-- A singleton `{g}` is intersecting if and only if the acted-on type `Ω` is nonempty. -/
@[simp, grind =]
theorem isIntersecting_singleton {g : G} :
    IsIntersecting G Ω ({g} : Set G) ↔ Nonempty Ω := by
  constructor
  · intro h
    exact h.nonempty_of_nonempty (Set.singleton_nonempty g)
  · rintro ⟨x⟩ a ha b hb
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
    exact ⟨x, rfl⟩

/-- Every singleton `{g}` is intersecting when `Ω` is nonempty. -/
theorem isIntersecting_singleton_of_nonempty [Nonempty Ω] (g : G) :
    IsIntersecting G Ω ({g} : Set G) :=
  isIntersecting_singleton.mpr ‹Nonempty Ω›

/-- Any subset of an intersecting set is intersecting. -/
theorem IsIntersecting.subset {A B : Set G} (hB : IsIntersecting G Ω B) (hAB : A ⊆ B) :
    IsIntersecting G Ω A :=
  fun g hg h hh ↦ hB g (hAB hg) h (hAB hh)

/-- Left coset translation `g • A` preserves `MulAction.IsIntersecting`. -/
theorem IsIntersecting.smul_left {A : Set G} (hA : IsIntersecting G Ω A) (g : G) :
    IsIntersecting G Ω (g • A) := by
  intro a ha b hb
  rcases ha with ⟨g₁, hg₁, rfl⟩
  rcases hb with ⟨g₂, hg₂, rfl⟩
  obtain ⟨x, hx⟩ := hA g₁ hg₁ g₂ hg₂
  refine ⟨x, ?_⟩
  change (g * g₁) • x = (g * g₂) • x
  rw [mul_smul, mul_smul, hx]

/-- Left coset translation `g • A` is intersecting if and only if `A` is intersecting. -/
@[simp, grind =]
theorem isIntersecting_smul_left_iff {A : Set G} {g : G} :
    IsIntersecting G Ω (g • A) ↔ IsIntersecting G Ω A :=
  ⟨fun h ↦ by simpa [inv_smul_smul] using h.smul_left g⁻¹, fun h ↦ h.smul_left g⟩

/-- Right translation `(· * g) '' A` preserves `MulAction.IsIntersecting`. -/
theorem IsIntersecting.image_mul_right {A : Set G} (hA : IsIntersecting G Ω A) (g : G) :
    IsIntersecting G Ω ((· * g) '' A) := by
  intro a ha b hb
  rcases ha with ⟨g₁, hg₁, rfl⟩
  rcases hb with ⟨g₂, hg₂, rfl⟩
  obtain ⟨x, hx⟩ := hA g₁ hg₁ g₂ hg₂
  refine ⟨g⁻¹ • x, ?_⟩
  rw [mul_smul, mul_smul, smul_inv_smul, hx]

/-- Right translation `(· * g) '' A` is intersecting if and only if `A` is intersecting. -/
theorem isIntersecting_image_mul_right_iff {A : Set G} {g : G} :
    IsIntersecting G Ω ((· * g) '' A) ↔ IsIntersecting G Ω A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_mul_right g⟩
  have h' := h.image_mul_right g⁻¹
  rwa [Set.image_image, show (fun x : G ↦ x * g * g⁻¹) = id by funext x; simp, Set.image_id] at h'

/-- Pointwise right multiplication `A * {g}` preserves `MulAction.IsIntersecting`. -/
theorem IsIntersecting.mul_singleton {A : Set G} (hA : IsIntersecting G Ω A) (g : G) :
    IsIntersecting G Ω (A * ({g} : Set G)) := by
  rw [Set.mul_singleton]
  exact hA.image_mul_right g

/-- Pointwise right multiplication `A * {g}` is intersecting if and only if `A` is intersecting. -/
@[grind =]
theorem isIntersecting_mul_singleton_iff {A : Set G} {g : G} :
    IsIntersecting G Ω (A * ({g} : Set G)) ↔ IsIntersecting G Ω A := by
  rw [Set.mul_singleton, isIntersecting_image_mul_right_iff]

private lemma card_image_eq {α β : Type*} (f : α → β) (hf : Function.Injective f) (A : Set α) :
    Nat.card ↥(f '' A) = Nat.card A :=
  (Nat.card_congr (Equiv.Set.image f A hf)).symm

private lemma card_smul_set_eq (g : G) (A : Set G) :
    Nat.card ↥(g • A) = Nat.card A := by
  refine Nat.card_congr ?_
  exact
    { toFun := fun a ↦ ⟨g⁻¹ • a.1, Set.mem_smul_set_iff_inv_smul_mem.mp a.2⟩
      invFun := fun a ↦ ⟨g • a.1, Set.smul_mem_smul_set a.2⟩
      left_inv := fun a ↦ Subtype.ext (smul_inv_smul g a.1)
      right_inv := fun a ↦ Subtype.ext (inv_smul_smul g a.1) }

private lemma card_image_mul_right_eq (g : G) (A : Set G) :
    Nat.card ↥((· * g) '' A) = Nat.card A :=
  card_image_eq (· * g) (mul_left_injective g) A

/-- Every nonempty intersecting subset `A : Set G` admits a left translate `x⁻¹ • A` with `x ∈ A`
containing `1`, remaining intersecting, and preserving `Nat.card`. -/
theorem IsIntersecting.exists_left_shift_one_mem {A : Set G} (hA : IsIntersecting G Ω A)
    (hne : A.Nonempty) :
    ∃ x ∈ A, (1 : G) ∈ x⁻¹ • A ∧ IsIntersecting G Ω (x⁻¹ • A) ∧
      Nat.card ↥(x⁻¹ • A) = Nat.card A := by
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, hx, ?_, hA.smul_left x⁻¹, card_smul_set_eq x⁻¹ A⟩
  exact ⟨x, hx, inv_mul_cancel x⟩

/-- Every point stabilizer `stabilizer G x` is an intersecting subset of `G`. -/
theorem isIntersecting_stabilizer (x : Ω) :
    IsIntersecting G Ω (stabilizer G x : Set G) :=
  fun _ hg _ hh ↦ ⟨x, (mem_stabilizer_iff.mp hg).trans (mem_stabilizer_iff.mp hh).symm⟩

/-- Every left coset `g • stabilizer G x` of a point stabilizer is intersecting. -/
theorem isIntersecting_smul_stabilizer (g : G) (x : Ω) :
    IsIntersecting G Ω (g • (stabilizer G x : Set G)) :=
  (isIntersecting_stabilizer x).smul_left g

/-- Every right coset `(· * g) '' stabilizer G x` of a point stabilizer is intersecting. -/
theorem isIntersecting_image_mul_right_stabilizer (g : G) (x : Ω) :
    IsIntersecting G Ω ((· * g) '' (stabilizer G x : Set G)) :=
  (isIntersecting_stabilizer x).image_mul_right g

/-- Right cosets of point stabilizers are left cosets of shifted point stabilizers:
`(· * g) '' stabilizer G x = g • stabilizer G (g⁻¹ • x)`. -/
theorem image_mul_right_stabilizer_eq_smul (g : G) (x : Ω) :
    (· * g) '' (stabilizer G x : Set G) = g • (stabilizer G (g⁻¹ • x) : Set G) := by
  ext k
  rw [Set.mem_image, Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [SetLike.mem_coe, mem_stabilizer_iff]
    calc
      (g⁻¹ • (s * g)) • (g⁻¹ • x) = (g⁻¹ * (s * g)) • (g⁻¹ • x) := rfl
      _ = g⁻¹ • (s • (g • (g⁻¹ • x))) := by simp [mul_smul]
      _ = g⁻¹ • (s • x) := by rw [smul_inv_smul]
      _ = g⁻¹ • x := by rw [mem_stabilizer_iff.mp hs]
  · intro hk
    refine ⟨g * (g⁻¹ * k) * g⁻¹, ?_, by group⟩
    rw [SetLike.mem_coe, mem_stabilizer_iff]
    have hk' : (g⁻¹ * k) • (g⁻¹ • x) = g⁻¹ • x := mem_stabilizer_iff.mp hk
    calc
      (g * (g⁻¹ * k) * g⁻¹) • x = g • ((g⁻¹ * k) • (g⁻¹ • x)) := by simp [mul_smul]
      _ = g • (g⁻¹ • x) := by rw [hk']
      _ = x := smul_inv_smul g x

/-- Pointwise right coset identity `stabilizer G x * {g} = g • stabilizer G (g⁻¹ • x)`. -/
theorem stabilizer_mul_singleton_eq_smul (g : G) (x : Ω) :
    (stabilizer G x : Set G) * ({g} : Set G) = g • (stabilizer G (g⁻¹ • x) : Set G) := by
  rw [Set.mul_singleton, image_mul_right_stabilizer_eq_smul]

/-- A subset `A : Set G` is a left coset of a point stabilizer if and only if it is a right coset of
a point stabilizer. -/
theorem isLeftCoset_stabilizer_iff_isRightCoset_stabilizer {A : Set G} :
    (∃ (g : G) (x : Ω), A = g • (stabilizer G x : Set G)) ↔
      ∃ (g : G) (x : Ω), A = (· * g) '' (stabilizer G x : Set G) := by
  constructor
  · rintro ⟨g, x, rfl⟩
    refine ⟨g, g • x, ?_⟩
    rw [image_mul_right_stabilizer_eq_smul, inv_smul_smul]
  · rintro ⟨g, x, rfl⟩
    exact ⟨g, g⁻¹ • x, image_mul_right_stabilizer_eq_smul g x⟩

/-- Equivariant invariance of `MulAction.IsIntersecting` along a group isomorphism `φ : G ≃* G'` and
a bijection `e : Ω ≃ Ω'` satisfying `e (g • x) = φ g • e x`. -/
theorem IsIntersecting.congr {G' Ω' : Type*} [Group G'] [MulAction G' Ω']
    (φ : G ≃* G') (e : Ω ≃ Ω') (hequiv : ∀ (g : G) (x : Ω), e (g • x) = φ g • e x)
    {A : Set G} :
    IsIntersecting G' Ω' (φ '' A) ↔ IsIntersecting G Ω A := by
  constructor
  · intro hA' g hg h hh
    obtain ⟨x', hx'⟩ := hA' (φ g) ⟨g, hg, rfl⟩ (φ h) ⟨h, hh, rfl⟩
    refine ⟨e.symm x', e.injective ?_⟩
    rw [hequiv, hequiv, e.apply_symm_apply, hx']
  · intro hA g' hg' h' hh'
    rcases hg' with ⟨g, hg, rfl⟩
    rcases hh' with ⟨h, hh, rfl⟩
    obtain ⟨x, hx⟩ := hA g hg h hh
    refine ⟨e x, ?_⟩
    rw [← hequiv, ← hequiv, hx]

end Intersecting

/-! ### Maximum intersecting sets, the EKR property, and the strict EKR property -/

private lemma card_toFinset_eq_nat_card {G : Type*} [Finite G] (S : Set G) :
    (Set.toFinite S).toFinset.card = Nat.card S := by
  classical
  have : Fintype S := (Set.toFinite S).fintype
  rw [Set.Finite.card_toFinset, Nat.card_eq_fintype_card]

/-- A subset `A : Set G` of a finite group `G` acting on `Ω` is a maximum intersecting set if `A` is
intersecting and every intersecting subset `B : Set G` satisfies `Nat.card B ≤ Nat.card A`. -/
def IsMaxIntersecting (G Ω : Type*) [Group G] [MulAction G Ω] [Finite G] (A : Set G) : Prop :=
  IsIntersecting G Ω A ∧
    ∀ B : Set G, IsIntersecting G Ω B →
      (Set.toFinite B).toFinset.card ≤ (Set.toFinite A).toFinset.card

/-- Definitional unfolding of `MulAction.IsMaxIntersecting`. -/
theorem isMaxIntersecting_def (G Ω : Type*) [Group G] [MulAction G Ω] [Finite G] (A : Set G) :
    IsMaxIntersecting G Ω A =
      (IsIntersecting G Ω A ∧ ∀ B : Set G, IsIntersecting G Ω B → Nat.card B ≤ Nat.card A) := by
  simp only [IsMaxIntersecting, card_toFinset_eq_nat_card]

/-- A finite group `G` acting on `Ω` has the Erdős–Ko–Rado (EKR) property if every intersecting
subset `A : Set G` has cardinality bounded above by the cardinality of some point stabilizer
`stabilizer G x`. -/
def HasEKRProperty (G Ω : Type*) [Group G] [MulAction G Ω] [Finite G] : Prop :=
  ∀ A : Set G, IsIntersecting G Ω A →
    ∃ x : Ω, (Set.toFinite A).toFinset.card ≤ Nat.card (stabilizer G x)

/-- Definitional unfolding of `MulAction.HasEKRProperty`. -/
theorem hasEKRProperty_def (G Ω : Type*) [Group G] [MulAction G Ω] [Finite G] :
    HasEKRProperty G Ω =
      (∀ A : Set G, IsIntersecting G Ω A → ∃ x : Ω, Nat.card A ≤ Nat.card (stabilizer G x)) := by
  simp only [HasEKRProperty, card_toFinset_eq_nat_card]

/-- A finite group `G` acting on `Ω` has the strict Erdős–Ko–Rado property if every maximum
intersecting subset of `G` is a left coset `g • stabilizer G x` of some point stabilizer. -/
def HasStrictEKRProperty (G Ω : Type*) [Group G] [MulAction G Ω] [Finite G] : Prop :=
  ∀ A : Set G, IsMaxIntersecting G Ω A → ∃ (g : G) (x : Ω), A = g • (stabilizer G x : Set G)

/-- Definitional unfolding of `MulAction.HasStrictEKRProperty`. -/
theorem hasStrictEKRProperty_def (G Ω : Type*) [Group G] [MulAction G Ω] [Finite G] :
    HasStrictEKRProperty G Ω =
      (∀ A : Set G, IsMaxIntersecting G Ω A →
        ∃ (g : G) (x : Ω), A = g • (stabilizer G x : Set G)) := by
  rfl

section EKR

variable {G Ω : Type*} [Group G] [MulAction G Ω]

/-- Characterization of `MulAction.IsMaxIntersecting` via `Nat.card`. -/
@[grind =]
theorem isMaxIntersecting_iff [Finite G] {A : Set G} :
    IsMaxIntersecting G Ω A ↔
      IsIntersecting G Ω A ∧ ∀ B : Set G, IsIntersecting G Ω B → Nat.card B ≤ Nat.card A := by
  rw [isMaxIntersecting_def]

/-- Every maximum intersecting set is intersecting. -/
theorem IsMaxIntersecting.isIntersecting [Finite G] {A : Set G}
    (hA : IsMaxIntersecting G Ω A) : IsIntersecting G Ω A :=
  (isMaxIntersecting_iff.mp hA).1

/-- Every intersecting set has cardinality at most that of any maximum intersecting set. -/
theorem IsMaxIntersecting.card_le [Finite G] {A B : Set G}
    (hA : IsMaxIntersecting G Ω A) (hB : IsIntersecting G Ω B) :
    Nat.card B ≤ Nat.card A :=
  (isMaxIntersecting_iff.mp hA).2 B hB

/-- Left coset translation preserves `MulAction.IsMaxIntersecting`. -/
theorem IsMaxIntersecting.smul_left [Finite G] {A : Set G}
    (hA : IsMaxIntersecting G Ω A) (g : G) :
    IsMaxIntersecting G Ω (g • A) :=
  isMaxIntersecting_iff.mpr
    ⟨hA.isIntersecting.smul_left g,
      fun _ hB ↦ (hA.card_le hB).trans_eq (card_smul_set_eq g A).symm⟩

/-- Left coset translation `g • A` is maximum intersecting if and only if `A` is. -/
@[simp, grind =]
theorem isMaxIntersecting_smul_left_iff [Finite G] {A : Set G} {g : G} :
    IsMaxIntersecting G Ω (g • A) ↔ IsMaxIntersecting G Ω A :=
  ⟨fun h ↦ by simpa [inv_smul_smul] using h.smul_left g⁻¹, fun h ↦ h.smul_left g⟩

/-- Right translation `(· * g) '' A` preserves `MulAction.IsMaxIntersecting`. -/
theorem IsMaxIntersecting.image_mul_right [Finite G] {A : Set G}
    (hA : IsMaxIntersecting G Ω A) (g : G) :
    IsMaxIntersecting G Ω ((· * g) '' A) :=
  isMaxIntersecting_iff.mpr
    ⟨hA.isIntersecting.image_mul_right g,
      fun _ hB ↦ (hA.card_le hB).trans_eq (card_image_mul_right_eq g A).symm⟩

/-- Right translation `(· * g) '' A` is maximum intersecting if and only if `A` is. -/
theorem isMaxIntersecting_image_mul_right_iff [Finite G] {A : Set G} {g : G} :
    IsMaxIntersecting G Ω ((· * g) '' A) ↔ IsMaxIntersecting G Ω A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_mul_right g⟩
  have h' := h.image_mul_right g⁻¹
  rwa [Set.image_image, show (fun x : G ↦ x * g * g⁻¹) = id by funext x; simp, Set.image_id] at h'

/-- Pointwise right multiplication `A * {g}` preserves `MulAction.IsMaxIntersecting`. -/
theorem IsMaxIntersecting.mul_singleton [Finite G] {A : Set G}
    (hA : IsMaxIntersecting G Ω A) (g : G) :
    IsMaxIntersecting G Ω (A * ({g} : Set G)) := by
  rw [Set.mul_singleton]
  exact hA.image_mul_right g

/-- Pointwise right multiplication `A * {g}` is maximum intersecting iff `A` is. -/
@[grind =]
theorem isMaxIntersecting_mul_singleton_iff [Finite G] {A : Set G} {g : G} :
    IsMaxIntersecting G Ω (A * ({g} : Set G)) ↔ IsMaxIntersecting G Ω A := by
  rw [Set.mul_singleton, isMaxIntersecting_image_mul_right_iff]

/-- Every finite group action admits at least one maximum intersecting subset of `G`. -/
theorem exists_isMaxIntersecting [Finite G] :
    ∃ A : Set G, IsMaxIntersecting G Ω A := by
  let S : Set (Set G) := {A : Set G | IsIntersecting G Ω A}
  have hS : S.Finite := Set.toFinite S
  obtain ⟨A, hA_mem, hA_max⟩ :=
    Finset.exists_max_image hS.toFinset (fun B : Set G ↦ Nat.card B)
      ⟨∅, hS.mem_toFinset.mpr isIntersecting_empty⟩
  exact ⟨A, isMaxIntersecting_iff.mpr
    ⟨hS.mem_toFinset.mp hA_mem, fun B hB ↦ hA_max B (hS.mem_toFinset.mpr hB)⟩⟩

/-- Characterization of `MulAction.HasEKRProperty` via `Nat.card`. -/
@[grind =]
theorem hasEKRProperty_iff [Finite G] :
    HasEKRProperty G Ω ↔
      ∀ A : Set G, IsIntersecting G Ω A → ∃ x : Ω, Nat.card A ≤ Nat.card (stabilizer G x) := by
  rw [hasEKRProperty_def]

/-- In a pretransitive group action, all point stabilizers have equal `Nat.card`. -/
theorem card_stabilizer_eq_of_isPretransitive [IsPretransitive G Ω] (x y : Ω) :
    Nat.card (stabilizer G x) = Nat.card (stabilizer G y) := by
  obtain ⟨g, rfl⟩ := IsPretransitive.exists_smul_eq (M := G) x y
  refine Nat.card_congr ?_
  exact
    { toFun := fun s ↦ ⟨g * s.1 * g⁻¹, by
        rw [mem_stabilizer_iff]
        calc
          (g * s.1 * g⁻¹) • (g • x) = g • (s.1 • (g⁻¹ • (g • x))) := by simp [mul_smul]
          _ = g • (s.1 • x) := by rw [inv_smul_smul]
          _ = g • x := by rw [mem_stabilizer_iff.mp s.2]⟩
      invFun := fun t ↦ ⟨g⁻¹ * t.1 * g, by
        rw [mem_stabilizer_iff]
        calc
          (g⁻¹ * t.1 * g) • x = g⁻¹ • (t.1 • (g • x)) := by simp [mul_smul]
          _ = g⁻¹ • (g • x) := by rw [mem_stabilizer_iff.mp t.2]
          _ = x := inv_smul_smul g x⟩
      left_inv := fun s ↦ Subtype.ext (by group)
      right_inv := fun t ↦ Subtype.ext (by group) }

/-- Under `MulAction.IsPretransitive G Ω`, `HasEKRProperty G Ω` bounds `Nat.card A` for every
intersecting subset `A : Set G` against every point stabilizer `stabilizer G x`. -/
theorem HasEKRProperty.card_le_stabilizer [Finite G] [IsPretransitive G Ω]
    (h : HasEKRProperty G Ω) {A : Set G} (hA : IsIntersecting G Ω A) (x : Ω) :
    Nat.card A ≤ Nat.card (stabilizer G x) := by
  obtain ⟨y, hy⟩ := hasEKRProperty_iff.mp h A hA
  exact hy.trans_eq (card_stabilizer_eq_of_isPretransitive y x)

/-- For a transitive action on a nonempty carrier `Ω`, `HasEKRProperty G Ω` holds if and only if
every intersecting subset `A : Set G` satisfies `Nat.card A ≤ Nat.card (stabilizer G x)` for all
`x : Ω`. -/
theorem hasEKRProperty_iff_forall_stabilizer [Finite G] [IsPretransitive G Ω] [Nonempty Ω] :
    HasEKRProperty G Ω ↔
      ∀ A : Set G, IsIntersecting G Ω A → ∀ x : Ω, Nat.card A ≤ Nat.card (stabilizer G x) := by
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  exact ⟨fun h A hA x ↦ h.card_le_stabilizer hA x,
    fun h ↦ hasEKRProperty_iff.mpr fun A hA ↦ ⟨x₀, h A hA x₀⟩⟩

/-- Under `MulAction.IsPretransitive G Ω` and `HasEKRProperty G Ω`, every point stabilizer is a
maximum intersecting subset of `G`. -/
theorem HasEKRProperty.isMaxIntersecting_stabilizer [Finite G] [IsPretransitive G Ω]
    (h : HasEKRProperty G Ω) (x : Ω) :
    IsMaxIntersecting G Ω (stabilizer G x : Set G) :=
  isMaxIntersecting_iff.mpr ⟨isIntersecting_stabilizer x, fun _ hB ↦ h.card_le_stabilizer hB x⟩

/-- Characterization of `MulAction.HasStrictEKRProperty` via stabilizer left cosets. -/
@[grind =]
theorem hasStrictEKRProperty_iff [Finite G] :
    HasStrictEKRProperty G Ω ↔
      ∀ A : Set G, IsMaxIntersecting G Ω A →
        ∃ (g : G) (x : Ω), A = g • (stabilizer G x : Set G) := by
  rfl

/-- `MulAction.HasStrictEKRProperty` is equivalently formulated using right cosets of point
stabilizers. -/
theorem hasStrictEKRProperty_iff_rightCoset [Finite G] :
    HasStrictEKRProperty G Ω ↔
      ∀ A : Set G, IsMaxIntersecting G Ω A →
        ∃ (g : G) (x : Ω), A = (· * g) '' (stabilizer G x : Set G) := by
  simp_rw [hasStrictEKRProperty_iff, isLeftCoset_stabilizer_iff_isRightCoset_stabilizer]

/-- The strict EKR property implies the EKR property for any finite group action. -/
theorem HasStrictEKRProperty.hasEKRProperty [Finite G]
    (h : HasStrictEKRProperty G Ω) : HasEKRProperty G Ω := by
  obtain ⟨M, hM⟩ := exists_isMaxIntersecting (G := G) (Ω := Ω)
  obtain ⟨g, x, hMx⟩ := h M hM
  refine hasEKRProperty_iff.mpr fun A hA ↦ ⟨x, (hM.card_le hA).trans_eq ?_⟩
  rw [hMx, card_smul_set_eq]
  rfl

/-- Under `MulAction.IsPretransitive G Ω`, if `HasStrictEKRProperty G Ω` holds, then every maximum
intersecting subset `A : Set G` has cardinality equal to `Nat.card (stabilizer G x)` for every
`x : Ω`. -/
theorem HasStrictEKRProperty.card_eq_stabilizer_of_isMaxIntersecting [Finite G]
    [IsPretransitive G Ω] (h : HasStrictEKRProperty G Ω) {A : Set G}
    (hA : IsMaxIntersecting G Ω A) (x : Ω) :
    Nat.card A = Nat.card (stabilizer G x) :=
  le_antisymm (h.hasEKRProperty.card_le_stabilizer hA.isIntersecting x)
    (hA.card_le (isIntersecting_stabilizer x))

private lemma smul_stabilizer_eq_self_of_one_mem {g : G} {x : Ω}
    (h1 : (1 : G) ∈ g • (stabilizer G x : Set G)) :
    g • (stabilizer G x : Set G) = (stabilizer G x : Set G) := by
  have hg : g ∈ stabilizer G x := by
    obtain ⟨s, hs, hgs⟩ := h1
    have hsinv : g = s⁻¹ := eq_inv_of_mul_eq_one_left hgs
    rw [hsinv]
    exact (stabilizer G x).inv_mem hs
  ext k
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  exact ⟨fun hk ↦ by simpa [mul_assoc] using (stabilizer G x).mul_mem hg hk,
    fun hk ↦ (stabilizer G x).mul_mem ((stabilizer G x).inv_mem hg) hk⟩

private lemma nonempty_of_card_stabilizer_le [Finite G] {A : Set G} {x₀ : Ω}
    (hle : Nat.card ↥(stabilizer G x₀ : Set G) ≤ Nat.card A) :
    A.Nonempty := by
  have hpos₀ : 0 < Nat.card ↥(stabilizer G x₀ : Set G) :=
    @Nat.card_pos ↥(stabilizer G x₀ : Set G) ⟨⟨1, (stabilizer G x₀).one_mem⟩⟩ _
  have hpos : 0 < Nat.card A := hpos₀.trans_le hle
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty.mp hempty] at hpos
  simp at hpos

/-- For a transitive action of a finite group `G` on a nonempty carrier `Ω`, `HasStrictEKRProperty`
holds if and only if `HasEKRProperty G Ω` holds and every intersecting subset `A : Set G` containing
`1` of stabilizer cardinality equals a point stabilizer. -/
theorem hasStrictEKRProperty_iff_of_isPretransitive [Finite G] [IsPretransitive G Ω]
    [Nonempty Ω] :
    HasStrictEKRProperty G Ω ↔
      HasEKRProperty G Ω ∧
        ∀ A : Set G, IsIntersecting G Ω A → (1 : G) ∈ A →
          (∀ x : Ω, Nat.card A = Nat.card (stabilizer G x)) →
          ∃ x : Ω, A = (stabilizer G x : Set G) := by
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  constructor
  · intro hStrict
    refine ⟨hStrict.hasEKRProperty, fun A hA h1 hcard ↦ ?_⟩
    have hA_max : IsMaxIntersecting G Ω A := isMaxIntersecting_iff.mpr ⟨hA, fun B hB ↦ by
      rw [hcard x₀]
      exact hStrict.hasEKRProperty.card_le_stabilizer hB x₀⟩
    obtain ⟨g, x, hAx⟩ := hStrict A hA_max
    refine ⟨x, ?_⟩
    rw [hAx] at h1 ⊢
    exact smul_stabilizer_eq_self_of_one_mem h1
  · rintro ⟨hEKR, hStab⟩ A hA_max
    have hcard : ∀ x : Ω, Nat.card A = Nat.card (stabilizer G x) := fun x ↦
      le_antisymm (hEKR.card_le_stabilizer hA_max.isIntersecting x)
        (hA_max.card_le (isIntersecting_stabilizer x))
    have hne : A.Nonempty :=
      nonempty_of_card_stabilizer_le (hA_max.card_le (isIntersecting_stabilizer x₀))
    obtain ⟨g, -, h1, hInt, hcard_shift⟩ := hA_max.isIntersecting.exists_left_shift_one_mem hne
    obtain ⟨x, hx⟩ := hStab (g⁻¹ • A) hInt h1 (fun y ↦ hcard_shift.trans (hcard y))
    refine ⟨g, x, ?_⟩
    rw [← hx, smul_inv_smul]

/-- Sufficient identity-normalized criterion for `MulAction.HasStrictEKRProperty`: if `Ω` is
nonempty and every intersecting subset `A : Set G` containing `1` is contained in some point
stabilizer, then `HasStrictEKRProperty G Ω` holds. -/
theorem hasStrictEKRProperty_of_forall_one_mem_subset_stabilizer [Finite G] [Nonempty Ω]
    (hsub : ∀ A : Set G, IsIntersecting G Ω A → (1 : G) ∈ A →
      ∃ x : Ω, A ⊆ (stabilizer G x : Set G)) :
    HasStrictEKRProperty G Ω := by
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  intro A hA_max
  have hne : A.Nonempty :=
    nonempty_of_card_stabilizer_le (hA_max.card_le (isIntersecting_stabilizer x₀))
  obtain ⟨g, -, h1, hInt, hcard_shift⟩ := hA_max.isIntersecting.exists_left_shift_one_mem hne
  obtain ⟨x, hx_sub⟩ := hsub (g⁻¹ • A) hInt h1
  have hle : Nat.card ↥(stabilizer G x : Set G) ≤ Nat.card ↥(g⁻¹ • A) :=
    (hA_max.card_le (isIntersecting_stabilizer x)).trans_eq hcard_shift.symm
  have heq : g⁻¹ • A = (stabilizer G x : Set G) :=
    Set.eq_of_subset_of_ncard_le hx_sub hle (Set.toFinite _)
  refine ⟨g, x, ?_⟩
  rw [← heq, smul_inv_smul]

private lemma image_equiv_stabilizer_eq {G' Ω' : Type*} [Group G'] [MulAction G' Ω']
    (φ : G ≃* G') (e : Ω ≃ Ω') (hequiv : ∀ (g : G) (x : Ω), e (g • x) = φ g • e x)
    (x : Ω) :
    φ '' (stabilizer G x : Set G) = (stabilizer G' (e x) : Set G') := by
  ext g'
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, mem_stabilizer_iff, ← hequiv, mem_stabilizer_iff.mp hg]
  · intro hg'
    refine ⟨φ.symm g', ?_, φ.apply_symm_apply g'⟩
    rw [SetLike.mem_coe, mem_stabilizer_iff]
    apply e.injective
    rw [hequiv, φ.apply_symm_apply]
    exact mem_stabilizer_iff.mp hg'

private lemma card_stabilizer_congr {G' Ω' : Type*} [Group G'] [MulAction G' Ω']
    (φ : G ≃* G') (e : Ω ≃ Ω') (hequiv : ∀ (g : G) (x : Ω), e (g • x) = φ g • e x)
    (x : Ω) :
    Nat.card (stabilizer G' (e x)) = Nat.card (stabilizer G x) := by
  change Nat.card ↥(stabilizer G' (e x) : Set G') = Nat.card ↥(stabilizer G x : Set G)
  rw [← image_equiv_stabilizer_eq φ e hequiv x]
  exact card_image_eq φ φ.injective (stabilizer G x : Set G)

private lemma symm_equivariant {G' Ω' : Type*} [Group G'] [MulAction G' Ω']
    (φ : G ≃* G') (e : Ω ≃ Ω') (hequiv : ∀ (g : G) (x : Ω), e (g • x) = φ g • e x)
    (g' : G') (x' : Ω') :
    e.symm (g' • x') = φ.symm g' • e.symm x' := by
  apply e.injective
  rw [e.apply_symm_apply, hequiv, φ.apply_symm_apply, e.apply_symm_apply]

/-- Equivariant invariance of `MulAction.IsMaxIntersecting` along `(φ : G ≃* G')` and
`(e : Ω ≃ Ω')`. -/
theorem IsMaxIntersecting.congr {G' Ω' : Type*} [Group G'] [MulAction G' Ω']
    [Finite G] [Finite G']
    (φ : G ≃* G') (e : Ω ≃ Ω') (hequiv : ∀ (g : G) (x : Ω), e (g • x) = φ g • e x)
    {A : Set G} :
    IsMaxIntersecting G' Ω' (φ '' A) ↔ IsMaxIntersecting G Ω A := by
  have hcardA : Nat.card ↥(φ '' A) = Nat.card A := card_image_eq φ φ.injective A
  constructor
  · intro hMax'
    refine isMaxIntersecting_iff.mpr
      ⟨(IsIntersecting.congr φ e hequiv).mp hMax'.isIntersecting, fun B hB ↦ ?_⟩
    have hB' : IsIntersecting G' Ω' (φ '' B) := (IsIntersecting.congr φ e hequiv).mpr hB
    have hcardB : Nat.card ↥(φ '' B) = Nat.card B := card_image_eq φ φ.injective B
    have hle := hMax'.card_le hB'
    omega
  · intro hMax
    refine isMaxIntersecting_iff.mpr
      ⟨(IsIntersecting.congr φ e hequiv).mpr hMax.isIntersecting, fun B' hB' ↦ ?_⟩
    have hsymm := symm_equivariant φ e hequiv
    have hB : IsIntersecting G Ω (φ.symm '' B') :=
      (IsIntersecting.congr φ.symm e.symm hsymm).mpr hB'
    have hcardB' : Nat.card ↥(φ.symm '' B') = Nat.card B' :=
      card_image_eq φ.symm φ.symm.injective B'
    have hle := hMax.card_le hB
    omega

private lemma hasEKRProperty_of_equiv {G' Ω' : Type*} [Group G'] [MulAction G' Ω']
    [Finite G] [Finite G']
    (φ : G ≃* G') (e : Ω ≃ Ω') (hequiv : ∀ (g : G) (x : Ω), e (g • x) = φ g • e x)
    (h1 : HasEKRProperty G Ω) : HasEKRProperty G' Ω' := by
  refine hasEKRProperty_iff.mpr fun A₂ hA₂ ↦ ?_
  have hsymm := symm_equivariant φ e hequiv
  have hInt₁ : IsIntersecting G Ω (φ.symm '' A₂) :=
    (IsIntersecting.congr φ.symm e.symm hsymm).mpr hA₂
  obtain ⟨x₁, hx₁⟩ := hasEKRProperty_iff.mp h1 (φ.symm '' A₂) hInt₁
  refine ⟨e x₁, ?_⟩
  have hcardA : Nat.card ↥(φ.symm '' A₂) = Nat.card A₂ :=
    card_image_eq φ.symm φ.symm.injective A₂
  rw [card_stabilizer_congr φ e hequiv x₁, ← hcardA]
  exact hx₁

/-- Equivariant invariance of `MulAction.HasEKRProperty` along `(φ : G ≃* G')` and
`(e : Ω ≃ Ω')`. -/
theorem HasEKRProperty.congr {G' Ω' : Type*} [Group G'] [MulAction G' Ω']
    [Finite G] [Finite G']
    (φ : G ≃* G') (e : Ω ≃ Ω') (hequiv : ∀ (g : G) (x : Ω), e (g • x) = φ g • e x) :
    HasEKRProperty G Ω ↔ HasEKRProperty G' Ω' :=
  ⟨hasEKRProperty_of_equiv φ e hequiv,
    hasEKRProperty_of_equiv φ.symm e.symm (symm_equivariant φ e hequiv)⟩

private lemma hasStrictEKRProperty_of_equiv {G' Ω' : Type*} [Group G'] [MulAction G' Ω']
    [Finite G] [Finite G']
    (φ : G ≃* G') (e : Ω ≃ Ω') (hequiv : ∀ (g : G) (x : Ω), e (g • x) = φ g • e x)
    (h1 : HasStrictEKRProperty G Ω) : HasStrictEKRProperty G' Ω' := by
  intro A₂ hA₂
  have hsymm := symm_equivariant φ e hequiv
  have hMax₁ : IsMaxIntersecting G Ω (φ.symm '' A₂) :=
    (IsMaxIntersecting.congr φ.symm e.symm hsymm).mpr hA₂
  obtain ⟨g₁, x₁, hcoset⟩ := h1 (φ.symm '' A₂) hMax₁
  refine ⟨φ g₁, e x₁, ?_⟩
  rw [← image_equiv_stabilizer_eq φ e hequiv x₁]
  have hA₂_eq : A₂ = φ '' (φ.symm '' A₂) := by
    ext z
    simp
  rw [hA₂_eq, hcoset]
  ext z
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨φ s, ⟨s, hs, rfl⟩, by simp [map_mul]⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨g₁ * s, ⟨s, hs, rfl⟩, by simp [map_mul]⟩

/-- Equivariant invariance of `MulAction.HasStrictEKRProperty` along `(φ : G ≃* G')` and
`(e : Ω ≃ Ω')`. -/
theorem HasStrictEKRProperty.congr {G' Ω' : Type*} [Group G'] [MulAction G' Ω']
    [Finite G] [Finite G']
    (φ : G ≃* G') (e : Ω ≃ Ω') (hequiv : ∀ (g : G) (x : Ω), e (g • x) = φ g • e x) :
    HasStrictEKRProperty G Ω ↔ HasStrictEKRProperty G' Ω' :=
  ⟨hasStrictEKRProperty_of_equiv φ e hequiv,
    hasStrictEKRProperty_of_equiv φ.symm e.symm (symm_equivariant φ e hequiv)⟩

end EKR

/-! ### Positive and negative permutation-group witnesses -/

section Witnesses

private lemma perm_fin_three_smul_eq_of_intersecting :
    ∀ (g k : Equiv.Perm (Fin 3)) (x : Fin 3),
      g ≠ 1 → g x = x → (∃ y : Fin 3, k y = y) → (∃ z : Fin 3, g z = k z) → k x = x := by
  decide

/-- Positive strict EKR witness: the natural action of `Equiv.Perm (Fin 3)` on `Fin 3` satisfies
`MulAction.HasStrictEKRProperty`. -/
theorem hasStrictEKRProperty_perm_fin_three :
    HasStrictEKRProperty (Equiv.Perm (Fin 3)) (Fin 3) := by
  apply hasStrictEKRProperty_of_forall_one_mem_subset_stabilizer
  intro A hA h1
  classical
  by_cases hne1 : ∃ g ∈ A, g ≠ 1
  · obtain ⟨g, hgA, hg1⟩ := hne1
    obtain ⟨x, hgx⟩ := exists_smul_eq_self_of_isIntersecting hA h1 hgA
    refine ⟨x, fun k hkA ↦ ?_⟩
    obtain ⟨y, hky⟩ := exists_smul_eq_self_of_isIntersecting hA h1 hkA
    obtain ⟨z, hgz⟩ := hA g hgA k hkA
    rw [SetLike.mem_coe, mem_stabilizer_iff]
    exact perm_fin_three_smul_eq_of_intersecting g k x hg1 hgx ⟨y, hky⟩ ⟨z, hgz⟩
  · push Not at hne1
    refine ⟨0, fun k hkA ↦ ?_⟩
    rw [hne1 k hkA]
    exact (stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)).one_mem

/-- Positive EKR witness: the natural action of `Equiv.Perm (Fin 3)` on `Fin 3` satisfies
`MulAction.HasEKRProperty`. -/
theorem hasEKRProperty_perm_fin_three :
    HasEKRProperty (Equiv.Perm (Fin 3)) (Fin 3) :=
  hasStrictEKRProperty_perm_fin_three.hasEKRProperty

private abbrev kleinGen₁ : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 2 3

private abbrev kleinGen₂ : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 4 5

private abbrev kleinGen₃ : Equiv.Perm (Fin 6) := Equiv.swap 2 3 * Equiv.swap 4 5

/-- The intransitive Klein four-subgroup `V₄ = ⟨(0 1)(2 3), (0 1)(4 5)⟩` of `Equiv.Perm (Fin 6)`. -/
def kleinFourPermFinSixSubgroup : Subgroup (Equiv.Perm (Fin 6)) :=
  Subgroup.closure {Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 4 5}

/-- Definitional unfolding of `MulAction.kleinFourPermFinSixSubgroup`. -/
theorem kleinFourPermFinSixSubgroup_def :
    kleinFourPermFinSixSubgroup =
      Subgroup.closure {Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 1 * Equiv.swap 4 5} := by
  rfl

/-- Explicit elementwise characterization of `MulAction.kleinFourPermFinSixSubgroup`. -/
@[simp, grind =]
theorem mem_kleinFourPermFinSixSubgroup_iff {g : Equiv.Perm (Fin 6)} :
    g ∈ kleinFourPermFinSixSubgroup ↔
      g = 1 ∨ g = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
        g = Equiv.swap 0 1 * Equiv.swap 4 5 ∨ g = Equiv.swap 2 3 * Equiv.swap 4 5 := by
  let H : Subgroup (Equiv.Perm (Fin 6)) :=
    { carrier := {k : Equiv.Perm (Fin 6) | k = 1 ∨ k = kleinGen₁ ∨ k = kleinGen₂ ∨ k = kleinGen₃}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
          simp only [Set.mem_ofPred_eq] <;> decide
      inv_mem' := by
        rintro a (rfl | rfl | rfl | rfl) <;>
          simp only [Set.mem_ofPred_eq] <;> decide }
  have hle₁ : kleinFourPermFinSixSubgroup ≤ H := by
    rw [kleinFourPermFinSixSubgroup, Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have hle₂ : H ≤ kleinFourPermFinSixSubgroup := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact kleinFourPermFinSixSubgroup.one_mem
    · exact Subgroup.subset_closure (Or.inl rfl)
    · exact Subgroup.subset_closure (Or.inr rfl)
    · have hmul : kleinGen₁ * kleinGen₂ = kleinGen₃ := by decide
      rw [← hmul]
      exact kleinFourPermFinSixSubgroup.mul_mem
        (Subgroup.subset_closure (Or.inl rfl))
        (Subgroup.subset_closure (Or.inr rfl))
  change g ∈ kleinFourPermFinSixSubgroup ↔ g ∈ H
  rw [le_antisymm hle₁ hle₂]

/-- `MulAction.kleinFourPermFinSixSubgroup` has cardinality `4`. -/
theorem card_kleinFourPermFinSixSubgroup :
    Nat.card kleinFourPermFinSixSubgroup = 4 := by
  let f : Fin 4 → kleinFourPermFinSixSubgroup := fun i ↦
    match i with
    | 0 => ⟨1, mem_kleinFourPermFinSixSubgroup_iff.mpr (Or.inl rfl)⟩
    | 1 => ⟨kleinGen₁, mem_kleinFourPermFinSixSubgroup_iff.mpr (Or.inr (Or.inl rfl))⟩
    | 2 => ⟨kleinGen₂, mem_kleinFourPermFinSixSubgroup_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
    | 3 => ⟨kleinGen₃, mem_kleinFourPermFinSixSubgroup_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hval : (f i).1 = (f j).1 := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> first | rfl | (revert hval; decide)
  have hsurj : Function.Surjective f := by
    rintro ⟨g, hg⟩
    rcases mem_kleinFourPermFinSixSubgroup_iff.mp hg with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm.trans (by simp)

/-- The entire subgroup `Set.univ : Set kleinFourPermFinSixSubgroup` is intersecting under the
natural action on `Fin 6`. -/
theorem isIntersecting_univ_kleinFourPermFinSixSubgroup :
    IsIntersecting kleinFourPermFinSixSubgroup (Fin 6) Set.univ := by
  rw [isIntersecting_iff_inv_mul_mem_stabilizer]
  intro g _ h _
  have hfix : ∀ k ∈ kleinFourPermFinSixSubgroup, ∃ x : Fin 6, k x = x := by
    intro k hk
    rcases mem_kleinFourPermFinSixSubgroup_iff.mp hk with rfl | rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩
  obtain ⟨x, hx⟩ := hfix (g⁻¹ * h).1 (g⁻¹ * h).2
  exact ⟨x, mem_stabilizer_iff.mpr hx⟩

private lemma card_subtype_pair_perm_fin_six {s : Equiv.Perm (Fin 6)}
    (hs_mem : s ∈ kleinFourPermFinSixSubgroup) (hs_ne : s ≠ 1)
    {P : kleinFourPermFinSixSubgroup → Prop}
    (hiff : ∀ k : kleinFourPermFinSixSubgroup, P k ↔ k.1 = 1 ∨ k.1 = s) :
    Nat.card {k : kleinFourPermFinSixSubgroup // P k} = 2 := by
  let f : Fin 2 → {k : kleinFourPermFinSixSubgroup // P k} := fun i ↦
    if i = 0 then ⟨1, (hiff 1).mpr (Or.inl rfl)⟩
    else ⟨⟨s, hs_mem⟩, (hiff ⟨s, hs_mem⟩).mpr (Or.inr rfl)⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hval : (f i).1.1 = (f j).1.1 := congrArg (fun z ↦ z.1.1) hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hs_ne hval.symm)
    · exact False.elim (hs_ne hval)
    · rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨k, hk⟩, hPk⟩
    rcases (hiff ⟨k, hk⟩).mp hPk with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm.trans (by simp)

private lemma card_stabilizer_klein_aux (x : Fin 6) {s : Equiv.Perm (Fin 6)}
    (hs_mem : s ∈ kleinFourPermFinSixSubgroup) (hs_ne : s ≠ 1)
    (hiff : ∀ k ∈ kleinFourPermFinSixSubgroup, k x = x ↔ k = 1 ∨ k = s) :
    Nat.card (stabilizer kleinFourPermFinSixSubgroup x) = 2 :=
  card_subtype_pair_perm_fin_six hs_mem hs_ne fun ⟨k, hk⟩ ↦ by
    rw [mem_stabilizer_iff]
    exact hiff k hk

/-- Every point stabilizer of `MulAction.kleinFourPermFinSixSubgroup` acting on `Fin 6` has
cardinality `2`. -/
theorem card_stabilizer_kleinFourPermFinSixSubgroup (x : Fin 6) :
    Nat.card (stabilizer kleinFourPermFinSixSubgroup x) = 2 := by
  have hg₁ : kleinGen₁ ∈ kleinFourPermFinSixSubgroup :=
    mem_kleinFourPermFinSixSubgroup_iff.mpr (Or.inr (Or.inl rfl))
  have hg₂ : kleinGen₂ ∈ kleinFourPermFinSixSubgroup :=
    mem_kleinFourPermFinSixSubgroup_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hg₃ : kleinGen₃ ∈ kleinFourPermFinSixSubgroup :=
    mem_kleinFourPermFinSixSubgroup_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))
  fin_cases x
  · exact card_stabilizer_klein_aux 0 hg₃ (by decide) fun k hk ↦ by
      rcases mem_kleinFourPermFinSixSubgroup_iff.mp hk with rfl | rfl | rfl | rfl <;> decide
  · exact card_stabilizer_klein_aux 1 hg₃ (by decide) fun k hk ↦ by
      rcases mem_kleinFourPermFinSixSubgroup_iff.mp hk with rfl | rfl | rfl | rfl <;> decide
  · exact card_stabilizer_klein_aux 2 hg₂ (by decide) fun k hk ↦ by
      rcases mem_kleinFourPermFinSixSubgroup_iff.mp hk with rfl | rfl | rfl | rfl <;> decide
  · exact card_stabilizer_klein_aux 3 hg₂ (by decide) fun k hk ↦ by
      rcases mem_kleinFourPermFinSixSubgroup_iff.mp hk with rfl | rfl | rfl | rfl <;> decide
  · exact card_stabilizer_klein_aux 4 hg₁ (by decide) fun k hk ↦ by
      rcases mem_kleinFourPermFinSixSubgroup_iff.mp hk with rfl | rfl | rfl | rfl <;> decide
  · exact card_stabilizer_klein_aux 5 hg₁ (by decide) fun k hk ↦ by
      rcases mem_kleinFourPermFinSixSubgroup_iff.mp hk with rfl | rfl | rfl | rfl <;> decide

/-- Negative EKR witness: the Klein four-subgroup `V₄ = ⟨(0 1)(2 3), (0 1)(4 5)⟩` of
`Equiv.Perm (Fin 6)` acting on `Fin 6` does not satisfy `MulAction.HasEKRProperty`. -/
theorem not_hasEKRProperty_kleinFourPermFinSixSubgroup :
    ¬ HasEKRProperty kleinFourPermFinSixSubgroup (Fin 6) := by
  intro hEKR
  obtain ⟨x, hx⟩ :=
    hasEKRProperty_iff.mp hEKR Set.univ isIntersecting_univ_kleinFourPermFinSixSubgroup
  rw [Nat.card_congr (Equiv.Set.univ kleinFourPermFinSixSubgroup),
    card_kleinFourPermFinSixSubgroup, card_stabilizer_kleinFourPermFinSixSubgroup x] at hx
  omega

/-- Negative strict EKR witness: `MulAction.kleinFourPermFinSixSubgroup` acting on `Fin 6` does not
satisfy `MulAction.HasStrictEKRProperty`. -/
theorem not_hasStrictEKRProperty_kleinFourPermFinSixSubgroup :
    ¬ HasStrictEKRProperty kleinFourPermFinSixSubgroup (Fin 6) :=
  fun h ↦ not_hasEKRProperty_kleinFourPermFinSixSubgroup h.hasEKRProperty

end Witnesses

end MulAction
