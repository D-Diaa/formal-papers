module

public import PaperLib.SetTheory.Descriptive.MarczewskiIdeal
public import Mathlib.Topology.Baire.BaireMeasurable

import PaperLib.Topology.Baire.BanachCategory
import TauCeti.Topology.MetricSpace.Perfect

/-!
# Category Bases

This module formalizes J. C. Morgan II's theory of category bases (`TopologicalSpace.CategoryBase`),
which unifies Baire category in topological spaces, measure-zero ideals, and Marczewski sets
within a single axiomatic framework:

1. **Category bases, regions, singular, meager, abundant, and Baire sets**:
   A category base `(X, 𝒞)` on a nonempty type `X` consists of a family `𝒞 : Set (Set X)` covering
   `X` whose nonempty members (*regions*) satisfy Morgan's disjoint-family dichotomy. We define
   regions (`IsRegion`), singular sets (`IsSingular`), meager sets (`IsMeager`), abundant sets
   (`IsAbundant`), sets abundant everywhere in a region (`IsAbundantEverywhereIn`), Baire sets
   (`IsBaireSet`), Baire bases (`IsBaireBase`), pseudobases (`IsPseudobase`), local countable
   pseudobases (`HasCountablePseudobaseOn`), Baire functions (`IsBaireFunction`), and smallness of
   pairwise disjoint families of regions (`HasSmallDisjointRegions`), together with complete
   `@[simp, grind =]` / `_def` / `_iff` APIs.
2. **Ideal, $\sigma$-ideal, Fundamental Theorem, and Baire-set structure**:
   We establish closure of singular sets under subsets and finite unions, $\sigma$-ideal closure of
   meager sets, union theorems for singular and meager sets supported on pairwise disjoint regions,
   Morgan's Fundamental Theorem (`CategoryBase.IsAbundant.exists_isAbundantEverywhereIn`),
   $\sigma$-algebra closure of Baire sets (`CategoryBase.IsBaireSet.iUnion`), the representation
   $E = (M \setminus F) \cup T$ of Baire sets modulo meager sets
   (`CategoryBase.IsBaireSet.exists_repr`), non-separability by Baire sets of two sets abundant
   everywhere in a common region (`CategoryBase.not_baireSeparable_of_isAbundantEverywhereIn`), and
   Borel preimage measurability of Baire functions
   (`CategoryBase.IsBaireFunction.isBaireSet_preimage_measurableSet`).
3. **Canonical models**:
   We instantiate and characterize the discrete category base (`discreteCategoryBase`), the
   topological open-set category base (`opensCategoryBase`), and the Marczewski perfect-set
   category base (`marczewskiCategoryBase`).

## Main declarations

- `TopologicalSpace.CategoryBase`, `TopologicalSpace.CategoryBase.ext`: Morgan category base
  structure and extensionality.
- `TopologicalSpace.CategoryBase.IsRegion`, `TopologicalSpace.CategoryBase.IsSingular`,
  `TopologicalSpace.CategoryBase.IsMeager`, `TopologicalSpace.CategoryBase.IsAbundant`,
  `TopologicalSpace.CategoryBase.IsAbundantEverywhereIn`,
  `TopologicalSpace.CategoryBase.IsBaireSet`, `TopologicalSpace.CategoryBase.IsBaireBase`,
  `TopologicalSpace.CategoryBase.IsPseudobase`,
  `TopologicalSpace.CategoryBase.HasCountablePseudobaseOn`,
  `TopologicalSpace.CategoryBase.IsBaireFunction`,
  `TopologicalSpace.CategoryBase.HasSmallDisjointRegions`: core predicates and `@[simp]` API.
- `TopologicalSpace.CategoryBase.IsMeager.iUnion`,
  `TopologicalSpace.CategoryBase.isSingular_iUnion_of_pairwiseDisjoint`,
  `TopologicalSpace.CategoryBase.isMeager_iUnion_of_pairwiseDisjoint`,
  `TopologicalSpace.CategoryBase.IsAbundant.exists_isAbundantEverywhereIn`,
  `TopologicalSpace.CategoryBase.IsBaireSet.iUnion`,
  `TopologicalSpace.CategoryBase.IsBaireSet.exists_repr`,
  `TopologicalSpace.CategoryBase.not_baireSeparable_of_isAbundantEverywhereIn`:
  $\sigma$-ideal, Fundamental Theorem, $\sigma$-algebra, and non-separability theorems.
- `TopologicalSpace.discreteCategoryBase`, `TopologicalSpace.opensCategoryBase`,
  `TopologicalSpace.marczewskiCategoryBase`: canonical discrete, topological, and Marczewski
  category bases.
-/

@[expose] public section

namespace TopologicalSpace

section CoreDefinitions

open Set Cardinal
open scoped Cardinal

universe u

/-- A **category base** `(X, 𝒞)` in the sense of J. C. Morgan II on a nonempty type `X`:
`sets` is a family `𝒞` of subsets of `X` covering `X`, whose nonempty members (*regions*) satisfy
Morgan's disjoint-family dichotomy for any nonempty pairwise disjoint family `𝒟` of regions with
`#𝒟 < #𝒞`. -/
structure CategoryBase (X : Type u) [Nonempty X] where
  /-- The underlying family `𝒞` of subsets of `X`. -/
  sets : Set (Set X)
  /-- Every point of `X` belongs to at least one region in `𝒞`. -/
  sUnion_eq_univ : ⋃₀ sets = Set.univ
  /-- If `A` is a region and `A ∩ ⋃₀ 𝒟` contains a region for a nonempty pairwise disjoint family
  `𝒟` of regions with `#𝒟 < #𝒞`, then `A ∩ D` contains a region for some `D ∈ 𝒟`. -/
  exists_inter_region_of_sUnion :
    ∀ ⦃A : Set X⦄, A ∈ sets → A.Nonempty →
    ∀ ⦃𝒟 : Set (Set X)⦄, 𝒟.Nonempty → (∀ D ∈ 𝒟, D ∈ sets ∧ D.Nonempty) →
    𝒟.PairwiseDisjoint id → #𝒟 < #sets →
    (∃ R ∈ sets, R.Nonempty ∧ R ⊆ A ∩ ⋃₀ 𝒟) →
    ∃ D ∈ 𝒟, ∃ R ∈ sets, R.Nonempty ∧ R ⊆ A ∩ D
  /-- If `A` is a region and `A ∩ ⋃₀ 𝒟` contains no region for a nonempty pairwise disjoint family
  `𝒟` of regions with `#𝒟 < #𝒞`, then `A` contains a region disjoint from every `D ∈ 𝒟`. -/
  exists_disjoint_region_of_not_sUnion :
    ∀ ⦃A : Set X⦄, A ∈ sets → A.Nonempty →
    ∀ ⦃𝒟 : Set (Set X)⦄, 𝒟.Nonempty → (∀ D ∈ 𝒟, D ∈ sets ∧ D.Nonempty) →
    𝒟.PairwiseDisjoint id → #𝒟 < #sets →
    (¬ ∃ R ∈ sets, R.Nonempty ∧ R ⊆ A ∩ ⋃₀ 𝒟) →
    ∃ B ∈ sets, B.Nonempty ∧ B ⊆ A ∧ ∀ D ∈ 𝒟, Disjoint B D

/-- Two category bases on `X` with the same family `sets` are equal. -/
@[ext]
theorem CategoryBase.ext {X : Type u} [Nonempty X] {C₁ C₂ : CategoryBase X}
    (h : C₁.sets = C₂.sets) : C₁ = C₂ := by
  cases C₁
  cases C₂
  cases h
  rfl

variable {X : Type u} [Nonempty X] (C : CategoryBase X)

/-- A subset `R ⊆ X` is a **region** of `C` if `R ∈ C.sets` and `R` is nonempty. -/
def CategoryBase.IsRegion (R : Set X) : Prop :=
  R ∈ C.sets ∧ R.Nonempty

/-- Definitional unfolding of `CategoryBase.IsRegion`. -/
lemma CategoryBase.isRegion_def (R : Set X) :
    C.IsRegion R = (R ∈ C.sets ∧ R.Nonempty) := rfl

/-- Characterization of `CategoryBase.IsRegion`. -/
@[simp, grind =]
theorem CategoryBase.isRegion_iff {R : Set X} :
    C.IsRegion R ↔ R ∈ C.sets ∧ R.Nonempty := Iff.rfl

/-- A subset `S ⊆ X` is **singular** in `C` if every region `A` contains a subregion `B ⊆ A`
disjoint from `S`. -/
def CategoryBase.IsSingular (S : Set X) : Prop :=
  ∀ ⦃A : Set X⦄, C.IsRegion A → ∃ B, C.IsRegion B ∧ B ⊆ A ∧ Disjoint B S

/-- Definitional unfolding of `CategoryBase.IsSingular`. -/
lemma CategoryBase.isSingular_def (S : Set X) :
    C.IsSingular S =
      (∀ ⦃A : Set X⦄, C.IsRegion A → ∃ B, C.IsRegion B ∧ B ⊆ A ∧ Disjoint B S) := rfl

/-- Characterization of `CategoryBase.IsSingular`. -/
@[simp, grind =]
theorem CategoryBase.isSingular_iff {S : Set X} :
    C.IsSingular S ↔
      ∀ ⦃A : Set X⦄, C.IsRegion A → ∃ B, C.IsRegion B ∧ B ⊆ A ∧ Disjoint B S := Iff.rfl

/-- A subset `S ⊆ X` is **meager** in `C` if it is a countable union of singular sets. -/
def CategoryBase.IsMeager (S : Set X) : Prop :=
  ∃ f : ℕ → Set X, (∀ n, C.IsSingular (f n)) ∧ S = ⋃ n, f n

/-- Definitional unfolding of `CategoryBase.IsMeager`. -/
lemma CategoryBase.isMeager_def (S : Set X) :
    C.IsMeager S = (∃ f : ℕ → Set X, (∀ n, C.IsSingular (f n)) ∧ S = ⋃ n, f n) := rfl

/-- Characterization of `CategoryBase.IsMeager`. -/
@[simp, grind =]
theorem CategoryBase.isMeager_iff {S : Set X} :
    C.IsMeager S ↔ ∃ f : ℕ → Set X, (∀ n, C.IsSingular (f n)) ∧ S = ⋃ n, f n := Iff.rfl

/-- A subset `S ⊆ X` is **abundant** in `C` if it is not meager in `C`. -/
def CategoryBase.IsAbundant (S : Set X) : Prop :=
  ¬ C.IsMeager S

/-- Definitional unfolding of `CategoryBase.IsAbundant`. -/
lemma CategoryBase.isAbundant_def (S : Set X) :
    C.IsAbundant S = ¬ C.IsMeager S := rfl

/-- Characterization of `CategoryBase.IsAbundant`. -/
@[simp, grind =]
theorem CategoryBase.isAbundant_iff {S : Set X} :
    C.IsAbundant S ↔ ¬ C.IsMeager S := Iff.rfl

/-- A subset `S ⊆ X` is **abundant everywhere in** `D` if `S ∩ B` is abundant for every region
`B ⊆ D`. -/
def CategoryBase.IsAbundantEverywhereIn (S D : Set X) : Prop :=
  ∀ ⦃B : Set X⦄, C.IsRegion B → B ⊆ D → C.IsAbundant (S ∩ B)

/-- Definitional unfolding of `CategoryBase.IsAbundantEverywhereIn`. -/
lemma CategoryBase.isAbundantEverywhereIn_def (S D : Set X) :
    C.IsAbundantEverywhereIn S D =
      (∀ ⦃B : Set X⦄, C.IsRegion B → B ⊆ D → C.IsAbundant (S ∩ B)) := rfl

/-- Characterization of `CategoryBase.IsAbundantEverywhereIn`. -/
@[simp, grind =]
theorem CategoryBase.isAbundantEverywhereIn_iff {S D : Set X} :
    C.IsAbundantEverywhereIn S D ↔
      ∀ ⦃B : Set X⦄, C.IsRegion B → B ⊆ D → C.IsAbundant (S ∩ B) := Iff.rfl

/-- A subset `E ⊆ X` is a **Baire set** in `C` if every region `A` contains a subregion `B ⊆ A`
such that either `E ∩ B` or `Eᶜ ∩ B` is meager. -/
def CategoryBase.IsBaireSet (E : Set X) : Prop :=
  ∀ ⦃A : Set X⦄, C.IsRegion A →
    ∃ B, C.IsRegion B ∧ B ⊆ A ∧ (C.IsMeager (E ∩ B) ∨ C.IsMeager (Eᶜ ∩ B))

/-- Definitional unfolding of `CategoryBase.IsBaireSet`. -/
lemma CategoryBase.isBaireSet_def (E : Set X) :
    C.IsBaireSet E =
      (∀ ⦃A : Set X⦄, C.IsRegion A →
        ∃ B, C.IsRegion B ∧ B ⊆ A ∧ (C.IsMeager (E ∩ B) ∨ C.IsMeager (Eᶜ ∩ B))) := rfl

/-- Characterization of `CategoryBase.IsBaireSet`. -/
@[simp, grind =]
theorem CategoryBase.isBaireSet_iff {E : Set X} :
    C.IsBaireSet E ↔
      ∀ ⦃A : Set X⦄, C.IsRegion A →
        ∃ B, C.IsRegion B ∧ B ⊆ A ∧ (C.IsMeager (E ∩ B) ∨ C.IsMeager (Eᶜ ∩ B)) := Iff.rfl

/-- A category base `C` is a **Baire base** if every region of `C` is abundant. -/
def CategoryBase.IsBaireBase : Prop :=
  ∀ ⦃R : Set X⦄, C.IsRegion R → C.IsAbundant R

/-- Definitional unfolding of `CategoryBase.IsBaireBase`. -/
lemma CategoryBase.isBaireBase_def :
    C.IsBaireBase = (∀ ⦃R : Set X⦄, C.IsRegion R → C.IsAbundant R) := rfl

/-- Characterization of `CategoryBase.IsBaireBase`. -/
@[simp, grind =]
theorem CategoryBase.isBaireBase_iff :
    C.IsBaireBase ↔ ∀ ⦃R : Set X⦄, C.IsRegion R → C.IsAbundant R := Iff.rfl

/-- A subfamily `ℬ` of regions is a **pseudobase** of `C` if every region of `C` contains some
member of `ℬ`. -/
def CategoryBase.IsPseudobase (ℬ : Set (Set X)) : Prop :=
  (∀ B ∈ ℬ, C.IsRegion B) ∧ ∀ ⦃A : Set X⦄, C.IsRegion A → ∃ B ∈ ℬ, B ⊆ A

/-- Definitional unfolding of `CategoryBase.IsPseudobase`. -/
lemma CategoryBase.isPseudobase_def (ℬ : Set (Set X)) :
    C.IsPseudobase ℬ =
      ((∀ B ∈ ℬ, C.IsRegion B) ∧ ∀ ⦃A : Set X⦄, C.IsRegion A → ∃ B ∈ ℬ, B ⊆ A) := rfl

/-- Characterization of `CategoryBase.IsPseudobase`. -/
@[simp, grind =]
theorem CategoryBase.isPseudobase_iff {ℬ : Set (Set X)} :
    C.IsPseudobase ℬ ↔
      (∀ B ∈ ℬ, C.IsRegion B) ∧ ∀ ⦃A : Set X⦄, C.IsRegion A → ∃ B ∈ ℬ, B ⊆ A := Iff.rfl

/-- The induced category base on a region `A` has a **countable pseudobase** if there exists a
countable family `ℬ` of subregions of `A` such that every subregion `R ⊆ A` contains some
`B ∈ ℬ`. -/
def CategoryBase.HasCountablePseudobaseOn (A : Set X) : Prop :=
  ∃ ℬ : Set (Set X), ℬ.Countable ∧ (∀ B ∈ ℬ, C.IsRegion B ∧ B ⊆ A) ∧
    ∀ ⦃R : Set X⦄, C.IsRegion R → R ⊆ A → ∃ B ∈ ℬ, B ⊆ R

/-- Definitional unfolding of `CategoryBase.HasCountablePseudobaseOn`. -/
lemma CategoryBase.hasCountablePseudobaseOn_def (A : Set X) :
    C.HasCountablePseudobaseOn A =
      (∃ ℬ : Set (Set X), ℬ.Countable ∧ (∀ B ∈ ℬ, C.IsRegion B ∧ B ⊆ A) ∧
        ∀ ⦃R : Set X⦄, C.IsRegion R → R ⊆ A → ∃ B ∈ ℬ, B ⊆ R) := rfl

/-- Characterization of `CategoryBase.HasCountablePseudobaseOn`. -/
@[simp, grind =]
theorem CategoryBase.hasCountablePseudobaseOn_iff {A : Set X} :
    C.HasCountablePseudobaseOn A ↔
      ∃ ℬ : Set (Set X), ℬ.Countable ∧ (∀ B ∈ ℬ, C.IsRegion B ∧ B ⊆ A) ∧
        ∀ ⦃R : Set X⦄, C.IsRegion R → R ⊆ A → ∃ B ∈ ℬ, B ⊆ R := Iff.rfl

/-- A function `f : X → Y` into a topological space `Y` is a **Baire function** with respect to
`C` if `f ⁻¹' U` is a Baire set in `C` for every open subset `U ⊆ Y`. -/
def CategoryBase.IsBaireFunction {Y : Type*} [TopologicalSpace Y] (f : X → Y) : Prop :=
  ∀ ⦃U : Set Y⦄, IsOpen U → C.IsBaireSet (f ⁻¹' U)

/-- Definitional unfolding of `CategoryBase.IsBaireFunction`. -/
lemma CategoryBase.isBaireFunction_def {Y : Type*} [TopologicalSpace Y] (f : X → Y) :
    C.IsBaireFunction f = (∀ ⦃U : Set Y⦄, IsOpen U → C.IsBaireSet (f ⁻¹' U)) := rfl

/-- Characterization of `CategoryBase.IsBaireFunction`. -/
@[simp, grind =]
theorem CategoryBase.isBaireFunction_iff {Y : Type*} [TopologicalSpace Y] {f : X → Y} :
    C.IsBaireFunction f ↔ ∀ ⦃U : Set Y⦄, IsOpen U → C.IsBaireSet (f ⁻¹' U) := Iff.rfl

/-- A category base `C` has **small disjoint region families** if every pairwise disjoint family
`𝒟` of regions has cardinality strictly less than `#C.sets`. -/
def CategoryBase.HasSmallDisjointRegions : Prop :=
  ∀ ⦃𝒟 : Set (Set X)⦄, (∀ D ∈ 𝒟, C.IsRegion D) → 𝒟.PairwiseDisjoint id → #𝒟 < #C.sets

/-- Definitional unfolding of `CategoryBase.HasSmallDisjointRegions`. -/
lemma CategoryBase.hasSmallDisjointRegions_def :
    C.HasSmallDisjointRegions =
      (∀ ⦃𝒟 : Set (Set X)⦄, (∀ D ∈ 𝒟, C.IsRegion D) → 𝒟.PairwiseDisjoint id → #𝒟 < #C.sets) :=
  rfl

/-- Characterization of `CategoryBase.HasSmallDisjointRegions`. -/
@[simp, grind =]
theorem CategoryBase.hasSmallDisjointRegions_iff :
    C.HasSmallDisjointRegions ↔
      ∀ ⦃𝒟 : Set (Set X)⦄, (∀ D ∈ 𝒟, C.IsRegion D) → 𝒟.PairwiseDisjoint id → #𝒟 < #C.sets :=
  Iff.rfl

end CoreDefinitions

section BasicIdealAndAlgebra

open Set Cardinal
open scoped Cardinal

universe u

variable {X : Type u} [Nonempty X] {C : CategoryBase X}

/-- Every point `x : X` belongs to some region of `C`. -/
theorem CategoryBase.exists_isRegion_mem (C : CategoryBase X) (x : X) :
    ∃ R, C.IsRegion R ∧ x ∈ R := by
  have hx : x ∈ ⋃₀ C.sets := by
    rw [C.sUnion_eq_univ]
    exact mem_univ x
  obtain ⟨R, hR, hxR⟩ := mem_sUnion.mp hx
  exact ⟨R, ⟨hR, ⟨x, hxR⟩⟩, hxR⟩

/-- Every category base possesses at least one region. -/
theorem CategoryBase.exists_isRegion (C : CategoryBase X) : ∃ R, C.IsRegion R := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨R, hR, _⟩ := C.exists_isRegion_mem x
  exact ⟨R, hR⟩

/-- The underlying family `C.sets` is nonempty. -/
theorem CategoryBase.nonempty_sets (C : CategoryBase X) : C.sets.Nonempty := by
  obtain ⟨R, hR⟩ := C.exists_isRegion
  exact ⟨R, hR.1⟩

/-- `#C.sets` is strictly positive. -/
theorem CategoryBase.card_sets_pos (C : CategoryBase X) : 0 < #C.sets :=
  pos_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr (nonempty_subtype.mpr C.nonempty_sets))

/-- The empty set is singular in every category base. -/
@[grind .]
theorem CategoryBase.isSingular_empty (C : CategoryBase X) : C.IsSingular ∅ :=
  fun _ hA ↦ ⟨_, hA, Subset.rfl, disjoint_empty _⟩

/-- Subsets of singular sets are singular. -/
theorem CategoryBase.IsSingular.mono {S₁ S₂ : Set X} (hS₂ : C.IsSingular S₂) (hsub : S₁ ⊆ S₂) :
    C.IsSingular S₁ := by
  intro A hA
  obtain ⟨B, hB, hBA, hdisj⟩ := hS₂ hA
  exact ⟨B, hB, hBA, hdisj.mono_right hsub⟩

/-- The union of two singular sets is singular. -/
theorem CategoryBase.IsSingular.union {S₁ S₂ : Set X} (hS₁ : C.IsSingular S₁)
    (hS₂ : C.IsSingular S₂) : C.IsSingular (S₁ ∪ S₂) := by
  intro A hA
  obtain ⟨B₁, hB₁, hB₁A, hdisj₁⟩ := hS₁ hA
  obtain ⟨B₂, hB₂, hB₂B₁, hdisj₂⟩ := hS₂ hB₁
  exact ⟨B₂, hB₂, hB₂B₁.trans hB₁A,
    disjoint_union_right.mpr ⟨hdisj₁.mono_left hB₂B₁, hdisj₂⟩⟩

/-- Finite indexed unions of singular sets are singular. -/
theorem CategoryBase.IsSingular.biUnion_finset {ι : Type*} (s : Finset ι) {S : ι → Set X}
    (hS : ∀ i ∈ s, C.IsSingular (S i)) : C.IsSingular (⋃ i ∈ s, S i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using C.isSingular_empty
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hS a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi))

/-- Every singular set is meager. -/
theorem CategoryBase.IsSingular.isMeager {S : Set X} (hS : C.IsSingular S) : C.IsMeager S :=
  ⟨fun _ ↦ S, fun _ ↦ hS, (iUnion_const S).symm⟩

/-- The empty set is meager in every category base. -/
@[grind .]
theorem CategoryBase.isMeager_empty (C : CategoryBase X) : C.IsMeager ∅ :=
  C.isSingular_empty.isMeager

/-- Subsets of meager sets are meager. -/
theorem CategoryBase.IsMeager.mono {S₁ S₂ : Set X} (hS₂ : C.IsMeager S₂) (hsub : S₁ ⊆ S₂) :
    C.IsMeager S₁ := by
  obtain ⟨f, hf, rfl⟩ := hS₂
  refine ⟨fun n ↦ S₁ ∩ f n, fun n ↦ (hf n).mono inter_subset_right, ?_⟩
  rw [← inter_iUnion, inter_eq_left.mpr hsub]

/-- A set is meager if and only if it is contained in a countable union of singular sets. -/
theorem CategoryBase.isMeager_iff_subset_iUnion {S : Set X} :
    C.IsMeager S ↔ ∃ f : ℕ → Set X, (∀ n, C.IsSingular (f n)) ∧ S ⊆ ⋃ n, f n :=
  ⟨fun ⟨f, hf, heq⟩ ↦ ⟨f, hf, heq.subset⟩,
   fun ⟨f, hf, hsub⟩ ↦ CategoryBase.IsMeager.mono ⟨f, hf, rfl⟩ hsub⟩

/-- Countable `ℕ`-indexed unions of meager sets are meager. -/
theorem CategoryBase.IsMeager.iUnion {S : ℕ → Set X} (hS : ∀ n, C.IsMeager (S n)) :
    C.IsMeager (⋃ n, S n) := by
  choose f hf heq using hS
  refine ⟨fun k ↦ f (Nat.unpair k).1 (Nat.unpair k).2,
    fun k ↦ hf (Nat.unpair k).1 (Nat.unpair k).2, ?_⟩
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨n, hxn⟩
    rw [heq n, mem_iUnion] at hxn
    obtain ⟨m, hxm⟩ := hxn
    exact ⟨Nat.pair n m, by simpa [Nat.unpair_pair] using hxm⟩
  · rintro ⟨k, hxk⟩
    refine ⟨(Nat.unpair k).1, ?_⟩
    rw [heq (Nat.unpair k).1, mem_iUnion]
    exact ⟨(Nat.unpair k).2, hxk⟩

/-- Countable indexed unions of meager sets are meager. -/
theorem CategoryBase.IsMeager.biUnion_countable {ι : Type*} {I : Set ι} (hI : I.Countable)
    {S : ι → Set X} (hS : ∀ i ∈ I, C.IsMeager (S i)) : C.IsMeager (⋃ i ∈ I, S i) := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simpa using C.isMeager_empty
  · obtain ⟨g, hg⟩ := hI.exists_surjective hne
    have h_eq : (⋃ i ∈ I, S i) = ⋃ n : ℕ, S (g n).1 := by
      ext x
      simp only [mem_iUnion, exists_prop]
      refine ⟨fun ⟨i, hiI, hxi⟩ ↦ ?_, fun ⟨n, hxn⟩ ↦ ⟨(g n).1, (g n).2, hxn⟩⟩
      obtain ⟨n, hn⟩ := hg ⟨i, hiI⟩
      exact ⟨n, by simpa [hn] using hxi⟩
    rw [h_eq]
    exact CategoryBase.IsMeager.iUnion fun n ↦ hS (g n).1 (g n).2

/-- Finite unions of meager sets are meager. -/
theorem CategoryBase.IsMeager.union {S₁ S₂ : Set X} (hS₁ : C.IsMeager S₁) (hS₂ : C.IsMeager S₂) :
    C.IsMeager (S₁ ∪ S₂) := by
  have heq : S₁ ∪ S₂ = ⋃ n : ℕ, if n = 0 then S₁ else S₂ := by
    ext x
    simp only [mem_union, mem_iUnion]
    refine ⟨?_, ?_⟩
    · rintro (hx₁ | hx₂)
      · exact ⟨0, by simp [hx₁]⟩
      · exact ⟨1, by simp [hx₂]⟩
    · rintro ⟨n, hxn⟩
      split_ifs at hxn with hn
      · exact Or.inl hxn
      · exact Or.inr hxn
  rw [heq]
  exact CategoryBase.IsMeager.iUnion fun n ↦ by
    split_ifs with hn
    · exact hS₁
    · exact hS₂

/-- Set differences with a meager minuend are meager. -/
theorem CategoryBase.IsMeager.sdiff {S₁ S₂ : Set X} (hS₁ : C.IsMeager S₁) :
    C.IsMeager (S₁ \ S₂) :=
  hS₁.mono sdiff_subset

/-- Supersets of abundant sets are abundant. -/
theorem CategoryBase.IsAbundant.mono {S₁ S₂ : Set X} (hS₁ : C.IsAbundant S₁) (hsub : S₁ ⊆ S₂) :
    C.IsAbundant S₂ :=
  fun hS₂ ↦ hS₁ (hS₂.mono hsub)

/-- Every abundant set is nonempty. -/
theorem CategoryBase.IsAbundant.nonempty {S : Set X} (hS : C.IsAbundant S) : S.Nonempty := by
  rw [nonempty_iff_ne_empty]
  rintro rfl
  exact hS C.isMeager_empty

/-- Removing a meager set from an abundant set leaves an abundant set. -/
theorem CategoryBase.IsAbundant.diff_isMeager {S M : Set X} (hS : C.IsAbundant S)
    (hM : C.IsMeager M) : C.IsAbundant (S \ M) := by
  intro hdiff
  have hsub : S ⊆ (S \ M) ∪ M := subset_sdiff_union S M
  exact hS ((hdiff.union hM).mono hsub)

/-- If a countable union is abundant, at least one term is abundant. -/
theorem CategoryBase.IsAbundant.exists_of_iUnion_nat {S : ℕ → Set X}
    (hS : C.IsAbundant (⋃ n, S n)) : ∃ n, C.IsAbundant (S n) := by
  by_contra! h_all
  exact hS (CategoryBase.IsMeager.iUnion fun n ↦ not_not.mp (h_all n))

/-- If `S` is abundant everywhere in a region `D`, then `S` itself is abundant. -/
theorem CategoryBase.IsAbundantEverywhereIn.isAbundant {S D : Set X}
    (hSD : C.IsAbundantEverywhereIn S D) (hD : C.IsRegion D) : C.IsAbundant S :=
  (hSD hD Subset.rfl).mono inter_subset_left

/-- Supersets inherit `IsAbundantEverywhereIn`. -/
theorem CategoryBase.IsAbundantEverywhereIn.mono {S₁ S₂ D : Set X}
    (hS₁ : C.IsAbundantEverywhereIn S₁ D) (hsub : S₁ ⊆ S₂) :
    C.IsAbundantEverywhereIn S₂ D :=
  fun _ hB hBD ↦ (hS₁ hB hBD).mono (fun _ ⟨hx₁, hxB⟩ ↦ ⟨hsub hx₁, hxB⟩)

/-- Passing to a subregion preserves `IsAbundantEverywhereIn`. -/
theorem CategoryBase.IsAbundantEverywhereIn.subregion {S D₁ D₂ : Set X}
    (hS : C.IsAbundantEverywhereIn S D₂) (hsub : D₁ ⊆ D₂) :
    C.IsAbundantEverywhereIn S D₁ :=
  fun _ hB hBD₁ ↦ hS hB (hBD₁.trans hsub)

/-- Removing a meager set preserves `IsAbundantEverywhereIn`. -/
theorem CategoryBase.IsAbundantEverywhereIn.diff_isMeager {S M D : Set X}
    (hS : C.IsAbundantEverywhereIn S D) (hM : C.IsMeager M) :
    C.IsAbundantEverywhereIn (S \ M) D := by
  intro B hB hBD
  have heq : (S \ M) ∩ B = (S ∩ B) \ M := by
    ext x
    simp only [mem_inter_iff, mem_sdiff]
    tauto
  rw [heq]
  exact (hS hB hBD).diff_isMeager hM

/-- In a Baire base, every region is abundant everywhere in itself. -/
theorem CategoryBase.IsBaireBase.isAbundantEverywhereIn_self (hC : C.IsBaireBase) {R : Set X} :
    C.IsAbundantEverywhereIn R R := by
  intro B hB hBR
  rw [inter_eq_right.mpr hBR]
  exact hC hB

/-- Complements of Baire sets are Baire sets. -/
theorem CategoryBase.IsBaireSet.compl {E : Set X} (hE : C.IsBaireSet E) : C.IsBaireSet Eᶜ := by
  intro A hA
  obtain ⟨B, hB, hBA, hcase⟩ := hE hA
  refine ⟨B, hB, hBA, ?_⟩
  simpa only [compl_compl, or_comm] using hcase

/-- Every meager set is a Baire set. -/
theorem CategoryBase.IsMeager.isBaireSet {S : Set X} (hS : C.IsMeager S) : C.IsBaireSet S :=
  fun _ hA ↦ ⟨_, hA, Subset.rfl, Or.inl (hS.mono inter_subset_left)⟩

/-- Every region is a Baire set. -/
theorem CategoryBase.IsRegion.isBaireSet {R : Set X} (hR : C.IsRegion R) : C.IsBaireSet R := by
  intro A hA
  by_cases hcard : 1 < #C.sets
  · by_cases hinter : ∃ B ∈ C.sets, B.Nonempty ∧ B ⊆ A ∩ ⋃₀ ({R} : Set (Set X))
    · obtain ⟨B, hB_mem, hB_ne, hB_sub⟩ := hinter
      rw [sUnion_singleton] at hB_sub
      refine ⟨B, ⟨hB_mem, hB_ne⟩, hB_sub.trans inter_subset_left, Or.inr ?_⟩
      have hemp : Rᶜ ∩ B = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
        exact fun hxR hxB ↦ hxR (hB_sub hxB).2
      rw [hemp]
      exact C.isMeager_empty
    · obtain ⟨B, hB_mem, hB_ne, hBA, hdisj⟩ :=
        C.exists_disjoint_region_of_not_sUnion hA.1 hA.2 (singleton_nonempty R)
          (by rintro D rfl; exact hR) (pairwiseDisjoint_singleton R id)
          (by simpa using hcard) hinter
      refine ⟨B, ⟨hB_mem, hB_ne⟩, hBA, Or.inl ?_⟩
      have hemp : R ∩ B = ∅ := (hdisj R (mem_singleton R)).symm.inter_eq
      rw [hemp]
      exact C.isMeager_empty
  · have hsub : #C.sets ≤ 1 := not_lt.mp hcard
    have hsubsing : C.sets.Subsingleton := by
      have : Subsingleton C.sets := Cardinal.le_one_iff_subsingleton.mp hsub
      exact fun a ha b hb ↦ Subtype.ext_iff.mp (Subsingleton.elim (⟨a, ha⟩ : C.sets) ⟨b, hb⟩)
    have hRA : R = A := hsubsing hR.1 hA.1
    refine ⟨A, hA, Subset.rfl, Or.inr ?_⟩
    have hemp : Rᶜ ∩ A = ∅ := by simp [hRA]
    rw [hemp]
    exact C.isMeager_empty

/-- Two sets both abundant everywhere in a common region `R` cannot be separated by a Baire
set. -/
theorem CategoryBase.not_baireSeparable_of_isAbundantEverywhereIn {A B R : Set X}
    (hR : C.IsRegion R) (hA : C.IsAbundantEverywhereIn A R)
    (hB : C.IsAbundantEverywhereIn B R) :
    ¬ ∃ E : Set X, C.IsBaireSet E ∧ A ⊆ E ∧ Disjoint E B := by
  rintro ⟨E, hE, hAE, hEB⟩
  obtain ⟨B', hB'R, hB'sub, hcase⟩ := hE hR
  rcases hcase with hEB' | hEcB'
  · exact hA hB'R hB'sub (hEB'.mono (fun _ ⟨hxA, hxB'⟩ ↦ ⟨hAE hxA, hxB'⟩))
  · have hBsub : B ⊆ Eᶜ := fun x hxB hxE ↦ Set.disjoint_left.mp hEB hxE hxB
    exact hB hB'R hB'sub (hEcB'.mono (fun _ ⟨hxB, hxB'⟩ ↦ ⟨hBsub hxB, hxB'⟩))

end BasicIdealAndAlgebra

section FundamentalAndBaireStructure

open Set Cardinal Function
open scoped Cardinal

universe u

variable {X : Type u} [Nonempty X] {C : CategoryBase X}

/-- **Disjoint-region union of singular sets**: if `(R i)` is a family of pairwise disjoint
regions in a category base with small disjoint region families and `S i ⊆ R i` is singular for
every `i`, then `⋃ i, S i` is singular. -/
theorem CategoryBase.isSingular_iUnion_of_pairwiseDisjoint
    (hsmall : C.HasSmallDisjointRegions) {ι : Type*} {R S : ι → Set X}
    (hR : ∀ i, C.IsRegion (R i)) (hdisj : Pairwise (Disjoint on R))
    (hSR : ∀ i, S i ⊆ R i) (hS : ∀ i, C.IsSingular (S i)) :
    C.IsSingular (⋃ i, S i) := by
  intro A hA
  let 𝒟 : Set (Set X) := range R
  rcases 𝒟.eq_empty_or_nonempty with hemp | hne
  · have hS_emp : (⋃ i, S i) = ∅ := by
      ext x
      simp only [mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
      intro i _
      have hi : R i ∈ 𝒟 := mem_range_self i
      rw [hemp] at hi
      exact hi
    rw [hS_emp]
    exact ⟨A, hA, Subset.rfl, disjoint_empty A⟩
  · have h𝒟_reg : ∀ D ∈ 𝒟, C.IsRegion D := by
      rintro _ ⟨i, rfl⟩
      exact hR i
    have h𝒟_disj : 𝒟.PairwiseDisjoint id := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne_ij
      exact hdisj fun hij ↦ hne_ij (congrArg R hij)
    have h𝒟_card : #𝒟 < #C.sets := hsmall h𝒟_reg h𝒟_disj
    by_cases hinter : ∃ R₀ ∈ C.sets, R₀.Nonempty ∧ R₀ ⊆ A ∩ ⋃₀ 𝒟
    · obtain ⟨D, ⟨i₀, rfl⟩, R₀, hR₀_mem, hR₀_ne, hR₀_sub⟩ :=
        C.exists_inter_region_of_sUnion hA.1 hA.2 hne h𝒟_reg h𝒟_disj h𝒟_card hinter
      obtain ⟨B, hB, hBR₀, hB_disj⟩ := hS i₀ ⟨hR₀_mem, hR₀_ne⟩
      refine ⟨B, hB, hBR₀.trans (hR₀_sub.trans inter_subset_left), disjoint_iUnion_right.mpr ?_⟩
      intro i
      by_cases hi : i = i₀
      · subst hi
        exact hB_disj
      · have hBRi : B ⊆ R i₀ := hBR₀.trans (hR₀_sub.trans inter_subset_right)
        exact ((hdisj (Ne.symm hi)).mono_left hBRi).mono_right (hSR i)
    · obtain ⟨B, hB_mem, hB_ne, hBA, hB_disj⟩ :=
        C.exists_disjoint_region_of_not_sUnion hA.1 hA.2 hne h𝒟_reg h𝒟_disj h𝒟_card hinter
      refine ⟨B, ⟨hB_mem, hB_ne⟩, hBA, disjoint_iUnion_right.mpr ?_⟩
      intro i
      exact (hB_disj (R i) (mem_range_self i)).mono_right (hSR i)

/-- **Disjoint-region union of meager sets**: if `(R i)` is a family of pairwise disjoint regions
in a category base with small disjoint region families and `S i ⊆ R i` is meager for every `i`,
then `⋃ i, S i` is meager. -/
theorem CategoryBase.isMeager_iUnion_of_pairwiseDisjoint
    (hsmall : C.HasSmallDisjointRegions) {ι : Type*} {R S : ι → Set X}
    (hR : ∀ i, C.IsRegion (R i)) (hdisj : Pairwise (Disjoint on R))
    (hSR : ∀ i, S i ⊆ R i) (hS : ∀ i, C.IsMeager (S i)) :
    C.IsMeager (⋃ i, S i) := by
  choose f hf heq using hS
  have h_eq : (⋃ i, S i) = ⋃ n : ℕ, ⋃ i : ι, (S i ∩ f i n) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨i, hxi⟩
      have hxi' := hxi
      rw [heq i, mem_iUnion] at hxi'
      obtain ⟨n, hxin⟩ := hxi'
      exact ⟨n, i, hxi, hxin⟩
    · rintro ⟨n, i, hxi, _⟩
      exact ⟨i, hxi⟩
  rw [h_eq]
  refine CategoryBase.IsMeager.iUnion fun n ↦ ?_
  exact (CategoryBase.isSingular_iUnion_of_pairwiseDisjoint hsmall hR hdisj
    (fun i ↦ inter_subset_left.trans (hSR i))
    (fun i ↦ (hf i n).mono inter_subset_right)).isMeager

/-- **Fundamental Theorem of Category Bases** (Morgan, Ch. 1, II, F): in a category base with
small disjoint region families, every abundant set is abundant everywhere in some region. -/
theorem CategoryBase.IsAbundant.exists_isAbundantEverywhereIn
    (hsmall : C.HasSmallDisjointRegions) {E : Set X} (hE : C.IsAbundant E) :
    ∃ D, C.IsRegion D ∧ C.IsAbundantEverywhereIn E D := by
  by_contra! h_not
  unfold CategoryBase.IsAbundantEverywhereIn CategoryBase.IsAbundant at h_not
  push Not at h_not
  let ℱ : Set (Set (Set X)) :=
    {𝒟 | (∀ D ∈ 𝒟, C.IsRegion D) ∧ 𝒟.PairwiseDisjoint id ∧ ∀ D ∈ 𝒟, C.IsMeager (E ∩ D)}
  have hzorn : ∃ ℳ, ℳ ∈ ℱ ∧ ∀ 𝒟 ∈ ℱ, ℳ ⊆ 𝒟 → 𝒟 = ℳ := by
    obtain ⟨ℳ, hℳ⟩ := zorn_subset ℱ fun c hc_sub hc_chain ↦ by
      refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun 𝒟 h𝒟 ↦ subset_sUnion_of_mem h𝒟⟩
      · rintro D ⟨𝒟, h𝒟c, hD𝒟⟩
        exact (hc_sub h𝒟c).1 D hD𝒟
      · rintro D₁ ⟨𝒟₁, h𝒟₁c, hD₁⟩ D₂ ⟨𝒟₂, h𝒟₂c, hD₂⟩ hne
        rcases hc_chain.total h𝒟₁c h𝒟₂c with h12 | h21
        · exact (hc_sub h𝒟₂c).2.1 (h12 hD₁) hD₂ hne
        · exact (hc_sub h𝒟₁c).2.1 hD₁ (h21 hD₂) hne
      · rintro D ⟨𝒟, h𝒟c, hD𝒟⟩
        exact (hc_sub h𝒟c).2.2 D hD𝒟
    exact ⟨ℳ, hℳ.prop, fun 𝒟 h𝒟 hsub ↦ hℳ.eq_of_ge h𝒟 hsub⟩
  obtain ⟨ℳ, hℳ_mem, hℳ_max⟩ := hzorn
  have hℳ_part1 : C.IsMeager (⋃ D : ℳ, (E ∩ D.1)) := by
    refine CategoryBase.isMeager_iUnion_of_pairwiseDisjoint hsmall
      (fun D ↦ hℳ_mem.1 D.1 D.2) ?_ (fun _ ↦ inter_subset_right)
      (fun D ↦ hℳ_mem.2.2 D.1 D.2)
    intro D₁ D₂ hne
    exact hℳ_mem.2.1 D₁.2 D₂.2 (fun h ↦ hne (Subtype.ext h))
  have hℳ_sing : C.IsSingular (E \ ⋃₀ ℳ) := by
    intro A hA
    rcases ℳ.eq_empty_or_nonempty with hemp | hne
    · obtain ⟨B, hB, hBA, hEB⟩ := h_not A hA
      have hB_ins : insert B ℳ ∈ ℱ := by
        refine ⟨?_, ?_, ?_⟩
        · rintro D (rfl | hD)
          · exact hB
          · exact hℳ_mem.1 D hD
        · simp [hemp]
        · rintro D (rfl | hD)
          · exact hEB
          · exact hℳ_mem.2.2 D hD
      have heq := hℳ_max (insert B ℳ) hB_ins (subset_insert B ℳ)
      have hBℳ : B ∈ ℳ := heq ▸ mem_insert B ℳ
      rw [hemp] at hBℳ
      exact False.elim hBℳ
    · have hℳ_card : #ℳ < #C.sets := hsmall hℳ_mem.1 hℳ_mem.2.1
      by_cases hinter : ∃ R ∈ C.sets, R.Nonempty ∧ R ⊆ A ∩ ⋃₀ ℳ
      · obtain ⟨D, hDℳ, B, hB_mem, hB_ne, hB_sub⟩ :=
          C.exists_inter_region_of_sUnion hA.1 hA.2 hne hℳ_mem.1 hℳ_mem.2.1 hℳ_card hinter
        refine ⟨B, ⟨hB_mem, hB_ne⟩, hB_sub.trans inter_subset_left, ?_⟩
        rw [disjoint_left]
        intro x hxB hxDiff
        exact hxDiff.2 (mem_sUnion.mpr ⟨D, hDℳ, (hB_sub hxB).2⟩)
      · obtain ⟨B, hB_mem, hB_ne, hBA, hB_disj⟩ :=
          C.exists_disjoint_region_of_not_sUnion hA.1 hA.2 hne hℳ_mem.1 hℳ_mem.2.1 hℳ_card hinter
        obtain ⟨B', hB', hB'B, hEB'⟩ := h_not B ⟨hB_mem, hB_ne⟩
        have hB'_disj : ∀ D ∈ ℳ, Disjoint B' D :=
          fun D hDℳ ↦ (hB_disj D hDℳ).mono_left hB'B
        have hB'_notMem : B' ∉ ℳ := fun hB'ℳ ↦
          hB'.2.ne_empty (disjoint_self.mp (hB'_disj B' hB'ℳ))
        have hB'_ins : insert B' ℳ ∈ ℱ := by
          refine ⟨?_, ?_, ?_⟩
          · rintro D (rfl | hD)
            · exact hB'
            · exact hℳ_mem.1 D hD
          · refine hℳ_mem.2.1.insert fun D hD _ ↦ hB'_disj D hD
          · rintro D (rfl | hD)
            · exact hEB'
            · exact hℳ_mem.2.2 D hD
        have heq := hℳ_max (insert B' ℳ) hB'_ins (subset_insert B' ℳ)
        exact False.elim (hB'_notMem (heq ▸ mem_insert B' ℳ))
  have hE_sub : E ⊆ (E \ ⋃₀ ℳ) ∪ (⋃ D : ℳ, (E ∩ D.1)) := by
    intro x hxE
    by_cases hxM : x ∈ ⋃₀ ℳ
    · obtain ⟨D, hDℳ, hxD⟩ := mem_sUnion.mp hxM
      exact Or.inr (mem_iUnion.mpr ⟨⟨D, hDℳ⟩, hxE, hxD⟩)
    · exact Or.inl ⟨hxE, hxM⟩
  exact hE ((hℳ_sing.isMeager.union hℳ_part1).mono hE_sub)

/-- Local form of the Fundamental Theorem: if `S ∩ A` is abundant for a region `A`, then `S` is
abundant everywhere in some subregion `D ⊆ A`. -/
theorem CategoryBase.IsAbundant.exists_subregion_isAbundantEverywhereIn
    (hsmall : C.HasSmallDisjointRegions) {S A : Set X} (hA : C.IsRegion A)
    (hSA : C.IsAbundant (S ∩ A)) :
    ∃ D, C.IsRegion D ∧ D ⊆ A ∧ C.IsAbundantEverywhereIn S D := by
  obtain ⟨R, hR, hSAR⟩ := hSA.exists_isAbundantEverywhereIn hsmall
  by_cases hcard : 1 < #C.sets
  · by_cases hinter : ∃ D ∈ C.sets, D.Nonempty ∧ D ⊆ R ∩ ⋃₀ ({A} : Set (Set X))
    · obtain ⟨D, hD_mem, hD_ne, hD_sub⟩ := hinter
      rw [sUnion_singleton] at hD_sub
      refine ⟨D, ⟨hD_mem, hD_ne⟩, hD_sub.trans inter_subset_right, fun B hB hBD ↦ ?_⟩
      have hBR : B ⊆ R := hBD.trans (hD_sub.trans inter_subset_left)
      have hBA : B ⊆ A := hBD.trans (hD_sub.trans inter_subset_right)
      have heq : (S ∩ A) ∩ B = S ∩ B := by
        ext x
        simp only [mem_inter_iff]
        exact ⟨fun ⟨⟨hxS, _⟩, hxB⟩ ↦ ⟨hxS, hxB⟩, fun ⟨hxS, hxB⟩ ↦ ⟨⟨hxS, hBA hxB⟩, hxB⟩⟩
      have hab := hSAR hB hBR
      rwa [heq] at hab
    · obtain ⟨B, hB_mem, hB_ne, hBR, hB_disj⟩ :=
        C.exists_disjoint_region_of_not_sUnion hR.1 hR.2 (singleton_nonempty A)
          (by rintro D rfl; exact hA) (pairwiseDisjoint_singleton A id)
          (by simpa using hcard) hinter
      have hemp : (S ∩ A) ∩ B = ∅ := by
        have hBA_disj : Disjoint B A := hB_disj A (mem_singleton A)
        ext x
        simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, hxA⟩, hxB⟩
        exact Set.disjoint_left.mp hBA_disj hxB hxA
      have hab := hSAR ⟨hB_mem, hB_ne⟩ hBR
      rw [hemp] at hab
      exact False.elim (hab C.isMeager_empty)
  · have hsubsing : C.sets.Subsingleton := by
      have : Subsingleton C.sets := Cardinal.le_one_iff_subsingleton.mp (not_lt.mp hcard)
      exact fun a ha b hb ↦ Subtype.ext_iff.mp (Subsingleton.elim (⟨a, ha⟩ : C.sets) ⟨b, hb⟩)
    have hRA : R = A := hsubsing hR.1 hA.1
    subst hRA
    refine ⟨R, hR, Subset.rfl, fun B hB hBR ↦ ?_⟩
    have heq : (S ∩ R) ∩ B = S ∩ B := by
      ext x
      simp only [mem_inter_iff]
      exact ⟨fun ⟨⟨hxS, _⟩, hxB⟩ ↦ ⟨hxS, hxB⟩, fun ⟨hxS, hxB⟩ ↦ ⟨⟨hxS, hBR hxB⟩, hxB⟩⟩
    have hab := hSAR hB hBR
    rwa [heq] at hab

/-- **$\sigma$-Algebra Closure of Baire Sets** (Morgan, Ch. 1, III, A, Thm 1): in a category base
with small disjoint region families, countable unions of Baire sets are Baire sets. -/
theorem CategoryBase.IsBaireSet.iUnion (hsmall : C.HasSmallDisjointRegions)
    {E : ℕ → Set X} (hE : ∀ n, C.IsBaireSet (E n)) :
    C.IsBaireSet (⋃ n, E n) := by
  intro A hA
  by_cases hcompl : C.IsMeager ((⋃ n, E n)ᶜ ∩ A)
  · exact ⟨A, hA, Subset.rfl, Or.inr hcompl⟩
  · obtain ⟨D₀, hD₀, hD₀A, hD₀_ab⟩ :=
      (show C.IsAbundant ((⋃ n, E n)ᶜ ∩ A) from hcompl).exists_subregion_isAbundantEverywhereIn
        hsmall hA
    refine ⟨D₀, hD₀, hD₀A, Or.inl ?_⟩
    have h_term : ∀ n : ℕ, C.IsMeager (E n ∩ D₀) := by
      intro n
      by_contra h_ab_n
      obtain ⟨D₁, hD₁, hD₁D₀, hD₁_ab⟩ :=
        (show C.IsAbundant (E n ∩ D₀) from h_ab_n).exists_subregion_isAbundantEverywhereIn
          hsmall hD₀
      obtain ⟨B₁, hB₁, hB₁D₁, hcase⟩ := hE n hD₁
      rcases hcase with h_m1 | h_m2
      · exact hD₁_ab hB₁ hB₁D₁ h_m1
      · have hsub : (⋃ k, E k)ᶜ ∩ B₁ ⊆ (E n)ᶜ ∩ B₁ := by
          rintro x ⟨hx_compl, hxB₁⟩
          exact ⟨fun hxEn ↦ hx_compl (mem_iUnion.mpr ⟨n, hxEn⟩), hxB₁⟩
        exact hD₀_ab hB₁ (hB₁D₁.trans hD₁D₀) (h_m2.mono hsub)
    have heq : (⋃ n, E n) ∩ D₀ = ⋃ n, (E n ∩ D₀) := by
      ext x
      simp only [mem_inter_iff, mem_iUnion]
      exact ⟨fun ⟨⟨n, hxn⟩, hxD₀⟩ ↦ ⟨n, hxn, hxD₀⟩, fun ⟨n, hxn, hxD₀⟩ ↦ ⟨⟨n, hxn⟩, hxD₀⟩⟩
    rw [heq]
    exact CategoryBase.IsMeager.iUnion h_term

/-- Countable indexed unions of Baire sets are Baire sets. -/
theorem CategoryBase.IsBaireSet.biUnion_countable (hsmall : C.HasSmallDisjointRegions)
    {ι : Type*} {I : Set ι} (hI : I.Countable) {E : ι → Set X}
    (hE : ∀ i ∈ I, C.IsBaireSet (E i)) : C.IsBaireSet (⋃ i ∈ I, E i) := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty]
    exact C.isMeager_empty.isBaireSet
  · obtain ⟨g, hg⟩ := hI.exists_surjective hne
    have h_eq : (⋃ i ∈ I, E i) = ⋃ n : ℕ, E (g n).1 := by
      ext x
      simp only [mem_iUnion, exists_prop]
      refine ⟨fun ⟨i, hiI, hxi⟩ ↦ ?_, fun ⟨n, hxn⟩ ↦ ⟨(g n).1, (g n).2, hxn⟩⟩
      obtain ⟨n, hn⟩ := hg ⟨i, hiI⟩
      exact ⟨n, by simpa [hn] using hxi⟩
    rw [h_eq]
    exact CategoryBase.IsBaireSet.iUnion hsmall fun n ↦ hE (g n).1 (g n).2

/-- **Representation of Baire Sets** (Morgan, Ch. 1, III, E, Thm 7): in a category base with
small disjoint region families, every Baire set `E` can be expressed as `E = (⋃₀ 𝒟 \ F) ∪ T`,
where `𝒟` is a pairwise disjoint family of regions, `F ⊆ ⋃₀ 𝒟` is meager, and `T` is a meager
set disjoint from `⋃₀ 𝒟`. -/
theorem CategoryBase.IsBaireSet.exists_repr (hsmall : C.HasSmallDisjointRegions)
    {E : Set X} (hE : C.IsBaireSet E) :
    ∃ (𝒟 : Set (Set X)) (F T : Set X),
      (∀ R ∈ 𝒟, C.IsRegion R) ∧
      𝒟.PairwiseDisjoint id ∧
      C.IsMeager F ∧ F ⊆ ⋃₀ 𝒟 ∧
      C.IsMeager T ∧ Disjoint T (⋃₀ 𝒟) ∧
      E = (⋃₀ 𝒟 \ F) ∪ T := by
  let ℱ : Set (Set (Set X)) :=
    {𝒟 | (∀ R ∈ 𝒟, C.IsRegion R) ∧ 𝒟.PairwiseDisjoint id ∧ ∀ R ∈ 𝒟, C.IsMeager (R \ E)}
  have hzorn : ∃ 𝒟, 𝒟 ∈ ℱ ∧ ∀ 𝒟' ∈ ℱ, 𝒟 ⊆ 𝒟' → 𝒟' = 𝒟 := by
    obtain ⟨𝒟, h𝒟⟩ := zorn_subset ℱ fun c hc_sub hc_chain ↦ by
      refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun 𝒟 h𝒟 ↦ subset_sUnion_of_mem h𝒟⟩
      · rintro R ⟨𝒟, h𝒟c, hR𝒟⟩
        exact (hc_sub h𝒟c).1 R hR𝒟
      · rintro R₁ ⟨𝒟₁, h𝒟₁c, hR₁⟩ R₂ ⟨𝒟₂, h𝒟₂c, hR₂⟩ hne
        rcases hc_chain.total h𝒟₁c h𝒟₂c with h12 | h21
        · exact (hc_sub h𝒟₂c).2.1 (h12 hR₁) hR₂ hne
        · exact (hc_sub h𝒟₁c).2.1 hR₁ (h21 hR₂) hne
      · rintro R ⟨𝒟, h𝒟c, hR𝒟⟩
        exact (hc_sub h𝒟c).2.2 R hR𝒟
    exact ⟨𝒟, h𝒟.prop, fun 𝒟' h𝒟' hsub ↦ h𝒟.eq_of_ge h𝒟' hsub⟩
  obtain ⟨𝒟, h𝒟_mem, h𝒟_max⟩ := hzorn
  let M : Set X := ⋃₀ 𝒟
  let F : Set X := M \ E
  let T : Set X := E \ M
  have hF_meager : C.IsMeager F := by
    have hF_eq : F = ⋃ R : 𝒟, (R.1 \ E) := by
      ext x
      simp only [F, M, mem_sdiff, mem_sUnion, mem_iUnion, Subtype.exists]
      exact ⟨fun ⟨⟨R, hR𝒟, hxR⟩, hxE⟩ ↦ ⟨R, hR𝒟, hxR, hxE⟩,
        fun ⟨R, hR𝒟, hxR, hxE⟩ ↦ ⟨⟨R, hR𝒟, hxR⟩, hxE⟩⟩
    rw [hF_eq]
    exact CategoryBase.isMeager_iUnion_of_pairwiseDisjoint hsmall
      (fun R ↦ h𝒟_mem.1 R.1 R.2)
      (fun R₁ R₂ hne ↦ h𝒟_mem.2.1 R₁.2 R₂.2 (fun h ↦ hne (Subtype.ext h)))
      (fun _ ↦ sdiff_subset)
      (fun R ↦ h𝒟_mem.2.2 R.1 R.2)
  have hT_meager : C.IsMeager T := by
    by_contra hT_ab
    obtain ⟨A, hA, hTA⟩ := (show C.IsAbundant T from hT_ab).exists_isAbundantEverywhereIn hsmall
    obtain ⟨B, hB, hBA, hcase⟩ := hE hA
    rcases hcase with hEB | hEcB
    · exact hTA hB hBA (hEB.mono (inter_subset_inter_left B sdiff_subset))
    · have hB_diff_E : C.IsMeager (B \ E) := by
        have heq : B \ E = Eᶜ ∩ B := by
          ext x
          simp [and_comm]
        rwa [heq]
      rcases 𝒟.eq_empty_or_nonempty with hemp𝒟 | hne𝒟
      · have hB_ins : insert B 𝒟 ∈ ℱ := by
          refine ⟨?_, ?_, ?_⟩
          · rintro R (rfl | hR)
            · exact hB
            · exact h𝒟_mem.1 R hR
          · simp [hemp𝒟]
          · rintro R (rfl | hR)
            · exact hB_diff_E
            · exact h𝒟_mem.2.2 R hR
        have heq := h𝒟_max (insert B 𝒟) hB_ins (subset_insert B 𝒟)
        have hB𝒟 : B ∈ 𝒟 := heq ▸ mem_insert B 𝒟
        rw [hemp𝒟] at hB𝒟
        exact False.elim hB𝒟
      · have h𝒟_card : #𝒟 < #C.sets := hsmall h𝒟_mem.1 h𝒟_mem.2.1
        by_cases hinter𝒟 : ∃ R₀ ∈ C.sets, R₀.Nonempty ∧ R₀ ⊆ B ∩ ⋃₀ 𝒟
        · obtain ⟨R, hR𝒟, R₀, hR₀_mem, hR₀_ne, hR₀_sub⟩ :=
            C.exists_inter_region_of_sUnion hB.1 hB.2 hne𝒟 h𝒟_mem.1 h𝒟_mem.2.1 h𝒟_card hinter𝒟
          have hemp : T ∩ R₀ = ∅ := by
            ext x
            simp only [T, M, mem_inter_iff, mem_sdiff, mem_sUnion, mem_empty_iff_false,
              iff_false, not_and]
            exact fun ⟨_, hxM⟩ hxR₀ ↦ hxM ⟨R, hR𝒟, (hR₀_sub hxR₀).2⟩
          have hab := hTA ⟨hR₀_mem, hR₀_ne⟩ ((hR₀_sub.trans inter_subset_left).trans hBA)
          rw [hemp] at hab
          exact hab C.isMeager_empty
        · obtain ⟨B', hB'_mem, hB'_ne, hB'B, hB'_disj⟩ :=
            C.exists_disjoint_region_of_not_sUnion hB.1 hB.2 hne𝒟 h𝒟_mem.1 h𝒟_mem.2.1
              h𝒟_card hinter𝒟
          have hB'_notMem : B' ∉ 𝒟 := fun hB'𝒟 ↦
            hB'_ne.ne_empty (disjoint_self.mp (hB'_disj B' hB'𝒟))
          have hB'_ins : insert B' 𝒟 ∈ ℱ := by
            refine ⟨?_, ?_, ?_⟩
            · rintro R (rfl | hR)
              · exact ⟨hB'_mem, hB'_ne⟩
              · exact h𝒟_mem.1 R hR
            · rintro R₁ (rfl | hR₁) R₂ (rfl | hR₂) hne
              · exact absurd rfl hne
              · exact hB'_disj R₂ hR₂
              · exact (hB'_disj R₁ hR₁).symm
              · exact h𝒟_mem.2.1 hR₁ hR₂ hne
            · rintro R (rfl | hR)
              · exact hB_diff_E.mono (sdiff_subset_sdiff_left hB'B)
              · exact h𝒟_mem.2.2 R hR
          have heq := h𝒟_max (insert B' 𝒟) hB'_ins (subset_insert B' 𝒟)
          exact hB'_notMem (heq ▸ mem_insert B' 𝒟)
  refine ⟨𝒟, F, T, h𝒟_mem.1, h𝒟_mem.2.1, hF_meager, sdiff_subset,
    hT_meager, disjoint_sdiff_self_left, ?_⟩
  ext x
  simp only [F, T, M, mem_union, mem_sdiff, not_and, not_not]
  by_cases hxM : x ∈ ⋃₀ 𝒟 <;> simp [hxM]

/-- Every Baire function `f : X → Y` into a measurable space equipped with the Borel
$\sigma$-algebra pulls back measurable (Borel) sets to Baire sets in `C`. -/
theorem CategoryBase.IsBaireFunction.isBaireSet_preimage_measurableSet
    (hsmall : C.HasSmallDisjointRegions) {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {f : X → Y} (hf : C.IsBaireFunction f) {S : Set Y}
    (hS : MeasurableSet S) : C.IsBaireSet (f ⁻¹' S) := by
  rw [BorelSpace.measurable_eq (α := Y)] at hS
  exact MeasurableSpace.generateFrom_induction (p := fun t _ ↦ C.IsBaireSet (f ⁻¹' t))
    {U : Set Y | IsOpen U}
    (fun U hU _ ↦ hf hU)
    (by rw [preimage_empty]; exact C.isMeager_empty.isBaireSet)
    (fun A _ ih ↦ by rw [preimage_compl]; exact ih.compl)
    (fun g _ ih ↦ by rw [preimage_iUnion]; exact CategoryBase.IsBaireSet.iUnion hsmall ih)
    S hS

end FundamentalAndBaireStructure

section CanonicalModels

open Set Cardinal
open scoped Cardinal

universe u

/-- The **discrete category base** on a nonempty type `X`, whose regions are the singletons
`{x}` (`x : X`). -/
def discreteCategoryBase (X : Type u) [Nonempty X] : CategoryBase X where
  sets := range fun x : X ↦ ({x} : Set X)
  sUnion_eq_univ := by
    ext x
    simp
  exists_inter_region_of_sUnion := by
    rintro A ⟨x, rfl⟩ _ 𝒟 _ h𝒟_reg _ _ ⟨R, ⟨y, rfl⟩, _, hR_sub⟩
    obtain ⟨D, hD𝒟, hyD⟩ := mem_sUnion.mp (hR_sub (mem_singleton y)).2
    have hxy : y = x := mem_singleton_iff.mp (hR_sub (mem_singleton y)).1
    subst hxy
    refine ⟨D, hD𝒟, {y}, ⟨y, rfl⟩, singleton_nonempty y, ?_⟩
    exact singleton_subset_iff.mpr ⟨mem_singleton y, hyD⟩
  exists_disjoint_region_of_not_sUnion := by
    rintro A ⟨x, rfl⟩ _ 𝒟 _ h𝒟_reg _ _ hnot
    refine ⟨{x}, ⟨x, rfl⟩, singleton_nonempty x, Subset.rfl, fun D hD𝒟 ↦ ?_⟩
    rw [disjoint_singleton_left]
    intro hxD
    exact hnot ⟨{x}, ⟨x, rfl⟩, singleton_nonempty x,
      singleton_subset_iff.mpr ⟨mem_singleton x, mem_sUnion.mpr ⟨D, hD𝒟, hxD⟩⟩⟩

/-- Regions in `discreteCategoryBase X` are precisely the singletons `{x}` (`x : X`). -/
@[grind =]
theorem isRegion_discreteCategoryBase_iff {X : Type u} [Nonempty X] {R : Set X} :
    (discreteCategoryBase X).IsRegion R ↔ ∃ x : X, R = {x} := by
  refine ⟨fun ⟨⟨x, hx⟩, _⟩ ↦ ⟨x, hx.symm⟩, ?_⟩
  rintro ⟨x, rfl⟩
  exact ⟨⟨x, rfl⟩, singleton_nonempty x⟩

/-- In `discreteCategoryBase X`, only `∅` is singular. -/
theorem isSingular_discreteCategoryBase_iff {X : Type u} [Nonempty X] {S : Set X} :
    (discreteCategoryBase X).IsSingular S ↔ S = ∅ := by
  refine ⟨fun hS ↦ eq_empty_iff_forall_notMem.mpr fun x hxS ↦ ?_, ?_⟩
  · obtain ⟨B, ⟨⟨y, rfl⟩, _⟩, hB_sub, hdisj⟩ :=
      hS ⟨⟨x, rfl⟩, singleton_nonempty x⟩
    have hyx : y = x := mem_singleton_iff.mp (hB_sub (mem_singleton y))
    subst hyx
    exact Set.disjoint_left.mp hdisj (mem_singleton y) hxS
  · rintro rfl
    exact (discreteCategoryBase X).isSingular_empty

/-- `discreteCategoryBase X` is a Baire base. -/
theorem isBaireBase_discreteCategoryBase (X : Type u) [Nonempty X] :
    (discreteCategoryBase X).IsBaireBase := by
  rintro R ⟨⟨x, rfl⟩, _⟩ ⟨f, hf, heq⟩
  have h_emp : ∀ n, f n = ∅ := fun n ↦ isSingular_discreteCategoryBase_iff.mp (hf n)
  simp [h_emp] at heq

/-- The **topological open-set category base** on a nonempty topological space `X`, whose regions
are the nonempty open subsets of `X`. -/
def opensCategoryBase (X : Type u) [TopologicalSpace X] [Nonempty X] : CategoryBase X where
  sets := {U : Set X | IsOpen U ∧ U.Nonempty}
  sUnion_eq_univ := by
    ext x
    simp only [mem_sUnion, mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨Set.univ, ⟨isOpen_univ, univ_nonempty⟩, mem_univ x⟩
  exists_inter_region_of_sUnion := by
    rintro A ⟨hA_open, _⟩ _ 𝒟 _ h𝒟_reg _ _ ⟨R, ⟨hR_open, _⟩, hR_ne, hR_sub⟩
    obtain ⟨x, hxR⟩ := hR_ne
    obtain ⟨D, hD𝒟, hxD⟩ := mem_sUnion.mp (hR_sub hxR).2
    refine ⟨D, hD𝒟, R ∩ D, ⟨hR_open.inter (h𝒟_reg D hD𝒟).1.1, ⟨x, hxR, hxD⟩⟩, ⟨x, hxR, hxD⟩, ?_⟩
    exact fun y ⟨hyR, hyD⟩ ↦ ⟨(hR_sub hyR).1, hyD⟩
  exists_disjoint_region_of_not_sUnion := by
    rintro A ⟨hA_open, hA_ne⟩ _ 𝒟 _ h𝒟_reg _ _ hnot
    refine ⟨A, ⟨hA_open, hA_ne⟩, hA_ne, Subset.rfl, fun D hD𝒟 ↦ ?_⟩
    rw [disjoint_iff_inter_eq_empty]
    by_contra! hne
    refine hnot ⟨A ∩ D, ⟨hA_open.inter (h𝒟_reg D hD𝒟).1.1, hne⟩, hne, ?_⟩
    exact fun x ⟨hxA, hxD⟩ ↦ ⟨hxA, mem_sUnion.mpr ⟨D, hD𝒟, hxD⟩⟩

/-- Regions in `opensCategoryBase X` are precisely the nonempty open subsets of `X`. -/
@[grind =]
theorem isRegion_opensCategoryBase_iff {X : Type u} [TopologicalSpace X] [Nonempty X] {R : Set X} :
    (opensCategoryBase X).IsRegion R ↔ IsOpen R ∧ R.Nonempty :=
  ⟨fun hR ↦ hR.1, fun hR ↦ ⟨hR, hR.2⟩⟩

/-- Every topological space with more than one nonempty open set has small disjoint region
families in `opensCategoryBase X` (by Cantor's theorem on unions of subcollections). -/
theorem hasSmallDisjointRegions_opensCategoryBase {X : Type u} [TopologicalSpace X] [Nonempty X]
    (hcard : 1 < #(opensCategoryBase X).sets) :
    (opensCategoryBase X).HasSmallDisjointRegions := by
  classical
  intro 𝒟 h𝒟_reg h𝒟_disj
  let φ : {𝒮 : Set 𝒟 // 𝒮.Nonempty} → (opensCategoryBase X).sets := fun 𝒮 ↦
    ⟨⋃₀ ((↑) '' 𝒮.1),
      ⟨isOpen_sUnion fun _ ⟨D, _, hD⟩ ↦ hD ▸ (h𝒟_reg D.1 D.2).1.1,
        by
          obtain ⟨D, hD𝒮⟩ := 𝒮.2
          obtain ⟨x, hxD⟩ := (h𝒟_reg D.1 D.2).2
          exact ⟨x, mem_sUnion.mpr ⟨D.1, mem_image_of_mem _ hD𝒮, hxD⟩⟩⟩⟩
  have hφ_inj : Function.Injective φ := by
    intro 𝒮₁ 𝒮₂ heq
    have hset : (⋃₀ ((↑) '' 𝒮₁.1) : Set X) = ⋃₀ ((↑) '' 𝒮₂.1) :=
      congrArg Subtype.val heq
    ext D
    constructor
    · intro hD₁
      obtain ⟨x, hxD⟩ := (h𝒟_reg D.1 D.2).2
      have hx_mem : x ∈ ⋃₀ ((↑) '' 𝒮₂.1) := by
        rw [← hset]
        exact mem_sUnion.mpr ⟨D.1, mem_image_of_mem _ hD₁, hxD⟩
      obtain ⟨_, ⟨D', hD'₂, rfl⟩, hxD'⟩ := mem_sUnion.mp hx_mem
      have hDD' : D = D' := by
        by_contra hne
        exact Set.disjoint_left.mp
          (h𝒟_disj D.2 D'.2 (fun h ↦ hne (Subtype.ext h))) hxD hxD'
      rwa [hDD']
    · intro hD₂
      obtain ⟨x, hxD⟩ := (h𝒟_reg D.1 D.2).2
      have hx_mem : x ∈ ⋃₀ ((↑) '' 𝒮₁.1) := by
        rw [hset]
        exact mem_sUnion.mpr ⟨D.1, mem_image_of_mem _ hD₂, hxD⟩
      obtain ⟨_, ⟨D', hD'₁, rfl⟩, hxD'⟩ := mem_sUnion.mp hx_mem
      have hDD' : D = D' := by
        by_contra hne
        exact Set.disjoint_left.mp
          (h𝒟_disj D.2 D'.2 (fun h ↦ hne (Subtype.ext h))) hxD hxD'
      rwa [hDD']
  have hle : #{𝒮 : Set 𝒟 // 𝒮.Nonempty} ≤ #(opensCategoryBase X).sets :=
    Cardinal.mk_le_of_injective hφ_inj
  have h_pow : (2 : Cardinal.{u}) ^ #𝒟 ≤ #{𝒮 : Set 𝒟 // 𝒮.Nonempty} + 1 := by
    rw [← Cardinal.mk_set]
    have h_eq : #(Set 𝒟) = #{𝒮 : Set 𝒟 // 𝒮.Nonempty} + 1 := by
      have h_split : Set 𝒟 ≃ {𝒮 : Set 𝒟 // 𝒮.Nonempty} ⊕ Unit :=
        { toFun := fun 𝒮 ↦ if h : 𝒮.Nonempty then Sum.inl ⟨𝒮, h⟩ else Sum.inr ()
          invFun := fun s ↦ match s with | Sum.inl 𝒮 => 𝒮.1 | Sum.inr () => ∅
          left_inv := fun 𝒮 ↦ by
            by_cases h : 𝒮.Nonempty
            · simp [h]
            · simp [not_nonempty_iff_eq_empty.mp h]
          right_inv := fun s ↦ by
            cases s with
            | inl 𝒮 => simp [𝒮.2]
            | inr u => simp }
      simpa using Cardinal.mk_congr h_split
    exact h_eq.le
  by_cases hfin : #𝒟 < ℵ₀
  · obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin
    rw [hn] at h_pow ⊢
    rcases n with _ | _ | m
    · exact (opensCategoryBase X).card_sets_pos
    · simpa using hcard
    · have h_nat : ∀ k : ℕ, (k + 2) + 2 ≤ 2 ^ (k + 2) := by
        intro k
        induction k with
        | zero => norm_num
        | succ j ih =>
          have hpow2 : 2 ^ (j + 1 + 2) = 2 ^ (j + 2) * 2 := by
            rw [show j + 1 + 2 = (j + 2) + 1 by omega, pow_succ]
          have hpos2 : 1 ≤ 2 ^ (j + 2) := Nat.one_le_two_pow
          linarith
      have h_card : ((m + 3 : ℕ) : Cardinal.{u}) + 1 ≤
          (2 : Cardinal.{u}) ^ ((m + 2 : ℕ) : Cardinal.{u}) := by
        exact_mod_cast h_nat m
      have h_le2 : ((m + 3 : ℕ) : Cardinal.{u}) + 1 ≤ #{𝒮 : Set 𝒟 // 𝒮.Nonempty} + 1 :=
        h_card.trans h_pow
      have h_m3 : ((m + 3 : ℕ) : Cardinal.{u}) ≤ #{𝒮 : Set 𝒟 // 𝒮.Nonempty} := by
        rcases lt_or_ge #{𝒮 : Set 𝒟 // 𝒮.Nonempty} ℵ₀ with hfin2 | hinf2
        · obtain ⟨s, hs⟩ := Cardinal.lt_aleph0.mp hfin2
          rw [hs] at h_le2 ⊢
          have hs_nat : m + 3 ≤ s := by
            have : (m + 3) + 1 ≤ s + 1 := by exact_mod_cast h_le2
            omega
          exact_mod_cast hs_nat
        · exact (Cardinal.lt_aleph0.mpr ⟨m + 3, by simp⟩).le.trans hinf2
      have h_lt_card : ((m + 1 + 1 : ℕ) : Cardinal.{u}) < ((m + 3 : ℕ) : Cardinal.{u}) := by
        exact_mod_cast (by omega : m + 1 + 1 < m + 3)
      exact h_lt_card.trans_le (h_m3.trans hle)
  · have hinf : ℵ₀ ≤ #𝒟 := not_lt.mp hfin
    have h_abs : #{𝒮 : Set 𝒟 // 𝒮.Nonempty} + 1 = #{𝒮 : Set 𝒟 // 𝒮.Nonempty} := by
      apply Cardinal.add_one_of_aleph0_le
      have h_inj_sing : Function.Injective (fun d : 𝒟 ↦
          (⟨{d}, singleton_nonempty d⟩ : {𝒮 : Set 𝒟 // 𝒮.Nonempty})) := by
        intro d₁ d₂ h
        exact singleton_injective (congrArg Subtype.val h)
      exact hinf.trans (Cardinal.mk_le_of_injective h_inj_sing)
    rw [h_abs] at h_pow
    exact (Cardinal.cantor #𝒟).trans_le (h_pow.trans hle)

/-- Singular sets in `opensCategoryBase X` are precisely nowhere dense subsets of `X`. -/
theorem isSingular_opensCategoryBase_iff_isNowhereDense {X : Type u} [TopologicalSpace X]
    [Nonempty X] {S : Set X} :
    (opensCategoryBase X).IsSingular S ↔ IsNowhereDense S := by
  change (opensCategoryBase X).IsSingular S ↔ interior (closure S) = ∅
  rw [eq_empty_iff_forall_notMem]
  refine ⟨fun hS x hx ↦ ?_, fun hS A hA ↦ ?_⟩
  · obtain ⟨B, ⟨⟨hB_open, hB_ne⟩, _⟩, hB_sub, hB_disj⟩ :=
      hS ⟨⟨isOpen_interior, ⟨x, hx⟩⟩, ⟨x, hx⟩⟩
    obtain ⟨y, hyB⟩ := hB_ne
    have hy_cl : y ∈ closure S := interior_subset (hB_sub hyB)
    obtain ⟨z, hzB, hzS⟩ := mem_closure_iff.mp hy_cl B hB_open hyB
    exact Set.disjoint_left.mp hB_disj hzB hzS
  · by_cases hsub : A ⊆ closure S
    · obtain ⟨x, hxA⟩ := hA.2
      exact False.elim (hS x (interior_maximal hsub hA.1.1 hxA))
    · obtain ⟨x, hxA, hx_cl⟩ := not_subset.mp hsub
      refine ⟨A \ closure S, ⟨⟨hA.1.1.sdiff isClosed_closure, ⟨x, hxA, hx_cl⟩⟩,
        ⟨x, hxA, hx_cl⟩⟩, sdiff_subset, ?_⟩
      rw [disjoint_left]
      exact fun y hy hyS ↦ hy.2 (subset_closure hyS)

/-- Meager sets in `opensCategoryBase X` are precisely topological meager sets (`IsMeagre`). -/
theorem isMeager_opensCategoryBase_iff_isMeagre {X : Type u} [TopologicalSpace X]
    [Nonempty X] {S : Set X} :
    (opensCategoryBase X).IsMeager S ↔ IsMeagre S := by
  rw [isMeagre_iff_eq_countable_union_isNowhereDense]
  refine ⟨fun ⟨f, hf, heq⟩ ↦ ?_, fun ⟨𝒜, h𝒜_nwd, h𝒜_cnt, heq⟩ ↦ ?_⟩
  · refine ⟨range f, ?_, countable_range f, by rwa [sUnion_range]⟩
    rintro _ ⟨n, rfl⟩
    exact isSingular_opensCategoryBase_iff_isNowhereDense.mp (hf n)
  · rcases 𝒜.eq_empty_or_nonempty with rfl | hne
    · rw [sUnion_empty] at heq
      subst heq
      exact (opensCategoryBase X).isMeager_empty
    · obtain ⟨g, hg⟩ := h𝒜_cnt.exists_surjective hne
      refine ⟨fun n ↦ (g n).1,
        fun n ↦ isSingular_opensCategoryBase_iff_isNowhereDense.mpr (h𝒜_nwd (g n).1 (g n).2), ?_⟩
      rw [heq]
      ext x
      simp only [mem_sUnion, mem_iUnion]
      refine ⟨fun ⟨t, ht𝒜, hxt⟩ ↦ ?_, fun ⟨n, hxn⟩ ↦ ⟨(g n).1, (g n).2, hxn⟩⟩
      obtain ⟨n, hn⟩ := hg ⟨t, ht𝒜⟩
      exact ⟨n, by simpa [hn] using hxt⟩

/-- `opensCategoryBase X` is a Baire base if and only if `X` is a `BaireSpace`. -/
theorem isBaireBase_opensCategoryBase_iff_baireSpace (X : Type u) [TopologicalSpace X]
    [Nonempty X] :
    (opensCategoryBase X).IsBaireBase ↔ BaireSpace X := by
  refine ⟨fun hC ↦ ⟨fun f hf_open hf_dense ↦ ?_⟩, fun hB R hR ↦ ?_⟩
  · have h_meager : IsMeagre (⋂ n, f n)ᶜ := by
      rw [compl_iInter, isMeagre_iff_eq_countable_union_isNowhereDense]
      refine ⟨range fun n ↦ (f n)ᶜ, ?_, countable_range _, (sUnion_range _).symm⟩
      rintro _ ⟨n, rfl⟩
      change interior (closure (f n)ᶜ) = ∅
      rw [closure_compl, (hf_open n).interior_eq, interior_compl,
        dense_iff_closure_eq.mp (hf_dense n), compl_univ]
    rw [dense_iff_inter_open]
    intro U hU hUne
    by_contra! h_disj
    have hU_sub : U ⊆ (⋂ n, f n)ᶜ := by
      intro x hxU hx_inter
      have hx_mem : x ∈ U ∩ ⋂ n, f n := ⟨hxU, hx_inter⟩
      rw [h_disj] at hx_mem
      exact hx_mem
    have hU_meager : (opensCategoryBase X).IsMeager U :=
      isMeager_opensCategoryBase_iff_isMeagre.mpr (h_meager.mono hU_sub)
    exact hC ⟨⟨hU, hUne⟩, hUne⟩ hU_meager
  · intro hR_meager
    have hR_meagre : IsMeagre R := isMeager_opensCategoryBase_iff_isMeagre.mp hR_meager
    have hint : interior R = ∅ :=
      (baireSpace_iff_forall_isMeagre_interior_eq_empty.mp hB) R hR_meagre
    rw [hR.1.1.interior_eq] at hint
    exact hR.2.ne_empty hint

private lemma card_isClosed_le_continuum_of_secondCountable (X : Type u) [TopologicalSpace X]
    [SecondCountableTopology X] :
    #{F : Set X | IsClosed F} ≤ 𝔠 := by
  let ℬ := TopologicalSpace.countableBasis X
  let φ : {F : Set X | IsClosed F} → Set ℬ := fun F ↦ {B : ℬ | Disjoint (B : Set X) F.1}
  have hφ_inj : Function.Injective φ := by
    intro F₁ F₂ heq
    apply Subtype.ext
    ext x
    constructor
    · intro hxF₁
      by_contra hxF₂
      obtain ⟨B, hBℬ, hxB, hB_sub⟩ :=
        (TopologicalSpace.isBasis_countableBasis X).mem_nhds_iff.mp
          (F₂.2.isOpen_compl.mem_nhds hxF₂)
      have hdisj₂ : (⟨B, hBℬ⟩ : ℬ) ∈ φ F₂ :=
        Set.disjoint_left.mpr fun y hyB hyF ↦ hB_sub hyB hyF
      have hdisj₁ : (⟨B, hBℬ⟩ : ℬ) ∈ φ F₁ := heq ▸ hdisj₂
      exact Set.disjoint_left.mp hdisj₁ hxB hxF₁
    · intro hxF₂
      by_contra hxF₁
      obtain ⟨B, hBℬ, hxB, hB_sub⟩ :=
        (TopologicalSpace.isBasis_countableBasis X).mem_nhds_iff.mp
          (F₁.2.isOpen_compl.mem_nhds hxF₁)
      have hdisj₁ : (⟨B, hBℬ⟩ : ℬ) ∈ φ F₁ :=
        Set.disjoint_left.mpr fun y hyB hyF ↦ hB_sub hyB hyF
      have hdisj₂ : (⟨B, hBℬ⟩ : ℬ) ∈ φ F₂ := heq.symm ▸ hdisj₁
      exact Set.disjoint_left.mp hdisj₂ hxB hxF₂
  have hle : #{F : Set X | IsClosed F} ≤ #(Set ℬ) := Cardinal.mk_le_of_injective hφ_inj
  rw [Cardinal.mk_set] at hle
  have hℬ_cnt : #ℬ ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr
    (TopologicalSpace.countable_countableBasis X)
  calc
    #{F : Set X | IsClosed F} ≤ (2 : Cardinal.{u}) ^ #ℬ := hle
    _ ≤ (2 : Cardinal.{u}) ^ ℵ₀ := Cardinal.power_le_power_left (by norm_num) hℬ_cnt
    _ = 𝔠 := Cardinal.two_power_aleph0

/-- The **Marczewski perfect-set category base** on a nonempty second-countable completely
metrizable space `X` without isolated points, whose regions are the nonempty perfect subsets
of `X`. -/
def marczewskiCategoryBase (X : Type u) [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] [SecondCountableTopology X] [PerfectSpace X] [Nonempty X] :
    CategoryBase X where
  sets := {P : Set X | Perfect P ∧ P.Nonempty}
  sUnion_eq_univ := by
    ext x
    simp only [mem_sUnion, mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨Set.univ, ⟨PerfectSpace.univ_perfect X, univ_nonempty⟩, mem_univ x⟩
  exists_inter_region_of_sUnion := by
    rintro A ⟨hA_perf, _⟩ _ 𝒟 _ h𝒟_reg h𝒟_disj h𝒟_card ⟨R, ⟨hR_perf, _⟩, hR_ne, hR_sub⟩
    by_contra! h_none
    have h_cnt : ∀ D ∈ 𝒟, (R ∩ D).Countable := by
      intro D hD𝒟
      obtain ⟨V, P, hV_cnt, hP_perf, hRD_eq⟩ :=
        exists_countable_union_perfect_of_isClosed (hR_perf.closed.inter (h𝒟_reg D hD𝒟).1.1.closed)
      rcases P.eq_empty_or_nonempty with rfl | hP_ne
      · rw [hRD_eq]
        simpa using hV_cnt
      · exfalso
        refine h_none D hD𝒟 P ⟨hP_perf, hP_ne⟩ hP_ne ?_
        have hP_sub : P ⊆ R ∩ D := by
          rw [hRD_eq]
          exact subset_union_right
        exact fun x hxP ↦ ⟨(hR_sub (hP_sub hxP).1).1, (hP_sub hxP).2⟩
    have hR_eq : R = ⋃ D : 𝒟, (R ∩ D.1) := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, Subtype.exists]
      refine ⟨fun hxR ↦ ?_, fun ⟨D, _, hxR, _⟩ ↦ hxR⟩
      obtain ⟨D, hD𝒟, hxD⟩ := mem_sUnion.mp (hR_sub hxR).2
      exact ⟨D, hD𝒟, hxR, hxD⟩
    have hR_le : #R ≤ #𝒟 * ℵ₀ := by
      rw [hR_eq]
      have h_surj : #(Σ D : 𝒟, (R ∩ D.1 : Set X)) ≥ #(⋃ D : 𝒟, (R ∩ D.1) : Set X) := by
        refine Cardinal.mk_le_of_surjective
          (f := fun p : (Σ D : 𝒟, (R ∩ D.1 : Set X)) ↦
            (⟨p.2.1, mem_iUnion.mpr ⟨p.1, p.2.2⟩⟩ : (⋃ D : 𝒟, (R ∩ D.1) : Set X))) ?_
        rintro ⟨x, hx⟩
        obtain ⟨D, hD⟩ := mem_iUnion.mp hx
        exact ⟨⟨D, ⟨x, hD⟩⟩, rfl⟩
      refine h_surj.trans ?_
      rw [Cardinal.mk_sigma]
      calc
        Cardinal.sum (fun D : 𝒟 ↦ #(R ∩ D.1 : Set X)) ≤ Cardinal.sum (fun _ : 𝒟 ↦ ℵ₀) :=
          Cardinal.sum_le_sum _ _ fun D ↦ (h_cnt D.1 D.2).le_aleph0
        _ = #𝒟 * ℵ₀ := Cardinal.sum_const' 𝒟 ℵ₀
    have h_sets_le : #{P : Set X | Perfect P ∧ P.Nonempty} ≤ 𝔠 := by
      have hinj : Function.Injective (fun P : {P : Set X | Perfect P ∧ P.Nonempty} ↦
          (⟨P.1, P.2.1.closed⟩ : {F : Set X | IsClosed F})) :=
        fun _ _ h ↦ Subtype.ext (congrArg (fun s : {F : Set X | IsClosed F} ↦ s.1) h)
      exact (Cardinal.mk_le_of_injective hinj).trans
        (card_isClosed_le_continuum_of_secondCountable X)
    have h𝒟_lt_c : #𝒟 < 𝔠 := h𝒟_card.trans_le h_sets_le
    have hR_lt_c : #R < 𝔠 :=
      hR_le.trans_lt (Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum h𝒟_lt_c
        Cardinal.aleph0_lt_continuum)
    exact not_lt_of_ge (Perfect.continuum_le_mk hR_perf hR_ne) hR_lt_c
  exists_disjoint_region_of_not_sUnion := by
    rintro A ⟨hA_perf, hA_ne⟩ _ 𝒟 _ h𝒟_reg _ h𝒟_card hnot
    have h_cnt : ∀ D ∈ 𝒟, (A ∩ D).Countable := by
      intro D hD𝒟
      obtain ⟨V, P, hV_cnt, hP_perf, hAD_eq⟩ :=
        exists_countable_union_perfect_of_isClosed (hA_perf.closed.inter (h𝒟_reg D hD𝒟).1.1.closed)
      rcases P.eq_empty_or_nonempty with rfl | hP_ne
      · rw [hAD_eq]
        simpa using hV_cnt
      · exfalso
        have hP_sub : P ⊆ A ∩ D := by
          rw [hAD_eq]
          exact subset_union_right
        refine hnot ⟨P, ⟨hP_perf, hP_ne⟩, hP_ne, fun x hxP ↦ ?_⟩
        exact ⟨(hP_sub hxP).1, mem_sUnion.mpr ⟨D, hD𝒟, (hP_sub hxP).2⟩⟩
    have hA_inter_eq : A ∩ ⋃₀ 𝒟 = ⋃ D : 𝒟, (A ∩ D.1) := by
      ext x
      simp only [mem_inter_iff, mem_sUnion, mem_iUnion, Subtype.exists]
      exact ⟨fun ⟨hxA, D, hD𝒟, hxD⟩ ↦ ⟨D, hD𝒟, hxA, hxD⟩,
        fun ⟨D, hD𝒟, hxA, hxD⟩ ↦ ⟨hxA, D, hD𝒟, hxD⟩⟩
    have h_le : #(A ∩ ⋃₀ 𝒟 : Set X) ≤ #𝒟 * ℵ₀ := by
      rw [hA_inter_eq]
      have h_surj : #(Σ D : 𝒟, (A ∩ D.1 : Set X)) ≥ #(⋃ D : 𝒟, (A ∩ D.1) : Set X) := by
        refine Cardinal.mk_le_of_surjective
          (f := fun p : (Σ D : 𝒟, (A ∩ D.1 : Set X)) ↦
            (⟨p.2.1, mem_iUnion.mpr ⟨p.1, p.2.2⟩⟩ : (⋃ D : 𝒟, (A ∩ D.1) : Set X))) ?_
        rintro ⟨x, hx⟩
        obtain ⟨D, hD⟩ := mem_iUnion.mp hx
        exact ⟨⟨D, ⟨x, hD⟩⟩, rfl⟩
      refine h_surj.trans ?_
      rw [Cardinal.mk_sigma]
      calc
        Cardinal.sum (fun D : 𝒟 ↦ #(A ∩ D.1 : Set X)) ≤ Cardinal.sum (fun _ : 𝒟 ↦ ℵ₀) :=
          Cardinal.sum_le_sum _ _ fun D ↦ (h_cnt D.1 D.2).le_aleph0
        _ = #𝒟 * ℵ₀ := Cardinal.sum_const' 𝒟 ℵ₀
    have h_sets_le : #{P : Set X | Perfect P ∧ P.Nonempty} ≤ 𝔠 := by
      have hinj : Function.Injective (fun P : {P : Set X | Perfect P ∧ P.Nonempty} ↦
          (⟨P.1, P.2.1.closed⟩ : {F : Set X | IsClosed F})) :=
        fun _ _ h ↦ Subtype.ext (congrArg (fun s : {F : Set X | IsClosed F} ↦ s.1) h)
      exact (Cardinal.mk_le_of_injective hinj).trans
        (card_isClosed_le_continuum_of_secondCountable X)
    have h_null : Descriptive.IsMarczewskiNull (A ∩ ⋃₀ 𝒟) :=
      Descriptive.isMarczewskiNull_of_card_lt_continuum
        (h_le.trans_lt (Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum
          (h𝒟_card.trans_le h_sets_le) Cardinal.aleph0_lt_continuum))
    obtain ⟨B, hBA, hB_perf, hB_ne, hB_disj⟩ := h_null hA_perf hA_ne
    refine ⟨B, ⟨hB_perf, hB_ne⟩, hB_ne, hBA, fun D hD𝒟 ↦ ?_⟩
    rw [disjoint_left]
    intro x hxB hxD
    exact Set.disjoint_left.mp hB_disj hxB ⟨hBA hxB, mem_sUnion.mpr ⟨D, hD𝒟, hxD⟩⟩

/-- Regions in `marczewskiCategoryBase X` are precisely the nonempty perfect subsets of `X`. -/
@[grind =]
theorem isRegion_marczewskiCategoryBase_iff {X : Type u} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] [SecondCountableTopology X] [PerfectSpace X] [Nonempty X]
    {R : Set X} :
    (marczewskiCategoryBase X).IsRegion R ↔ Perfect R ∧ R.Nonempty :=
  ⟨fun hR ↦ hR.1, fun hR ↦ ⟨hR, hR.2⟩⟩

/-- Singular sets in `marczewskiCategoryBase X` are precisely Marczewski null (`s₀`) sets. -/
theorem isSingular_marczewskiCategoryBase_iff_isMarczewskiNull {X : Type u} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] [SecondCountableTopology X] [PerfectSpace X] [Nonempty X]
    {S : Set X} :
    (marczewskiCategoryBase X).IsSingular S ↔ Descriptive.IsMarczewskiNull S := by
  refine ⟨fun hS P hP hne ↦ ?_, fun hS A hA ↦ ?_⟩
  · obtain ⟨B, hB_reg, hBP, hB_disj⟩ := hS ⟨⟨hP, hne⟩, hne⟩
    dsimp [marczewskiCategoryBase] at hB_reg
    exact ⟨B, hBP, hB_reg.1.1, hB_reg.2, hB_disj⟩
  · dsimp [marczewskiCategoryBase] at hA
    obtain ⟨B, hBA, hB_perf, hB_ne, hB_disj⟩ := hS hA.1.1 hA.2
    exact ⟨B, ⟨⟨hB_perf, hB_ne⟩, hB_ne⟩, hBA, hB_disj⟩

/-- Meager sets in `marczewskiCategoryBase X` are precisely Marczewski null (`s₀`) sets. -/
theorem isMeager_marczewskiCategoryBase_iff_isMarczewskiNull {X : Type u} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] [SecondCountableTopology X] [PerfectSpace X] [Nonempty X]
    {S : Set X} :
    (marczewskiCategoryBase X).IsMeager S ↔ Descriptive.IsMarczewskiNull S := by
  refine ⟨fun ⟨f, hf, heq⟩ ↦ ?_, fun hS ↦ ?_⟩
  · rw [heq]
    exact Descriptive.IsMarczewskiNull.iUnion fun n ↦
      isSingular_marczewskiCategoryBase_iff_isMarczewskiNull.mp (hf n)
  · exact (isSingular_marczewskiCategoryBase_iff_isMarczewskiNull.mpr hS).isMeager

/-- `marczewskiCategoryBase X` is a Baire base. -/
theorem isBaireBase_marczewskiCategoryBase (X : Type u) [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] [SecondCountableTopology X] [PerfectSpace X] [Nonempty X] :
    (marczewskiCategoryBase X).IsBaireBase := by
  intro R hR hR_meager
  dsimp [marczewskiCategoryBase] at hR
  exact Descriptive.not_isMarczewskiNull_of_perfect_nonempty hR.1.1 hR.2
    (isMeager_marczewskiCategoryBase_iff_isMarczewskiNull.mp hR_meager)

end CanonicalModels

end TopologicalSpace
