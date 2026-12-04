module

public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Data.Finset.Defs

import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Finset.Image

/-!
# Syndetic and Thick Subsets in Semigroups and Groups

This module formalizes left-translation preimages, multiplicative and additive syndetic and thick
subsets in semigroups and groups, union/intersection/pointwise characterizations, upward closure,
Boolean complement and intersection duality, pointwise group-action bridges, and left-translation
invariance in groups.

## Main declarations

- `Set.leftPreimageSet`, `Set.leftAddPreimageSet`, `Set.IsSyndeticSet`, `Set.IsAddSyndeticSet`,
  `Set.IsThickSet`, `Set.IsAddThickSet`: left-translation preimages and multiplicative/additive
  syndetic and thick subset predicates in semigroups.
- `Set.isSyndeticSet_iff_not_isThickSet_compl`, `Set.isThickSet_iff_not_isSyndeticSet_compl`,
  `Set.isSyndeticSet_iff_forall_isThickSet_inter_nonempty`,
  `Set.isThickSet_iff_forall_isSyndeticSet_inter_nonempty`: Boolean complement and intersection
  duality (together with their `@[to_additive]` counterparts).
- `Set.leftPreimageSet_eq_inv_smul`, `Set.leftAddPreimageSet_eq_neg_vadd`,
  `Set.isSyndeticSet_leftPreimageSet_iff`, `Set.isThickSet_leftPreimageSet_iff`: pointwise action
  bridges (`g⁻¹ • A`, `-g +ᵥ A`) and left-translation invariance in groups.
-/

@[expose] public section

section SyndeticAndThickSubsetsInSemigroups

namespace Set

open scoped Pointwise

variable {S : Type*} [Semigroup S]

/-- The left-translation preimage $t^{-1} A = \{s \in S \mid t \cdot s \in A\}$ of a subset
$A \subseteq S$ by an element $t \in S$. -/
@[to_additive leftAddPreimageSet
  /-- The additive left-translation preimage $-t + A = \{s \in S \mid t + s \in A\}$ of a subset
  $A \subseteq S$ by an element $t \in S$. -/]
def leftPreimageSet (t : S) (A : Set S) : Set S := {s : S | t * s ∈ A}

/-- Definitional unfolding of `Set.leftPreimageSet`. -/
@[to_additive leftAddPreimageSet_def
  /-- Definitional unfolding of `Set.leftAddPreimageSet`. -/]
lemma leftPreimageSet_def (t : S) (A : Set S) : leftPreimageSet t A = {s : S | t * s ∈ A} := rfl

/-- In a semigroup $S$, an element $s \in S$ belongs to `Set.leftPreimageSet` $t$ $A$ if and only
if $t \cdot s \in A$. -/
@[to_additive (attr := simp, grind =) mem_leftAddPreimageSet_iff
  /-- In an additive semigroup $S$, an element $s \in S$ belongs to `Set.leftAddPreimageSet` $t$
  $A$ if and only if $t + s \in A$. -/]
lemma mem_leftPreimageSet_iff {t s : S} {A : Set S} :
    s ∈ leftPreimageSet t A ↔ t * s ∈ A := Iff.rfl

/-- `Set.leftPreimageSet` coincides with the left-multiplication preimage
`(fun s ↦ t * s) ⁻¹' A`. -/
@[to_additive (attr := grind =) leftAddPreimageSet_eq_preimage
  /-- `Set.leftAddPreimageSet` coincides with the left-addition preimage
  `(fun s ↦ t + s) ⁻¹' A`. -/]
theorem leftPreimageSet_eq_preimage (t : S) (A : Set S) :
    leftPreimageSet t A = (fun s ↦ t * s) ⁻¹' A := rfl

/-- A subset $A \subseteq S$ of a semigroup $S$ is syndetic if there exists a finite subset
$F \subseteq S$ such that for every $s \in S$ there exists $t \in F$ with $t \cdot s \in A$. -/
@[to_additive IsAddSyndeticSet
  /-- A subset $A \subseteq S$ of an additive semigroup $S$ is additively syndetic if there exists
  a finite subset $F \subseteq S$ such that for every $s \in S$ there exists $t \in F$ with
  $t + s \in A$. -/]
def IsSyndeticSet (A : Set S) : Prop := ∃ F : Finset S, ∀ s : S, ∃ t ∈ F, t * s ∈ A

/-- A subset $A \subseteq S$ of a semigroup $S$ satisfies `Set.IsSyndeticSet` if and only if there
exists a finite subset $F \subseteq S$ such that for every $s \in S$ there exists $t \in F$ with
$t \cdot s \in A$. -/
@[to_additive (attr := simp, grind =) isAddSyndeticSet_iff
  /-- A subset $A \subseteq S$ of an additive semigroup $S$ satisfies `Set.IsAddSyndeticSet` if
  and only if there exists a finite subset $F \subseteq S$ such that for every $s \in S$ there
  exists $t \in F$ with $t + s \in A$. -/]
lemma isSyndeticSet_iff {A : Set S} :
    IsSyndeticSet A ↔ ∃ F : Finset S, ∀ s : S, ∃ t ∈ F, t * s ∈ A := Iff.rfl

/-- Characterization of `Set.IsSyndeticSet` via finite unions of left-translation preimages:
$A \subseteq S$ is syndetic iff $\bigcup_{t \in F} t^{-1} A = S$ for some finite
$F \subseteq S$. -/
@[to_additive isAddSyndeticSet_iff_iUnion_eq_univ
  /-- Characterization of `Set.IsAddSyndeticSet` via finite unions of additive left-translation
  preimages: $A \subseteq S$ is additively syndetic iff $\bigcup_{t \in F} (-t + A) = S$ for some
  finite $F \subseteq S$. -/]
theorem isSyndeticSet_iff_iUnion_eq_univ {A : Set S} :
    IsSyndeticSet A ↔ ∃ F : Finset S, (⋃ t ∈ F, leftPreimageSet t A) = Set.univ := by
  simp only [isSyndeticSet_iff, Set.eq_univ_iff_forall, Set.mem_iUnion, mem_leftPreimageSet_iff,
    exists_prop]

/-- A subset $T \subseteq S$ of a semigroup $S$ is thick if for every finite subset $F \subseteq S$
there exists $s \in S$ such that $t \cdot s \in T$ for all $t \in F$. -/
@[to_additive IsAddThickSet
  /-- A subset $T \subseteq S$ of an additive semigroup $S$ is additively thick if for every finite
  subset $F \subseteq S$ there exists $s \in S$ such that $t + s \in T$ for all $t \in F$. -/]
def IsThickSet (T : Set S) : Prop := ∀ F : Finset S, ∃ s : S, ∀ t ∈ F, t * s ∈ T

/-- A subset $T \subseteq S$ of a semigroup $S$ satisfies `Set.IsThickSet` if and only if for
every finite subset $F \subseteq S$ there exists $s \in S$ such that $t \cdot s \in T$ for all
$t \in F$. -/
@[to_additive (attr := simp, grind =) isAddThickSet_iff
  /-- A subset $T \subseteq S$ of an additive semigroup $S$ satisfies `Set.IsAddThickSet` if and
  only if for every finite subset $F \subseteq S$ there exists $s \in S$ such that $t + s \in T$
  for all $t \in F$. -/]
lemma isThickSet_iff {T : Set S} :
    IsThickSet T ↔ ∀ F : Finset S, ∃ s : S, ∀ t ∈ F, t * s ∈ T := Iff.rfl

/-- Characterization of `Set.IsThickSet` via finite intersections of left-translation preimages:
$T \subseteq S$ is thick iff $\bigcap_{t \in F} t^{-1} T \neq \emptyset$ for every finite
$F \subseteq S$. -/
@[to_additive isAddThickSet_iff_iInter_nonempty
  /-- Characterization of `Set.IsAddThickSet` via finite intersections of additive left-translation
  preimages: $T \subseteq S$ is additively thick iff $\bigcap_{t \in F} (-t + T) \neq \emptyset$
  for every finite $F \subseteq S$. -/]
theorem isThickSet_iff_iInter_nonempty {T : Set S} :
    IsThickSet T ↔ ∀ F : Finset S, (⋂ t ∈ F, leftPreimageSet t T).Nonempty := by
  simp only [isThickSet_iff, Set.Nonempty, Set.mem_iInter, mem_leftPreimageSet_iff]

/-- Pointwise characterization of `Set.IsThickSet`: $T \subseteq S$ is thick iff for every finite
$F \subseteq S$ there exists $s \in S$ with $F \cdot \{s\} \subseteq T$. -/
@[to_additive isAddThickSet_iff_exists_add_singleton_subset
  /-- Pointwise characterization of `Set.IsAddThickSet`: $T \subseteq S$ is additively thick iff
  for every finite $F \subseteq S$ there exists $s \in S$ with $F + \{s\} \subseteq T$. -/]
theorem isThickSet_iff_exists_mul_singleton_subset {T : Set S} :
    IsThickSet T ↔ ∀ F : Finset S, ∃ s : S, (F : Set S) * {s} ⊆ T := by
  refine ⟨fun h F ↦ ?_, fun h F ↦ ?_⟩
  · obtain ⟨s, hs⟩ := h F
    refine ⟨s, ?_⟩
    rintro _ ⟨t, ht, _, rfl, rfl⟩
    exact hs t ht
  · obtain ⟨s, hs⟩ := h F
    exact ⟨s, fun t ht ↦ hs ⟨t, ht, s, rfl, rfl⟩⟩

end Set

end SyndeticAndThickSubsetsInSemigroups

section SyndeticAndThickDuality

namespace Set

variable {S : Type*} [Semigroup S]

/-- Any superset of a syndetic set in $S$ is syndetic. -/
@[to_additive
  /-- Any superset of an additively syndetic set in $S$ is additively syndetic. -/]
theorem IsSyndeticSet.mono {A B : Set S} (hA : IsSyndeticSet A) (hAB : A ⊆ B) : IsSyndeticSet B :=
  let ⟨F, hF⟩ := hA; ⟨F, fun s ↦ let ⟨t, htF, hts⟩ := hF s; ⟨t, htF, hAB hts⟩⟩

/-- Any superset of a thick set in $S$ is thick. -/
@[to_additive
  /-- Any superset of an additively thick set in $S$ is additively thick. -/]
theorem IsThickSet.mono {A B : Set S} (hA : IsThickSet A) (hAB : A ⊆ B) : IsThickSet B :=
  fun F ↦ let ⟨s, hs⟩ := hA F; ⟨s, fun t htF ↦ hAB (hs t htF)⟩

/-- In a non-empty semigroup $S$, the universal set `Set.univ` is syndetic. -/
@[to_additive isAddSyndeticSet_univ
  /-- In a non-empty additive semigroup $S$, the universal set `Set.univ` is additively
  syndetic. -/]
theorem isSyndeticSet_univ [Nonempty S] : IsSyndeticSet (Set.univ : Set S) :=
  let ⟨s₀⟩ := ‹Nonempty S›; ⟨{s₀}, fun _ ↦ ⟨s₀, Finset.mem_singleton_self s₀, Set.mem_univ _⟩⟩

/-- In a non-empty semigroup $S$, the empty set is not syndetic. -/
@[to_additive not_isAddSyndeticSet_empty
  /-- In a non-empty additive semigroup $S$, the empty set is not additively syndetic. -/]
theorem not_isSyndeticSet_empty [Nonempty S] : ¬ IsSyndeticSet (∅ : Set S) :=
  let ⟨s₀⟩ := ‹Nonempty S›; fun ⟨_, hF⟩ ↦ let ⟨_, _, hmem⟩ := hF s₀; hmem

/-- In a non-empty semigroup $S$, the universal set `Set.univ` is thick. -/
@[to_additive isAddThickSet_univ
  /-- In a non-empty additive semigroup $S$, the universal set `Set.univ` is additively thick. -/]
theorem isThickSet_univ [Nonempty S] : IsThickSet (Set.univ : Set S) :=
  let ⟨s₀⟩ := ‹Nonempty S›; fun _ ↦ ⟨s₀, fun _ _ ↦ Set.mem_univ _⟩

/-- In a non-empty semigroup $S$, the empty set is not thick. -/
@[to_additive not_isAddThickSet_empty
  /-- In a non-empty additive semigroup $S$, the empty set is not additively thick. -/]
theorem not_isThickSet_empty [Nonempty S] : ¬ IsThickSet (∅ : Set S) :=
  let ⟨s₀⟩ := ‹Nonempty S›; fun h ↦ let ⟨_, hs⟩ := h {s₀}; hs s₀ (Finset.mem_singleton_self s₀)

/-- Complement duality: a subset $A \subseteq S$ is syndetic if and only if its complement
$S \setminus A$ is not thick. -/
@[to_additive isAddSyndeticSet_iff_not_isAddThickSet_compl
  /-- Complement duality: a subset $A \subseteq S$ is additively syndetic if and only if its
  complement $S \setminus A$ is not additively thick. -/]
theorem isSyndeticSet_iff_not_isThickSet_compl {A : Set S} :
    IsSyndeticSet A ↔ ¬ IsThickSet Aᶜ := by
  rw [isSyndeticSet_iff, isThickSet_iff]; push Not; simp only [Set.mem_compl_iff, not_not]

/-- Complement duality: a subset $A \subseteq S$ is thick if and only if its complement
$S \setminus A$ is not syndetic. -/
@[to_additive isAddThickSet_iff_not_isAddSyndeticSet_compl
  /-- Complement duality: a subset $A \subseteq S$ is additively thick if and only if its
  complement $S \setminus A$ is not additively syndetic. -/]
theorem isThickSet_iff_not_isSyndeticSet_compl {A : Set S} :
    IsThickSet A ↔ ¬ IsSyndeticSet Aᶜ := by
  rw [isSyndeticSet_iff_not_isThickSet_compl, compl_compl, not_not]

/-- Every syndetic subset $A \subseteq S$ has non-empty intersection with every thick subset
$T \subseteq S$. -/
@[to_additive IsAddSyndeticSet.inter_nonempty_of_isAddThickSet
  /-- Every additively syndetic subset $A \subseteq S$ has non-empty intersection with every
  additively thick subset $T \subseteq S$. -/]
theorem IsSyndeticSet.inter_nonempty_of_isThickSet {A T : Set S}
    (hA : IsSyndeticSet A) (hT : IsThickSet T) : (A ∩ T).Nonempty :=
  let ⟨F, hF⟩ := hA; let ⟨s, hs⟩ := hT F; let ⟨t, htF, htsA⟩ := hF s; ⟨t * s, htsA, hs t htF⟩

/-- Intersection duality: a subset $A \subseteq S$ is syndetic if and only if $A \cap T \neq
\emptyset$ for every thick subset $T \subseteq S$. -/
@[to_additive isAddSyndeticSet_iff_forall_isAddThickSet_inter_nonempty
  /-- Intersection duality: a subset $A \subseteq S$ is additively syndetic if and only if
  $A \cap T \neq \emptyset$ for every additively thick subset $T \subseteq S$. -/]
theorem isSyndeticSet_iff_forall_isThickSet_inter_nonempty {A : Set S} :
    IsSyndeticSet A ↔ ∀ T : Set S, IsThickSet T → (A ∩ T).Nonempty :=
  ⟨fun hA _ hT ↦ hA.inter_nonempty_of_isThickSet hT, fun h ↦
    isSyndeticSet_iff_not_isThickSet_compl.mpr fun hAc ↦ let ⟨_, hxA, hxAc⟩ := h Aᶜ hAc; hxAc hxA⟩

/-- Intersection duality: a subset $T \subseteq S$ is thick if and only if $T \cap A \neq
\emptyset$ for every syndetic subset $A \subseteq S$. -/
@[to_additive isAddThickSet_iff_forall_isAddSyndeticSet_inter_nonempty
  /-- Intersection duality: a subset $T \subseteq S$ is additively thick if and only if
  $T \cap A \neq \emptyset$ for every additively syndetic subset $A \subseteq S$. -/]
theorem isThickSet_iff_forall_isSyndeticSet_inter_nonempty {T : Set S} :
    IsThickSet T ↔ ∀ A : Set S, IsSyndeticSet A → (T ∩ A).Nonempty :=
  ⟨fun hT A hA ↦ Set.inter_comm T A ▸ hA.inter_nonempty_of_isThickSet hT, fun h ↦
    isThickSet_iff_not_isSyndeticSet_compl.mpr fun hTc ↦ let ⟨_, hxT, hxTc⟩ := h Tᶜ hTc; hxTc hxT⟩

/-- Left-translation invariance of thick sets in a semigroup $S$: if $T \subseteq S$ is thick, then
$g^{-1} T = \{x \in S \mid g \cdot x \in T\}$ is thick for every $g \in S$. -/
@[to_additive
  /-- Additive left-translation invariance of thick sets in an additive semigroup $S$: if
  $T \subseteq S$ is additively thick, then $-g + T = \{x \in S \mid g + x \in T\}$ is additively
  thick for every $g \in S$. -/]
theorem IsThickSet.preimage_mul_left {T : Set S} (hT : IsThickSet T) (g : S) :
    IsThickSet (leftPreimageSet g T) := by
  classical
  intro F; rcases hT (F.image (fun t ↦ g * t)) with ⟨s, hs⟩
  exact ⟨s, fun t htF ↦ by
    rw [mem_leftPreimageSet_iff, ← mul_assoc]
    exact hs (g * t) (Finset.mem_image.mpr ⟨t, htF, rfl⟩)⟩

end Set

end SyndeticAndThickDuality

section SyndeticAndThickInGroups

namespace Set

open scoped Pointwise

variable {G : Type*} [Group G]

/-- In a group $G$, the left-translation preimage `Set.leftPreimageSet` coincides with the
pointwise action `g⁻¹ • A`. -/
@[to_additive leftAddPreimageSet_eq_neg_vadd
  /-- In an additive group $G$, the additive left-translation preimage `Set.leftAddPreimageSet`
  coincides with the pointwise translation `-g +ᵥ A`. -/]
theorem leftPreimageSet_eq_inv_smul (g : G) (A : Set G) :
    leftPreimageSet g A = g⁻¹ • A := by
  ext x
  simp only [mem_leftPreimageSet_iff, Set.mem_smul_set_iff_inv_smul_mem, inv_inv, smul_eq_mul]

/-- In a group $G$, the left-translation preimage `Set.leftPreimageSet` coincides with the
pointwise product `{g⁻¹} * A`. -/
@[to_additive leftAddPreimageSet_eq_singleton_neg_add
  /-- In an additive group $G$, the additive left-translation preimage `Set.leftAddPreimageSet`
  coincides with the pointwise sum `{-g} + A`. -/]
theorem leftPreimageSet_eq_singleton_inv_mul (g : G) (A : Set G) :
    leftPreimageSet g A = {g⁻¹} * A := by
  rw [leftPreimageSet_eq_inv_smul, ← Set.singleton_smul]
  rfl

/-- Left-translation invariance of syndetic sets in a group $G$: if $A \subseteq G$ is syndetic,
then $g^{-1} A = \{x \in G \mid g \cdot x \in A\}$ is syndetic for every $g \in G$. -/
@[to_additive
  /-- Additive left-translation invariance of syndetic sets in an additive group $G$: if
  $A \subseteq G$ is additively syndetic, then $-g + A = \{x \in G \mid g + x \in A\}$ is
  additively syndetic for every $g \in G$. -/]
theorem IsSyndeticSet.preimage_mul_left {A : Set G} (hA : IsSyndeticSet A) (g : G) :
    IsSyndeticSet (leftPreimageSet g A) := by
  rw [isSyndeticSet_iff_not_isThickSet_compl] at hA ⊢
  exact fun hcompl ↦ hA ((hcompl.preimage_mul_left g⁻¹).mono fun x hx hxA ↦
    hx (by rw [mem_leftPreimageSet_iff, mul_inv_cancel_left]; exact hxA))

/-- In a group $G$, $g^{-1} A$ is syndetic if and only if $A$ is syndetic. -/
@[to_additive (attr := grind =) isAddSyndeticSet_leftAddPreimageSet_iff
  /-- In an additive group $G$, $-g + A$ is additively syndetic if and only if $A$ is additively
  syndetic. -/]
theorem isSyndeticSet_leftPreimageSet_iff {A : Set G} (g : G) :
    IsSyndeticSet (leftPreimageSet g A) ↔ IsSyndeticSet A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.preimage_mul_left g⟩
  refine (h.preimage_mul_left g⁻¹).mono fun x hx ↦ ?_
  simpa only [mem_leftPreimageSet_iff, mul_inv_cancel_left] using hx

/-- In a group $G$, $g^{-1} T$ is thick if and only if $T$ is thick. -/
@[to_additive (attr := grind =) isAddThickSet_leftAddPreimageSet_iff
  /-- In an additive group $G$, $-g + T$ is additively thick if and only if $T$ is additively
  thick. -/]
theorem isThickSet_leftPreimageSet_iff {T : Set G} (g : G) :
    IsThickSet (leftPreimageSet g T) ↔ IsThickSet T := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.preimage_mul_left g⟩
  refine (h.preimage_mul_left g⁻¹).mono fun x hx ↦ ?_
  simpa only [mem_leftPreimageSet_iff, mul_inv_cancel_left] using hx

end Set

end SyndeticAndThickInGroups

section NonVacuityExamples

namespace Set

/-- Positive non-vacuity witness for `Set.IsAddSyndeticSet`: the proper subset $2\mathbb{Z}$ of
even integers in $\mathbb{Z}$ is additively syndetic and distinct from `Set.univ`. -/
theorem exists_nontrivial_isAddSyndeticSet_ne_univ :
    ∃ (G : Type) (_ : Nontrivial G) (_ : AddGroup G) (A : Set G),
      IsAddSyndeticSet A ∧ A ≠ Set.univ := by
  refine ⟨ℤ, inferInstance, inferInstance, {x : ℤ | x % 2 = 0}, ⟨{0, 1}, fun s ↦ ?_⟩, ?_⟩
  · by_cases h : s % 2 = 0
    · exact ⟨0, by simp, by simpa using h⟩
    · refine ⟨1, by simp, ?_⟩
      simp only [Set.mem_ofPred_eq]
      omega
  · intro huniv
    have hmem : (1 : ℤ) ∈ {x : ℤ | x % 2 = 0} := by rw [huniv]; trivial
    simp only [Set.mem_ofPred_eq] at hmem
    omega

/-- Negative non-tautology witness for `Set.IsAddSyndeticSet` on $\mathbb{Z}$. -/
theorem exists_nontrivial_not_isAddSyndeticSet :
    ∃ (G : Type) (_ : Nontrivial G) (_ : AddGroup G) (A : Set G), ¬ IsAddSyndeticSet A :=
  ⟨ℤ, inferInstance, inferInstance, ∅, not_isAddSyndeticSet_empty⟩

/-- Positive non-vacuity witness for `Set.IsAddThickSet`: the proper subset $\mathbb{Z}_{\ge 0}$
of nonnegative integers in $\mathbb{Z}$ is additively thick and distinct from `Set.univ`. -/
theorem exists_nontrivial_isAddThickSet_ne_univ :
    ∃ (G : Type) (_ : Nontrivial G) (_ : AddGroup G) (T : Set G),
      IsAddThickSet T ∧ T ≠ Set.univ := by
  refine ⟨ℤ, inferInstance, inferInstance, {x : ℤ | 0 ≤ x}, fun F ↦ ?_, ?_⟩
  · have h_bound : ∃ m : ℤ, ∀ t ∈ F, m ≤ t := by
      induction F using Finset.cons_induction with
      | empty => exact ⟨0, by simp⟩
      | cons a s _ ih =>
        obtain ⟨m, hm⟩ := ih
        refine ⟨min a m, fun t ht ↦ ?_⟩
        rcases Finset.mem_cons.mp ht with rfl | hts
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (hm t hts)
    obtain ⟨m, hm⟩ := h_bound
    refine ⟨-m, fun t ht ↦ ?_⟩
    have hmt := hm t ht
    simp only [Set.mem_ofPred_eq]
    omega
  · intro huniv
    have hmem : (-1 : ℤ) ∈ {x : ℤ | 0 ≤ x} := by rw [huniv]; trivial
    simp only [Set.mem_ofPred_eq] at hmem
    omega

/-- Negative non-tautology witness for `Set.IsAddThickSet` on $\mathbb{Z}$. -/
theorem exists_nontrivial_not_isAddThickSet :
    ∃ (G : Type) (_ : Nontrivial G) (_ : AddGroup G) (T : Set G), ¬ IsAddThickSet T :=
  ⟨ℤ, inferInstance, inferInstance, ∅, not_isAddThickSet_empty⟩

/-- Positive non-vacuity witness for `Set.IsSyndeticSet` on a nontrivial multiplicative group. -/
theorem exists_nontrivial_isSyndeticSet_ne_univ :
    ∃ (G : Type) (_ : Nontrivial G) (_ : Group G) (A : Set G),
      IsSyndeticSet A ∧ A ≠ Set.univ := by
  obtain ⟨G, hG, hAdd, A, ⟨F, hF⟩, hne⟩ := exists_nontrivial_isAddSyndeticSet_ne_univ
  refine ⟨Multiplicative G, inferInstance, inferInstance, Multiplicative.toAdd ⁻¹' A,
    ⟨F.map Multiplicative.ofAdd.toEmbedding, fun s ↦ ?_⟩, ?_⟩
  · obtain ⟨t, htF, hts⟩ := hF (Multiplicative.toAdd s)
    refine ⟨Multiplicative.ofAdd t, Finset.mem_map.mpr ⟨t, htF, rfl⟩, ?_⟩
    simpa only [Set.mem_preimage, toAdd_mul, toAdd_ofAdd] using hts
  · intro huniv
    apply hne
    apply Set.eq_univ_of_forall
    intro x
    have hx : Multiplicative.ofAdd x ∈ Multiplicative.toAdd ⁻¹' A := by
      rw [huniv]; trivial
    simpa only [Set.mem_preimage, toAdd_ofAdd] using hx

/-- Negative non-tautology witness for `Set.IsSyndeticSet` on a nontrivial multiplicative group. -/
theorem exists_nontrivial_not_isSyndeticSet :
    ∃ (G : Type) (_ : Nontrivial G) (_ : Group G) (A : Set G), ¬ IsSyndeticSet A :=
  ⟨Multiplicative ℤ, inferInstance, inferInstance, ∅, not_isSyndeticSet_empty⟩

/-- Positive non-vacuity witness for `Set.IsThickSet` on a nontrivial multiplicative group. -/
theorem exists_nontrivial_isThickSet_ne_univ :
    ∃ (G : Type) (_ : Nontrivial G) (_ : Group G) (T : Set G),
      IsThickSet T ∧ T ≠ Set.univ := by
  obtain ⟨G, hG, hAdd, T, hT, hne⟩ := exists_nontrivial_isAddThickSet_ne_univ
  refine ⟨Multiplicative G, inferInstance, inferInstance, Multiplicative.toAdd ⁻¹' T,
    fun F ↦ ?_, ?_⟩
  · obtain ⟨s, hs⟩ := hT (F.map Multiplicative.toAdd.toEmbedding)
    refine ⟨Multiplicative.ofAdd s, fun t ht ↦ ?_⟩
    have ht' : Multiplicative.toAdd t ∈ F.map Multiplicative.toAdd.toEmbedding :=
      Finset.mem_map.mpr ⟨t, ht, rfl⟩
    simpa only [Set.mem_preimage, toAdd_mul, toAdd_ofAdd] using hs (Multiplicative.toAdd t) ht'
  · intro huniv
    apply hne
    apply Set.eq_univ_of_forall
    intro x
    have hx : Multiplicative.ofAdd x ∈ Multiplicative.toAdd ⁻¹' T := by
      rw [huniv]; trivial
    simpa only [Set.mem_preimage, toAdd_ofAdd] using hx

/-- Negative non-tautology witness for `Set.IsThickSet` on a nontrivial multiplicative group. -/
theorem exists_nontrivial_not_isThickSet :
    ∃ (G : Type) (_ : Nontrivial G) (_ : Group G) (T : Set G), ¬ IsThickSet T :=
  ⟨Multiplicative ℤ, inferInstance, inferInstance, ∅, not_isThickSet_empty⟩

end Set

end NonVacuityExamples
