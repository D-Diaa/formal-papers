/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Cardinal.CardinalInvariants.Basic
public import PaperLib.Topology.SelectionPrinciples.Basic
public import PaperLib.Topology.SelectionPrinciples.MrowkaIsbell

/-!
# Almost Disjoint Ideals, Mathias Selectivity, and $+$-Ramseyness

This module develops almost disjoint families on arbitrary types, their generated ideals and
co-ideals, Mathias's selectivity lemma for $\mathcal{I}(\mathcal{A})^+$, Hrušák's tree
$+$-Ramseyness property, and the cardinal invariant $\mathfrak{r}_a$ together with Hrušák's
bound $\mathfrak{r}_a \le \mathfrak{a}_T$ under standard Lean axioms:

1. **Almost disjoint families on arbitrary types (`PaperLib.Set.IsAlmostDisjointOn`)**:
   the predicate `(∀ A ∈ 𝒜, A.Infinite) ∧ 𝒜.Pairwise (fun A B ↦ (A ∩ B).Finite)`, with
   `_def`/`_iff` unfolding, monotonicity, bridge to `Topology.IsAlmostDisjointFamily` on
   $\mathbb{N}$ (`PaperLib.Set.isAlmostDisjointOn_nat_iff`), and transport along bijections
   `e : D ≃ D'` (`PaperLib.Set.isAlmostDisjointOn_image_equiv_iff`).
2. **Generated ideals and positive sets (`PaperLib.Set.almostDisjointIdeal`,
   `PaperLib.Set.almostDisjointPositive`)**:
   $\mathcal{I}(\mathcal{A}) = \{S \subseteq D \mid \exists \mathcal{F} : \mathrm{Finset}\,
   \mathcal{A},\ (S \setminus \bigcup_{A \in \mathcal{F}} A.1).\mathrm{Finite}\}$ and its co-ideal
   $\mathcal{I}(\mathcal{A})^+ = \mathcal{P}(D) \setminus \mathcal{I}(\mathcal{A})$, with ideal
   closure laws, `PaperLib.Set.mem_almostDisjointPositive_of_finite_inter`, properness
   `PaperLib.Set.univ_notMem_almostDisjointIdeal` when $\mathcal{A}$ is infinite and almost
   disjoint, and bijection transport.
3. **Mathias's selectivity lemma (`PaperLib.Set.hasSingleSelection_almostDisjointPositive`)**:
   for every almost disjoint family $\mathcal{A}$ on any type $D$,
   $S_1(\mathcal{I}(\mathcal{A})^+, \mathcal{I}(\mathcal{A})^+)$ holds (and hence
   $S_{\mathrm{fin}}(\mathcal{I}(\mathcal{A})^+, \mathcal{I}(\mathcal{A})^+)$ holds via
   `PaperLib.Set.hasFinSelection_almostDisjointPositive`).
4. **Tree $+$-Ramseyness and Hrušák's invariant (`PaperLib.Set.IsPlusRamsey`,
   `PaperLib.Cardinal.plusRamseyNumber`)**:
   tree $+$-Ramseyness on `Descriptive.tree D`, bijection invariance, the $+$-Ramseyness theorem
   for countable families (`PaperLib.Set.IsPlusRamsey.of_countable`), the invariant $\mathfrak{r}_a$
   (`PaperLib.Cardinal.plusRamseyNumber`), attainment
   `PaperLib.Cardinal.exists_not_isPlusRamsey_mk_eq_plusRamseyNumber`,
   Hrušák's Proposition II.4 bound $\mathfrak{r}_a \le \mathfrak{a}_T$
   (`PaperLib.Cardinal.plusRamseyNumber_le_compactPartitionNumber`), and
   $\aleph_1 \le \mathfrak{r}_a \le \mathfrak{c}$.
5. **Positive and negative witnesses**:
   almost disjointness and selectivity on `Topology.treeBranchFamily`, a countable disjoint column
   partition on $\mathbb{N}$ generating a $+$-Ramsey ideal, and Hrušák's compact-partition family
   giving a non-$+$-Ramsey ideal of cardinality $\mathfrak{a}_T$
   (`PaperLib.Cardinal.Baire.compactPartitionNumber`).

## Main definitions

- `PaperLib.Set.IsAlmostDisjointOn`, `PaperLib.Set.almostDisjointIdeal`,
  `PaperLib.Set.almostDisjointPositive`, `PaperLib.Set.IsPlusRamsey`: almost disjoint families on
  arbitrary types, generated ideals and positive co-ideals, and tree $+$-Ramseyness.
- `PaperLib.Cardinal.plusRamseyNumber`: Hrušák's $+$-Ramsey cardinal invariant $\mathfrak{r}_a$.

## Main results

- `PaperLib.Set.isAlmostDisjointOn_def`, `PaperLib.Set.isAlmostDisjointOn_iff`,
  `PaperLib.Set.IsAlmostDisjointOn.infinite_of_mem`,
  `PaperLib.Set.IsAlmostDisjointOn.finite_inter`, `PaperLib.Set.IsAlmostDisjointOn.mono`,
  `PaperLib.Set.isAlmostDisjointOn_nat_iff`, `PaperLib.Set.isAlmostDisjointOn_image_equiv_iff`.
- `PaperLib.Set.almostDisjointIdeal_def`, `PaperLib.Set.mem_almostDisjointIdeal_iff`,
  `PaperLib.Set.almostDisjointPositive_def`, `PaperLib.Set.mem_almostDisjointPositive_iff`,
  `PaperLib.Set.finite_mem_almostDisjointIdeal`, `PaperLib.Set.subset_mem_almostDisjointIdeal`,
  `PaperLib.Set.union_mem_almostDisjointIdeal`,
  `PaperLib.Set.superset_mem_almostDisjointPositive`,
  `PaperLib.Set.infinite_of_mem_almostDisjointPositive`,
  `PaperLib.Set.mem_almostDisjointPositive_of_finite_inter`,
  `PaperLib.Set.univ_notMem_almostDisjointIdeal`,
  `PaperLib.Set.univ_mem_almostDisjointPositive`,
  `PaperLib.Set.mem_almostDisjointIdeal_image_equiv_iff`,
  `PaperLib.Set.mem_almostDisjointPositive_image_equiv_iff`.
- `PaperLib.Set.hasSingleSelection_almostDisjointPositive`,
  `PaperLib.Set.hasFinSelection_almostDisjointPositive`.
- `PaperLib.Set.isPlusRamsey_def`, `PaperLib.Set.isPlusRamsey_iff`,
  `PaperLib.Set.isPlusRamsey_iff_body`, `PaperLib.Set.isPlusRamsey_image_equiv_iff`,
  `PaperLib.Set.IsPlusRamsey.of_countable`.
- `PaperLib.Cardinal.plusRamseyNumber_def`,
  `PaperLib.Cardinal.plusRamseyNumber_le_of_not_isPlusRamsey`,
  `PaperLib.Cardinal.plusRamseyNumber_le_compactPartitionNumber`,
  `PaperLib.Cardinal.exists_not_isPlusRamsey_mk_eq_plusRamseyNumber`,
  `PaperLib.Cardinal.plusRamseyNumber_le_continuum`,
  `PaperLib.Cardinal.aleph_one_le_plusRamseyNumber`.
- `PaperLib.Set.isAlmostDisjointOn_treeBranchFamily`,
  `PaperLib.Set.hasSingleSelection_almostDisjointPositive_treeBranchFamily`,
  `PaperLib.Set.exists_not_isAlmostDisjointOn_nat`,
  `PaperLib.Set.exists_infinite_isAlmostDisjointOn_isPlusRamsey_nat`,
  `PaperLib.Cardinal.exists_compactPartition_not_isPlusRamsey_nat`.

## References

- T. Bartoszyński and H. Judah, *Set Theory: On the Structure of the Real Line*, A K Peters, 1995,
  DOI `10.1201/9781439863466`, ISBN `1-56881-044-X`.
- T. Jech, *Set Theory*, 3rd millennium ed., Springer, 2003, DOI `10.1007/3-540-44761-x`,
  ISBN `978-3-540-44085-7`.
- A. R. D. Mathias, *Happy families*, Annals of Mathematical Logic **12** (1977), 59–111,
  DOI `10.1016/0003-4843(77)90006-7`.
- M. Hrušák, *Almost Disjoint Families and Topology*, in *Recent Progress in General Topology
  III*, Atlantis Press, 2013, DOI `10.2991/978-94-6239-024-9_14`.
- M. Hrušák, D. Meza-Alcántara, E. Thümmel, and C. Uzcátegui, *Ramsey type properties of ideals*,
  Annals of Pure and Applied Logic **168** (2017), 2022–2049, DOI `10.1016/j.apal.2017.06.001`.
-/

public section

open Filter _root_.Set
open scoped Cardinal

universe u v

namespace PaperLib.Set

/-! ### Almost Disjoint Families on Arbitrary Types -/

section AlmostDisjointOn

/-- A family $\mathcal{A}$ of subsets of $D$ is *almost disjoint* if every member is infinite
and any two distinct members have finite intersection. -/
@[expose]
def IsAlmostDisjointOn {D : Type*} (𝒜 : _root_.Set (_root_.Set D)) : Prop :=
  (∀ A ∈ 𝒜, A.Infinite) ∧ 𝒜.Pairwise (fun A B ↦ (A ∩ B).Finite)

/-- Definitional equality unfolding `PaperLib.Set.IsAlmostDisjointOn`. -/
lemma isAlmostDisjointOn_def {D : Type*} (𝒜 : _root_.Set (_root_.Set D)) :
    IsAlmostDisjointOn 𝒜 =
      ((∀ A ∈ 𝒜, A.Infinite) ∧ 𝒜.Pairwise (fun A B ↦ (A ∩ B).Finite)) := rfl

/-- Characterization of `PaperLib.Set.IsAlmostDisjointOn`. -/
@[grind =]
theorem isAlmostDisjointOn_iff {D : Type*} {𝒜 : _root_.Set (_root_.Set D)} :
    IsAlmostDisjointOn 𝒜 ↔
      (∀ A ∈ 𝒜, A.Infinite) ∧ 𝒜.Pairwise (fun A B ↦ (A ∩ B).Finite) := Iff.rfl

/-- Every member of an almost disjoint family is infinite. -/
theorem IsAlmostDisjointOn.infinite_of_mem {D : Type*} {𝒜 : _root_.Set (_root_.Set D)}
    (h𝒜 : IsAlmostDisjointOn 𝒜) {A : _root_.Set D} (hA : A ∈ 𝒜) : A.Infinite := h𝒜.1 A hA

/-- Any two distinct members of an almost disjoint family have finite intersection. -/
theorem IsAlmostDisjointOn.finite_inter {D : Type*} {𝒜 : _root_.Set (_root_.Set D)}
    (h𝒜 : IsAlmostDisjointOn 𝒜) {A B : _root_.Set D} (hA : A ∈ 𝒜) (hB : B ∈ 𝒜) (hne : A ≠ B) :
    (A ∩ B).Finite := h𝒜.2 hA hB hne

/-- Any subfamily of an almost disjoint family is almost disjoint. -/
theorem IsAlmostDisjointOn.mono {D : Type*} {𝒜 ℬ : _root_.Set (_root_.Set D)}
    (hℬ : IsAlmostDisjointOn ℬ) (hsub : 𝒜 ⊆ ℬ) : IsAlmostDisjointOn 𝒜 :=
  ⟨fun _ hA ↦ hℬ.1 _ (hsub hA), hℬ.2.mono hsub⟩

/-- On $\mathbb{N}$, `PaperLib.Set.IsAlmostDisjointOn` coincides with
`Topology.IsAlmostDisjointFamily`. -/
theorem isAlmostDisjointOn_nat_iff {𝒜 : _root_.Set (_root_.Set ℕ)} :
    IsAlmostDisjointOn 𝒜 ↔ Topology.IsAlmostDisjointFamily 𝒜 := by
  rw [isAlmostDisjointOn_iff, Topology.isAlmostDisjointFamily_iff]; rfl

private lemma image_symm_image_equiv {D : Type u} {D' : Type v} (e : D ≃ D')
    (𝒜 : _root_.Set (_root_.Set D)) :
    (fun B ↦ e.symm '' B) '' ((fun A ↦ e '' A) '' 𝒜) = 𝒜 := by
  ext A; simp only [_root_.Set.mem_image]
  exact ⟨fun ⟨_, ⟨A₀, hA₀, rfl⟩, hEq⟩ ↦ by
      have hpre : e.symm '' (e '' A₀) = A₀ := by simp [← _root_.Set.image_comp]
      exact hEq ▸ hpre.symm ▸ hA₀,
    fun hA ↦ ⟨e '' A, ⟨A, hA, rfl⟩, by simp [← _root_.Set.image_comp]⟩⟩

private lemma isAlmostDisjointOn_image_equiv {D : Type u} {D' : Type v} (e : D ≃ D')
    {𝒜 : _root_.Set (_root_.Set D)} (h𝒜 : IsAlmostDisjointOn 𝒜) :
    IsAlmostDisjointOn ((fun A ↦ e '' A) '' 𝒜) := by
  refine ⟨fun _ ⟨A, hA, hEq⟩ ↦ hEq ▸ (h𝒜.infinite_of_mem hA).image e.injective.injOn, ?_⟩
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
  rw [← _root_.Set.image_inter e.injective]
  exact (h𝒜.finite_inter hA hB fun h ↦ hne (congrArg (fun S ↦ e '' S) h)).image e

/-- Almost disjointness is invariant under transporting sets along a bijection `e : D ≃ D'`. -/
theorem isAlmostDisjointOn_image_equiv_iff {D : Type u} {D' : Type v} (e : D ≃ D')
    (𝒜 : _root_.Set (_root_.Set D)) :
    IsAlmostDisjointOn ((fun A ↦ e '' A) '' 𝒜) ↔ IsAlmostDisjointOn 𝒜 :=
  ⟨fun h ↦ (image_symm_image_equiv e 𝒜) ▸ isAlmostDisjointOn_image_equiv e.symm h,
    isAlmostDisjointOn_image_equiv e⟩

end AlmostDisjointOn

/-! ### Ideals and Co-Ideals Generated by Almost Disjoint Families -/

section AlmostDisjointIdeal

variable {D : Type*} {𝒜 : _root_.Set (_root_.Set D)}

/-- The ideal $\mathcal{I}(\mathcal{A})$ generated by $\mathcal{A}$ together with finite subsets:
sets $S \subseteq D$ contained modulo finite in a finite union of members of $\mathcal{A}$. -/
@[expose]
def almostDisjointIdeal {D : Type*} (𝒜 : _root_.Set (_root_.Set D)) : _root_.Set (_root_.Set D) :=
  {S : _root_.Set D | ∃ ℱ : Finset 𝒜, (S \ ⋃ A ∈ ℱ, A.1).Finite}

/-- Definitional equality unfolding `PaperLib.Set.almostDisjointIdeal`. -/
lemma almostDisjointIdeal_def {D : Type*} (𝒜 : _root_.Set (_root_.Set D)) :
    almostDisjointIdeal 𝒜 =
      {S : _root_.Set D | ∃ ℱ : Finset 𝒜, (S \ ⋃ A ∈ ℱ, A.1).Finite} := rfl

/-- Membership characterization of `PaperLib.Set.almostDisjointIdeal`. -/
@[grind =]
theorem mem_almostDisjointIdeal_iff {S : _root_.Set D} :
    S ∈ almostDisjointIdeal 𝒜 ↔ ∃ ℱ : Finset 𝒜, (S \ ⋃ A ∈ ℱ, A.1).Finite := Iff.rfl

/-- The co-ideal $\mathcal{I}(\mathcal{A})^+ = \mathcal{P}(D) \setminus \mathcal{I}(\mathcal{A})$
of $\mathcal{I}(\mathcal{A})$-positive subsets of $D$. -/
@[expose]
def almostDisjointPositive {D : Type*} (𝒜 : _root_.Set (_root_.Set D)) :
    _root_.Set (_root_.Set D) :=
  (almostDisjointIdeal 𝒜)ᶜ

/-- Definitional equality unfolding `PaperLib.Set.almostDisjointPositive`. -/
lemma almostDisjointPositive_def {D : Type*} (𝒜 : _root_.Set (_root_.Set D)) :
    almostDisjointPositive 𝒜 = (almostDisjointIdeal 𝒜)ᶜ := rfl

/-- Membership characterization of `PaperLib.Set.almostDisjointPositive`. -/
@[simp, grind =]
theorem mem_almostDisjointPositive_iff {S : _root_.Set D} :
    S ∈ almostDisjointPositive 𝒜 ↔ S ∉ almostDisjointIdeal 𝒜 := Iff.rfl

/-- Universal quantifier characterization of `PaperLib.Set.almostDisjointPositive`. -/
theorem mem_almostDisjointPositive_iff_forall {S : _root_.Set D} :
    S ∈ almostDisjointPositive 𝒜 ↔ ∀ ℱ : Finset 𝒜, (S \ ⋃ A ∈ ℱ, A.1).Infinite := by
  simp only [mem_almostDisjointPositive_iff, mem_almostDisjointIdeal_iff, not_exists,
    _root_.Set.not_finite]

/-- Characterization of `PaperLib.Set.almostDisjointIdeal` via finite subsets of `Set D` contained
in $\mathcal{A}$. -/
theorem mem_almostDisjointIdeal_iff_exists_finset_subset {S : _root_.Set D} :
    S ∈ almostDisjointIdeal 𝒜 ↔
      ∃ ℱ : Finset (_root_.Set D), (ℱ : _root_.Set (_root_.Set D)) ⊆ 𝒜 ∧
        (S \ ⋃ A ∈ ℱ, A).Finite := by
  classical
  constructor
  · rintro ⟨ℱ, hℱ⟩
    refine ⟨ℱ.image Subtype.val, fun A hA ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp hA) with ⟨B, -, rfl⟩; exact B.2
    · convert hℱ using 2; ext x; simp
  · rintro ⟨ℱ, hsub, hℱ⟩
    refine ⟨ℱ.attach.image (fun A ↦ ⟨A.1, hsub (Finset.mem_coe.mpr A.2)⟩), ?_⟩
    have heq :
        (⋃ A ∈ ℱ.attach.image (fun A ↦ (⟨A.1, hsub (Finset.mem_coe.mpr A.2)⟩ : 𝒜)), A.1) =
          ⋃ A ∈ ℱ, A := by
      ext x
      simp only [_root_.Set.mem_iUnion, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists, exists_prop]
      exact ⟨fun ⟨_, _, ⟨A, hA, hAB⟩, hx⟩ ↦ ⟨A, hA, by cases hAB; exact hx⟩,
        fun ⟨A, hA, hx⟩ ↦ ⟨A, hsub hA, ⟨A, hA, rfl⟩, hx⟩⟩
    exact heq ▸ hℱ

/-- The empty set belongs to `PaperLib.Set.almostDisjointIdeal 𝒜`. -/
theorem empty_mem_almostDisjointIdeal : (∅ : _root_.Set D) ∈ almostDisjointIdeal 𝒜 :=
  ⟨∅, by simp⟩

/-- Every finite subset of $D$ belongs to `PaperLib.Set.almostDisjointIdeal 𝒜`. -/
theorem finite_mem_almostDisjointIdeal {S : _root_.Set D} (hS : S.Finite) :
    S ∈ almostDisjointIdeal 𝒜 :=
  ⟨∅, by simpa using hS⟩

/-- `PaperLib.Set.almostDisjointIdeal 𝒜` is downward closed under inclusion. -/
theorem subset_mem_almostDisjointIdeal {S T : _root_.Set D} (hST : S ⊆ T)
    (hT : T ∈ almostDisjointIdeal 𝒜) : S ∈ almostDisjointIdeal 𝒜 := by
  rcases mem_almostDisjointIdeal_iff.mp hT with ⟨ℱ, hℱ⟩
  exact ⟨ℱ, hℱ.subset (_root_.Set.sdiff_subset_sdiff_left hST)⟩

/-- `PaperLib.Set.almostDisjointIdeal 𝒜` is closed under binary unions. -/
theorem union_mem_almostDisjointIdeal {S T : _root_.Set D}
    (hS : S ∈ almostDisjointIdeal 𝒜) (hT : T ∈ almostDisjointIdeal 𝒜) :
    S ∪ T ∈ almostDisjointIdeal 𝒜 := by
  classical
  rcases mem_almostDisjointIdeal_iff.mp hS with ⟨ℱ₁, hℱ₁⟩
  rcases mem_almostDisjointIdeal_iff.mp hT with ⟨ℱ₂, hℱ₂⟩
  refine ⟨ℱ₁ ∪ ℱ₂, (hℱ₁.union hℱ₂).subset ?_⟩
  intro x ⟨hxST, hnot⟩
  rcases hxST with hxS | hxT
  · exact Or.inl ⟨hxS, fun h ↦ by
      rcases _root_.Set.mem_iUnion₂.mp h with ⟨A, hA, hxA⟩
      exact hnot (_root_.Set.mem_biUnion (Finset.mem_union_left ℱ₂ hA) hxA)⟩
  · exact Or.inr ⟨hxT, fun h ↦ by
      rcases _root_.Set.mem_iUnion₂.mp h with ⟨A, hA, hxA⟩
      exact hnot (_root_.Set.mem_biUnion (Finset.mem_union_right ℱ₁ hA) hxA)⟩

/-- `PaperLib.Set.almostDisjointPositive 𝒜` is upward closed under inclusion. -/
theorem superset_mem_almostDisjointPositive {S T : _root_.Set D} (hST : S ⊆ T)
    (hS : S ∈ almostDisjointPositive 𝒜) : T ∈ almostDisjointPositive 𝒜 :=
  fun hT ↦ hS (subset_mem_almostDisjointIdeal hST hT)

/-- Every $\mathcal{I}(\mathcal{A})$-positive set is infinite. -/
theorem infinite_of_mem_almostDisjointPositive {S : _root_.Set D}
    (hS : S ∈ almostDisjointPositive 𝒜) : S.Infinite :=
  fun hfin ↦ hS (finite_mem_almostDisjointIdeal hfin)

/-- Every infinite subset of $D$ having finite intersection with each $A \in \mathcal{A}$ belongs
to `PaperLib.Set.almostDisjointPositive 𝒜`. -/
theorem mem_almostDisjointPositive_of_finite_inter {S : _root_.Set D} (hS : S.Infinite)
    (hinter : ∀ A ∈ 𝒜, (S ∩ A).Finite) : S ∈ almostDisjointPositive 𝒜 := by
  rintro ⟨ℱ, hℱ⟩
  have hsub : S ⊆ (S \ ⋃ A ∈ ℱ, A.1) ∪ ⋃ A ∈ ℱ, (S ∩ A.1) := by
    intro x hxS
    by_cases hxU : x ∈ ⋃ A ∈ ℱ, A.1
    · rcases _root_.Set.mem_iUnion₂.mp hxU with ⟨A, hA, hxA⟩
      exact Or.inr (_root_.Set.mem_biUnion hA ⟨hxS, hxA⟩)
    · exact Or.inl ⟨hxS, hxU⟩
  have hfinU : (⋃ A ∈ ℱ, (S ∩ A.1)).Finite :=
    ℱ.finite_toSet.biUnion fun A _ ↦ hinter A.1 A.2
  exact hS ((hℱ.union hfinU).subset hsub)

/-- When $\mathcal{A}$ is infinite and almost disjoint, `Set.univ` is not in
`PaperLib.Set.almostDisjointIdeal 𝒜`, so $\mathcal{I}(\mathcal{A})$ is a proper ideal. -/
theorem univ_notMem_almostDisjointIdeal (hinf : 𝒜.Infinite) (h𝒜 : IsAlmostDisjointOn 𝒜) :
    (_root_.Set.univ : _root_.Set D) ∉ almostDisjointIdeal 𝒜 := by
  rintro ⟨ℱ, hℱ⟩
  obtain ⟨B, hB𝒜, hBnot⟩ := (hinf.sdiff (ℱ.image Subtype.val).finite_toSet).nonempty
  have hBsub : B ⊆ (_root_.Set.univ \ ⋃ A ∈ ℱ, A.1) ∪ ⋃ A ∈ ℱ, (B ∩ A.1) := fun x hxB ↦ by
    by_cases hxU : x ∈ ⋃ A ∈ ℱ, A.1
    · rcases _root_.Set.mem_iUnion₂.mp hxU with ⟨A, hA, hxA⟩
      exact Or.inr (_root_.Set.mem_biUnion hA ⟨hxB, hxA⟩)
    · exact Or.inl ⟨_root_.Set.mem_univ x, hxU⟩
  have hfinU : (⋃ A ∈ ℱ, (B ∩ A.1)).Finite :=
    ℱ.finite_toSet.biUnion fun A hA ↦ h𝒜.finite_inter hB𝒜 A.2 fun heq ↦
      hBnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨A, hA, heq.symm⟩))
  exact h𝒜.infinite_of_mem hB𝒜 ((hℱ.union hfinU).subset hBsub)

/-- When $\mathcal{A}$ is infinite and almost disjoint, `Set.univ` belongs to
`PaperLib.Set.almostDisjointPositive 𝒜`. -/
theorem univ_mem_almostDisjointPositive (hinf : 𝒜.Infinite) (h𝒜 : IsAlmostDisjointOn 𝒜) :
    (_root_.Set.univ : _root_.Set D) ∈ almostDisjointPositive 𝒜 :=
  univ_notMem_almostDisjointIdeal hinf h𝒜

private lemma mem_almostDisjointIdeal_image_equiv {D : Type u} {D' : Type v} (e : D ≃ D')
    (𝒜 : _root_.Set (_root_.Set D)) {S : _root_.Set D} (hS : S ∈ almostDisjointIdeal 𝒜) :
    e '' S ∈ almostDisjointIdeal ((fun A ↦ e '' A) '' 𝒜) := by
  classical
  rcases mem_almostDisjointIdeal_iff.mp hS with ⟨ℱ, hℱ⟩
  let f : 𝒜 → ((fun A ↦ e '' A) '' 𝒜) := fun A ↦ ⟨e '' A.1, ⟨A.1, A.2, rfl⟩⟩
  refine ⟨ℱ.image f, (hℱ.image e).subset ?_⟩
  rintro _ ⟨⟨x, hxS, rfl⟩, hnot⟩
  refine ⟨x, ⟨hxS, fun hxU ↦ hnot ?_⟩, rfl⟩
  rcases _root_.Set.mem_iUnion₂.mp hxU with ⟨A, hA, hxA⟩
  exact _root_.Set.mem_biUnion (Finset.mem_image_of_mem f hA) ⟨x, hxA, rfl⟩

/-- Membership in `PaperLib.Set.almostDisjointIdeal` is preserved by transporting along a bijection
`e : D ≃ D'`. -/
theorem mem_almostDisjointIdeal_image_equiv_iff {D : Type u} {D' : Type v} (e : D ≃ D')
    (𝒜 : _root_.Set (_root_.Set D)) (S : _root_.Set D) :
    e '' S ∈ almostDisjointIdeal ((fun A ↦ e '' A) '' 𝒜) ↔ S ∈ almostDisjointIdeal 𝒜 := by
  refine ⟨fun h ↦ ?_, mem_almostDisjointIdeal_image_equiv e 𝒜⟩
  have hbackS : e.symm '' (e '' S) = S := by simp [← _root_.Set.image_comp]
  rw [← hbackS, ← image_symm_image_equiv e 𝒜]
  exact mem_almostDisjointIdeal_image_equiv e.symm _ h

/-- Membership in `PaperLib.Set.almostDisjointPositive` is preserved by transporting along a
bijection `e : D ≃ D'`. -/
theorem mem_almostDisjointPositive_image_equiv_iff {D : Type u} {D' : Type v} (e : D ≃ D')
    (𝒜 : _root_.Set (_root_.Set D)) (S : _root_.Set D) :
    e '' S ∈ almostDisjointPositive ((fun A ↦ e '' A) '' 𝒜) ↔ S ∈ almostDisjointPositive 𝒜 := by
  rw [mem_almostDisjointPositive_iff, mem_almostDisjointPositive_iff,
    mem_almostDisjointIdeal_image_equiv_iff]

/-- Transporting `PaperLib.Set.almostDisjointIdeal` along a bijection `e : D ≃ D'`. -/
theorem almostDisjointIdeal_image_equiv {D : Type u} {D' : Type v} (e : D ≃ D')
    (𝒜 : _root_.Set (_root_.Set D)) :
    almostDisjointIdeal ((fun A ↦ e '' A) '' 𝒜) =
      (fun S ↦ e '' S) '' almostDisjointIdeal 𝒜 := by
  ext S'
  refine ⟨fun hS' ↦ ⟨e.symm '' S', ?_, by simp [← _root_.Set.image_comp]⟩,
    fun ⟨S, hS, hEq⟩ ↦ hEq ▸ (mem_almostDisjointIdeal_image_equiv_iff e 𝒜 S).mpr hS⟩
  rw [← mem_almostDisjointIdeal_image_equiv_iff e 𝒜 (e.symm '' S')]
  simpa [← _root_.Set.image_comp] using hS'

end AlmostDisjointIdeal

/-! ### Mathias's Selectivity Lemma -/

section MathiasSelectivity

private lemma exists_injective_mem_of_infinite {D : Type*} (S : ℕ → _root_.Set D)
    (hS : ∀ m, (S m).Infinite) :
    ∃ y : ℕ → D, (∀ m, y m ∈ S m) ∧ Function.Injective y := by
  classical
  let step : ∀ m : ℕ, (∀ i, i < m → D) → D := fun m prev ↦
    ((hS m).sdiff (_root_.Set.finite_range (fun i : Fin m ↦ prev i.1 i.2))).nonempty.some
  let y : ℕ → D := WellFounded.fix Nat.lt_wfRel.wf step
  have hy_eq : ∀ m, y m = step m (fun i _ ↦ y i) := WellFounded.fix_eq Nat.lt_wfRel.wf step
  have hy_mem : ∀ m, y m ∈ S m \ _root_.Set.range (fun i : Fin m ↦ y i.1) := fun m ↦ by
    rw [hy_eq m]
    exact ((hS m).sdiff (_root_.Set.finite_range (fun i : Fin m ↦ y i.1))).nonempty.some_mem
  refine ⟨y, fun m ↦ (hy_mem m).1, fun a b hab ↦ ?_⟩
  wlog hlt : a < b generalizing a b
  · exact (lt_or_eq_of_le (Nat.le_of_not_lt hlt)).elim (fun hba ↦ (this b a hab.symm hba).symm)
      Eq.symm
  exact False.elim ((hy_mem b).2 ⟨⟨a, hlt⟩, hab⟩)

/-- **Mathias's selectivity lemma**: for every almost disjoint family $\mathcal{A}$ on any type
$D$, the selection principle $S_1(\mathcal{I}(\mathcal{A})^+, \mathcal{I}(\mathcal{A})^+)$ holds.
(Note that $\mathcal{A}$ is not required to be infinite: when $\mathcal{A}$ is finite and
$\mathcal{I}(\mathcal{A})^+ = \emptyset$ it holds vacuously, whereas infinite $\mathcal{A}$
ensures $\mathcal{I}(\mathcal{A})$ is proper via `PaperLib.Set.univ_notMem_almostDisjointIdeal`.)
-/
theorem hasSingleSelection_almostDisjointPositive {D : Type*} {𝒜 : _root_.Set (_root_.Set D)}
    (h𝒜 : IsAlmostDisjointOn 𝒜) :
    Topology.HasSingleSelection (almostDisjointPositive 𝒜) (almostDisjointPositive 𝒜) := by
  classical
  rw [Topology.hasSingleSelection_iff]
  intro X hX
  have hstage : ∀ (k : ℕ) (G : Finset 𝒜),
      ∃ (y : ℕ → D) (F : Finset 𝒜),
        (∀ m, y m ∈ X (Nat.pair k m)) ∧
        (_root_.Set.range y).Infinite ∧
        Disjoint F G ∧
        (_root_.Set.range y ∈ almostDisjointIdeal 𝒜 →
          (_root_.Set.range y \ ⋃ A ∈ F, A.1).Finite) := by
    intro k G
    have hS : ∀ m : ℕ, (X (Nat.pair k m) \ ⋃ A ∈ G, A.1).Infinite := fun m ↦
      mem_almostDisjointPositive_iff_forall.mp (hX (Nat.pair k m)) G
    obtain ⟨y, hy_mem, hy_inj⟩ := exists_injective_mem_of_infinite _ hS
    have hy_inf : (_root_.Set.range y).Infinite := _root_.Set.infinite_range_of_injective hy_inj
    by_cases hy_id : _root_.Set.range y ∈ almostDisjointIdeal 𝒜
    · obtain ⟨ℱ, hℱ⟩ := mem_almostDisjointIdeal_iff.mp hy_id
      refine ⟨y, ℱ \ G, fun m ↦ (hy_mem m).1, hy_inf, Finset.sdiff_disjoint,
        fun _ ↦ hℱ.subset ?_⟩
      rintro d ⟨⟨m, rfl⟩, hdnot⟩
      refine ⟨⟨m, rfl⟩, fun hdU ↦ hdnot ?_⟩
      rcases _root_.Set.mem_iUnion₂.mp hdU with ⟨A, hA, hdA⟩
      exact _root_.Set.mem_biUnion
        (Finset.mem_sdiff.mpr ⟨hA, fun hAG ↦ (hy_mem m).2 (_root_.Set.mem_biUnion hAG hdA)⟩) hdA
    · exact ⟨y, ∅, fun m ↦ (hy_mem m).1, hy_inf, Finset.disjoint_empty_left G,
        fun h ↦ False.elim (hy_id h)⟩
  choose stageY stageF hstageX hstageInf hstageDisj hstageId using hstage
  let acc : ℕ → Finset 𝒜 := Nat.rec ∅ (fun k G ↦ G ∪ stageF k G)
  have hacc_sub : ∀ {i j : ℕ}, i ≤ j → acc i ⊆ acc j := fun hij ↦ by
    induction hij with
    | refl => exact Finset.Subset.rfl
    | step _ ih => exact ih.trans Finset.subset_union_left
  have hF_pairwise :
      Pairwise (fun k₁ k₂ ↦ Disjoint (stageF k₁ (acc k₁)) (stageF k₂ (acc k₂))) := by
    intro k₁ k₂ hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact (this hne.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm)).symm
    exact (hstageDisj k₂ (acc k₂)).symm.mono_left (Finset.subset_union_right.trans (hacc_sub hlt))
  let u : ℕ → D := fun n ↦ stageY (Nat.unpair n).1 (acc (Nat.unpair n).1) (Nat.unpair n).2
  refine ⟨u, fun n ↦ ?_, ?_⟩
  · simpa [u, Nat.pair_unpair] using
      hstageX (Nat.unpair n).1 (acc (Nat.unpair n).1) (Nat.unpair n).2
  · intro hu_id
    rcases mem_almostDisjointIdeal_iff.mp hu_id with ⟨ℋ, hℋ⟩
    have hy_sub_u : ∀ k, _root_.Set.range (stageY k (acc k)) ⊆ _root_.Set.range u :=
      fun k _ ⟨m, hm⟩ ↦ ⟨Nat.pair k m, by simp [u, Nat.unpair_pair, hm]⟩
    have hbad : (⋃ A ∈ ℋ, {k : ℕ | A ∈ stageF k (acc k)}).Finite :=
      ℋ.finite_toSet.biUnion fun A _ ↦ _root_.Set.Subsingleton.finite fun k₁ hk₁ k₂ hk₂ ↦ by
        by_contra hne; exact Finset.disjoint_left.mp (hF_pairwise hne) hk₁ hk₂
    obtain ⟨k, -, hk_not⟩ := (_root_.Set.infinite_univ.sdiff hbad).nonempty
    have hdisj : Disjoint (stageF k (acc k)) ℋ := Finset.disjoint_right.mpr fun A hAH hAF ↦
      hk_not (_root_.Set.mem_biUnion hAH hAF)
    have hFk_fin := hstageId k (acc k) (subset_mem_almostDisjointIdeal (hy_sub_u k) hu_id)
    have hHk_fin := hℋ.subset (_root_.Set.sdiff_subset_sdiff_left (hy_sub_u k))
    have hFH_fin : ((⋃ A ∈ stageF k (acc k), A.1) ∩ ⋃ B ∈ ℋ, B.1).Finite := by
      have heq : (⋃ A ∈ stageF k (acc k), A.1) ∩ ⋃ B ∈ ℋ, B.1 =
          ⋃ A ∈ stageF k (acc k), ⋃ B ∈ ℋ, (A.1 ∩ B.1) := by
        ext x; simp only [_root_.Set.mem_inter_iff, _root_.Set.mem_iUnion, exists_prop]
        exact ⟨fun ⟨⟨A, hA, hxA⟩, ⟨B, hB, hxB⟩⟩ ↦ ⟨A, hA, B, hB, hxA, hxB⟩,
          fun ⟨A, hA, B, hB, hxA, hxB⟩ ↦ ⟨⟨A, hA, hxA⟩, ⟨B, hB, hxB⟩⟩⟩
      rw [heq]
      exact (stageF k (acc k)).finite_toSet.biUnion fun A hA ↦
        ℋ.finite_toSet.biUnion fun B hB ↦ h𝒜.finite_inter A.2 B.2 fun heqAB ↦
          Finset.disjoint_left.mp hdisj hA (Subtype.ext heqAB ▸ hB)
    have hcov : _root_.Set.range (stageY k (acc k)) ⊆
        (_root_.Set.range (stageY k (acc k)) \ ⋃ A ∈ stageF k (acc k), A.1) ∪
          (_root_.Set.range (stageY k (acc k)) \ ⋃ B ∈ ℋ, B.1) ∪
          ((⋃ A ∈ stageF k (acc k), A.1) ∩ ⋃ B ∈ ℋ, B.1) := by
      intro x hx
      by_cases hxF : x ∈ ⋃ A ∈ stageF k (acc k), A.1
      · by_cases hxH : x ∈ ⋃ B ∈ ℋ, B.1
        · exact Or.inr ⟨hxF, hxH⟩
        · exact Or.inl (Or.inr ⟨hx, hxH⟩)
      · exact Or.inl (Or.inl ⟨hx, hxF⟩)
    exact hstageInf k (acc k) (((hFk_fin.union hHk_fin).union hFH_fin).subset hcov)

/-- For every almost disjoint family $\mathcal{A}$ on any type $D$, the finite selection principle
$S_{\mathrm{fin}}(\mathcal{I}(\mathcal{A})^+, \mathcal{I}(\mathcal{A})^+)$ holds. -/
theorem hasFinSelection_almostDisjointPositive {D : Type*} {𝒜 : _root_.Set (_root_.Set D)}
    (h𝒜 : IsAlmostDisjointOn 𝒜) :
    Topology.HasFinSelection (almostDisjointPositive 𝒜) (almostDisjointPositive 𝒜) :=
  (hasSingleSelection_almostDisjointPositive h𝒜).hasFinSelection

end MathiasSelectivity

/-! ### Tree $+$-Ramseyness -/

section PlusRamsey

/-- A collection $\mathcal{I} \subseteq \mathcal{P}(D)$ (typically a proper ideal) is
*$+$-Ramsey* if every nonempty descriptive tree $T \subseteq D^{<\omega}$ whose successor set
$\{x \in D \mid s \mathbin{{}^\frown} \langle x \rangle \in T\}$ lies outside $\mathcal{I}$ at
every node $s \in T$ admits an infinite branch $f : \mathbb{N} \to D$ with
$\mathrm{range}(f) \notin \mathcal{I}$. -/
@[expose]
def IsPlusRamsey {D : Type*} (ℐ : _root_.Set (_root_.Set D)) : Prop :=
  ∀ T : Descriptive.tree D, [] ∈ T → (∀ s ∈ T, {x : D | s ++ [x] ∈ T} ∉ ℐ) →
    ∃ f : ℕ → D, (∀ n, Descriptive.seqPrefix f n ∈ T) ∧ _root_.Set.range f ∉ ℐ

/-- Definitional equality unfolding `PaperLib.Set.IsPlusRamsey`. -/
lemma isPlusRamsey_def {D : Type*} (ℐ : _root_.Set (_root_.Set D)) :
    IsPlusRamsey ℐ =
      (∀ T : Descriptive.tree D, [] ∈ T → (∀ s ∈ T, {x : D | s ++ [x] ∈ T} ∉ ℐ) →
        ∃ f : ℕ → D, (∀ n, Descriptive.seqPrefix f n ∈ T) ∧ _root_.Set.range f ∉ ℐ) :=
  rfl

/-- Characterization of `PaperLib.Set.IsPlusRamsey`. -/
@[grind =]
theorem isPlusRamsey_iff {D : Type*} {ℐ : _root_.Set (_root_.Set D)} :
    IsPlusRamsey ℐ ↔
      ∀ T : Descriptive.tree D, [] ∈ T → (∀ s ∈ T, {x : D | s ++ [x] ∈ T} ∉ ℐ) →
        ∃ f : ℕ → D, (∀ n, Descriptive.seqPrefix f n ∈ T) ∧ _root_.Set.range f ∉ ℐ :=
  Iff.rfl

/-- Characterization of `PaperLib.Set.IsPlusRamsey` in terms of `Descriptive.Tree.body`. -/
theorem isPlusRamsey_iff_body {D : Type*} {ℐ : _root_.Set (_root_.Set D)} :
    IsPlusRamsey ℐ ↔
      ∀ T : Descriptive.tree D, [] ∈ T → (∀ s ∈ T, {x : D | s ++ [x] ∈ T} ∉ ℐ) →
        ∃ f ∈ Descriptive.Tree.body T, _root_.Set.range f ∉ ℐ :=
  Iff.rfl

private def mapTree {D : Type u} {D' : Type v} (e : D ≃ D')
    (T : Descriptive.tree D) : Descriptive.tree D' where
  val := {u : List D' | u.map e.symm ∈ T}
  property := by
    intro u a hu
    rw [_root_.Set.mem_ofPred_eq, List.map_append, List.map_cons, List.map_nil] at hu
    exact Descriptive.Tree.mem_of_append hu

private lemma isPlusRamsey_image_equiv {D : Type u} {D' : Type v} (e : D ≃ D')
    {ℐ : _root_.Set (_root_.Set D)} (hℐ : IsPlusRamsey ℐ) :
    IsPlusRamsey ((fun S ↦ e '' S) '' ℐ) := by
  intro T' h0' hsucc'
  let T : Descriptive.tree D := mapTree e.symm T'
  have h0 : [] ∈ T := by simpa [T, mapTree] using h0'
  have hsucc : ∀ s ∈ T, {x : D | s ++ [x] ∈ T} ∉ ℐ := fun s hsT hsI ↦ by
    apply hsucc' (s.map e) (by simpa [T, mapTree, List.map_map] using hsT)
    refine ⟨{x : D | s ++ [x] ∈ T}, hsI, ?_⟩
    ext y; simp only [_root_.Set.mem_image, _root_.Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by
        simpa [hxy, List.map_append] using (by simpa [T, mapTree, List.map_map] using hx :
          (s ++ [x]).map e ∈ T'),
      fun hy ↦ ⟨e.symm y,
        show (s ++ [e.symm y]).map e ∈ T' by simpa [List.map_append] using hy,
        e.apply_symm_apply y⟩⟩
  obtain ⟨f, hfT, hfI⟩ := hℐ T h0 hsucc
  refine ⟨e ∘ f, fun n ↦ ?_, fun ⟨S, hSI, hSrng⟩ ↦ hfI ?_⟩
  · have hmap : (Descriptive.seqPrefix f n).map e = Descriptive.seqPrefix (e ∘ f) n := by
      simp [Descriptive.seqPrefix_def, List.map_ofFn, Function.comp_def]
    exact hmap ▸ (by simpa [T, mapTree] using hfT n : (Descriptive.seqPrefix f n).map e ∈ T')
  · have heq : _root_.Set.range f = S :=
      _root_.Set.image_injective.mpr e.injective
        (by simpa [_root_.Set.range_comp] using hSrng.symm)
    exact heq ▸ hSI

/-- Tree $+$-Ramseyness is invariant under transporting ideals along a bijection `e : D ≃ D'`. -/
theorem isPlusRamsey_image_equiv_iff {D : Type u} {D' : Type v} (e : D ≃ D')
    (ℐ : _root_.Set (_root_.Set D)) : IsPlusRamsey ((fun S ↦ e '' S) '' ℐ) ↔ IsPlusRamsey ℐ :=
  ⟨fun h ↦ (image_symm_image_equiv e ℐ) ▸ isPlusRamsey_image_equiv e.symm h,
    isPlusRamsey_image_equiv e⟩

/-- Tree $+$-Ramseyness of `PaperLib.Set.almostDisjointIdeal` is invariant under transporting the
family along a bijection `e : D ≃ D'`. -/
theorem isPlusRamsey_almostDisjointIdeal_image_equiv_iff {D : Type u} {D' : Type v} (e : D ≃ D')
    (𝒜 : _root_.Set (_root_.Set D)) :
    IsPlusRamsey (almostDisjointIdeal ((fun A ↦ e '' A) '' 𝒜)) ↔
      IsPlusRamsey (almostDisjointIdeal 𝒜) := by
  rw [almostDisjointIdeal_image_equiv e 𝒜, isPlusRamsey_image_equiv_iff e]

/-- Every countable family $\mathcal{A}$ on any type $D$ generates a $+$-Ramsey ideal
$\mathcal{I}(\mathcal{A})$. -/
theorem IsPlusRamsey.of_countable {D : Type*} {𝒜 : _root_.Set (_root_.Set D)} (hcnt : 𝒜.Countable) :
    IsPlusRamsey (almostDisjointIdeal 𝒜) := by
  classical
  have : Countable 𝒜 := hcnt.to_subtype
  obtain ⟨ι, hι⟩ := Countable.exists_injective_nat 𝒜
  let F : ℕ → Finset 𝒜 := fun n ↦ ((_root_.Set.finite_lt_nat n).preimage hι.injOn).toFinset
  have hF_mono : Monotone F := fun m n hmn A hA ↦ by
    rw [_root_.Set.Finite.mem_toFinset, _root_.Set.mem_preimage] at hA ⊢
    exact lt_of_lt_of_le (show ι A < m from hA) hmn
  intro T h0 hsucc
  obtain ⟨d₀, -⟩ := (infinite_of_mem_almostDisjointPositive (hsucc [] h0)).nonempty
  let step : ∀ n : ℕ, (∀ i, i < n → D) → D := fun n prev ↦ by
    let s : List D := List.ofFn (fun i : Fin n ↦ prev i.1 i.2)
    by_cases hs : s ∈ T
    · exact ((mem_almostDisjointPositive_iff_forall.mp (hsucc s hs) (F n)).sdiff
        (_root_.Set.finite_range (fun i : Fin n ↦ prev i.1 i.2))).nonempty.some
    · exact d₀
  let f : ℕ → D := WellFounded.fix Nat.lt_wfRel.wf step
  have hf_eq : ∀ n, f n = step n (fun i _ ↦ f i) := WellFounded.fix_eq Nat.lt_wfRel.wf step
  have hf_all : ∀ n, Descriptive.seqPrefix f n ∈ T ∧
      (∀ m < n, f m ∉ ⋃ A ∈ F m, A.1) ∧ (∀ i j, i < j → j < n → f i ≠ f j) := by
    intro n
    induction n with
    | zero => exact ⟨by simpa using h0, fun _ hm ↦ absurd hm (Nat.not_lt_zero _),
        fun _ _ _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ n ih =>
      rcases ih with ⟨hsT, hFprev, hinj_prev⟩
      have hs_eq : List.ofFn (fun i : Fin n ↦ f i.1) = Descriptive.seqPrefix f n := rfl
      have hfn_spec : f n ∈ ({x : D | Descriptive.seqPrefix f n ++ [x] ∈ T} \
            ⋃ A ∈ F n, A.1) \ _root_.Set.range (fun i : Fin n ↦ f i.1) := by
        rw [hf_eq n]; dsimp only [step]; rw [hs_eq]; simp only [hsT, ↓reduceDIte]
        exact ((mem_almostDisjointPositive_iff_forall.mp (hsucc _ hsT) (F n)).sdiff
          (_root_.Set.finite_range (fun i : Fin n ↦ f i.1))).nonempty.some_mem
      refine ⟨by rw [Descriptive.seqPrefix_succ]; exact hfn_spec.1.1, fun m hm ↦ ?_,
        fun i j hij hj ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        exacts [hFprev m hlt, hfn_spec.1.2]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjn | rfl
        exacts [hinj_prev i j hij hjn, fun heq ↦ hfn_spec.2 ⟨⟨i, hij⟩, heq⟩]
  have hf_inj : Function.Injective f := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (lt_or_eq_of_le (Nat.le_of_not_lt hlt)).elim (fun hji ↦ (this hij.symm hji).symm)
        Eq.symm
    exact False.elim ((hf_all (j + 1)).2.2 i j hlt (Nat.lt_succ_self j) hij)
  refine ⟨f, fun n ↦ (hf_all n).1, ?_⟩
  rintro ⟨ℱ, hℱ⟩
  let N : ℕ := ℱ.sup (fun A ↦ ι A + 1)
  have hℱ_sub : ℱ ⊆ F N := fun A hA ↦ by
    rw [_root_.Set.Finite.mem_toFinset, _root_.Set.mem_preimage]
    exact lt_of_lt_of_le (Nat.lt_succ_self (ι A)) (Finset.le_sup (f := fun B ↦ ι B + 1) hA)
  have hsub : f '' _root_.Set.Ici N ⊆ _root_.Set.range f \ ⋃ A ∈ ℱ, A.1 := by
    rintro _ ⟨n, hn, rfl⟩
    refine ⟨⟨n, rfl⟩, fun hxU ↦ ?_⟩
    rcases _root_.Set.mem_iUnion₂.mp hxU with ⟨A, hA, hfA⟩
    exact (hf_all (n + 1)).2.1 n (Nat.lt_succ_self n)
      (_root_.Set.mem_biUnion (hF_mono hn (hℱ_sub hA)) hfA)
  exact ((_root_.Set.Ici_infinite N).image hf_inj.injOn) (hℱ.subset hsub)

end PlusRamsey

end PaperLib.Set

namespace PaperLib.Cardinal

open Baire

/-! ### The $+$-Ramsey Number $\mathfrak{r}_a$ and Hrušák's Bound -/

section PlusRamseyNumber

/-- Hrušák's cardinal invariant $\mathfrak{r}_a$: the least cardinality of an infinite almost
disjoint family $\mathcal{A}$ on $\mathbb{N}$ whose ideal $\mathcal{I}(\mathcal{A})$ fails to
be $+$-Ramsey. -/
@[expose]
noncomputable def plusRamseyNumber : _root_.Cardinal.{0} :=
  sInf {κ : _root_.Cardinal.{0} |
    ∃ 𝒜 : _root_.Set (_root_.Set ℕ), #𝒜 = κ ∧ 𝒜.Infinite ∧
      PaperLib.Set.IsAlmostDisjointOn 𝒜 ∧
      ¬ PaperLib.Set.IsPlusRamsey (PaperLib.Set.almostDisjointIdeal 𝒜)}

/-- Definitional equality unfolding `PaperLib.Cardinal.plusRamseyNumber`. -/
lemma plusRamseyNumber_def :
    plusRamseyNumber = sInf {κ : _root_.Cardinal.{0} |
      ∃ 𝒜 : _root_.Set (_root_.Set ℕ), #𝒜 = κ ∧ 𝒜.Infinite ∧
        PaperLib.Set.IsAlmostDisjointOn 𝒜 ∧
        ¬ PaperLib.Set.IsPlusRamsey (PaperLib.Set.almostDisjointIdeal 𝒜)} :=
  rfl

/-- Every infinite almost disjoint family on any countably infinite type $D$ whose generated ideal
is not $+$-Ramsey has cardinality at least
`_root_.Cardinal.lift.{u, 0} PaperLib.Cardinal.plusRamseyNumber`. -/
theorem plusRamseyNumber_le_of_not_isPlusRamsey {D : Type u} [Countable D] [Infinite D]
    {𝒜 : _root_.Set (_root_.Set D)} (hinf : 𝒜.Infinite)
    (h𝒜 : PaperLib.Set.IsAlmostDisjointOn 𝒜)
    (hnot : ¬ PaperLib.Set.IsPlusRamsey (PaperLib.Set.almostDisjointIdeal 𝒜)) :
    _root_.Cardinal.lift.{u, 0} plusRamseyNumber ≤ #𝒜 := by
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := D) (β := ℕ)
  let mapSet : _root_.Set D → _root_.Set ℕ := fun A ↦ e '' A
  have hinj : Function.Injective mapSet := _root_.Set.image_injective.mpr e.injective
  let 𝒜₀ : _root_.Set (_root_.Set ℕ) := mapSet '' 𝒜
  have h𝒜₀_inf : 𝒜₀.Infinite := hinf.image hinj.injOn
  have h𝒜₀_ad : PaperLib.Set.IsAlmostDisjointOn 𝒜₀ :=
    (PaperLib.Set.isAlmostDisjointOn_image_equiv_iff e 𝒜).mpr h𝒜
  have h𝒜₀_not : ¬ PaperLib.Set.IsPlusRamsey (PaperLib.Set.almostDisjointIdeal 𝒜₀) := by
    rwa [PaperLib.Set.isPlusRamsey_almostDisjointIdeal_image_equiv_iff e 𝒜]
  have hle : plusRamseyNumber ≤ #𝒜₀ :=
    csInf_le' ⟨𝒜₀, rfl, h𝒜₀_inf, h𝒜₀_ad, h𝒜₀_not⟩
  have hmk : _root_.Cardinal.lift.{u, 0} #𝒜₀ = #𝒜 := by
    simpa [𝒜₀] using _root_.Cardinal.mk_image_eq_lift mapSet 𝒜 hinj
  exact (_root_.Cardinal.lift_le.{u, 0}.mpr hle).trans_eq hmk

section HrusakConstruction

private lemma finite_of_finitelyBranching_of_body_eq_empty {A : Type*}
    {S : Descriptive.tree A} (hfin : ∀ u ∈ S, {a : A | u ++ [a] ∈ S}.Finite)
    (hempty : Descriptive.Tree.body S = ∅) : (S : _root_.Set (List A)).Finite := by
  by_contra hinf
  rw [_root_.Set.not_finite] at hinf
  let S' : Descriptive.tree A :=
    { val := {u : List A | u ∈ S ∧ {v : List A | u <+: v ∧ v ∈ S}.Infinite}
      property := by
        rintro u a ⟨huS, huinf⟩
        refine ⟨Descriptive.Tree.mem_of_append huS, huinf.mono fun v hv ↦ ?_⟩
        exact ⟨(List.prefix_append u [a]).trans hv.1, hv.2⟩ }
  have h0' : [] ∈ S' := by
    obtain ⟨v₀, hv₀⟩ := hinf.nonempty
    refine ⟨Descriptive.Tree.mem_of_prefix v₀.nil_prefix hv₀, ?_⟩
    convert hinf using 1
    ext v
    simp
  have hpruned' : Descriptive.Tree.IsPruned S' := by
    rintro u ⟨huS, huinf⟩
    let C : _root_.Set A := {a : A | u ++ [a] ∈ S}
    have hCfin : C.Finite := hfin u huS
    have hsub : {v : List A | u <+: v ∧ v ∈ S} ⊆
        {u} ∪ ⋃ a ∈ C, {v : List A | u ++ [a] <+: v ∧ v ∈ S} := by
      rintro v ⟨⟨l, rfl⟩, hvS⟩
      cases l with
      | nil => exact Or.inl (by simp)
      | cons a l' =>
        have hua : u ++ [a] ∈ S :=
          Descriptive.Tree.mem_of_append (y := l') (by simpa [List.append_assoc] using hvS)
        exact Or.inr (_root_.Set.mem_biUnion hua ⟨⟨l', by simp [List.append_assoc]⟩, hvS⟩)
    by_contra hnone; push Not at hnone
    have hfinU : (⋃ a ∈ C, {v : List A | u ++ [a] <+: v ∧ v ∈ S}).Finite :=
      hCfin.biUnion fun a ha ↦ by
        by_contra hinf_a; rw [_root_.Set.not_finite] at hinf_a; exact hnone a ⟨ha, hinf_a⟩
    exact huinf (((_root_.Set.finite_singleton u).union hfinU).subset hsub)
  obtain ⟨x, hx⟩ := hpruned'.nonempty_body h0'
  exact _root_.Set.notMem_empty x (hempty ▸ (fun n ↦ (hx n).1 : x ∈ Descriptive.Tree.body S))

private lemma prefixTree_finitelyBranching_of_isCompact {K : _root_.Set (ℕ → ℕ)}
    (hK : IsCompact K) :
    ∀ u ∈ Descriptive.Tree.prefixTree K,
      {a : ℕ | u ++ [a] ∈ Descriptive.Tree.prefixTree K}.Finite := by
  obtain ⟨b, hb⟩ := Descriptive.exists_le_of_isCompact_baire hK
  intro u _
  refine (_root_.Set.finite_le_nat (b u.length)).subset fun a ha ↦ ?_
  rw [_root_.Set.mem_ofPred_eq, Descriptive.Tree.mem_prefixTree_iff_length] at ha
  rcases ha with ⟨x, hxK, hlen⟩
  have h1 := Descriptive.seqPrefix_eq_iff.mp hlen u.length (by simp)
  exact (by simpa using h1 : x u.length = a) ▸ hb x hxK u.length

private lemma prefixTree_inter_finite_of_isCompact_disjoint {K₁ K₂ : _root_.Set (ℕ → ℕ)}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hdisj : Disjoint K₁ K₂) :
    ((Descriptive.Tree.prefixTree K₁ : _root_.Set (List ℕ)) ∩
      (Descriptive.Tree.prefixTree K₂ : _root_.Set (List ℕ))).Finite := by
  let S : Descriptive.tree ℕ :=
    Descriptive.Tree.prefixTree K₁ ⊓ Descriptive.Tree.prefixTree K₂
  refine finite_of_finitelyBranching_of_body_eq_empty (S := S)
    (fun u hu ↦ (prefixTree_finitelyBranching_of_isCompact hK₁ u hu.1).subset fun a ha ↦ ha.1) ?_
  rw [Descriptive.Tree.body_inf, Descriptive.Tree.body_prefixTree_eq_of_isClosed hK₁.isClosed,
    Descriptive.Tree.body_prefixTree_eq_of_isClosed hK₂.isClosed, hdisj.inter_eq]

private def prefixChain (f : ℕ → ℕ) (n : ℕ) : List (List ℕ) :=
  List.ofFn (fun i : Fin n ↦ Descriptive.seqPrefix f (i.1 + 1))

@[simp] private lemma length_prefixChain (f : ℕ → ℕ) (n : ℕ) :
    (prefixChain f n).length = n := by simp [prefixChain]

private lemma prefixChain_succ (f : ℕ → ℕ) (n : ℕ) :
    prefixChain f (n + 1) = prefixChain f n ++ [Descriptive.seqPrefix f (n + 1)] := by
  rw [prefixChain, List.ofFn_succ', List.concat_eq_append]; rfl

private lemma prefixChain_take (f : ℕ → ℕ) (m n : ℕ) :
    (prefixChain f n).take m = prefixChain f (min m n) := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_; simp [prefixChain]

private lemma prefixChain_getElem (f : ℕ → ℕ) (n i : ℕ) (hi : i < (prefixChain f n).length) :
    (prefixChain f n)[i] = Descriptive.seqPrefix f (i + 1) := by simp [prefixChain]

private def prefixChainTree : Descriptive.tree (List ℕ) where
  val := {u : List (List ℕ) | ∃ f : ℕ → ℕ, u = prefixChain f u.length}
  property := by
    rintro u a ⟨f, hfa⟩
    exact ⟨f, by simpa [prefixChain_take] using congrArg (·.take u.length) hfa⟩

private lemma exists_compactPartition_not_isPlusRamsey_list_nat :
    ∃ 𝒜 : _root_.Set (_root_.Set (List ℕ)),
      #𝒜 = compactPartitionNumber ∧
      𝒜.Infinite ∧
      PaperLib.Set.IsAlmostDisjointOn 𝒜 ∧
      ¬ PaperLib.Set.IsPlusRamsey (PaperLib.Set.almostDisjointIdeal 𝒜) := by
  classical
  obtain ⟨𝒦, h𝒦card, h𝒦comp, h𝒦disj, h𝒦cov⟩ :=
    exists_compact_partition_mk_eq_compactPartitionNumber
  let B : _root_.Set (ℕ → ℕ) → _root_.Set (List ℕ) :=
    fun K ↦ (Descriptive.Tree.prefixTree K : _root_.Set (List ℕ))
  have hBinj : _root_.Set.InjOn B 𝒦 := by
    intro K₁ hK₁ K₂ hK₂ hEq
    have h1 := Descriptive.Tree.body_prefixTree_eq_of_isClosed (h𝒦comp K₁ hK₁).1.isClosed
    have h2 := Descriptive.Tree.body_prefixTree_eq_of_isClosed (h𝒦comp K₂ hK₂).1.isClosed
    rw [← h1, ← h2, SetLike.coe_injective hEq]
  let 𝒜 : _root_.Set (_root_.Set (List ℕ)) := B '' 𝒦
  have h𝒜card : #𝒜 = compactPartitionNumber := by
    simpa [𝒜, h𝒦card] using _root_.Cardinal.mk_image_eq_of_injOn B 𝒦 hBinj
  have h𝒜inf : 𝒜.Infinite := by
    rw [← _root_.Set.infinite_coe_iff, ← _root_.Cardinal.aleph0_le_mk_iff, h𝒜card]
    exact _root_.Cardinal.aleph0_lt_aleph_one.le.trans aleph_one_le_compactPartitionNumber
  have h𝒜ad : PaperLib.Set.IsAlmostDisjointOn 𝒜 := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨K, hKmem, rfl⟩
      obtain ⟨f, hfK⟩ := (h𝒦comp K hKmem).2
      exact _root_.Set.infinite_of_injective_forall_mem (f := Descriptive.seqPrefix f)
        (fun m n hmn ↦ by simpa [Descriptive.length_seqPrefix] using congrArg List.length hmn)
        fun n ↦ ⟨f, hfK, n, rfl⟩
    · rintro _ ⟨K₁, hK₁, rfl⟩ _ ⟨K₂, hK₂, rfl⟩ hne
      exact prefixTree_inter_finite_of_isCompact_disjoint (h𝒦comp K₁ hK₁).1
        (h𝒦comp K₂ hK₂).1 (h𝒦disj hK₁ hK₂ fun h ↦ hne (congrArg B h))
  have hT0 : [] ∈ prefixChainTree := ⟨0, by simp [prefixChain]⟩
  have hTsucc : ∀ s ∈ prefixChainTree,
      {x : List ℕ | s ++ [x] ∈ prefixChainTree} ∉ PaperLib.Set.almostDisjointIdeal 𝒜 := by
    intro s hsT
    rcases hsT with ⟨f, hsf⟩
    let w : List ℕ := Descriptive.seqPrefix f s.length
    have hsucc_eq :
        {x : List ℕ | s ++ [x] ∈ prefixChainTree} =
          _root_.Set.range (fun k : ℕ ↦ w ++ [k]) := by
      ext x
      simp only [_root_.Set.mem_ofPred_eq, _root_.Set.mem_range]
      constructor
      · rintro ⟨g, hgx⟩
        simp only [List.length_append, List.length_singleton, prefixChain_succ] at hgx
        have htake : s = prefixChain g s.length := by
          simpa [List.take_left'] using
            congrArg (fun l : List (List ℕ) ↦ l.take s.length) hgx
        have hlast : x = Descriptive.seqPrefix g (s.length + 1) := by
          simpa using congrArg (fun l : List (List ℕ) ↦ l.getLast?) hgx
        have hpref : w = Descriptive.seqPrefix g s.length := by
          cases hlen_s : s.length with
          | zero => simp [w, hlen_s]
          | succ m =>
            have hm_s : m < s.length := hlen_s ▸ Nat.lt_succ_self m
            have hm1 : m < (prefixChain f s.length).length := by simpa using hm_s
            have hm2 : m < (prefixChain g s.length).length := by simpa using hm_s
            have hget := congrArg (fun l : List (List ℕ) ↦ l[m]?) (hsf.symm.trans htake)
            rw [List.getElem?_eq_getElem hm1, List.getElem?_eq_getElem hm2,
              prefixChain_getElem, prefixChain_getElem, Option.some.injEq] at hget
            simpa [w, hlen_s] using hget
        exact ⟨g s.length, by rw [hlast, hpref, Descriptive.seqPrefix_succ]⟩
      · rintro ⟨k, rfl⟩
        let g : ℕ → ℕ := fun i ↦ if i < s.length then f i else k
        have hgs : Descriptive.seqPrefix g s.length = w := by
          refine List.ext_getElem (by simp [w]) fun j hj₁ hj₂ ↦ ?_
          rw [Descriptive.length_seqPrefix] at hj₁
          rw [Descriptive.getElem_seqPrefix, Descriptive.getElem_seqPrefix]
          simp [g, hj₁]
        have hchain : prefixChain g s.length = s := by
          have heq : prefixChain g s.length = prefixChain f s.length := by
            refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
            rw [length_prefixChain] at hj₁
            rw [prefixChain_getElem, prefixChain_getElem]
            refine List.ext_getElem (by simp) fun r hr₁ hr₂ ↦ ?_
            rw [Descriptive.length_seqPrefix] at hr₁
            rw [Descriptive.getElem_seqPrefix, Descriptive.getElem_seqPrefix]
            simp [g, lt_of_lt_of_le hr₁ hj₁]
          exact heq.trans hsf.symm
        refine ⟨g, ?_⟩
        simp only [List.length_append, List.length_singleton, prefixChain_succ, hchain,
          Descriptive.seqPrefix_succ, hgs]
        simp [g]
    rw [hsucc_eq]
    refine PaperLib.Set.mem_almostDisjointPositive_of_finite_inter
      (_root_.Set.infinite_range_of_injective
        fun k₁ k₂ hk ↦ by simpa using congrArg List.getLast? hk) ?_
    rintro _ ⟨K, hKmem, rfl⟩
    obtain ⟨b, hb⟩ := Descriptive.exists_le_of_isCompact_baire (h𝒦comp K hKmem).1
    refine ((_root_.Set.finite_le_nat (b w.length)).image (fun k : ℕ ↦ w ++ [k])).subset ?_
    rintro x ⟨⟨k, rfl⟩, hxBK⟩
    change w ++ [k] ∈ Descriptive.Tree.prefixTree K at hxBK
    rw [Descriptive.Tree.mem_prefixTree_iff_length] at hxBK
    rcases hxBK with ⟨y, hyK, hylen⟩
    have hget : y w.length = k := by
      have h1 := Descriptive.seqPrefix_eq_iff.mp hylen w.length (by simp)
      simpa using h1
    exact ⟨k, hget ▸ hb y hyK w.length, rfl⟩
  have hnot : ¬ PaperLib.Set.IsPlusRamsey (PaperLib.Set.almostDisjointIdeal 𝒜) := by
    intro hPR
    obtain ⟨F, hFT, hFrng⟩ := hPR prefixChainTree hT0 hTsucc
    have hFspec : ∀ n : ℕ, ∃ g : ℕ → ℕ, ∀ i ≤ n, F i = Descriptive.seqPrefix g (i + 1) := by
      intro n; obtain ⟨g, hg⟩ := hFT (n + 1); refine ⟨g, fun i hi ↦ ?_⟩
      have hi1 : i < (Descriptive.seqPrefix F (n + 1)).length := by
        simpa using Nat.lt_succ_of_le hi
      have hi2 : i < (prefixChain g (Descriptive.seqPrefix F (n + 1)).length).length := by
        simpa using Nat.lt_succ_of_le hi
      have hget := congrArg (fun l : List (List ℕ) ↦ l[i]?) hg
      rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
        Descriptive.getElem_seqPrefix, prefixChain_getElem _ _ _ hi2, Option.some.injEq] at hget
      exact hget
    have hF_len : ∀ n : ℕ, (F n).length = n + 1 := fun n ↦ by
      obtain ⟨g, hg⟩ := hFspec n; rw [hg n (le_refl n), Descriptive.length_seqPrefix]
    let f : ℕ → ℕ := fun n ↦ (F n)[n]'(by rw [hF_len]; exact Nat.lt_succ_self n)
    have hF_eq : ∀ n : ℕ, F n = Descriptive.seqPrefix f (n + 1) := by
      intro n
      refine List.ext_getElem (by rw [hF_len, Descriptive.length_seqPrefix]) fun j hj₁ hj₂ ↦ ?_
      rw [Descriptive.length_seqPrefix] at hj₂
      obtain ⟨g, hg⟩ := hFspec n
      have hget_at : ∀ {k : ℕ}, k ≤ n → ∀ (hjk : j < (F k).length), (F k)[j]'hjk = g j :=
        fun {k} hk hjk ↦ by
          have hj_g : j < (Descriptive.seqPrefix g (k + 1)).length := by simpa [hF_len] using hjk
          have hget := congrArg (fun l : List ℕ ↦ l[j]?) (hg _ hk)
          rw [List.getElem?_eq_getElem hjk, List.getElem?_eq_getElem hj_g,
            Descriptive.getElem_seqPrefix, Option.some.injEq] at hget
          exact hget
      rw [Descriptive.getElem_seqPrefix, hget_at (le_refl n) hj₁,
        ← hget_at (Nat.lt_succ_iff.mp hj₂) (by rw [hF_len]; exact Nat.lt_succ_self j)]
    rcases _root_.Set.mem_sUnion.mp (h𝒦cov ▸ _root_.Set.mem_univ f) with ⟨K, hKmem, hfK⟩
    have hsub : _root_.Set.range F ⊆ B K := by
      rintro _ ⟨n, rfl⟩; exact ⟨f, hfK, n + 1, (hF_eq n).symm⟩
    exact hFrng (PaperLib.Set.subset_mem_almostDisjointIdeal hsub
      ⟨{⟨B K, ⟨K, hKmem, rfl⟩⟩}, by simp⟩)
  exact ⟨𝒜, h𝒜card, h𝒜inf, h𝒜ad, hnot⟩

end HrusakConstruction

/-- Positive witness of size $\mathfrak{a}_T$ on $\mathbb{N}$: Hrušák's compact-partition
construction yields an infinite almost disjoint family $\mathcal{A}$ on $\mathbb{N}$ of
cardinality `PaperLib.Cardinal.Baire.compactPartitionNumber` whose ideal
$\mathcal{I}(\mathcal{A})$ is not $+$-Ramsey. -/
theorem exists_compactPartition_not_isPlusRamsey_nat :
    ∃ 𝒜 : _root_.Set (_root_.Set ℕ),
      #𝒜 = compactPartitionNumber ∧
      𝒜.Infinite ∧
      PaperLib.Set.IsAlmostDisjointOn 𝒜 ∧
      ¬ PaperLib.Set.IsPlusRamsey (PaperLib.Set.almostDisjointIdeal 𝒜) := by
  obtain ⟨𝒜₀, hcard, hinf, had, hnot⟩ := exists_compactPartition_not_isPlusRamsey_list_nat
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := List ℕ) (β := ℕ)
  let mapSet : _root_.Set (List ℕ) → _root_.Set ℕ := fun A ↦ e '' A
  have hinj : Function.Injective mapSet := _root_.Set.image_injective.mpr e.injective
  refine ⟨mapSet '' 𝒜₀, ?_, hinf.image hinj.injOn,
    (PaperLib.Set.isAlmostDisjointOn_image_equiv_iff e 𝒜₀).mpr had, ?_⟩
  · simpa [hcard] using _root_.Cardinal.mk_image_eq_of_injOn mapSet 𝒜₀ hinj.injOn
  · rwa [PaperLib.Set.isPlusRamsey_almostDisjointIdeal_image_equiv_iff e 𝒜₀]

/-- **Hrušák's compact-partition bound**: $\mathfrak{r}_a \le \mathfrak{a}_T$, i.e. the
$+$-Ramsey number is at most the compact partition number of Baire space. -/
theorem plusRamseyNumber_le_compactPartitionNumber :
    plusRamseyNumber ≤ compactPartitionNumber := by
  obtain ⟨𝒜, hcard, hinf, had, hnot⟩ := exists_compactPartition_not_isPlusRamsey_nat
  exact csInf_le' ⟨𝒜, hcard, hinf, had, hnot⟩

/-- The infimum `PaperLib.Cardinal.plusRamseyNumber` is attained by an infinite almost disjoint
family on $\mathbb{N}$ whose generated ideal is not $+$-Ramsey. -/
theorem exists_not_isPlusRamsey_mk_eq_plusRamseyNumber :
    ∃ 𝒜 : _root_.Set (_root_.Set ℕ),
      #𝒜 = plusRamseyNumber ∧
      𝒜.Infinite ∧
      PaperLib.Set.IsAlmostDisjointOn 𝒜 ∧
      ¬ PaperLib.Set.IsPlusRamsey (PaperLib.Set.almostDisjointIdeal 𝒜) := by
  obtain ⟨𝒜, hcard, hinf, had, hnot⟩ := exists_compactPartition_not_isPlusRamsey_nat
  have hmem : compactPartitionNumber ∈ {κ : _root_.Cardinal.{0} |
      ∃ 𝒜 : _root_.Set (_root_.Set ℕ), #𝒜 = κ ∧ 𝒜.Infinite ∧
        PaperLib.Set.IsAlmostDisjointOn 𝒜 ∧
        ¬ PaperLib.Set.IsPlusRamsey (PaperLib.Set.almostDisjointIdeal 𝒜)} :=
    ⟨𝒜, hcard, hinf, had, hnot⟩
  exact csInf_mem ⟨compactPartitionNumber, hmem⟩

/-- The $+$-Ramsey number is at most the continuum: $\mathfrak{r}_a \le \mathfrak{c}$. -/
theorem plusRamseyNumber_le_continuum : plusRamseyNumber ≤ 𝔠 :=
  plusRamseyNumber_le_compactPartitionNumber.trans compactPartitionNumber_le_continuum

/-- Every countable almost disjoint family generates a $+$-Ramsey ideal, so
$\aleph_1 \le \mathfrak{r}_a$. -/
theorem aleph_one_le_plusRamseyNumber : ℵ₁ ≤ plusRamseyNumber := by
  rw [_root_.Cardinal.aleph_one_le_iff, ← not_le]
  intro hle
  obtain ⟨𝒜, hcard, -, -, hnot⟩ := exists_not_isPlusRamsey_mk_eq_plusRamseyNumber
  exact hnot (PaperLib.Set.IsPlusRamsey.of_countable
    (_root_.Cardinal.le_aleph0_iff_set_countable.mp (hcard ▸ hle)))

@[simp] theorem plusRamseyNumber_pos : 0 < plusRamseyNumber :=
  (_root_.Cardinal.aleph0_pos.trans _root_.Cardinal.aleph0_lt_aleph_one).trans_le
    aleph_one_le_plusRamseyNumber

@[simp] theorem plusRamseyNumber_ne_zero : plusRamseyNumber ≠ 0 := plusRamseyNumber_pos.ne'

@[simp] theorem plusRamseyNumber_add_aleph0 : plusRamseyNumber + ℵ₀ = plusRamseyNumber :=
  _root_.Cardinal.add_eq_left
    (_root_.Cardinal.aleph0_lt_aleph_one.le.trans aleph_one_le_plusRamseyNumber)
    (_root_.Cardinal.aleph0_lt_aleph_one.le.trans aleph_one_le_plusRamseyNumber)

@[simp] theorem aleph0_add_plusRamseyNumber : ℵ₀ + plusRamseyNumber = plusRamseyNumber :=
  (add_comm _ _).trans plusRamseyNumber_add_aleph0

@[simp] theorem plusRamseyNumber_mul_aleph0 : plusRamseyNumber * ℵ₀ = plusRamseyNumber :=
  _root_.Cardinal.mul_eq_left
    (_root_.Cardinal.aleph0_lt_aleph_one.le.trans aleph_one_le_plusRamseyNumber)
    (_root_.Cardinal.aleph0_lt_aleph_one.le.trans aleph_one_le_plusRamseyNumber)
    _root_.Cardinal.aleph0_ne_zero

@[simp] theorem aleph0_mul_plusRamseyNumber : ℵ₀ * plusRamseyNumber = plusRamseyNumber :=
  (mul_comm _ _).trans plusRamseyNumber_mul_aleph0

end PlusRamseyNumber

end PaperLib.Cardinal

namespace PaperLib.Set

/-! ### Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `Topology.treeBranchFamily` on $\mathbb{N}$ is an infinite almost disjoint
family (`PaperLib.Set.IsAlmostDisjointOn`). -/
theorem isAlmostDisjointOn_treeBranchFamily : IsAlmostDisjointOn Topology.treeBranchFamily :=
  isAlmostDisjointOn_nat_iff.mpr Topology.isAlmostDisjointFamily_treeBranchFamily

/-- Positive witness: the positive co-ideal of `Topology.treeBranchFamily` satisfies Mathias's
single-selection principle $S_1$. -/
theorem hasSingleSelection_almostDisjointPositive_treeBranchFamily :
    Topology.HasSingleSelection
      (almostDisjointPositive Topology.treeBranchFamily)
      (almostDisjointPositive Topology.treeBranchFamily) :=
  hasSingleSelection_almostDisjointPositive isAlmostDisjointOn_treeBranchFamily

/-- Negative witness: there exists a family of infinite subsets of $\mathbb{N}$ that is not almost
disjoint. -/
theorem exists_not_isAlmostDisjointOn_nat :
    ∃ 𝒜 : _root_.Set (_root_.Set ℕ), (∀ A ∈ 𝒜, A.Infinite) ∧ ¬ IsAlmostDisjointOn 𝒜 := by
  refine ⟨{_root_.Set.univ, _root_.Set.Ici (1 : ℕ)}, fun A hA ↦ ?_, fun h ↦ ?_⟩
  · rcases hA with rfl | rfl <;> [exact _root_.Set.infinite_univ; exact _root_.Set.Ici_infinite 1]
  · have hne : (_root_.Set.univ : _root_.Set ℕ) ≠ _root_.Set.Ici 1 := fun heq ↦ by
      have h0 : (0 : ℕ) ∈ _root_.Set.Ici (1 : ℕ) := heq ▸ _root_.Set.mem_univ 0; simp at h0
    have hfin := h.finite_inter (_root_.Set.mem_insert _ _)
      (_root_.Set.mem_insert_of_mem _ rfl) hne
    rw [_root_.Set.univ_inter] at hfin; exact _root_.Set.Ici_infinite 1 hfin

/-- Positive witness for `PaperLib.Set.IsPlusRamsey`: the countable pairwise disjoint column
partition $\{\{ \mathrm{pair}(k, m) \mid m \in \mathbb{N} \} \mid k \in \mathbb{N}\}$ on
$\mathbb{N}$ is an infinite almost disjoint family generating a $+$-Ramsey ideal. -/
theorem exists_infinite_isAlmostDisjointOn_isPlusRamsey_nat :
    ∃ 𝒜 : _root_.Set (_root_.Set ℕ),
      𝒜.Infinite ∧ IsAlmostDisjointOn 𝒜 ∧ IsPlusRamsey (almostDisjointIdeal 𝒜) := by
  let col : ℕ → _root_.Set ℕ := fun k ↦ _root_.Set.range (Nat.pair k)
  have hcol_inf : ∀ k, (col k).Infinite := fun k ↦
    _root_.Set.infinite_range_of_injective fun m₁ m₂ h ↦ by
      simpa [Nat.unpair_pair] using congrArg (fun p ↦ (Nat.unpair p).2) h
  have hcol_disj : ∀ {k₁ k₂}, k₁ ≠ k₂ → col k₁ ∩ col k₂ = ∅ := fun {k₁ k₂} hne ↦ by
    ext x; simp only [col, _root_.Set.mem_inter_iff, _root_.Set.mem_range,
      _root_.Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨_, rfl⟩ ⟨_, hm⟩
    have h1 := congrArg (fun p ↦ (Nat.unpair p).1) hm; simp only [Nat.unpair_pair] at h1
    exact hne h1.symm
  have hinj : Function.Injective col := fun k₁ k₂ h ↦ by
    by_contra hne
    have h0 : Nat.pair k₁ 0 ∈ col k₁ ∩ col k₂ :=
      ⟨⟨0, rfl⟩, by change col k₁ = col k₂ at h; exact h ▸ ⟨0, rfl⟩⟩
    rw [hcol_disj hne] at h0; exact h0
  refine ⟨_root_.Set.range col, _root_.Set.infinite_range_of_injective hinj,
    ⟨fun _ ⟨k, hk⟩ ↦ hk ▸ hcol_inf k, fun _ ⟨k₁, h₁⟩ _ ⟨k₂, h₂⟩ hne ↦ ?_⟩,
    IsPlusRamsey.of_countable (_root_.Set.countable_range col)⟩
  dsimp only
  rw [← h₁, ← h₂, hcol_disj fun h ↦ hne (h₁ ▸ h₂ ▸ congrArg col h)]
  exact _root_.Set.finite_empty

end Witnesses

end PaperLib.Set
