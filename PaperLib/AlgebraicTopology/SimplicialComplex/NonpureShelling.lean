/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.UpperLower.Principal

import Mathlib.Data.Finset.Max

/-!
# Nonpure Shellability, Restriction Maps, and Boolean Interval Partitions

Combinatorial theory of nonpure shellability for finite abstract simplicial complexes, following
A. Björner and M. Wachs (1996), *Shellable nonpure complexes and posets. I*, §2. Finite abstract
simplicial complexes on `[Fintype V]` are modeled via `Δ : LowerSet (Finset V)`, distinguishing the
empty complex `⊥` (`∅`) from the irrelevant complex `LowerSet.Iic ∅` (`{∅}`) and allowing facets of
arbitrary dimensions.

All results in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `LowerSet.facetFinset`: finite set of inclusion-maximal faces (facets) of
  `Δ : LowerSet (Finset V)`.
- `LowerSet.nonpureRestriction`: restriction set $\mathcal{R}_F(k)$ of `F k` along a sequence
  `F : Fin m → Finset V`.
- `LowerSet.facetRestriction`: facet-indexed restriction map associated to `F : Fin m → Finset V`.
- `LowerSet.IsFacetOrdering`: predicate asserting `F : Fin m → Finset V` is an injective enumeration
  of `Δ.facetFinset`.
- `LowerSet.IsNonpureShelling`, `LowerSet.IsNonpureShellable`: Björner–Wachs nonpure shellings and
  nonpure shellability of `Δ : LowerSet (Finset V)`.

## Main results

- `LowerSet.exists_mem_facetFinset_subset`, `LowerSet.mem_iff_exists_mem_facetFinset_subset`,
  `LowerSet.facetFinset_bot`, `LowerSet.facetFinset_iic`,
  `LowerSet.facetFinset_sup_iic_of_incomparable`: facet generation and boundary formulas.
- `LowerSet.isNonpureShelling_of_restriction_criterion`,
  `LowerSet.isNonpureShelling_iff_restriction_criterion`: restriction-map characterization of
  nonpure shellings.
- `LowerSet.IsNonpureShelling.exists_lt_subset_iff`,
  `LowerSet.IsNonpureShelling.existsUnique_mem_Icc`,
  `LowerSet.IsNonpureShelling.pairwiseDisjoint_Icc`,
  `LowerSet.IsNonpureShelling.coe_eq_iUnion_Icc`,
  `LowerSet.IsNonpureShelling.existsUnique_mem_facetFinset_Icc`,
  `LowerSet.IsNonpureShelling.pairwiseDisjoint_facetFinset_Icc`,
  `LowerSet.IsNonpureShelling.coe_eq_biUnion_facetFinset_Icc`: Björner–Wachs Boolean interval
  partition of a nonpure shellable complex.
- `LowerSet.isNonpureShellable_bot`, `LowerSet.isNonpureShellable_iic_empty`,
  `LowerSet.edgeAndIsolatedVertex`, `LowerSet.isNonpureShellable_edgeAndIsolatedVertex`,
  `LowerSet.disjointEdgesLowerSet`, `LowerSet.not_isNonpureShellable_disjointEdgesLowerSet`:
  boundary cases, genuine nonpure shellable example, and disconnected obstruction.

## References

- A. Björner and M. Wachs, *Shellable nonpure complexes and posets. I*, Transactions of the
  American Mathematical Society **348** (1996), no. 4, 1299–1327,
  `doi:10.1090/s0002-9947-96-01534-6`.
- D. N. Kozlov, *Combinatorial Algebraic Topology*, Algorithms and Computation in Mathematics,
  Springer-Verlag, Berlin, 2007, `doi:10.1007/978-3-540-71962-5`.
- R. P. Stanley, *Combinatorics and Commutative Algebra*, 2nd ed., Birkhäuser Boston, 1996,
  `doi:10.1007/b139094`.

## Tags

simplicial complex, nonpure shellability, restriction map, Boolean interval partition
-/

public section

namespace LowerSet

open Function

/-! ### 1. Facets of finite downward-closed simplicial families -/

section Facets

variable {V : Type*} [Fintype V]

/-- Finite set of facets (inclusion-maximal faces) of `Δ : LowerSet (Finset V)`. -/
noncomputable def facetFinset (Δ : LowerSet (Finset V)) : Finset (Finset V) :=
  @Finset.filter (Finset V) (fun F ↦ F ∈ Δ ∧ ∀ G ∈ Δ, F ⊆ G → F = G) (Classical.decPred _)
    Finset.univ

/-- Definitional filter formula for `LowerSet.facetFinset`. -/
theorem facetFinset_def (Δ : LowerSet (Finset V)) :
    Δ.facetFinset = @Finset.filter (Finset V) (fun F ↦ F ∈ Δ ∧ ∀ G ∈ Δ, F ⊆ G → F = G)
      (Classical.decPred _) Finset.univ := by rfl

/-- `F ∈ Δ.facetFinset` iff `F ∈ Δ` and every `G ∈ Δ` containing `F` equals `F`. -/
theorem mem_facetFinset_iff {Δ : LowerSet (Finset V)} {F : Finset V} :
    F ∈ Δ.facetFinset ↔ F ∈ Δ ∧ ∀ G ∈ Δ, F ⊆ G → F = G := by
  rw [facetFinset_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact and_iff_right (Finset.mem_univ F)

/-- Every facet in `Δ.facetFinset` belongs to `Δ`. -/
theorem mem_of_mem_facetFinset {Δ : LowerSet (Finset V)} {F : Finset V}
    (hF : F ∈ Δ.facetFinset) : F ∈ Δ := (mem_facetFinset_iff.mp hF).1

/-- Maximality of facets: if `F ∈ Δ.facetFinset`, `G ∈ Δ`, and `F ⊆ G`, then `F = G`. -/
theorem eq_of_mem_facetFinset_of_subset {Δ : LowerSet (Finset V)} {F G : Finset V}
    (hF : F ∈ Δ.facetFinset) (hG : G ∈ Δ) (hsub : F ⊆ G) : F = G :=
  (mem_facetFinset_iff.mp hF).2 G hG hsub

/-- A facet `F ∈ Δ.facetFinset` is never contained in a distinct face `G ∈ Δ`. -/
theorem not_subset_of_mem_facetFinset_of_ne {Δ : LowerSet (Finset V)} {F G : Finset V}
    (hF : F ∈ Δ.facetFinset) (hG : G ∈ Δ) (hne : F ≠ G) : ¬ F ⊆ G :=
  fun hsub ↦ hne (eq_of_mem_facetFinset_of_subset hF hG hsub)

/-- Every face `C ∈ Δ` is contained in at least one facet of `Δ`. -/
theorem exists_mem_facetFinset_subset {Δ : LowerSet (Finset V)} {C : Finset V} (hC : C ∈ Δ) :
    ∃ F ∈ Δ.facetFinset, C ⊆ F := by
  classical
  let S : Finset (Finset V) := Finset.univ.filter fun G ↦ G ∈ Δ ∧ C ⊆ G
  obtain ⟨F, hFS, hmax⟩ := S.exists_max_image Finset.card
    ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC, Finset.Subset.rfl⟩⟩
  obtain ⟨hFΔ, hCF⟩ := (Finset.mem_filter.mp hFS).2
  exact ⟨F, mem_facetFinset_iff.mpr ⟨hFΔ, fun G hGΔ hFG ↦
    Finset.eq_of_subset_of_card_le hFG
      (hmax G (Finset.mem_filter.mpr ⟨Finset.mem_univ G, hGΔ, hCF.trans hFG⟩))⟩, hCF⟩

/-- `C ∈ Δ` iff `C` is contained in some facet in `Δ.facetFinset`. -/
theorem mem_iff_exists_mem_facetFinset_subset {Δ : LowerSet (Finset V)} {C : Finset V} :
    C ∈ Δ ↔ ∃ F ∈ Δ.facetFinset, C ⊆ F :=
  ⟨exists_mem_facetFinset_subset, fun ⟨_, hF, hCF⟩ ↦ Δ.lower hCF (mem_of_mem_facetFinset hF)⟩

/-- `Δ.facetFinset` is empty iff `Δ = ⊥`. -/
@[simp] theorem facetFinset_eq_empty_iff {Δ : LowerSet (Finset V)} :
    Δ.facetFinset = ∅ ↔ Δ = ⊥ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ SetLike.ext fun C ↦ ⟨fun hC ↦ ?_, False.elim⟩,
    fun h F hF ↦ by rw [h] at hF; exact (mem_of_mem_facetFinset hF).elim⟩
  obtain ⟨F, hF, _⟩ := exists_mem_facetFinset_subset hC; exact (h F hF).elim

/-- The empty complex `⊥ : LowerSet (Finset V)` has empty facet set `∅`. -/
@[simp] theorem facetFinset_bot : (⊥ : LowerSet (Finset V)).facetFinset = ∅ :=
  facetFinset_eq_empty_iff.mpr rfl

/-- The principal simplex `LowerSet.Iic S` has `{S}` as its unique facet. -/
@[simp] theorem facetFinset_iic (S : Finset V) : (LowerSet.Iic S).facetFinset = {S} := by
  ext F; rw [mem_facetFinset_iff, Finset.mem_singleton, LowerSet.mem_Iic_iff]
  exact ⟨fun ⟨hFS, hmax⟩ ↦ hmax S (LowerSet.mem_Iic_iff.mpr Finset.Subset.rfl) hFS,
    fun h ↦ ⟨h.le, fun G hGS hFG ↦ Finset.Subset.antisymm hFG
      ((LowerSet.mem_Iic_iff.mp hGS).trans h.symm.le)⟩⟩

/-- The irrelevant complex `LowerSet.Iic ∅ = {∅}` has `{∅}` as its facet set. -/
theorem facetFinset_iic_empty : (LowerSet.Iic (∅ : Finset V)).facetFinset = {∅} :=
  facetFinset_iic ∅

/-- For incomparable `A, B`, `(LowerSet.Iic A ⊔ LowerSet.Iic B).facetFinset = {A, B}`. -/
theorem facetFinset_sup_iic_of_incomparable [DecidableEq V] {A B : Finset V} (hAB : ¬ A ⊆ B)
    (hBA : ¬ B ⊆ A) : (LowerSet.Iic A ⊔ LowerSet.Iic B).facetFinset = {A, B} := by
  ext F
  simp only [mem_facetFinset_iff, LowerSet.mem_sup_iff, LowerSet.mem_Iic_iff, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨h, hmax⟩ ↦ h.elim (fun hFA ↦ Or.inl (hmax A (Or.inl Finset.Subset.rfl) hFA))
      fun hFB ↦ Or.inr (hmax B (Or.inr Finset.Subset.rfl) hFB), ?_⟩
  rintro (rfl | rfl)
  · exact ⟨Or.inl Finset.Subset.rfl, fun G hG hAG ↦ hG.elim (Finset.Subset.antisymm hAG)
      fun hGB ↦ absurd (hAG.trans hGB) hAB⟩
  · exact ⟨Or.inr Finset.Subset.rfl, fun G hG hBG ↦ hG.elim
      (fun hGA ↦ absurd (hBG.trans hGA) hBA) (Finset.Subset.antisymm hBG)⟩

end Facets

/-! ### 2. Restriction sets for finite facet sequences -/

section Restriction

variable {V : Type*} {m : ℕ}

/-- Nonpure restriction set $\mathcal{R}_F(k)$ of `F k` along `F : Fin m → Finset V`, namely
`{v ∈ F k | ∃ j < k, (F k : Set V) \ {v} ⊆ (F j : Set V)}`. -/
noncomputable def nonpureRestriction (F : Fin m → Finset V) (k : Fin m) : Finset V :=
  @Finset.filter V (fun v ↦ ∃ j < k, (F k : Set V) \ {v} ⊆ (F j : Set V)) (Classical.decPred _)
    (F k)

/-- Definitional filter formula for `LowerSet.nonpureRestriction`. -/
theorem nonpureRestriction_def (F : Fin m → Finset V) (k : Fin m) :
    nonpureRestriction F k = @Finset.filter V
      (fun v ↦ ∃ j < k, (F k : Set V) \ {v} ⊆ (F j : Set V)) (Classical.decPred _) (F k) := by
  rfl

/-- `v ∈ nonpureRestriction F k` iff `v ∈ F k` and `F k \ {v} ⊆ F j` for some `j < k`. -/
theorem mem_nonpureRestriction_iff {F : Fin m → Finset V} {k : Fin m} {v : V} :
    v ∈ nonpureRestriction F k ↔ v ∈ F k ∧ ∃ j < k, (F k : Set V) \ {v} ⊆ (F j : Set V) := by
  rw [nonpureRestriction_def, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- Under `[DecidableEq V]`, `v ∈ nonpureRestriction F k` iff `v ∈ F k` and `(F k).erase v ⊆ F j`
for some `j < k`. -/
theorem mem_nonpureRestriction_iff_erase_subset [DecidableEq V] {F : Fin m → Finset V}
    {k : Fin m} {v : V} :
    v ∈ nonpureRestriction F k ↔ v ∈ F k ∧ ∃ j < k, (F k).erase v ⊆ F j := by
  rw [mem_nonpureRestriction_iff]
  refine and_congr_right' (exists_congr fun _ ↦ and_congr_right' ?_)
  rw [← Finset.coe_erase, Finset.coe_subset]

/-- Every restriction set `nonpureRestriction F k` is contained in `F k`. -/
theorem nonpureRestriction_subset (F : Fin m → Finset V) (k : Fin m) :
    nonpureRestriction F k ⊆ F k := fun _ hv ↦ (mem_nonpureRestriction_iff.mp hv).1

/-- The restriction set of the initial entry `F ⟨0, hm⟩` is empty. -/
@[simp] theorem nonpureRestriction_zero (F : Fin m → Finset V) (hm : 0 < m) :
    nonpureRestriction F ⟨0, hm⟩ = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hv ↦
    let ⟨_, j, hj, _⟩ := mem_nonpureRestriction_iff.mp hv; Nat.not_lt_zero j.1 hj

/-- Facet-indexed restriction map associated to `F : Fin m → Finset V`, assigning
`nonpureRestriction F k` when `F k = G` and `∅` outside `Set.range F`. -/
noncomputable def facetRestriction (F : Fin m → Finset V) (G : Finset V) : Finset V :=
  @dite _ (∃ k : Fin m, F k = G) (Classical.propDecidable _)
    (fun h ↦ nonpureRestriction F (Classical.choose h)) (fun _ ↦ ∅)

/-- Definitional formula for `LowerSet.facetRestriction`. -/
theorem facetRestriction_def (F : Fin m → Finset V) (G : Finset V) :
    facetRestriction F G = @dite _ (∃ k : Fin m, F k = G) (Classical.propDecidable _)
      (fun h ↦ nonpureRestriction F (Classical.choose h)) (fun _ ↦ ∅) := by rfl

/-- Along any injective sequence `F`, `facetRestriction F (F k) = nonpureRestriction F k`. -/
@[simp] theorem facetRestriction_apply_of_injective {F : Fin m → Finset V}
    (hinj : Function.Injective F) (k : Fin m) :
    facetRestriction F (F k) = nonpureRestriction F k := by
  rw [facetRestriction_def]; split_ifs with hex
  · exact congrArg (nonpureRestriction F) (hinj (Classical.choose_spec hex))
  · exact absurd ⟨k, rfl⟩ hex

end Restriction

/-! ### 3. Facet orderings, nonpure shellings, criterion, and Boolean interval partition -/

section Shelling

variable {V : Type*} [Fintype V]

/-- `F : Fin m → Finset V` is a facet ordering of `Δ` if `F` is injective with range
`Δ.facetFinset`. -/
def IsFacetOrdering (Δ : LowerSet (Finset V)) {m : ℕ} (F : Fin m → Finset V) : Prop :=
  Function.Injective F ∧ Set.range F = (Δ.facetFinset : Set (Finset V))

/-- Definitional formula for `LowerSet.IsFacetOrdering`. -/
theorem isFacetOrdering_def (Δ : LowerSet (Finset V)) {m : ℕ} (F : Fin m → Finset V) :
    Δ.IsFacetOrdering F ↔
      Function.Injective F ∧ Set.range F = (Δ.facetFinset : Set (Finset V)) := Iff.rfl

/-- Characterization of `Δ.IsFacetOrdering F` via injectivity and facet-set range equality. -/
theorem isFacetOrdering_iff {Δ : LowerSet (Finset V)} {m : ℕ}
    {F : Fin m → Finset V} : Δ.IsFacetOrdering F ↔
      Function.Injective F ∧ Set.range F = (Δ.facetFinset : Set (Finset V)) := Iff.rfl

/-- Injectivity of a facet ordering `F`. -/
theorem IsFacetOrdering.injective {Δ : LowerSet (Finset V)} {m : ℕ} {F : Fin m → Finset V}
    (hF : Δ.IsFacetOrdering F) : Function.Injective F := (isFacetOrdering_iff.mp hF).1

/-- Range identity `Set.range F = Δ.facetFinset` of a facet ordering `F`. -/
theorem IsFacetOrdering.range_eq {Δ : LowerSet (Finset V)} {m : ℕ} {F : Fin m → Finset V}
    (hF : Δ.IsFacetOrdering F) : Set.range F = (Δ.facetFinset : Set (Finset V)) :=
  (isFacetOrdering_iff.mp hF).2

/-- Every entry `F k` of a facet ordering `F` belongs to `Δ.facetFinset`. -/
theorem IsFacetOrdering.mem_facetFinset {Δ : LowerSet (Finset V)} {m : ℕ} {F : Fin m → Finset V}
    (hF : Δ.IsFacetOrdering F) (k : Fin m) : F k ∈ Δ.facetFinset :=
  Finset.mem_coe.mp (hF.range_eq ▸ Set.mem_range_self k)

/-- Every entry `F k` of a facet ordering `F` belongs to `Δ`. -/
theorem IsFacetOrdering.mem {Δ : LowerSet (Finset V)} {m : ℕ} {F : Fin m → Finset V}
    (hF : Δ.IsFacetOrdering F) (k : Fin m) : F k ∈ Δ :=
  mem_of_mem_facetFinset (hF.mem_facetFinset k)

/-- Every facet `G ∈ Δ.facetFinset` equals `F k` for some `k : Fin m`. -/
theorem IsFacetOrdering.exists_eq_of_mem_facetFinset {Δ : LowerSet (Finset V)} {m : ℕ}
    {F : Fin m → Finset V} (hF : Δ.IsFacetOrdering F) {G : Finset V} (hG : G ∈ Δ.facetFinset) :
    ∃ k : Fin m, F k = G := by
  have hmem : G ∈ Set.range F := by rw [hF.range_eq]; exact Finset.mem_coe.mpr hG
  exact hmem

/-- Every face `C ∈ Δ` lies in `F k` for some index `k : Fin m` of a facet ordering `F`. -/
theorem IsFacetOrdering.exists_subset_of_mem {Δ : LowerSet (Finset V)} {m : ℕ}
    {F : Fin m → Finset V} (hF : Δ.IsFacetOrdering F) {C : Finset V} (hC : C ∈ Δ) :
    ∃ k : Fin m, C ⊆ F k := by
  obtain ⟨G, hG, hCG⟩ := exists_mem_facetFinset_subset hC
  obtain ⟨k, rfl⟩ := hF.exists_eq_of_mem_facetFinset hG; exact ⟨k, hCG⟩

/-- Distinct indices in a facet ordering yield incomparable facets: `i ≠ k → ¬ F i ⊆ F k`. -/
theorem IsFacetOrdering.not_subset_of_ne {Δ : LowerSet (Finset V)} {m : ℕ}
    {F : Fin m → Finset V} (hF : Δ.IsFacetOrdering F) {i k : Fin m} (hne : i ≠ k) :
    ¬ F i ⊆ F k :=
  not_subset_of_mem_facetFinset_of_ne (hF.mem_facetFinset i) (hF.mem k) (hF.injective.ne hne)

/-- The length `m` of any facet ordering `F : Fin m → Finset V` of `Δ` equals
`Δ.facetFinset.card`. -/
theorem IsFacetOrdering.card_facetFinset {Δ : LowerSet (Finset V)} {m : ℕ}
    {F : Fin m → Finset V} (hF : Δ.IsFacetOrdering F) : Δ.facetFinset.card = m := by
  classical
  have himg : Finset.univ.image F = Δ.facetFinset := Finset.coe_inj.mp (by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hF.range_eq])
  rw [← himg, Finset.card_image_of_injective _ hF.injective, Finset.card_fin]

/-- For a facet ordering `F`, `facetRestriction F (F k) = nonpureRestriction F k`. -/
theorem facetRestriction_apply {Δ : LowerSet (Finset V)} {m : ℕ} {F : Fin m → Finset V}
    (hord : Δ.IsFacetOrdering F) (k : Fin m) :
    facetRestriction F (F k) = nonpureRestriction F k :=
  facetRestriction_apply_of_injective hord.injective k

/-- `F : Fin m → Finset V` is a nonpure shelling of `Δ` if `F` is a facet ordering of `Δ` and for
all `i < k` there exist `j < k` and `v ∈ F k` with
`(F i : Set V) ∩ (F k : Set V) ⊆ (F j : Set V) ∩ (F k : Set V) = (F k : Set V) \ {v}`. -/
def IsNonpureShelling (Δ : LowerSet (Finset V)) {m : ℕ} (F : Fin m → Finset V) : Prop :=
  Δ.IsFacetOrdering F ∧ ∀ ⦃i k : Fin m⦄, i < k →
    ∃ (j : Fin m) (v : V), j < k ∧ v ∈ F k ∧
      (F i : Set V) ∩ (F k : Set V) ⊆ (F j : Set V) ∩ (F k : Set V) ∧
      (F j : Set V) ∩ (F k : Set V) = (F k : Set V) \ {v}

/-- Definitional formula for `LowerSet.IsNonpureShelling`. -/
theorem isNonpureShelling_def (Δ : LowerSet (Finset V)) {m : ℕ} (F : Fin m → Finset V) :
    Δ.IsNonpureShelling F ↔ Δ.IsFacetOrdering F ∧ ∀ ⦃i k : Fin m⦄, i < k →
      ∃ (j : Fin m) (v : V), j < k ∧ v ∈ F k ∧
        (F i : Set V) ∩ (F k : Set V) ⊆ (F j : Set V) ∩ (F k : Set V) ∧
        (F j : Set V) ∩ (F k : Set V) = (F k : Set V) \ {v} := Iff.rfl

/-- Unfolding characterization of `Δ.IsNonpureShelling F`. -/
theorem isNonpureShelling_iff {Δ : LowerSet (Finset V)} {m : ℕ}
    {F : Fin m → Finset V} : Δ.IsNonpureShelling F ↔
      (Function.Injective F ∧ Set.range F = (Δ.facetFinset : Set (Finset V))) ∧
        ∀ ⦃i k : Fin m⦄, i < k →
          ∃ (j : Fin m) (v : V), j < k ∧ v ∈ F k ∧
            (F i : Set V) ∩ (F k : Set V) ⊆ (F j : Set V) ∩ (F k : Set V) ∧
            (F j : Set V) ∩ (F k : Set V) = (F k : Set V) \ {v} := by
  rw [isNonpureShelling_def, isFacetOrdering_iff]

/-- Under `[DecidableEq V]`, `Δ.IsNonpureShelling F` is characterized via `Finset` intersections
and `Finset.erase`. -/
theorem isNonpureShelling_iff_finset [DecidableEq V] {Δ : LowerSet (Finset V)} {m : ℕ}
    {F : Fin m → Finset V} :
    Δ.IsNonpureShelling F ↔ Δ.IsFacetOrdering F ∧ ∀ ⦃i k : Fin m⦄, i < k →
      ∃ (j : Fin m) (v : V), j < k ∧ v ∈ F k ∧
        F i ∩ F k ⊆ F j ∩ F k ∧ F j ∩ F k = (F k).erase v := by
  rw [isNonpureShelling_def]
  refine and_congr_right' (forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦
    exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right' (and_congr_right' ?_))
  rw [← Finset.coe_inter, ← Finset.coe_inter, Finset.coe_subset, ← Finset.coe_erase,
    Finset.coe_inj]

/-- Underlying facet ordering of a nonpure shelling. -/
theorem IsNonpureShelling.isFacetOrdering {Δ : LowerSet (Finset V)} {m : ℕ}
    {F : Fin m → Finset V} (hS : Δ.IsNonpureShelling F) : Δ.IsFacetOrdering F :=
  ((isNonpureShelling_def Δ F).mp hS).1

/-- `Δ : LowerSet (Finset V)` is nonpure shellable if it admits a nonpure shelling. -/
def IsNonpureShellable (Δ : LowerSet (Finset V)) : Prop :=
  ∃ (m : ℕ) (F : Fin m → Finset V), Δ.IsNonpureShelling F

/-- Definitional formula for `LowerSet.IsNonpureShellable`. -/
theorem isNonpureShellable_def (Δ : LowerSet (Finset V)) :
    Δ.IsNonpureShellable ↔ ∃ (m : ℕ) (F : Fin m → Finset V), Δ.IsNonpureShelling F := Iff.rfl

/-- Unfolding characterization of `Δ.IsNonpureShellable`. -/
theorem isNonpureShellable_iff {Δ : LowerSet (Finset V)} :
    Δ.IsNonpureShellable ↔ ∃ (m : ℕ) (F : Fin m → Finset V), Δ.IsNonpureShelling F := Iff.rfl

/-- Any nonpure shelling `F` of `Δ` witnesses `Δ.IsNonpureShellable`. -/
theorem IsNonpureShelling.isNonpureShellable {Δ : LowerSet (Finset V)} {m : ℕ}
    {F : Fin m → Finset V} (hS : Δ.IsNonpureShelling F) : Δ.IsNonpureShellable :=
  isNonpureShellable_iff.mpr ⟨m, F, hS⟩

/-- Restriction-map criterion for nonpure shellings: if `F` is a facet ordering of `Δ` and `R`
matches the restriction condition while satisfying `¬ R k ⊆ F i` for all `i < k`, then `F` is a
nonpure shelling of `Δ` and `nonpureRestriction F k = R k` for all `k`. -/
theorem isNonpureShelling_of_restriction_criterion {Δ : LowerSet (Finset V)} {m : ℕ}
    {F R : Fin m → Finset V} (hord : Δ.IsFacetOrdering F)
    (hR : ∀ (k : Fin m) (v : V),
      v ∈ R k ↔ v ∈ F k ∧ ∃ j < k, (F k : Set V) \ {v} ⊆ (F j : Set V))
    (hnot : ∀ ⦃i k : Fin m⦄, i < k → ¬ R k ⊆ F i) :
    Δ.IsNonpureShelling F ∧ ∀ k : Fin m, nonpureRestriction F k = R k := by
  refine ⟨(isNonpureShelling_def Δ F).mpr ⟨hord, fun i k hik ↦ ?_⟩,
    fun k ↦ Finset.ext fun v ↦ by rw [mem_nonpureRestriction_iff, hR k v]⟩
  obtain ⟨v, hvR, hv_not_i⟩ := Finset.not_subset.mp (hnot hik)
  obtain ⟨hvk, j, hjk, hdiff_j⟩ := (hR k v).mp hvR
  have hv_not_j : v ∉ F j := fun hvj ↦ hord.not_subset_of_ne hjk.ne' fun x hxk ↦ by
    by_cases hxv : x = v
    · exact hxv ▸ hvj
    · exact hdiff_j ⟨hxk, hxv⟩
  have hker : (F j : Set V) ∩ (F k : Set V) = (F k : Set V) \ {v} :=
    Set.Subset.antisymm (fun x ⟨hxj, hxk⟩ ↦ ⟨hxk, fun hxv ↦ hv_not_j (hxv ▸ hxj)⟩)
      (fun x hx ↦ ⟨hdiff_j hx, hx.1⟩)
  exact ⟨j, v, hjk, hvk, hker.symm ▸ fun x ⟨hxi, hxk⟩ ↦ ⟨hxk, fun hxv ↦ hv_not_i (hxv ▸ hxi)⟩,
    hker⟩

/-- For a nonpure shelling `F` of `Δ` and `C ⊆ F k`, `C` lies in an earlier facet `F i` (`i < k`)
iff `¬ nonpureRestriction F k ⊆ C`. -/
theorem IsNonpureShelling.exists_lt_subset_iff {Δ : LowerSet (Finset V)} {m : ℕ}
    {F : Fin m → Finset V} (hS : Δ.IsNonpureShelling F) {k : Fin m} {C : Finset V}
    (hC : C ⊆ F k) : (∃ i < k, C ⊆ F i) ↔ ¬ nonpureRestriction F k ⊆ C := by
  constructor
  · rintro ⟨i, hik, hCi⟩ hRC
    obtain ⟨j, v, hjk, hvk, hinter, hker⟩ := ((isNonpureShelling_def Δ F).mp hS).2 hik
    have hvR : v ∈ nonpureRestriction F k :=
      mem_nonpureRestriction_iff.mpr ⟨hvk, j, hjk, hker ▸ Set.inter_subset_left⟩
    exact (hker ▸ hinter ⟨hCi (hRC hvR), hC (hRC hvR)⟩).2 rfl
  · intro hnot
    obtain ⟨v, hvR, hvC⟩ := Finset.not_subset.mp hnot
    obtain ⟨_, j, hjk, hdiff⟩ := mem_nonpureRestriction_iff.mp hvR
    exact ⟨j, hjk, fun x hxC ↦ hdiff ⟨hC hxC, fun hxv ↦ hvC (hxv ▸ hxC)⟩⟩

/-- In a nonpure shelling `F`, no restriction set `nonpureRestriction F k` is contained in an
earlier facet `F i` (`i < k`). -/
theorem IsNonpureShelling.not_nonpureRestriction_subset_of_lt {Δ : LowerSet (Finset V)} {m : ℕ}
    {F : Fin m → Finset V} (hS : Δ.IsNonpureShelling F) {i k : Fin m} (hik : i < k) :
    ¬ nonpureRestriction F k ⊆ F i :=
  fun hsub ↦
    (hS.exists_lt_subset_iff (nonpureRestriction_subset F k)).mp ⟨i, hik, hsub⟩ Finset.Subset.rfl

/-- Exact restriction-set characterization: `F` is a nonpure shelling of `Δ` iff `F` is a facet
ordering of `Δ` and `¬ nonpureRestriction F k ⊆ F i` for all `i < k`. -/
theorem isNonpureShelling_iff_restriction_criterion {Δ : LowerSet (Finset V)} {m : ℕ}
    {F : Fin m → Finset V} :
    Δ.IsNonpureShelling F ↔
      Δ.IsFacetOrdering F ∧ ∀ ⦃i k : Fin m⦄, i < k → ¬ nonpureRestriction F k ⊆ F i :=
  ⟨fun hS ↦ ⟨hS.isFacetOrdering, fun _ _ hik ↦ hS.not_nonpureRestriction_subset_of_lt hik⟩,
    fun ⟨hord, hnot⟩ ↦
      (isNonpureShelling_of_restriction_criterion hord
        (fun _ _ ↦ mem_nonpureRestriction_iff) hnot).1⟩

/-- In a nonpure shelling `F`, every positive-index facet `F k` (`0 < k.1`) has a nonempty
restriction set. -/
theorem IsNonpureShelling.nonpureRestriction_nonempty_of_pos {Δ : LowerSet (Finset V)} {m : ℕ}
    {F : Fin m → Finset V} (hS : Δ.IsNonpureShelling F) {k : Fin m} (hk : 0 < k.1) :
    (nonpureRestriction F k).Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
    (hS.exists_lt_subset_iff (Finset.empty_subset (F k))).mp
      ⟨⟨0, hk.trans k.2⟩, hk, Finset.empty_subset _⟩ (hemp ▸ Finset.Subset.rfl)

/-- Unique interval membership: for a nonpure shelling `F` of `Δ`, every face `C ∈ Δ` belongs to
a unique Boolean interval `[nonpureRestriction F k, F k]`. -/
theorem IsNonpureShelling.existsUnique_mem_Icc {Δ : LowerSet (Finset V)} {m : ℕ}
    {F : Fin m → Finset V} (hS : Δ.IsNonpureShelling F) {C : Finset V} (hC : C ∈ Δ) :
    ∃! k : Fin m, nonpureRestriction F k ⊆ C ∧ C ⊆ F k := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun k ↦ C ⊆ F k
  obtain ⟨k₁, hk₁⟩ := hS.isFacetOrdering.exists_subset_of_mem hC
  have hSne : S.Nonempty := ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, hk₁⟩⟩
  let k₀ : Fin m := S.min' hSne
  have hk₀C : C ⊆ F k₀ := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have hno_lt : ¬ ∃ i < k₀, C ⊆ F i := fun ⟨i, hik₀, hCi⟩ ↦
    hik₀.not_ge (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hCi⟩))
  refine ⟨k₀, ⟨not_not.mp ((hS.exists_lt_subset_iff hk₀C).not.mp hno_lt), hk₀C⟩,
    fun k ⟨hRk, hCk⟩ ↦ ?_⟩
  have hk₀_le : k₀ ≤ k := Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hCk⟩)
  by_contra hkne
  exact (hS.exists_lt_subset_iff hCk).mp ⟨k₀, lt_of_le_of_ne hk₀_le (Ne.symm hkne), hk₀C⟩ hRk

/-- The Boolean intervals `Set.Icc (nonpureRestriction F k) (F k)` of a nonpure shelling `F` are
pairwise disjoint across `k : Fin m`. -/
theorem IsNonpureShelling.pairwiseDisjoint_Icc {Δ : LowerSet (Finset V)} {m : ℕ}
    {F : Fin m → Finset V} (hS : Δ.IsNonpureShelling F) :
    Pairwise (Disjoint on fun k : Fin m ↦ Set.Icc (nonpureRestriction F k) (F k)) :=
  fun k₁ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne <|
    (hS.existsUnique_mem_Icc
      (Δ.lower (Set.mem_Icc.mp h₁).2 (hS.isFacetOrdering.mem k₁))).unique h₁ h₂

/-- Boolean-interval decomposition of a nonpure shellable complex: `(Δ : Set (Finset V))` is the
union of `Set.Icc (nonpureRestriction F k) (F k)` over `k : Fin m`. -/
theorem IsNonpureShelling.coe_eq_iUnion_Icc {Δ : LowerSet (Finset V)} {m : ℕ}
    {F : Fin m → Finset V} (hS : Δ.IsNonpureShelling F) :
    (Δ : Set (Finset V)) = ⋃ k : Fin m, Set.Icc (nonpureRestriction F k) (F k) :=
  Set.ext fun C ↦ by
    rw [SetLike.mem_coe, Set.mem_iUnion]
    exact ⟨fun hC ↦ let ⟨k, hk, _⟩ := hS.existsUnique_mem_Icc hC; ⟨k, hk⟩,
      fun ⟨k, hk⟩ ↦ Δ.lower hk.2 (hS.isFacetOrdering.mem k)⟩

/-- For every facet `G ∈ Δ.facetFinset` of a nonpure shelling `F`, `facetRestriction F G ⊆ G`. -/
theorem IsNonpureShelling.facetRestriction_subset {Δ : LowerSet (Finset V)} {m : ℕ}
    {F : Fin m → Finset V} (hS : Δ.IsNonpureShelling F) {G : Finset V} (hG : G ∈ Δ.facetFinset) :
    facetRestriction F G ⊆ G := by
  obtain ⟨k, rfl⟩ := hS.isFacetOrdering.exists_eq_of_mem_facetFinset hG
  rw [facetRestriction_apply hS.isFacetOrdering k]; exact nonpureRestriction_subset F k

/-- Facet-indexed unique interval membership: for a nonpure shelling `F` of `Δ`, every face
`C ∈ Δ` belongs to `[facetRestriction F G, G]` for a unique facet `G ∈ Δ.facetFinset`. -/
theorem IsNonpureShelling.existsUnique_mem_facetFinset_Icc {Δ : LowerSet (Finset V)} {m : ℕ}
    {F : Fin m → Finset V} (hS : Δ.IsNonpureShelling F) {C : Finset V} (hC : C ∈ Δ) :
    ∃! G : Finset V, G ∈ Δ.facetFinset ∧ facetRestriction F G ⊆ C ∧ C ⊆ G := by
  obtain ⟨k₀, hk₀, huniq⟩ := hS.existsUnique_mem_Icc hC
  refine ⟨F k₀, ⟨hS.isFacetOrdering.mem_facetFinset k₀, ?_⟩, fun G ⟨hGF, hRG, hCG⟩ ↦ ?_⟩
  · rw [facetRestriction_apply hS.isFacetOrdering k₀]; exact hk₀
  · obtain ⟨k, rfl⟩ := hS.isFacetOrdering.exists_eq_of_mem_facetFinset hGF
    rw [facetRestriction_apply hS.isFacetOrdering k] at hRG
    exact congrArg F (huniq k ⟨hRG, hCG⟩)

/-- Facet-indexed pairwise disjointness of `Set.Icc (facetRestriction F G) G` over
`G ∈ Δ.facetFinset`. -/
theorem IsNonpureShelling.pairwiseDisjoint_facetFinset_Icc {Δ : LowerSet (Finset V)} {m : ℕ}
    {F : Fin m → Finset V} (hS : Δ.IsNonpureShelling F) :
    Set.PairwiseDisjoint (Δ.facetFinset : Set (Finset V))
      (fun G ↦ Set.Icc (facetRestriction F G) G) :=
  fun _ hG₁ _ hG₂ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne <|
    (hS.existsUnique_mem_facetFinset_Icc
      (Δ.lower h₁.2 (mem_of_mem_facetFinset (Finset.mem_coe.mp hG₁)))).unique
      ⟨Finset.mem_coe.mp hG₁, h₁.1, h₁.2⟩ ⟨Finset.mem_coe.mp hG₂, h₂.1, h₂.2⟩

/-- Facet-indexed Boolean-interval decomposition: `(Δ : Set (Finset V))` is the union of
`Set.Icc (facetRestriction F G) G` over `G ∈ Δ.facetFinset`. -/
theorem IsNonpureShelling.coe_eq_biUnion_facetFinset_Icc {Δ : LowerSet (Finset V)} {m : ℕ}
    {F : Fin m → Finset V} (hS : Δ.IsNonpureShelling F) :
    (Δ : Set (Finset V)) = ⋃ G ∈ Δ.facetFinset, Set.Icc (facetRestriction F G) G := by
  rw [hS.coe_eq_iUnion_Icc]; ext C; simp only [Set.mem_iUnion, Set.mem_Icc]
  refine ⟨fun ⟨k, hRk, hCk⟩ ↦ ⟨F k, hS.isFacetOrdering.mem_facetFinset k,
      by rw [facetRestriction_apply hS.isFacetOrdering k]; exact hRk, hCk⟩, ?_⟩
  rintro ⟨G, hG, hRG, hCG⟩
  obtain ⟨k, rfl⟩ := hS.isFacetOrdering.exists_eq_of_mem_facetFinset hG
  rw [facetRestriction_apply hS.isFacetOrdering k] at hRG; exact ⟨k, hRG, hCG⟩

/-- The empty complex `⊥ : LowerSet (Finset V)` is nonpure shellable via `Fin.elim0`. -/
theorem isNonpureShellable_bot : (⊥ : LowerSet (Finset V)).IsNonpureShellable :=
  isNonpureShellable_iff.mpr
    ⟨0, Fin.elim0, isNonpureShelling_iff.mpr
      ⟨⟨fun i ↦ Fin.elim0 i, by simp [facetFinset_bot]⟩, fun i ↦ Fin.elim0 i⟩⟩

/-- Every principal simplex `LowerSet.Iic S` (`S : Finset V`) is nonpure shellable. -/
theorem isNonpureShellable_iic (S : Finset V) : (LowerSet.Iic S).IsNonpureShellable := by
  refine isNonpureShellable_iff.mpr ⟨1, fun _ ↦ S, isNonpureShelling_iff.mpr
    ⟨⟨fun i j _ ↦ Subsingleton.elim i j, ?_⟩, fun i k hik ↦ ?_⟩⟩
  · rw [facetFinset_iic, Finset.coe_singleton, Set.range_const]
  · exact absurd (Subsingleton.elim i k) hik.ne

/-- The irrelevant complex `LowerSet.Iic (∅ : Finset V) = {∅}` is nonpure shellable. -/
theorem isNonpureShellable_iic_empty : (LowerSet.Iic (∅ : Finset V)).IsNonpureShellable :=
  isNonpureShellable_iic ∅

end Shelling

/-! ### 4. Concrete nonpure shellable and non-shellable benchmarks -/

section Benchmarks

/-- Genuine nonpure simplicial complex on `Fin 3` with facets `{0, 2}` (dimension `1`) and `{1}`
(dimension `0`). -/
def edgeAndIsolatedVertex : LowerSet (Finset (Fin 3)) := LowerSet.Iic {0, 2} ⊔ LowerSet.Iic {1}

/-- Definitional formula for `LowerSet.edgeAndIsolatedVertex`. -/
theorem edgeAndIsolatedVertex_def :
    edgeAndIsolatedVertex = (LowerSet.Iic ({0, 2} : Finset (Fin 3)) ⊔ LowerSet.Iic {1}) := by rfl

/-- Membership characterization for `edgeAndIsolatedVertex`. -/
@[simp, grind =] theorem mem_edgeAndIsolatedVertex_iff {C : Finset (Fin 3)} :
    C ∈ edgeAndIsolatedVertex ↔ C ⊆ {0, 2} ∨ C ⊆ {1} := by
  rw [edgeAndIsolatedVertex_def, LowerSet.mem_sup_iff, LowerSet.mem_Iic_iff, LowerSet.mem_Iic_iff]

/-- The facet set of `edgeAndIsolatedVertex` is `{{0, 2}, {1}}`. -/
theorem facetFinset_edgeAndIsolatedVertex : edgeAndIsolatedVertex.facetFinset = {{0, 2}, {1}} :=
  facetFinset_sup_iic_of_incomparable (by decide) (by decide)

/-- The two-facet ordering `0 ↦ {0, 2}`, `1 ↦ {1}` is a nonpure shelling of
`edgeAndIsolatedVertex`. -/
theorem isNonpureShelling_edgeAndIsolatedVertex :
    edgeAndIsolatedVertex.IsNonpureShelling
      (fun k : Fin 2 ↦ if k = 0 then ({0, 2} : Finset (Fin 3)) else {1}) := by
  let F : Fin 2 → Finset (Fin 3) := fun k ↦ if k = 0 then {0, 2} else {1}
  let R : Fin 2 → Finset (Fin 3) := fun k ↦ if k = 0 then ∅ else {1}
  have hord : edgeAndIsolatedVertex.IsFacetOrdering F := by
    refine isFacetOrdering_iff.mpr ⟨by decide, Set.ext fun G ↦ ?_⟩
    rw [Finset.mem_coe, facetFinset_edgeAndIsolatedVertex, Set.mem_range]; revert G; decide
  refine (isNonpureShelling_of_restriction_criterion (R := R) hord (fun k v ↦ ?_)
    (by decide)).1
  simp_rw [← Finset.coe_erase, Finset.coe_subset]; revert k v; decide

/-- The nonpure complex `edgeAndIsolatedVertex` on `Fin 3` is nonpure shellable. -/
theorem isNonpureShellable_edgeAndIsolatedVertex : edgeAndIsolatedVertex.IsNonpureShellable :=
  isNonpureShelling_edgeAndIsolatedVertex.isNonpureShellable

/-- The `1`-dimensional simplicial complex on `Fin 4` generated by two disjoint edges `{0, 1}`
and `{2, 3}`. -/
def disjointEdgesLowerSet : LowerSet (Finset (Fin 4)) := LowerSet.Iic {0, 1} ⊔ LowerSet.Iic {2, 3}

/-- Definitional formula for `LowerSet.disjointEdgesLowerSet`. -/
theorem disjointEdgesLowerSet_def :
    disjointEdgesLowerSet = (LowerSet.Iic ({0, 1} : Finset (Fin 4)) ⊔ LowerSet.Iic {2, 3}) := by
  rfl

/-- Membership characterization for `disjointEdgesLowerSet`. -/
@[simp, grind =] theorem mem_disjointEdgesLowerSet_iff {C : Finset (Fin 4)} :
    C ∈ disjointEdgesLowerSet ↔ C ⊆ {0, 1} ∨ C ⊆ {2, 3} := by
  rw [disjointEdgesLowerSet_def, LowerSet.mem_sup_iff, LowerSet.mem_Iic_iff, LowerSet.mem_Iic_iff]

/-- The facet set of `disjointEdgesLowerSet` is `{{0, 1}, {2, 3}}`. -/
theorem facetFinset_disjointEdgesLowerSet :
    disjointEdgesLowerSet.facetFinset = {{0, 1}, {2, 3}} :=
  facetFinset_sup_iic_of_incomparable (by decide) (by decide)

/-- Two disjoint edges `{0, 1}` and `{2, 3}` on `Fin 4` do not admit any nonpure shelling. -/
theorem not_isNonpureShellable_disjointEdgesLowerSet :
    ¬ disjointEdgesLowerSet.IsNonpureShellable := by
  rintro ⟨m, F, hS⟩
  have hm : m = 2 := by
    have hc := hS.isFacetOrdering.card_facetFinset
    rw [facetFinset_disjointEdgesLowerSet] at hc; exact hc.symm.trans (by decide)
  subst hm
  obtain ⟨hord, hshell⟩ := isNonpureShelling_iff_finset.mp hS
  obtain ⟨j, v, hj1, hv1, _, hker⟩ := hshell (show (0 : Fin 2) < 1 by decide)
  obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj1)
  have hmem : ∀ k : Fin 2, F k = {0, 1} ∨ F k = {2, 3} := fun k ↦ by
    simpa only [facetFinset_disjointEdgesLowerSet, Finset.mem_insert, Finset.mem_singleton] using
      hord.mem_facetFinset k
  have hne01 : F 0 ≠ F 1 := hord.injective.ne (by decide)
  have hinter_empty : F 0 ∩ F 1 = ∅ := by
    rcases hmem 0 with h0 | h0 <;> rcases hmem 1 with h1 | h1
    · exact absurd (h0.trans h1.symm) hne01
    · rw [h0, h1]; decide
    · rw [h0, h1]; decide
    · exact absurd (h0.trans h1.symm) hne01
  have hcard1 : (F 1).card = 2 := by rcases hmem 1 with h1 | h1 <;> rw [h1] <;> decide
  have hcard_eq : (F 0 ∩ F 1).card = ((F 1).erase v).card := congrArg Finset.card hker
  rw [hinter_empty, Finset.card_empty, Finset.card_erase_of_mem hv1, hcard1] at hcard_eq; omega

end Benchmarks

end LowerSet
