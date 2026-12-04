module

public import Mathlib.ModelTheory.Complexity

import TauCeti.ModelTheory.Complexity

/-!
# Algebraic Sets, Vanishing Atomic Ideals, and Equational Radicals

Foundational operators of universal algebraic geometry over arbitrary one-sorted first-order
languages `L`, structures `M`, and variable index types `α`: solution loci
`PaperLib.FirstOrder.Language.algebraicSet`, the atomic-definability predicate
`PaperLib.FirstOrder.Language.IsAlgebraicSet`, vanishing atomic ideals
`PaperLib.FirstOrder.Language.vanishingAtomicSet`, equational radicals
`PaperLib.FirstOrder.Language.equationalRadical`, and semantic equivalence of formula systems
`PaperLib.FirstOrder.Language.SystemsEquivalent`, together with their antitone Galois connection,
triple-application closure identities, subsingleton reduction, functoriality under variable
relabelling, language expansions, and `L`-embeddings, finite-subsystem pullback, and concrete
witnesses under standard Lean axioms.

## Main definitions

- `PaperLib.FirstOrder.Language.algebraicSet`: solution locus cut out in `α → M` by a set `S` of
  `L`-formulas.
- `PaperLib.FirstOrder.Language.IsAlgebraicSet`: predicate that a subset `Y ⊆ (α → M)` is cut out
  by a set of atomic `L`-formulas.
- `PaperLib.FirstOrder.Language.vanishingAtomicSet`: vanishing atomic ideal of `Y ⊆ (α → M)` in
  `M`.
- `PaperLib.FirstOrder.Language.equationalRadical`: equational radical `I_M(V_M(S))` of a formula
  system `S` over `M`.
- `PaperLib.FirstOrder.Language.SystemsEquivalent`: semantic equivalence of formula systems having
  equal solution loci over `M`.
- `PaperLib.FirstOrder.Language.emptyDiagFormula`, `PaperLib.FirstOrder.Language.emptyVarEqual`:
  diagonal and coordinate-equality atomic formulas over `Language.empty`.

## Main results

- `PaperLib.FirstOrder.Language.algebraicSet_empty`,
  `PaperLib.FirstOrder.Language.algebraicSet_singleton`,
  `PaperLib.FirstOrder.Language.algebraicSet_insert`,
  `PaperLib.FirstOrder.Language.algebraicSet_union`,
  `PaperLib.FirstOrder.Language.algebraicSet_iUnion`,
  `PaperLib.FirstOrder.Language.algebraicSet_sUnion`,
  `PaperLib.FirstOrder.Language.algebraicSet_antitone`,
  `PaperLib.FirstOrder.Language.exists_subsingleton_algebraicSet_eq_of_subsingleton`,
  `PaperLib.FirstOrder.Language.exists_subsingleton_algebraicSet_eq_of_isEmpty`: solution-locus
  calculus, union-to-intersection laws, antitonicity, and subsingleton reduction.
- `PaperLib.FirstOrder.Language.isAlgebraicSet_univ`,
  `PaperLib.FirstOrder.Language.IsAlgebraicSet.inter`,
  `PaperLib.FirstOrder.Language.IsAlgebraicSet.iInter`,
  `PaperLib.FirstOrder.Language.IsAlgebraicSet.sInter`: closure of algebraic sets under arbitrary
  intersections.
- `PaperLib.FirstOrder.Language.subset_vanishingAtomicSet_iff`,
  `PaperLib.FirstOrder.Language.galoisConnection_algebraicSet_vanishingAtomicSet`,
  `PaperLib.FirstOrder.Language.algebraicSet_vanishingAtomicSet_of_isAtomic`,
  `PaperLib.FirstOrder.Language.isAlgebraicSet_iff_algebraicSet_vanishingAtomicSet_eq`,
  `PaperLib.FirstOrder.Language.vanishingAtomicSet_algebraicSet_vanishingAtomicSet`: antitone
  Galois connection and triple-application closure identities.
- `PaperLib.FirstOrder.Language.subset_equationalRadical_of_isAtomic`,
  `PaperLib.FirstOrder.Language.equationalRadical_monotone`,
  `PaperLib.FirstOrder.Language.algebraicSet_equationalRadical_of_isAtomic`,
  `PaperLib.FirstOrder.Language.equationalRadical_idem`,
  `PaperLib.FirstOrder.Language.systemsEquivalent_iff_equationalRadical_eq`: radical closure,
  idempotence, and radical characterization of system equivalence.
- `PaperLib.FirstOrder.Language.Formula.isAtomic_relabel`,
  `PaperLib.FirstOrder.Language.algebraicSet_image_relabel`,
  `PaperLib.FirstOrder.Language.LHom.isAtomic_onFormula`,
  `PaperLib.FirstOrder.Language.algebraicSet_image_onFormula`,
  `PaperLib.FirstOrder.Language.Formula.IsAtomic.realize_embedding`,
  `PaperLib.FirstOrder.Language.Embedding.algebraicSet_eq_preimage`,
  `PaperLib.FirstOrder.Language.exists_finite_algebraicSet_eq_of_map`: functorial transport under
  variable relabelling, language homomorphisms, and `L`-embeddings, plus general finite-subsystem
  pullback.
- `PaperLib.FirstOrder.Language.nonempty_algebraicSet_emptyDiagFormula_bool`,
  `PaperLib.FirstOrder.Language.algebraicSet_emptyDiagFormula_bool_ne_univ`,
  `PaperLib.FirstOrder.Language.emptyVarEqual_mem_equationalRadical_diff_bool`,
  `PaperLib.FirstOrder.Language.exists_strictSubset_equationalRadical_bool`: nontrivial algebraic
  sets and strict radical inclusion witnesses over `Bool` in `Language.empty`.

## References

- Gilbert Baumslag, Alexei Myasnikov, and Vladimir Remeslennikov, *Algebraic Geometry over Groups
  I. Algebraic Sets and Ideal Theory*, J. Algebra **219** (1999), no. 1, 16–79,
  `doi:10.1006/jabr.1999.7881`.
- E. Yu. Daniyarova, A. G. Myasnikov, and V. N. Remeslennikov, *Algebraic geometry over algebraic
  structures. II. Foundations*, J. Math. Sci. **185** (2012), no. 3, 389–416,
  `doi:10.1007/s10958-012-0923-z`, `Zbl 1256.03037`.
- Wilfrid Hodges, *Model Theory*, Encyclopedia of Mathematics and its Applications, vol. 42,
  Cambridge University Press, 1993, `ISBN 978-0-521-30442-9`, `doi:10.1017/cbo9780511551574`.
- David Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics, vol. 217,
  Springer-Verlag, New York, 2002, `ISBN 0-387-98760-6`, `doi:10.1007/b98860`,
  `Zbl 1003.03034`.
-/

public section

universe u v u₁ v₁ u₂ v₂ w w' w₁ w₂ u' v'

open FirstOrder FirstOrder.Language

namespace PaperLib.FirstOrder.Language

/-! ### Solution Loci (`algebraicSet`) -/

section AlgebraicSet

variable (L : Language.{u, v}) (M : Type w) [L.Structure M]

/-- The algebraic set (solution locus) cut out in `α → M` by a set `S` of `L`-formulas in free
variables `α`, consisting of all valuations `v : α → M` realizing every formula in `S`. -/
def algebraicSet {α : Type u'} (S : Set (L.Formula α)) : Set (α → M) :=
  {v | ∀ φ ∈ S, φ.Realize v}

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.algebraicSet`. -/
theorem algebraicSet_def {α : Type u'} (S : Set (L.Formula α)) :
    algebraicSet L M S = {v | ∀ φ ∈ S, φ.Realize v} :=
  by rfl

variable {L M} {α : Type u'}

/-- Membership characterization for `PaperLib.FirstOrder.Language.algebraicSet`. -/
@[grind =]
theorem mem_algebraicSet_iff {S : Set (L.Formula α)} {v : α → M} :
    v ∈ algebraicSet L M S ↔ ∀ φ ∈ S, φ.Realize v :=
  Iff.rfl

/-- The empty system of formulas cuts out the entire space `α → M`. -/
@[simp]
theorem algebraicSet_empty :
    algebraicSet L M (∅ : Set (L.Formula α)) = Set.univ := by
  ext v
  simp [mem_algebraicSet_iff]

/-- A singleton formula system `{φ}` cuts out the realization locus `{v | φ.Realize v}`. -/
@[simp]
theorem algebraicSet_singleton (φ : L.Formula α) :
    algebraicSet L M ({φ} : Set (L.Formula α)) = {v | φ.Realize v} := by
  ext v
  simp [mem_algebraicSet_iff]

/-- Adjoining a formula `φ` intersects the algebraic set with `{v | φ.Realize v}`. -/
@[simp]
theorem algebraicSet_insert (φ : L.Formula α) (S : Set (L.Formula α)) :
    algebraicSet L M (insert φ S) = {v | φ.Realize v} ∩ algebraicSet L M S := by
  ext v
  simp [mem_algebraicSet_iff]

/-- Binary union of formula systems corresponds to intersection of solution loci. -/
@[simp]
theorem algebraicSet_union (S₁ S₂ : Set (L.Formula α)) :
    algebraicSet L M (S₁ ∪ S₂) = algebraicSet L M S₁ ∩ algebraicSet L M S₂ := by
  ext v
  simp [mem_algebraicSet_iff, or_imp, forall_and]

/-- Indexed union of formula systems corresponds to indexed intersection of solution loci. -/
theorem algebraicSet_iUnion {ι : Sort*} (S : ι → Set (L.Formula α)) :
    algebraicSet L M (⋃ i, S i) = ⋂ i, algebraicSet L M (S i) := by
  ext v
  simp only [mem_algebraicSet_iff, Set.mem_iUnion, Set.mem_iInter]
  exact ⟨fun h i φ hφ ↦ h φ ⟨i, hφ⟩, fun h φ ⟨i, hφ⟩ ↦ h i φ hφ⟩

/-- Union of a collection of formula systems corresponds to intersection of their solution loci. -/
theorem algebraicSet_sUnion (𝒮 : Set (Set (L.Formula α))) :
    algebraicSet L M (⋃₀ 𝒮) = ⋂ S ∈ 𝒮, algebraicSet L M S := by
  ext v
  simp only [mem_algebraicSet_iff, Set.mem_sUnion, Set.mem_iInter]
  exact ⟨fun h S hS φ hφ ↦ h φ ⟨S, hS, hφ⟩, fun h φ ⟨S, hS, hφ⟩ ↦ h S hS φ hφ⟩

/-- `PaperLib.FirstOrder.Language.algebraicSet` reverses set inclusion. -/
theorem algebraicSet_antitone : Antitone (algebraicSet L M (α := α)) :=
  fun _ _ h _ hv φ hφ ↦ hv φ (h hφ)

/-- Over a subsingleton valuation space `α → M`, every formula system `S` admits a subsingleton
subsystem `S₀ ⊆ S` cutting out the same solution locus. -/
theorem exists_subsingleton_algebraicSet_eq_of_subsingleton [Subsingleton (α → M)]
    (S : Set (L.Formula α)) :
    ∃ S₀ ⊆ S, S₀.Subsingleton ∧ algebraicSet L M S₀ = algebraicSet L M S := by
  by_cases hne : Nonempty (α → M)
  · obtain ⟨v₀⟩ := hne
    by_cases hv₀ : v₀ ∈ algebraicSet L M S
    · refine ⟨∅, Set.empty_subset _, Set.subsingleton_empty, ?_⟩
      ext v
      rw [Subsingleton.elim v v₀]
      simp [hv₀]
    · rw [mem_algebraicSet_iff] at hv₀
      push Not at hv₀
      obtain ⟨φ, hφS, hφ⟩ := hv₀
      refine ⟨{φ}, Set.singleton_subset_iff.mpr hφS, Set.subsingleton_singleton, ?_⟩
      ext v
      rw [Subsingleton.elim v v₀]
      refine ⟨fun hv ↦ False.elim (hφ (by simpa using hv)), fun hv ↦ False.elim (hφ (hv φ hφS))⟩
  · rw [not_nonempty_iff] at hne
    refine ⟨∅, Set.empty_subset _, Set.subsingleton_empty, ?_⟩
    ext v
    exact isEmptyElim v

/-- Over an empty variable type `[IsEmpty α]`, every formula system `S` admits a subsingleton
subsystem `S₀ ⊆ S` cutting out the same solution locus. -/
theorem exists_subsingleton_algebraicSet_eq_of_isEmpty [IsEmpty α] (S : Set (L.Formula α)) :
    ∃ S₀ ⊆ S, S₀.Subsingleton ∧ algebraicSet L M S₀ = algebraicSet L M S :=
  exists_subsingleton_algebraicSet_eq_of_subsingleton S

end AlgebraicSet

/-! ### Algebraic Set Predicate (`IsAlgebraicSet`) -/

section IsAlgebraicSet

variable (L : Language.{u, v}) (M : Type w) [L.Structure M]

/-- A subset `Y ⊆ (α → M)` is an algebraic set over `M` if it equals `algebraicSet L M S` for some
set `S` of atomic `L`-formulas in free variables `α`. -/
def IsAlgebraicSet {α : Type u'} (Y : Set (α → M)) : Prop :=
  ∃ S : Set (L.Formula α), (∀ φ ∈ S, φ.IsAtomic) ∧ algebraicSet L M S = Y

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.IsAlgebraicSet`. -/
theorem isAlgebraicSet_def {α : Type u'} (Y : Set (α → M)) :
    IsAlgebraicSet L M Y =
      (∃ S : Set (L.Formula α), (∀ φ ∈ S, φ.IsAtomic) ∧ algebraicSet L M S = Y) :=
  by rfl

variable {L M} {α : Type u'}

/-- Characterization of `PaperLib.FirstOrder.Language.IsAlgebraicSet` via an atomic defining
system. -/
theorem isAlgebraicSet_iff {Y : Set (α → M)} :
    IsAlgebraicSet L M Y ↔
      ∃ S : Set (L.Formula α), (∀ φ ∈ S, φ.IsAtomic) ∧ algebraicSet L M S = Y :=
  Iff.rfl

/-- Every set of atomic formulas defines an algebraic set. -/
theorem IsAlgebraicSet.of_isAtomic {S : Set (L.Formula α)} (hS : ∀ φ ∈ S, φ.IsAtomic) :
    IsAlgebraicSet L M (algebraicSet L M S) :=
  ⟨S, hS, rfl⟩

/-- The ambient valuation space `Set.univ` is an algebraic set, cut out by `∅`. -/
@[simp]
theorem isAlgebraicSet_univ : IsAlgebraicSet L M (Set.univ : Set (α → M)) :=
  ⟨∅, fun _ h ↦ False.elim h, algebraicSet_empty⟩

/-- Binary intersections of algebraic sets are algebraic sets. -/
theorem IsAlgebraicSet.inter {Y₁ Y₂ : Set (α → M)} (h₁ : IsAlgebraicSet L M Y₁)
    (h₂ : IsAlgebraicSet L M Y₂) : IsAlgebraicSet L M (Y₁ ∩ Y₂) := by
  obtain ⟨S₁, hS₁, rfl⟩ := h₁
  obtain ⟨S₂, hS₂, rfl⟩ := h₂
  refine ⟨S₁ ∪ S₂, ?_, algebraicSet_union S₁ S₂⟩
  rintro φ (hφ | hφ)
  · exact hS₁ φ hφ
  · exact hS₂ φ hφ

/-- Arbitrary indexed intersections of algebraic sets are algebraic sets. -/
theorem IsAlgebraicSet.iInter {ι : Sort*} {Y : ι → Set (α → M)}
    (h : ∀ i, IsAlgebraicSet L M (Y i)) : IsAlgebraicSet L M (⋂ i, Y i) := by
  choose S hS hSY using h
  refine ⟨⋃ i, S i, ?_, ?_⟩
  · rintro φ hφ
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hφ
    exact hS i φ hi
  · rw [algebraicSet_iUnion]
    exact Set.iInter_congr hSY

/-- Arbitrary set intersections of algebraic sets are algebraic sets. -/
theorem IsAlgebraicSet.sInter {𝒴 : Set (Set (α → M))}
    (h : ∀ Y ∈ 𝒴, IsAlgebraicSet L M Y) : IsAlgebraicSet L M (⋂₀ 𝒴) := by
  rw [Set.sInter_eq_biInter]
  exact IsAlgebraicSet.iInter fun Y ↦ IsAlgebraicSet.iInter fun hY ↦ h Y hY

end IsAlgebraicSet

/-! ### Vanishing Atomic Ideals (`vanishingAtomicSet`) and Galois Calculus -/

section VanishingAtomicSet

variable (L : Language.{u, v}) (M : Type w) [L.Structure M]

/-- The vanishing atomic ideal (vanishing atomic set) of `Y ⊆ (α → M)` in `M`, consisting of all
atomic `L`-formulas in free variables `α` realized at every valuation in `Y`. -/
def vanishingAtomicSet {α : Type u'} (Y : Set (α → M)) : Set (L.Formula α) :=
  {φ | φ.IsAtomic ∧ ∀ v ∈ Y, φ.Realize v}

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.vanishingAtomicSet`. -/
theorem vanishingAtomicSet_def {α : Type u'} (Y : Set (α → M)) :
    vanishingAtomicSet L M Y = {φ | φ.IsAtomic ∧ ∀ v ∈ Y, φ.Realize v} :=
  by rfl

variable {L M} {α : Type u'}

/-- Membership characterization for `PaperLib.FirstOrder.Language.vanishingAtomicSet`. -/
@[grind =]
theorem mem_vanishingAtomicSet_iff {Y : Set (α → M)} {φ : L.Formula α} :
    φ ∈ vanishingAtomicSet L M Y ↔ φ.IsAtomic ∧ ∀ v ∈ Y, φ.Realize v :=
  Iff.rfl

/-- Every member of `vanishingAtomicSet L M Y` is an atomic formula. -/
theorem isAtomic_of_mem_vanishingAtomicSet {Y : Set (α → M)} {φ : L.Formula α}
    (h : φ ∈ vanishingAtomicSet L M Y) : φ.IsAtomic :=
  h.1

/-- The vanishing atomic ideal of `∅` consists of all atomic formulas. -/
@[simp]
theorem vanishingAtomicSet_empty :
    vanishingAtomicSet L M (∅ : Set (α → M)) = {φ | φ.IsAtomic} := by
  ext φ
  simp [mem_vanishingAtomicSet_iff]

/-- The vanishing atomic ideal of `Y₁ ∪ Y₂` is the intersection of the vanishing atomic ideals. -/
theorem vanishingAtomicSet_union (Y₁ Y₂ : Set (α → M)) :
    vanishingAtomicSet L M (Y₁ ∪ Y₂) =
      vanishingAtomicSet L M Y₁ ∩ vanishingAtomicSet L M Y₂ := by
  ext φ
  simp only [mem_vanishingAtomicSet_iff, Set.mem_union, or_imp, forall_and, Set.mem_inter_iff]
  tauto

/-- `PaperLib.FirstOrder.Language.vanishingAtomicSet` reverses set inclusion. -/
theorem vanishingAtomicSet_antitone : Antitone (vanishingAtomicSet L M (α := α)) :=
  fun _ _ h _ hφ ↦ ⟨hφ.1, fun v hv ↦ hφ.2 v (h hv)⟩

/-- Every point set `Y` is contained in the algebraic set cut out by its vanishing atomic ideal. -/
theorem subset_algebraicSet_vanishingAtomicSet (Y : Set (α → M)) :
    Y ⊆ algebraicSet L M (vanishingAtomicSet L M Y) :=
  fun _ hv _ hφ ↦ hφ.2 _ hv

/-- Antitone adjunction between `algebraicSet` and `vanishingAtomicSet` on atomic systems `S`. -/
theorem subset_vanishingAtomicSet_iff {S : Set (L.Formula α)} (hS : ∀ φ ∈ S, φ.IsAtomic)
    {Y : Set (α → M)} :
    S ⊆ vanishingAtomicSet L M Y ↔ Y ⊆ algebraicSet L M S :=
  ⟨fun h _ hv _ hφ ↦ (h hφ).2 _ hv, fun h φ hφ ↦ ⟨hS φ hφ, fun _ hv ↦ h hv φ hφ⟩⟩

/-- Order-dual `GaloisConnection` between atomic formula sets and point sets in `α → M`. -/
theorem galoisConnection_algebraicSet_vanishingAtomicSet :
    GaloisConnection
      (fun A : Set {φ : L.Formula α // φ.IsAtomic} ↦
        OrderDual.toDual (algebraicSet L M (Subtype.val '' A)))
      (fun Y : (Set (α → M))ᵒᵈ ↦
        Subtype.val ⁻¹' vanishingAtomicSet L M (OrderDual.ofDual Y)) := by
  intro A Y
  change OrderDual.ofDual Y ⊆ algebraicSet L M (Subtype.val '' A) ↔
    A ⊆ Subtype.val ⁻¹' vanishingAtomicSet L M (OrderDual.ofDual Y)
  rw [← Set.image_subset_iff,
    subset_vanishingAtomicSet_iff (by rintro _ ⟨⟨_, hφ⟩, _, rfl⟩; exact hφ)]

/-- Triple-application identity `V(I(V(S))) = V(S)` for any atomic system `S`. -/
theorem algebraicSet_vanishingAtomicSet_of_isAtomic {S : Set (L.Formula α)}
    (hS : ∀ φ ∈ S, φ.IsAtomic) :
    algebraicSet L M (vanishingAtomicSet L M (algebraicSet L M S)) = algebraicSet L M S :=
  Set.Subset.antisymm
    (algebraicSet_antitone ((subset_vanishingAtomicSet_iff hS).mpr Set.Subset.rfl))
    (subset_algebraicSet_vanishingAtomicSet _)

/-- A subset `Y ⊆ (α → M)` is an algebraic set if and only if `V(I(Y)) = Y`. -/
theorem isAlgebraicSet_iff_algebraicSet_vanishingAtomicSet_eq {Y : Set (α → M)} :
    IsAlgebraicSet L M Y ↔ algebraicSet L M (vanishingAtomicSet L M Y) = Y := by
  refine ⟨?_, fun h ↦ ⟨vanishingAtomicSet L M Y, fun _ ↦ isAtomic_of_mem_vanishingAtomicSet, h⟩⟩
  rintro ⟨S, hS, rfl⟩
  exact algebraicSet_vanishingAtomicSet_of_isAtomic hS

/-- Triple-application identity `I(V(I(Y))) = I(Y)` for any point set `Y ⊆ (α → M)`. -/
theorem vanishingAtomicSet_algebraicSet_vanishingAtomicSet (Y : Set (α → M)) :
    vanishingAtomicSet L M (algebraicSet L M (vanishingAtomicSet L M Y)) =
      vanishingAtomicSet L M Y :=
  Set.Subset.antisymm
    (vanishingAtomicSet_antitone (subset_algebraicSet_vanishingAtomicSet Y))
    ((subset_vanishingAtomicSet_iff fun _ ↦ isAtomic_of_mem_vanishingAtomicSet).mpr
      Set.Subset.rfl)

end VanishingAtomicSet

/-! ### Equational Radicals (`equationalRadical`) and System Equivalence (`SystemsEquivalent`) -/

section RadicalAndEquivalence

variable (L : Language.{u, v}) (M : Type w) [L.Structure M]

/-- The equational radical `I_M(V_M(S))` of a formula system `S` over `M`, consisting of all atomic
`L`-formulas realized at every point of `algebraicSet L M S`. -/
def equationalRadical {α : Type u'} (S : Set (L.Formula α)) : Set (L.Formula α) :=
  vanishingAtomicSet L M (algebraicSet L M S)

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.equationalRadical`. -/
theorem equationalRadical_def {α : Type u'} (S : Set (L.Formula α)) :
    equationalRadical L M S = vanishingAtomicSet L M (algebraicSet L M S) :=
  by rfl

/-- Two formula systems `S₁` and `S₂` in free variables `α` are semantically equivalent over `M` if
they cut out the same solution locus in `α → M`. -/
def SystemsEquivalent {α : Type u'} (S₁ S₂ : Set (L.Formula α)) : Prop :=
  algebraicSet L M S₁ = algebraicSet L M S₂

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.SystemsEquivalent`. -/
theorem systemsEquivalent_def {α : Type u'} (S₁ S₂ : Set (L.Formula α)) :
    SystemsEquivalent L M S₁ S₂ = (algebraicSet L M S₁ = algebraicSet L M S₂) :=
  by rfl

variable {L M} {α : Type u'}

/-- Membership characterization for `PaperLib.FirstOrder.Language.equationalRadical`. -/
@[grind =]
theorem mem_equationalRadical_iff {S : Set (L.Formula α)} {φ : L.Formula α} :
    φ ∈ equationalRadical L M S ↔ φ.IsAtomic ∧ ∀ v ∈ algebraicSet L M S, φ.Realize v :=
  Iff.rfl

/-- Every formula in `equationalRadical L M S` is atomic. -/
theorem isAtomic_of_mem_equationalRadical {S : Set (L.Formula α)} {φ : L.Formula α}
    (h : φ ∈ equationalRadical L M S) : φ.IsAtomic :=
  h.1

/-- Every atomic system `S` is contained in its equational radical over `M`. -/
theorem subset_equationalRadical_of_isAtomic {S : Set (L.Formula α)}
    (hS : ∀ φ ∈ S, φ.IsAtomic) : S ⊆ equationalRadical L M S :=
  (subset_vanishingAtomicSet_iff hS).mpr Set.Subset.rfl

/-- `PaperLib.FirstOrder.Language.equationalRadical` is monotone with respect to inclusion of
formula systems. -/
theorem equationalRadical_monotone : Monotone (equationalRadical L M (α := α)) :=
  fun _ _ h ↦ vanishingAtomicSet_antitone (algebraicSet_antitone h)

/-- An atomic system and its equational radical cut out the same algebraic set in `α → M`. -/
theorem algebraicSet_equationalRadical_of_isAtomic {S : Set (L.Formula α)}
    (hS : ∀ φ ∈ S, φ.IsAtomic) :
    algebraicSet L M (equationalRadical L M S) = algebraicSet L M S :=
  algebraicSet_vanishingAtomicSet_of_isAtomic hS

/-- Idempotence of the equational radical operator `Rad_M(Rad_M(S)) = Rad_M(S)`. -/
@[simp]
theorem equationalRadical_idem (S : Set (L.Formula α)) :
    equationalRadical L M (equationalRadical L M S) = equationalRadical L M S :=
  vanishingAtomicSet_algebraicSet_vanishingAtomicSet (algebraicSet L M S)

/-- Characterization of `PaperLib.FirstOrder.Language.SystemsEquivalent` via equality of solution
loci. -/
@[simp, grind =]
theorem systemsEquivalent_iff {S₁ S₂ : Set (L.Formula α)} :
    SystemsEquivalent L M S₁ S₂ ↔ algebraicSet L M S₁ = algebraicSet L M S₂ :=
  Iff.rfl

/-- Reflexivity of `PaperLib.FirstOrder.Language.SystemsEquivalent`. -/
@[refl]
theorem SystemsEquivalent.refl (S : Set (L.Formula α)) : SystemsEquivalent L M S S :=
  by rfl

/-- Symmetry of `PaperLib.FirstOrder.Language.SystemsEquivalent`. -/
@[symm]
theorem SystemsEquivalent.symm {S₁ S₂ : Set (L.Formula α)}
    (h : SystemsEquivalent L M S₁ S₂) : SystemsEquivalent L M S₂ S₁ :=
  Eq.symm h

/-- Transitivity of `PaperLib.FirstOrder.Language.SystemsEquivalent`. -/
@[trans]
theorem SystemsEquivalent.trans {S₁ S₂ S₃ : Set (L.Formula α)}
    (h₁₂ : SystemsEquivalent L M S₁ S₂) (h₂₃ : SystemsEquivalent L M S₂ S₃) :
    SystemsEquivalent L M S₁ S₃ :=
  Eq.trans h₁₂ h₂₃

/-- Two atomic formula systems are equivalent over `M` iff their equational radicals coincide. -/
theorem systemsEquivalent_iff_equationalRadical_eq {S₁ S₂ : Set (L.Formula α)}
    (h₁ : ∀ φ ∈ S₁, φ.IsAtomic) (h₂ : ∀ φ ∈ S₂, φ.IsAtomic) :
    SystemsEquivalent L M S₁ S₂ ↔ equationalRadical L M S₁ = equationalRadical L M S₂ := by
  refine ⟨fun h ↦ by rw [equationalRadical_def, equationalRadical_def, h], fun h ↦ ?_⟩
  rw [systemsEquivalent_iff, ← algebraicSet_equationalRadical_of_isAtomic h₁,
    ← algebraicSet_equationalRadical_of_isAtomic h₂, h]

end RadicalAndEquivalence

/-! ### Functorial Transport and Finite-Subsystem Pullback -/

section Transport

/-- Relabelling free variables of an atomic formula along `g : α → β` yields an atomic formula. -/
theorem Formula.isAtomic_relabel {L : Language.{u, v}} {α : Type u'} {β : Type v'}
    {φ : L.Formula α} (hφ : φ.IsAtomic) (g : α → β) :
    (Formula.relabel g φ).IsAtomic :=
  BoundedFormula.IsAtomic.relabel hφ (Sum.inl ∘ g)

/-- Variable relabelling along `g : α → β` preserves and reflects atomic formulas. -/
@[simp]
theorem Formula.isAtomic_relabel_iff {L : Language.{u, v}} {α : Type u'} {β : Type v'}
    (g : α → β) (φ : L.Formula α) :
    (Formula.relabel g φ).IsAtomic ↔ φ.IsAtomic := by
  refine ⟨fun h ↦ ?_, fun h ↦ Formula.isAtomic_relabel h g⟩
  cases φ with
  | falsum => cases h
  | equal t₁ t₂ => exact BoundedFormula.IsAtomic.equal t₁ t₂
  | rel R ts => exact BoundedFormula.IsAtomic.rel R ts
  | imp φ₁ φ₂ => cases h
  | all ψ => exact False.elim (BoundedFormula.not_all_isAtomic _ h)

/-- Relabelling variables of `S` along `g : α → β` pulls the algebraic set back along `(· ∘ g)`. -/
theorem algebraicSet_image_relabel {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type u'} {β : Type v'} (g : α → β) (S : Set (L.Formula α)) :
    algebraicSet L M (Formula.relabel g '' S) = (· ∘ g) ⁻¹' algebraicSet L M S := by
  ext w
  simp [mem_algebraicSet_iff, Formula.realize_relabel]

/-- Translating an atomic formula along a language homomorphism `ϕ : L →ᴸ L'` preserves
atomicity. -/
theorem LHom.isAtomic_onFormula {L : Language.{u₁, v₁}} {L' : Language.{u₂, v₂}} {α : Type u'}
    {φ : L.Formula α} (hφ : φ.IsAtomic) (ϕ : L →ᴸ L') :
    (ϕ.onFormula φ).IsAtomic :=
  hφ.onBoundedFormula ϕ

/-- Translating a formula system `S` along `ϕ : L →ᴸ L'` leaves its solution locus unchanged in any
`ϕ`-expansion on `M`. -/
theorem algebraicSet_image_onFormula {L : Language.{u₁, v₁}} {L' : Language.{u₂, v₂}}
    {M : Type w} [Language.Structure L M] [Language.Structure L' M] (ϕ : L →ᴸ L')
    [ϕ.IsExpansionOn M] {α : Type u'} (S : Set (L.Formula α)) :
    algebraicSet L' M (ϕ.onFormula '' S) = algebraicSet L M S := by
  ext v
  simp [mem_algebraicSet_iff, ϕ.realize_onFormula]

/-- Atomic `L`-formulas are both preserved and reflected along `L`-embeddings. -/
theorem Formula.IsAtomic.realize_embedding {L : Language.{u, v}} {N : Type w} {M : Type w'}
    [L.Structure N] [L.Structure M] {α : Type u'} {φ : L.Formula α} (hφ : φ.IsAtomic)
    (f : N ↪[L] M) {v : α → N} :
    φ.Realize (f ∘ v) ↔ φ.Realize v := by
  have h := hφ.isQF.realize_embedding f (v := v) (xs := default)
  rwa [Subsingleton.elim (f ∘ (default : Fin 0 → N)) default] at h

/-- Along an `L`-embedding `f : N ↪[L] M`, the algebraic set of an atomic system `S` in `N` is the
preimage under `(f ∘ ·)` of its algebraic set in `M`. -/
theorem Embedding.algebraicSet_eq_preimage {L : Language.{u, v}} {N : Type w} {M : Type w'}
    [L.Structure N] [L.Structure M] (f : N ↪[L] M) {α : Type u'} {S : Set (L.Formula α)}
    (hS : ∀ φ ∈ S, φ.IsAtomic) :
    algebraicSet L N S = (f ∘ ·) ⁻¹' algebraicSet L M S := by
  ext v
  simp only [mem_algebraicSet_iff, Set.mem_preimage]
  exact forall₂_congr fun φ hφ ↦ (Formula.IsAtomic.realize_embedding (hS φ hφ) f).symm

/-- General finite-subsystem pullback: if formula translation `f` and valuation map `g` satisfy
`((f φ).Realize (g v) ↔ φ.Realize v)` for all `φ ∈ S`, then any finite equivalent subsystem of
`f '' S` over `M₂` pulls back to a finite equivalent subsystem of `S` over `M₁`. -/
theorem exists_finite_algebraicSet_eq_of_map
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {M₁ : Type w₁} {M₂ : Type w₂} [L₁.Structure M₁] [L₂.Structure M₂]
    {α₁ : Type u'} {α₂ : Type v'} {S : Set (L₁.Formula α₁)}
    (f : L₁.Formula α₁ → L₂.Formula α₂) (g : (α₁ → M₁) → (α₂ → M₂))
    (hfg : ∀ (v : α₁ → M₁) ⦃φ : L₁.Formula α₁⦄, φ ∈ S → ((f φ).Realize (g v) ↔ φ.Realize v))
    (hT : ∃ T₀ ⊆ f '' S, T₀.Finite ∧ algebraicSet L₂ M₂ T₀ = algebraicSet L₂ M₂ (f '' S)) :
    ∃ S₀ ⊆ S, S₀.Finite ∧ algebraicSet L₁ M₁ S₀ = algebraicSet L₁ M₁ S := by
  obtain ⟨T₀, hT₀_sub, hT₀_fin, hT₀_eq⟩ := hT
  have hchoose : ∀ ψ : T₀, ∃ φ ∈ S, f φ = ψ.1 := fun ψ ↦ hT₀_sub ψ.2
  choose p hpS hpf using hchoose
  let _ : Finite T₀ := hT₀_fin.to_subtype
  have hrange_fin : (Set.range p).Finite := by
    rw [← Set.image_univ]
    exact Set.finite_univ.image p
  refine ⟨Set.range p, ?_, hrange_fin, ?_⟩
  · rintro _ ⟨ψ, rfl⟩
    exact hpS ψ
  · refine Set.Subset.antisymm (fun v hv φ hφ ↦ ?_)
      (algebraicSet_antitone (by rintro _ ⟨ψ, rfl⟩; exact hpS ψ))
    have hgv : g v ∈ algebraicSet L₂ M₂ T₀ := by
      intro ψ hψ
      have hψ' : f (p ⟨ψ, hψ⟩) = ψ := hpf ⟨ψ, hψ⟩
      rw [← hψ', hfg v (hpS ⟨ψ, hψ⟩)]
      exact hv (p ⟨ψ, hψ⟩) ⟨⟨ψ, hψ⟩, rfl⟩
    rw [hT₀_eq] at hgv
    exact (hfg v hφ).mp (hgv (f φ) ⟨φ, hφ, rfl⟩)

end Transport

/-! ### Concrete Nontrivial Witnesses under Standard Lean Axioms -/

section Witnesses

attribute [local instance] Language.emptyStructure

/-- The binary diagonal equation `x₀ = x₁` over the empty language `Language.empty`. -/
def emptyDiagFormula : Language.empty.Formula (Fin 2) :=
  (Term.var (Sum.inl 0)).bdEqual (Term.var (Sum.inl 1))

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.emptyDiagFormula`. -/
theorem emptyDiagFormula_def :
    emptyDiagFormula =
      ((Term.var (Sum.inl (0 : Fin 2)) : Language.empty.Term (Fin 2 ⊕ Fin 0)).bdEqual
        (Term.var (Sum.inl 1))) :=
  by rfl

/-- `PaperLib.FirstOrder.Language.emptyDiagFormula` is an atomic formula. -/
theorem isAtomic_emptyDiagFormula : emptyDiagFormula.IsAtomic :=
  BoundedFormula.IsAtomic.equal _ _

/-- Realization equivalence for `PaperLib.FirstOrder.Language.emptyDiagFormula`. -/
@[simp, grind =]
theorem realize_emptyDiagFormula {M : Type w} [Language.empty.Structure M] (v : Fin 2 → M) :
    emptyDiagFormula.Realize v ↔ v 0 = v 1 := by
  simp [emptyDiagFormula, Formula.Realize]

/-- Over `Bool`, the diagonal algebraic set cut out by `{emptyDiagFormula}` is nonempty. -/
theorem nonempty_algebraicSet_emptyDiagFormula_bool :
    (algebraicSet Language.empty Bool {emptyDiagFormula}).Nonempty :=
  ⟨fun _ ↦ false, by simp⟩

/-- Over `Bool`, the diagonal algebraic set cut out by `{emptyDiagFormula}` is a proper subset of
`Fin 2 → Bool`. -/
theorem algebraicSet_emptyDiagFormula_bool_ne_univ :
    algebraicSet Language.empty Bool {emptyDiagFormula} ≠ Set.univ := by
  intro h
  have hmem : (![false, true] : Fin 2 → Bool) ∈
      algebraicSet Language.empty Bool {emptyDiagFormula} := by
    rw [h]
    trivial
  simp at hmem

/-- The coordinate-equality atomic formula `x_i = x_j` in free variables `α` over the empty
language `Language.empty`. -/
def emptyVarEqual {α : Type u'} (i j : α) : Language.empty.Formula α :=
  (Term.var (Sum.inl i)).bdEqual (Term.var (Sum.inl j))

/-- Definitional unfolding of `PaperLib.FirstOrder.Language.emptyVarEqual`. -/
theorem emptyVarEqual_def {α : Type u'} (i j : α) :
    emptyVarEqual i j =
      ((Term.var (Sum.inl i) : Language.empty.Term (α ⊕ Fin 0)).bdEqual
        (Term.var (Sum.inl j))) :=
  by rfl

/-- `PaperLib.FirstOrder.Language.emptyVarEqual i j` is an atomic formula. -/
@[simp]
theorem isAtomic_emptyVarEqual {α : Type u'} (i j : α) :
    (emptyVarEqual i j).IsAtomic :=
  BoundedFormula.IsAtomic.equal _ _

/-- Realization equivalence for `PaperLib.FirstOrder.Language.emptyVarEqual`. -/
@[simp, grind =]
theorem realize_emptyVarEqual {M : Type w} [Language.empty.Structure M] {α : Type u'}
    (i j : α) (v : α → M) :
    (emptyVarEqual i j).Realize v ↔ v i = v j := by
  simp [emptyVarEqual, Formula.Realize]

/-- Concrete witness under standard Lean axioms of strict radical inclusion: in `Fin 3 → Bool` over
`Language.empty`, the atomic system `S = {emptyVarEqual 0 1, emptyVarEqual 1 2}` satisfies
`emptyVarEqual 0 2 ∈ equationalRadical Language.empty Bool S \ S` and
`S ⊂ equationalRadical Language.empty Bool S`. -/
theorem emptyVarEqual_mem_equationalRadical_diff_bool :
    let S : Set (Language.empty.Formula (Fin 3)) := {emptyVarEqual 0 1, emptyVarEqual 1 2}
    (∀ φ ∈ S, φ.IsAtomic) ∧
      emptyVarEqual (0 : Fin 3) 2 ∈ equationalRadical Language.empty Bool S \ S ∧
      S ⊂ equationalRadical Language.empty Bool S := by
  intro S
  have hatom : ∀ φ ∈ S, φ.IsAtomic := by
    rintro φ (rfl | rfl) <;> exact isAtomic_emptyVarEqual _ _
  have hmem_rad : emptyVarEqual (0 : Fin 3) 2 ∈ equationalRadical Language.empty Bool S := by
    refine ⟨isAtomic_emptyVarEqual _ _, fun v hv ↦ ?_⟩
    have h₀₁ : v 0 = v 1 := (realize_emptyVarEqual 0 1 v).mp (hv _ (Or.inl rfl))
    have h₁₂ : v 1 = v 2 := (realize_emptyVarEqual 1 2 v).mp (hv _ (Or.inr rfl))
    exact (realize_emptyVarEqual 0 2 v).mpr (h₀₁.trans h₁₂)
  have hnot_mem : emptyVarEqual (0 : Fin 3) 2 ∉ S := by
    rintro (h₀₁ | h₁₂)
    · have heval := congrArg (Formula.Realize · (![true, true, false] : Fin 3 → Bool)) h₀₁
      simp at heval
    · have heval := congrArg (Formula.Realize · (![false, true, true] : Fin 3 → Bool)) h₁₂
      simp at heval
  exact ⟨hatom, ⟨hmem_rad, hnot_mem⟩,
    (subset_equationalRadical_of_isAtomic hatom).ssubset_of_ne
      (fun heq ↦ hnot_mem (heq ▸ hmem_rad))⟩

/-- Witness under standard Lean axioms of strict radical inclusion: in `Fin 3 → Bool` over
`Language.empty`, the atomic system `S = {x₀ = x₁, x₁ = x₂}` satisfies
`S ⊂ equationalRadical Language.empty Bool S` because transitivity forces
`x₀ = x₂ ∈ equationalRadical Language.empty Bool S \ S`. -/
theorem exists_strictSubset_equationalRadical_bool :
    ∃ S : Set (Language.empty.Formula (Fin 3)),
      (∀ φ ∈ S, φ.IsAtomic) ∧ S ⊂ equationalRadical Language.empty Bool S := by
  obtain ⟨hatom, _, hssub⟩ := emptyVarEqual_mem_equationalRadical_diff_bool
  exact ⟨_, hatom, hssub⟩

end Witnesses

end PaperLib.FirstOrder.Language
