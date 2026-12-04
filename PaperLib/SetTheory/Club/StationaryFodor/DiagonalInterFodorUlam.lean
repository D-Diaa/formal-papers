/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Cardinal.ClubFilter
public import PaperLib.SetTheory.Cardinal.NormalIdeal
public import PaperLib.SetTheory.Cardinal.UlamMatrix
public import Mathlib.SetTheory.Cardinal.Cofinality.Club

import Mathlib.Algebra.Ring.Parity
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Club Sets, Diagonal Intersection, Fodor's Pressing-Down Lemma, and Ulam's Stationary Decomposition

This module develops the theory of closed unbounded (club) and stationary subsets on linearly
ordered sets and regular cardinal orders under standard Lean axioms, building on
`Mathlib.SetTheory.Cardinal.Cofinality.Club`, `PaperLib.SetTheory.Cardinal.ClubFilter`,
`PaperLib.SetTheory.Cardinal.NormalIdeal`, and `PaperLib.SetTheory.Cardinal.UlamMatrix`.

## Main definitions

- `LogicSetTheory.ClubRealizability.IsClubSet`,
  `LogicSetTheory.ClubRealizability.IsStationarySet`: canonical abbreviations for `IsClub` and
  `IsStationary`.
- `LogicSetTheory.ClubRealizability.diagonalInter`,
  `LogicSetTheory.ClubRealizability.diagonalUnion`: diagonal intersection and diagonal union on
  strict orders.
- `LogicSetTheory.ClubRealizability.IsNonStationarySet`,
  `LogicSetTheory.ClubRealizability.clubFilter`,
  `LogicSetTheory.ClubRealizability.nonStationaryIdeal`: non-stationary predicate, club filter, and
  dual non-stationary ideal.
- `LogicSetTheory.ClubRealizability.closurePoints`,
  `LogicSetTheory.ClubRealizability.closurePointsFamily`: closure points of functions and small
  families.
- `LogicSetTheory.ClubRealizability.ulamSuccPredecessorInj`,
  `LogicSetTheory.ClubRealizability.ulamMatrixSucc`: general `μ × μ⁺` Ulam matrix on
  `(Order.succ μ).ord.ToType`.

## Main results

- `LogicSetTheory.ClubRealizability.compl_diagonalInter`,
  `LogicSetTheory.ClubRealizability.compl_diagonalUnion`: De Morgan complement dualities for
  diagonal operations.
- `LogicSetTheory.ClubRealizability.club_closed_smallInter_diagonalInter`,
  `LogicSetTheory.ClubRealizability.isNonStationarySet_diagonalUnion`: closure of clubs and the
  non-stationary ideal under small and diagonal operations.
- `LogicSetTheory.ClubRealizability.isClubSet_closurePoints`,
  `LogicSetTheory.ClubRealizability.isClubSet_isLimitElement`: clubness of closure points and limit
  elements in uncountable regular cardinal orders.
- `LogicSetTheory.ClubRealizability.fodor_pressingDown_constant_stationary`: Fodor's pressing-down
  lemma, diagonal-union equivalence, small-range pigeonhole variant, and pressing-down on clubs.
- `LogicSetTheory.ClubRealizability.ulam_aleph_one_stationary_decomposition`,
  `LogicSetTheory.ClubRealizability.ulam_aleph_one_stationary_partition`,
  `LogicSetTheory.ClubRealizability.ulam_succ_stationary_partition`: Ulam's stationary
  decomposition and full partition of `(ℵ₁ : Cardinal.{u}).ord.ToType` and
  `(Order.succ μ).ord.ToType` for every infinite cardinal `μ`, with non-vacuity witnesses on `ω₁`
  and sharpness counterexamples on `ℕ`.

## References

- T. Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003,
  doi:10.1007/3-540-44761-x, ISBN 978-3-540-44085-7.
- K. Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland, Amsterdam, 1980,
  ISBN 978-0-444-85401-8.
- A. Kanamori, *The Higher Infinite*, Springer-Verlag, Berlin, 1997,
  doi:10.1007/978-3-662-13167-1.
- G. Fodor, *Eine Bemerkung zur Theorie der regressiven Funktionen*, Acta Sci. Math. (Szeged) 17
  (1956), 139–142.
- S. Ulam, *Zur Masstheorie in der allgemeinen Mengenlehre*, Fund. Math. 16 (1930), 140–150,
  doi:10.4064/fm-16-1-140-150.
-/

public section

open Cardinal Ordinal

universe u v

namespace LogicSetTheory.ClubRealizability

/-! ### Section 1: Club Sets, Stationary Sets, Diagonal Operations, and Non-Stationary Ideal -/

section ClubAndStationary

variable {α : Type*} [LinearOrder α]

/-- A subset `C` of a linearly ordered type `α` is a *club* (closed unbounded) set if `C` is
closed under directed suprema (`DirSupClosed C`) and cofinal in `α` (`IsCofinal C`). -/
public abbrev IsClubSet (C : Set α) : Prop := IsClub C

/-- Unfolding equation for `IsClubSet`. -/
theorem isClubSet_def (C : Set α) : IsClubSet C = IsClub C := rfl

/-- Characterization of `IsClubSet` in terms of directed supremum closure and cofinality. -/
@[simp, grind =]
theorem isClubSet_iff {C : Set α} : IsClubSet C ↔ DirSupClosed C ∧ IsCofinal C :=
  isClub_iff (s := C)

/-- `Set.univ` is a club subset of any linearly ordered type `α`. -/
theorem isClubSet_univ : IsClubSet (Set.univ : Set α) := IsClub.univ

/-- On a nonempty linearly ordered type `α`, every club subset is nonempty. -/
theorem IsClubSet.nonempty [Nonempty α] {C : Set α} (hC : IsClubSet C) : C.Nonempty :=
  IsClub.nonempty hC

/-- The binary union of two club subsets is a club subset. -/
theorem IsClubSet.union {C D : Set α} (hC : IsClubSet C) (hD : IsClubSet D) :
    IsClubSet (C ∪ D) :=
  IsClub.union hC hD

/-- On a well-founded linearly ordered type `α` with `Order.cof α ≠ ℵ₀`, the binary intersection
of two club subsets is a club subset. -/
theorem IsClubSet.inter [WellFoundedLT α] (hα : Order.cof α ≠ ℵ₀) {C D : Set α}
    (hC : IsClubSet C) (hD : IsClubSet D) : IsClubSet (C ∩ D) :=
  IsClub.inter hα hC hD

/-- Every closed terminal ray `Set.Ici a = {x | a ≤ x}` is a club subset of `α`. -/
theorem isClubSet_Ici (a : α) : IsClubSet (Set.Ici a) :=
  ⟨IsUpperSet.dirSupClosed (IsUpperSet.Ici a),
    fun x ↦ ⟨max a x, le_max_left a x, le_max_right a x⟩⟩

/-- When `α` has no maximum element, every open terminal ray `Set.Ioi a = {x | a < x}` is a club
subset of `α`. -/
theorem isClubSet_Ioi [NoMaxOrder α] (a : α) : IsClubSet (Set.Ioi a) := by
  refine ⟨IsUpperSet.dirSupClosed (IsUpperSet.Ioi a), fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ := exists_gt (max a x)
  exact ⟨y, (le_max_left a x).trans_lt hy, (le_max_right a x).trans hy.le⟩

/-- A subset `S` of a linearly ordered type `α` is *stationary* in `α` if `S` intersects every
club subset `C ⊆ α`. -/
public abbrev IsStationarySet (S : Set α) : Prop := IsStationary S

/-- Unfolding equation for `IsStationarySet`. -/
theorem isStationarySet_def (S : Set α) : IsStationarySet S = IsStationary S := rfl

/-- Characterization of `IsStationarySet` in terms of intersecting all club subsets. -/
theorem isStationarySet_iff {S : Set α} :
    IsStationarySet S ↔ ∀ C, IsClubSet C → (S ∩ C).Nonempty :=
  ⟨fun hS _ hC ↦ hS hC, fun h _ hC ↦ h _ hC⟩

/-- A subset `S ⊆ α` fails to be stationary if and only if it is disjoint from some club `C`. -/
theorem not_isStationarySet_iff {S : Set α} :
    ¬ IsStationarySet S ↔ ∃ C, IsClubSet C ∧ Disjoint S C :=
  not_isStationary_iff

/-- Upward monotonicity of `IsStationarySet`. -/
theorem IsStationarySet.mono {S T : Set α} (hS : IsStationarySet S) (hST : S ⊆ T) :
    IsStationarySet T :=
  IsStationary.mono hS hST

/-- Every stationary subset of `α` is nonempty. -/
theorem IsStationarySet.nonempty {S : Set α} (hS : IsStationarySet S) : S.Nonempty :=
  IsStationary.nonempty hS

/-- On a nonempty well-founded linearly ordered type `α` with `Order.cof α ≠ ℵ₀`, every club
subset is stationary. -/
theorem IsClubSet.isStationarySet [WellFoundedLT α] [Nonempty α] (hα : Order.cof α ≠ ℵ₀)
    {C : Set α} (hC : IsClubSet C) : IsStationarySet C :=
  IsClub.isStationary hα hC

/-- A subset `S ⊆ α` is stationary if and only if `S ∩ C` is stationary for every club `C`. -/
theorem isStationarySet_iff_inter_club_stationary [WellFoundedLT α] (hα : Order.cof α ≠ ℵ₀)
    {S : Set α} : IsStationarySet S ↔ ∀ C, IsClubSet C → IsStationarySet (S ∩ C) := by
  refine ⟨fun hS C hC D hD ↦ ?_, fun h ↦ ?_⟩
  · rw [Set.inter_assoc]
    exact hS (hC.inter hα hD)
  · simpa using h Set.univ isClubSet_univ

/-- On a nonempty well-founded linearly ordered type `α` with `Order.cof α ≠ ℵ₀`, `S ⊆ α` is
stationary if and only if `S ∩ C` is cofinal in `α` for every club `C`. -/
theorem isStationarySet_iff_inter_club_cofinal [WellFoundedLT α] [Nonempty α]
    (hα : Order.cof α ≠ ℵ₀) {S : Set α} :
    IsStationarySet S ↔ ∀ C, IsClubSet C → IsCofinal (S ∩ C) := by
  refine ⟨fun hS C hC x ↦ ?_, fun h C hC ↦ ?_⟩
  · obtain ⟨y, hyS, hyC, hxy⟩ := hS (hC.inter hα (isClubSet_Ici x))
    exact ⟨y, ⟨hyS, hyC⟩, hxy⟩
  · obtain ⟨y, hySC, _⟩ := h C hC (Classical.arbitrary α)
    exact ⟨y, hySC⟩

end ClubAndStationary

section DiagonalOperations

variable {α : Type*} [LT α]

/-- Diagonal intersection $\triangle_{b < a} f(b) = \{a \in \alpha \mid \forall b < a,\;
a \in f(b)\}$ on a type `α` equipped with `<`. -/
public abbrev diagonalInter (f : α → Set α) : Set α := Set.diagInter f

/-- Unfolding equation for `diagonalInter`. -/
theorem diagonalInter_def (f : α → Set α) :
    diagonalInter f = {a : α | ∀ b < a, a ∈ f b} := rfl

/-- Membership characterization of `diagonalInter`. -/
@[grind =]
theorem mem_diagonalInter_iff {f : α → Set α} {a : α} :
    a ∈ diagonalInter f ↔ ∀ b < a, a ∈ f b := Iff.rfl

/-- Pointwise monotonicity of `diagonalInter`. -/
@[gcongr]
theorem diagonalInter_mono {f g : α → Set α} (h : ∀ b, f b ⊆ g b) :
    diagonalInter f ⊆ diagonalInter g := Set.diagInter_mono h

/-- The diagonal intersection of the constant `Set.univ` family is `Set.univ`. -/
@[grind =]
theorem diagonalInter_univ :
    diagonalInter (fun _ : α ↦ (Set.univ : Set α)) = Set.univ := Set.diagInter_univ

/-- The full indexed intersection `⋂ b, f b` is contained in `diagonalInter f`. -/
theorem iInter_subset_diagonalInter (f : α → Set α) : (⋂ b, f b) ⊆ diagonalInter f :=
  Set.iInter_subset_diagInter f

/-- Diagonal intersection commutes with pointwise binary intersections. -/
theorem diagonalInter_inter (f g : α → Set α) :
    diagonalInter (fun b ↦ f b ∩ g b) = diagonalInter f ∩ diagonalInter g :=
  Set.diagInter_inter f g

/-- Diagonal union $\nabla_{b < a} f(b) = \{a \in \alpha \mid \exists b < a,\;
a \in f(b)\}$ on a type `α` equipped with `<`. -/
public abbrev diagonalUnion (f : α → Set α) : Set α := Set.diagUnion f

/-- Unfolding equation for `diagonalUnion`. -/
theorem diagonalUnion_def (f : α → Set α) :
    diagonalUnion f = {a : α | ∃ b < a, a ∈ f b} := Set.diagUnion_def f

/-- Membership characterization of `diagonalUnion`. -/
@[grind =]
theorem mem_diagonalUnion_iff {f : α → Set α} {a : α} :
    a ∈ diagonalUnion f ↔ ∃ b < a, a ∈ f b := Set.mem_diagUnion_iff

/-- Pointwise monotonicity of `diagonalUnion`. -/
@[gcongr]
theorem diagonalUnion_mono {f g : α → Set α} (h : ∀ b, f b ⊆ g b) :
    diagonalUnion f ⊆ diagonalUnion g := Set.diagUnion_mono h

/-- The diagonal union of the constant `∅` family is `∅`. -/
@[grind =]
theorem diagonalUnion_empty :
    diagonalUnion (fun _ : α ↦ (∅ : Set α)) = ∅ := Set.diagUnion_empty

/-- The diagonal union `diagonalUnion f` is contained in the full union `⋃ b, f b`. -/
theorem diagonalUnion_subset_iUnion (f : α → Set α) : diagonalUnion f ⊆ ⋃ b, f b :=
  Set.diagUnion_subset_iUnion f

/-- Diagonal union commutes with pointwise binary unions. -/
theorem diagonalUnion_union (f g : α → Set α) :
    diagonalUnion (fun b ↦ f b ∪ g b) = diagonalUnion f ∪ diagonalUnion g :=
  Set.diagUnion_union f g

/-- De Morgan duality: the complement of a diagonal intersection is the diagonal union of the
pointwise complements. -/
theorem compl_diagonalInter (f : α → Set α) :
    (diagonalInter f)ᶜ = diagonalUnion (fun b ↦ (f b)ᶜ) := Set.compl_diagInter f

/-- De Morgan duality: the complement of a diagonal union is the diagonal intersection of the
pointwise complements. -/
theorem compl_diagonalUnion (f : α → Set α) :
    (diagonalUnion f)ᶜ = diagonalInter (fun b ↦ (f b)ᶜ) := Set.compl_diagUnion f

/-- Expressing `diagonalInter` as the complement of `diagonalUnion` of complements. -/
theorem diagonalInter_eq_compl_diagonalUnion (f : α → Set α) :
    diagonalInter f = (diagonalUnion (fun b ↦ (f b)ᶜ))ᶜ := by
  rw [← compl_diagonalInter, compl_compl]

/-- Expressing `diagonalUnion` as the complement of `diagonalInter` of complements. -/
theorem diagonalUnion_eq_compl_diagonalInter (f : α → Set α) :
    diagonalUnion f = (diagonalInter (fun b ↦ (f b)ᶜ))ᶜ := by
  rw [← compl_diagonalUnion, compl_compl]

end DiagonalOperations

section NonStationaryIdealAndClosure

/-- Predicate expressing that `S ⊆ α` is non-stationary (`¬ IsStationarySet S`). -/
@[expose]
def IsNonStationarySet {α : Type*} [LinearOrder α] (S : Set α) : Prop :=
  ¬ IsStationarySet S

/-- Unfolding equation for `IsNonStationarySet`. -/
theorem isNonStationarySet_def {α : Type*} [LinearOrder α] (S : Set α) :
    IsNonStationarySet S = ¬ IsStationarySet S := rfl

/-- Characterization of `IsNonStationarySet` via disjointness from a club subset. -/
@[simp, grind =]
theorem isNonStationarySet_iff {α : Type*} [LinearOrder α] {S : Set α} :
    IsNonStationarySet S ↔ ∃ C, IsClubSet C ∧ Disjoint S C :=
  not_isStationary_iff

/-- Downward monotonicity of `IsNonStationarySet`. -/
theorem IsNonStationarySet.mono {α : Type*} [LinearOrder α] {S T : Set α}
    (hT : IsNonStationarySet T) (hST : S ⊆ T) : IsNonStationarySet S :=
  fun hS ↦ hT (hS.mono hST)

/-- The empty set is always non-stationary. -/
theorem isNonStationarySet_empty {α : Type*} [LinearOrder α] :
    IsNonStationarySet (∅ : Set α) :=
  not_isStationary_empty

/-- On a nonempty linearly ordered type `α`, `Set.univ` is stationary (not non-stationary). -/
theorem not_isNonStationarySet_univ {α : Type*} [LinearOrder α] [Nonempty α] :
    ¬ IsNonStationarySet (Set.univ : Set α) :=
  fun h ↦ h IsStationary.univ

/-- The non-stationary ideal on a well-founded linearly ordered type `α` with `Order.cof α ≠ ℵ₀`,
as an `Order.Ideal (Set α)` via canonical `Order.nonstationaryIdeal`. -/
public abbrev nonStationaryIdeal (α : Type*) [LinearOrder α] [WellFoundedLT α]
    (hα : Order.cof α ≠ ℵ₀) : Order.Ideal (Set α) :=
  Order.nonstationaryIdeal α hα

/-- Unfolding equation for `nonStationaryIdeal`. -/
theorem nonStationaryIdeal_def (α : Type*) [LinearOrder α] [WellFoundedLT α]
    (hα : Order.cof α ≠ ℵ₀) :
    nonStationaryIdeal α hα = Order.nonstationaryIdeal α hα := rfl

/-- Membership characterization of `nonStationaryIdeal`. -/
@[grind =]
theorem mem_nonStationaryIdeal_iff {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {hα : Order.cof α ≠ ℵ₀} {S : Set α} :
    S ∈ nonStationaryIdeal α hα ↔ IsNonStationarySet S :=
  Order.mem_nonstationaryIdeal_iff_not_isStationary hα

/-- The club filter on a well-founded linearly ordered type `α` with `Order.cof α ≠ ℵ₀`. -/
public abbrev clubFilter (α : Type*) [LinearOrder α] [WellFoundedLT α]
    (hα : Order.cof α ≠ ℵ₀) : Filter α :=
  Order.clubFilter α hα

/-- Unfolding equation for `clubFilter`. -/
theorem clubFilter_def (α : Type*) [LinearOrder α] [WellFoundedLT α]
    (hα : Order.cof α ≠ ℵ₀) : clubFilter α hα = Order.clubFilter α hα := rfl

/-- Membership characterization of `clubFilter`. -/
@[grind =]
theorem mem_clubFilter_iff {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {hα : Order.cof α ≠ ℵ₀} {S : Set α} :
    S ∈ clubFilter α hα ↔ ∃ C ⊆ S, IsClubSet C :=
  Order.mem_clubFilter_iff

/-- Every club subset `C ⊆ α` belongs to `clubFilter α hα`. -/
theorem IsClubSet.mem_clubFilter {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {hα : Order.cof α ≠ ℵ₀} {C : Set α} (hC : IsClubSet C) :
    C ∈ clubFilter α hα :=
  IsClub.mem_clubFilter hC

/-- Stationary duality with the club filter: `S` is stationary iff `Sᶜ ∉ clubFilter α hα`. -/
theorem isStationarySet_iff_compl_notMem_clubFilter {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (hα : Order.cof α ≠ ℵ₀) {S : Set α} :
    IsStationarySet S ↔ Sᶜ ∉ clubFilter α hα :=
  Order.isStationary_iff_compl_notMem_clubFilter hα

/-- Non-stationarity duality: `S` is non-stationary iff `Sᶜ ∈ clubFilter α hα`. -/
theorem isNonStationarySet_iff_compl_mem_clubFilter {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (hα : Order.cof α ≠ ℵ₀) {S : Set α} :
    IsNonStationarySet S ↔ Sᶜ ∈ clubFilter α hα := by
  rw [isNonStationarySet_def, isStationarySet_iff_compl_notMem_clubFilter hα, not_not]

/-- Membership in `nonStationaryIdeal α hα` is dual to membership of the complement in
`clubFilter α hα`. -/
theorem mem_nonStationaryIdeal_iff_compl_mem_clubFilter {α : Type*} [LinearOrder α]
    [WellFoundedLT α] (hα : Order.cof α ≠ ℵ₀) {S : Set α} :
    S ∈ nonStationaryIdeal α hα ↔ Sᶜ ∈ clubFilter α hα :=
  Order.mem_nonstationaryIdeal_iff

/-- `clubFilter α hα` is closed under intersections of families of size `< Order.cof α`. -/
theorem sInter_mem_clubFilter {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (hα : Order.cof α ≠ ℵ₀) {𝒮 : Set (Set α)} (h𝒮 : #𝒮 < Order.cof α)
    (hmem : ∀ A ∈ 𝒮, A ∈ clubFilter α hα) : ⋂₀ 𝒮 ∈ clubFilter α hα :=
  Order.sInter_mem_clubFilter hα h𝒮 hmem

/-- `clubFilter α hα` satisfies `CardinalInterFilter` for `Order.cof α`. -/
theorem cardinalInterFilter_clubFilter {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (hα : Order.cof α ≠ ℵ₀) : CardinalInterFilter (clubFilter α hα) (Order.cof α) :=
  Order.cardinalInterFilter_clubFilter hα

/-- On a regular cardinal order `α` with `Order.cof α ≠ ℵ₀`, `clubFilter α hα` is closed under
diagonal intersections. -/
theorem diagInter_mem_clubFilter {α : Type*} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (hα : Order.cof α ≠ ℵ₀) {f : α → Set α}
    (hf : ∀ b, f b ∈ clubFilter α hα) : diagonalInter f ∈ clubFilter α hα :=
  Order.diagInter_mem_clubFilter hα hf

/-- On a well-founded linearly ordered type `α` with `Order.cof α ≠ ℵ₀`, clubs are closed under
intersections of families `𝒮` of cardinality strictly less than `Order.cof α`. -/
theorem IsClubSet.sInter {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (hα : Order.cof α ≠ ℵ₀)
    {𝒮 : Set (Set α)} (h𝒮 : #𝒮 < Order.cof α) (hmem : ∀ C ∈ 𝒮, IsClubSet C) :
    IsClubSet (⋂₀ 𝒮) :=
  IsClub.sInter hα h𝒮 hmem

/-- On a well-founded linearly ordered type `α` with `Order.cof α ≠ ℵ₀`, clubs are closed under
indexed intersections of families of cardinality strictly less than `Order.cof α`. -/
theorem IsClubSet.iInter {α : Type u} [LinearOrder α] [WellFoundedLT α]
    (hα : Order.cof α ≠ ℵ₀) {ι : Type v}
    (hι : Cardinal.lift.{u, v} #ι < Cardinal.lift.{v, u} (Order.cof α))
    {f : ι → Set α} (hf : ∀ i, IsClubSet (f i)) :
    IsClubSet (⋂ i, f i) :=
  IsClub.iInter hα hι hf

/-- On a regular cardinal order `α` with `Order.cof α ≠ ℵ₀`, clubs are closed under diagonal
intersections `diagonalInter f`. -/
theorem IsClubSet.diagonalInter {α : Type*} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (hα : Order.cof α ≠ ℵ₀)
    {f : α → Set α} (hf : ∀ b, IsClubSet (f b)) : IsClubSet (diagonalInter f) :=
  IsClub.diag hα hf

/-- On a regular cardinal order `α` with `Order.cof α ≠ ℵ₀`, the collection of club subsets of
`α` is closed under intersections of families `𝒮` of cardinality `< Order.cof α` and under
diagonal intersections `diagonalInter f`. -/
theorem club_closed_smallInter_diagonalInter {α : Type*} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (hα : Order.cof α ≠ ℵ₀) :
    (∀ 𝒮 : Set (Set α), #𝒮 < Order.cof α → (∀ C ∈ 𝒮, IsClubSet C) → IsClubSet (⋂₀ 𝒮)) ∧
      (∀ f : α → Set α, (∀ b, IsClubSet (f b)) → IsClubSet (diagonalInter f)) :=
  ⟨fun _ h𝒮 hmem ↦ IsClubSet.sInter hα h𝒮 hmem, fun _ hf ↦ IsClubSet.diagonalInter hα hf⟩

/-- On a nonempty regular cardinal order `α` with `Order.cof α ≠ ℵ₀`, `clubFilter α hα` is a
normal filter. -/
theorem isNormal_clubFilter {α : Type*} [LinearOrder α] [WellFoundedLT α] [Nonempty α]
    [IsRegularCardinalOrder α] (hα : Order.cof α ≠ ℵ₀) :
    (clubFilter α hα).IsNormal :=
  Order.isNormal_clubFilter hα

/-- On a nonempty regular cardinal order `α` with `Order.cof α ≠ ℵ₀`, `clubFilter α hα` is a
fine normal filter. -/
theorem isFineNormal_clubFilter {α : Type*} [LinearOrder α] [WellFoundedLT α] [Nonempty α]
    [IsRegularCardinalOrder α] (hα : Order.cof α ≠ ℵ₀) :
    (clubFilter α hα).IsFineNormal :=
  Order.isFineNormal_clubFilter hα

/-- Binary union of two non-stationary subsets is non-stationary when `Order.cof α ≠ ℵ₀`. -/
theorem IsNonStationarySet.union {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (hα : Order.cof α ≠ ℵ₀) {S T : Set α} (hS : IsNonStationarySet S)
    (hT : IsNonStationarySet T) : IsNonStationarySet (S ∪ T) := by
  rw [isNonStationarySet_def, isStationarySet_def, isStationary_union_iff hα]
  exact not_or.mpr ⟨hS, hT⟩

/-- Non-stationary subsets of `α` are closed under unions of families `𝒮` of cardinality
strictly less than `Order.cof α`. -/
theorem isNonStationarySet_sUnion {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (hα : Order.cof α ≠ ℵ₀) {𝒮 : Set (Set α)} (h𝒮 : #𝒮 < Order.cof α)
    (hmem : ∀ S ∈ 𝒮, IsNonStationarySet S) : IsNonStationarySet (⋃₀ 𝒮) := by
  rw [isNonStationarySet_def, isStationarySet_def, isStationary_sUnion_iff hα h𝒮]
  push Not
  exact hmem

/-- Non-stationary subsets of `α` are closed under indexed unions of families of cardinality
strictly less than `Order.cof α`. -/
theorem isNonStationarySet_iUnion {α : Type u} [LinearOrder α] [WellFoundedLT α]
    (hα : Order.cof α ≠ ℵ₀) {ι : Type v}
    (hι : Cardinal.lift.{u, v} #ι < Cardinal.lift.{v, u} (Order.cof α))
    {f : ι → Set α} (hf : ∀ i, IsNonStationarySet (f i)) :
    IsNonStationarySet (⋃ i, f i) := by
  rw [isNonStationarySet_def, isStationarySet_def, isStationary_iUnion_iff hα hι]
  push Not
  exact hf

/-- On a regular cardinal order `α` with `Order.cof α ≠ ℵ₀`, non-stationary subsets are closed
under diagonal unions: if `f b` is non-stationary for every `b : α`, then `diagonalUnion f`
is non-stationary. -/
theorem isNonStationarySet_diagonalUnion {α : Type*} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (hα : Order.cof α ≠ ℵ₀)
    {f : α → Set α} (hf : ∀ b, IsNonStationarySet (f b)) :
    IsNonStationarySet (diagonalUnion f) := by
  rw [isNonStationarySet_iff_compl_mem_clubFilter hα, compl_diagonalUnion]
  exact diagInter_mem_clubFilter hα fun b ↦
    (isNonStationarySet_iff_compl_mem_clubFilter hα).mp (hf b)

end NonStationaryIdealAndClosure

/-! ### Section 2: Closure Points of Functions and the Club of Limit Elements -/

section ClosurePointsAndLimits

/-- The set of closure points of `f : α → α`, consisting of all `a : α` such that `f b < a`
for every `b < a`. -/
@[expose]
def closurePoints {α : Type*} [LT α] (f : α → α) : Set α :=
  {a : α | ∀ b < a, f b < a}

/-- Unfolding equation for `closurePoints`. -/
theorem closurePoints_def {α : Type*} [LT α] (f : α → α) :
    closurePoints f = {a : α | ∀ b < a, f b < a} := rfl

/-- Membership characterization of `closurePoints`. -/
@[simp, grind =]
theorem mem_closurePoints_iff {α : Type*} [LT α] {f : α → α} {a : α} :
    a ∈ closurePoints f ↔ ∀ b < a, f b < a := Iff.rfl

/-- `closurePoints f` equals the diagonal intersection of the open terminal rays
`Set.Ioi (f b)`. -/
theorem closurePoints_eq_diagonalInter {α : Type*} [Preorder α] (f : α → α) :
    closurePoints f = diagonalInter (fun b ↦ Set.Ioi (f b)) := rfl

/-- The set of simultaneous closure points of a family `F : ι → α → α`, consisting of all
`a : α` such that `F i b < a` for every `i : ι` and every `b < a`. -/
@[expose]
def closurePointsFamily {α ι : Type*} [LT α] (F : ι → α → α) : Set α :=
  {a : α | ∀ i, ∀ b < a, F i b < a}

/-- Unfolding equation for `closurePointsFamily`. -/
theorem closurePointsFamily_def {α ι : Type*} [LT α] (F : ι → α → α) :
    closurePointsFamily F = {a : α | ∀ i, ∀ b < a, F i b < a} := rfl

/-- Membership characterization of `closurePointsFamily`. -/
@[simp, grind =]
theorem mem_closurePointsFamily_iff {α ι : Type*} [LT α] {F : ι → α → α} {a : α} :
    a ∈ closurePointsFamily F ↔ ∀ i, ∀ b < a, F i b < a := Iff.rfl

/-- `closurePointsFamily F` equals the indexed intersection `⋂ i, closurePoints (F i)`. -/
theorem closurePointsFamily_eq_iInter {α ι : Type*} [LT α] (F : ι → α → α) :
    closurePointsFamily F = ⋂ i, closurePoints (F i) := by
  refine Set.ext fun a ↦ ?_
  rw [mem_closurePointsFamily_iff, Set.mem_iInter]
  exact forall_congr' fun i ↦ mem_closurePoints_iff.symm

/-- On any linearly ordered type `α`, `closurePoints f` is closed under directed suprema. -/
theorem dirSupClosed_closurePoints {α : Type*} [LinearOrder α] (f : α → α) :
    DirSupClosed (closurePoints f) := by
  rw [dirSupClosed_iff_of_linearOrder]
  intro t ht _ x hxlub b hbx
  have hnot : ¬ ∀ c ∈ t, c ≤ b := fun h ↦ (hxlub.2 h).not_gt hbx
  push Not at hnot
  obtain ⟨c, hct, hbc⟩ := hnot
  exact (ht hct b hbc).trans_le (hxlub.1 hct)

/-- On an uncountable regular cardinal order `α` (`[IsRegularCardinalOrder α]`,
`Order.cof α ≠ ℵ₀`, `[NoMaxOrder α]`), `closurePoints f` is a club subset of `α` for every
function `f : α → α`. -/
theorem isClubSet_closurePoints {α : Type*} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] [NoMaxOrder α] (hα : Order.cof α ≠ ℵ₀) (f : α → α) :
    IsClubSet (closurePoints f) := by
  rw [closurePoints_eq_diagonalInter]
  exact IsClubSet.diagonalInter hα fun b ↦ isClubSet_Ioi (f b)

/-- On an uncountable regular cardinal order `α`, the simultaneous closure points
`closurePointsFamily F` of any family `F : ι → α → α` of cardinality `< Order.cof α` form a
club subset of `α`. -/
theorem isClubSet_closurePointsFamily {α : Type u} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] [NoMaxOrder α] (hα : Order.cof α ≠ ℵ₀) {ι : Type v}
    (hι : Cardinal.lift.{u, v} #ι < Cardinal.lift.{v, u} (Order.cof α)) (F : ι → α → α) :
    IsClubSet (closurePointsFamily F) := by
  rw [closurePointsFamily_eq_iInter]
  exact IsClubSet.iInter hα hι fun i ↦ isClubSet_closurePoints hα (F i)

/-- In any uncountable regular cardinal order `α` (`[IsRegularCardinalOrder α]`,
`Order.cof α ≠ ℵ₀`, `[NoMaxOrder α]`), the set of limit elements
`{a : α | Order.IsLimitElement a}` is a club subset of `α`. -/
theorem isClubSet_isLimitElement {α : Type*} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] [NoMaxOrder α] (hα : Order.cof α ≠ ℵ₀) :
    IsClubSet {a : α | Order.IsLimitElement a} := by
  cases isEmpty_or_nonempty α
  · exact IsClub.of_isEmpty
  let : OrderBot α := WellFoundedLT.toOrderBot α
  let : SuccOrder α := SuccOrder.ofLinearWellFoundedLT α
  have heq : {a : α | Order.IsLimitElement a} = Set.Ioi (⊥ : α) ∩ closurePoints Order.succ := by
    ext a
    simp only [Set.mem_ofPred_eq, Order.isLimitElement_iff, Set.mem_inter_iff, Set.mem_Ioi,
      mem_closurePoints_iff]
    refine ⟨fun ⟨⟨x, hxa⟩, hdens⟩ ↦ ⟨bot_le.trans_lt hxa, fun b hba ↦ ?_⟩,
      fun ⟨hbota, hsucc⟩ ↦ ⟨⟨⊥, hbota⟩, fun b hba ↦ ⟨Order.succ b, Order.lt_succ b, hsucc b hba⟩⟩⟩
    obtain ⟨y, hby, hya⟩ := hdens b hba
    exact (Order.succ_le_of_lt hby).trans_lt hya
  rw [heq]
  exact (isClubSet_Ioi (⊥ : α)).inter hα (isClubSet_closurePoints hα Order.succ)

private lemma isRegularCardinalOrder_ord_toType {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsRegularCardinalOrder κ.ord.ToType :=
  ⟨by rw [Ordinal.type_toType, ← Ordinal.cof_type κ.ord.ToType, Ordinal.type_toType, hκ.cof_ord]⟩

private lemma cof_ord_toType_ne_aleph0 {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ) :
    Order.cof κ.ord.ToType ≠ ℵ₀ := by
  have := isRegularCardinalOrder_ord_toType hκ
  rw [Order.cof_eq_cardinalMk, mk_ord_toType]
  exact hunc.ne'

private lemma noMaxOrder_ord_toType {κ : Cardinal.{u}} (hinf : ℵ₀ ≤ κ) :
    NoMaxOrder κ.ord.ToType := by
  refine ⟨fun x ↦ ?_⟩
  by_contra! hx
  have hlt : #(Set.Iio x) < κ := by
    have h := Cardinal.mk_Iio_lt x (by rw [mk_ord_toType, Ordinal.type_toType])
    rwa [mk_ord_toType] at h
  have hadd : #(Set.Iio x) + 1 < κ :=
    Cardinal.add_lt_of_lt hinf hlt (one_lt_aleph0.trans_le hinf)
  have huniv : (Set.univ : Set κ.ord.ToType) = insert x (Set.Iio x) := by
    ext y
    simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_Iio, true_iff]
    exact le_iff_eq_or_lt.mp (hx y)
  have hle : κ ≤ #(Set.Iio x) + 1 := by
    calc
      κ = #κ.ord.ToType := (mk_ord_toType κ).symm
      _ = #(Set.univ : Set κ.ord.ToType) := by simp
      _ = #((insert x (Set.Iio x) : Set κ.ord.ToType)) := by rw [huniv]
      _ ≤ #(Set.Iio x) + 1 := Cardinal.mk_insert_le
  exact hadd.not_ge hle

/-- For every uncountable regular cardinal `κ : Cardinal.{u}`, the set of limit elements in
`κ.ord.ToType` is a club subset (and hence stationary). -/
theorem isClubSet_isLimitElement_ord_toType {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hunc : ℵ₀ < κ) :
    IsClubSet {a : κ.ord.ToType | Order.IsLimitElement a} := by
  have := isRegularCardinalOrder_ord_toType hκ
  have := noMaxOrder_ord_toType hunc.le
  exact isClubSet_isLimitElement (cof_ord_toType_ne_aleph0 hκ hunc)

end ClosurePointsAndLimits

/-! ### Section 3: Fodor's Pressing-Down Lemma and Equivalent Formulations -/

section FodorsLemma

/-- **Fodor's Pressing-Down Lemma**: on a regular cardinal order `α` with `Order.cof α ≠ ℵ₀`,
if `S ⊆ α` is stationary and `f : α → α` is regressive on `S` (`∀ x ∈ S, f x < x`), then there
exists `a : α` such that `S ∩ f ⁻¹' {a}` is stationary. -/
theorem fodor_pressingDown_constant_stationary {α : Type*} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (hα : Order.cof α ≠ ℵ₀) {S : Set α}
    (hS : IsStationarySet S) {f : α → α} (hf : Set.IsRegressiveOn f S) :
    ∃ a : α, IsStationarySet (S ∩ f ⁻¹' {a}) :=
  exists_isStationary_preimage_singleton hα hS hf

/-- Set-comprehension form of Fodor's pressing-down lemma: `{x ∈ S | f x = a}` is stationary
for some `a : α`. -/
theorem fodor_pressingDown_eq_stationary {α : Type*} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (hα : Order.cof α ≠ ℵ₀) {S : Set α}
    (hS : IsStationarySet S) {f : α → α} (hf : Set.IsRegressiveOn f S) :
    ∃ a : α, IsStationarySet {x ∈ S | f x = a} :=
  fodor_pressingDown_constant_stationary hα hS hf

/-- Dual diagonal-union form of Fodor's lemma: if `S ⊆ α` is stationary and
`S ⊆ diagonalUnion T`, then `S ∩ T b` is stationary for some `b : α`. -/
theorem exists_isStationarySet_inter_of_subset_diagonalUnion {α : Type*} [LinearOrder α]
    [WellFoundedLT α] [IsRegularCardinalOrder α] (hα : Order.cof α ≠ ℵ₀)
    {S : Set α} (hS : IsStationarySet S) {T : α → Set α} (hST : S ⊆ diagonalUnion T) :
    ∃ b : α, IsStationarySet (S ∩ T b) := by
  classical
  let f : α → α := fun x ↦ if hx : x ∈ S then (hST hx).choose else x
  have hf : Set.IsRegressiveOn f S := fun x hx ↦ by
    dsimp only [f]
    split_ifs
    exact (hST hx).choose_spec.1
  obtain ⟨b, hb⟩ := fodor_pressingDown_constant_stationary hα hS hf
  refine ⟨b, hb.mono fun x ⟨hxS, hfx⟩ ↦ ⟨hxS, ?_⟩⟩
  have hmem : x ∈ T (f x) := by
    dsimp only [f]
    split_ifs
    exact (hST hxS).choose_spec.2
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hfx
  rwa [hfx] at hmem

/-- Exact equivalence for diagonal unions: under `[NoMaxOrder α]`, `S ∩ diagonalUnion T` is
stationary if and only if `S ∩ T b` is stationary for some `b : α`. -/
theorem isStationarySet_inter_diagonalUnion_iff {α : Type*} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] [NoMaxOrder α] (hα : Order.cof α ≠ ℵ₀)
    (S : Set α) (T : α → Set α) :
    IsStationarySet (S ∩ diagonalUnion T) ↔ ∃ b : α, IsStationarySet (S ∩ T b) := by
  refine ⟨fun h ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · obtain ⟨b, hb⟩ := exists_isStationarySet_inter_of_subset_diagonalUnion hα h
      Set.inter_subset_right
    exact ⟨b, hb.mono (Set.inter_subset_inter_left (T b) Set.inter_subset_left)⟩
  · have hsub : (S ∩ T b) ∩ Set.Ioi b ⊆ S ∩ diagonalUnion T :=
      fun x ⟨⟨hxS, hxTb⟩, hbx⟩ ↦ ⟨hxS, b, hbx, hxTb⟩
    exact ((isStationarySet_iff_inter_club_stationary hα).mp hb (Set.Ioi b)
      (isClubSet_Ioi b)).mono hsub

/-- Small-range pressing-down theorem (universe-polymorphic): if `S ⊆ α` is stationary and
`f : α → β` takes values in a type `β` of cardinality strictly less than `Order.cof α`, then
some fiber `S ∩ f ⁻¹' {b}` is stationary. -/
theorem exists_isStationarySet_preimage_of_lift_card_lt_cof {α : Type u}
    [LinearOrder α] [WellFoundedLT α] (hα : Order.cof α ≠ ℵ₀) {β : Type v}
    (hβ : Cardinal.lift.{u, v} #β < Cardinal.lift.{v, u} (Order.cof α))
    {S : Set α} (hS : IsStationarySet S) (f : α → β) :
    ∃ b : β, IsStationarySet (S ∩ f ⁻¹' {b}) := by
  have hunion : (⋃ b : β, S ∩ f ⁻¹' {b}) = S := by ext x; simp
  rw [← hunion, isStationarySet_def, isStationary_iUnion_iff hα hβ] at hS
  exact hS

/-- Small-range pressing-down theorem (same-universe specialization): if `#β < Order.cof α` and
`S ⊆ α` is stationary, then `S ∩ f ⁻¹' {b}` is stationary for some `b : β`. -/
theorem exists_isStationarySet_preimage_of_card_lt_cof {α β : Type u}
    [LinearOrder α] [WellFoundedLT α] (hα : Order.cof α ≠ ℵ₀) (hβ : #β < Order.cof α)
    {S : Set α} (hS : IsStationarySet S) (f : α → β) :
    ∃ b : β, IsStationarySet (S ∩ f ⁻¹' {b}) :=
  exists_isStationarySet_preimage_of_lift_card_lt_cof hα (by simpa using hβ) hS f

/-- Every stationary subset of a linearly ordered type `α` is cofinal in `α`. -/
theorem IsStationarySet.isCofinal {α : Type*} [LinearOrder α] {S : Set α}
    (hS : IsStationarySet S) : IsCofinal S :=
  fun x ↦ hS (isClubSet_Ici x)

/-- Every stationary subset `S ⊆ α` has cardinality at least `Order.cof α`. -/
theorem cof_le_cardinalMk_of_isStationarySet {α : Type*} [LinearOrder α] {S : Set α}
    (hS : IsStationarySet S) : Order.cof α ≤ #S :=
  Order.cof_le hS.isCofinal

/-- On a regular cardinal order `α`, every stationary subset `S ⊆ α` has cardinality equal to
`Order.cof α` (and `#α`). -/
theorem cardinalMk_eq_cof_of_isStationarySet {α : Type*} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] {S : Set α} (hS : IsStationarySet S) :
    #S = Order.cof α :=
  le_antisymm (Order.cof_eq_cardinalMk (α := α) ▸ Cardinal.mk_set_le S)
    (cof_le_cardinalMk_of_isStationarySet hS)

/-- Pressing-down on a club: on a nonempty regular cardinal order `α` with `Order.cof α ≠ ℵ₀`,
every regressive function `f : α → α` on a club `C` is constant on a stationary subset. -/
theorem exists_isStationarySet_constant_on_club {α : Type*} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] [Nonempty α] (hα : Order.cof α ≠ ℵ₀)
    {C : Set α} (hC : IsClubSet C) {f : α → α} (hf : Set.IsRegressiveOn f C) :
    ∃ a : α, IsStationarySet (C ∩ f ⁻¹' {a}) :=
  fodor_pressingDown_constant_stationary hα (hC.isStationarySet hα) hf

/-- Pressing-down on a club yields a constant fiber that is stationary and has cardinality at
least `Order.cof α`. -/
theorem exists_isStationarySet_and_cof_le_card_of_isRegressiveOn_club {α : Type*}
    [LinearOrder α] [WellFoundedLT α] [IsRegularCardinalOrder α] [Nonempty α]
    (hα : Order.cof α ≠ ℵ₀) {C : Set α} (hC : IsClubSet C) {f : α → α}
    (hf : Set.IsRegressiveOn f C) :
    ∃ a : α, IsStationarySet (C ∩ f ⁻¹' {a}) ∧ Order.cof α ≤ #((C ∩ f ⁻¹' {a} : Set α)) := by
  obtain ⟨a, ha⟩ := exists_isStationarySet_constant_on_club hα hC hf
  exact ⟨a, ha, cof_le_cardinalMk_of_isStationarySet ha⟩

end FodorsLemma

/-! ### Section 4: Ulam's Matrix Stationary Decompositions and Partitions -/

section UlamStationaryDecomposition

private lemma stationary_partition_of_pairwise_disjoint {α ι : Type*} [LinearOrder α]
    [Nonempty ι] {S : ι → Set α} (hDisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hStat : ∀ i, IsStationarySet (S i)) :
    ∃ P : ι → Set α,
      (Pairwise fun i j ↦ Disjoint (P i) (P j)) ∧
      (⋃ i, P i) = Set.univ ∧
      (∀ i, IsStationarySet (P i)) := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let R : Set α := (⋃ i, S i)ᶜ
  let P : ι → Set α := fun i ↦ if i = i₀ then S i₀ ∪ R else S i
  have hdisj_R (i : ι) : Disjoint R (S i) :=
    Set.disjoint_left.mpr fun _ hxR hxi ↦ hxR (Set.mem_iUnion.mpr ⟨i, hxi⟩)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [P]
    split_ifs with hi hj hj
    · exact (hij (hi.trans hj.symm)).elim
    · subst hi; exact Disjoint.union_left (hDisj hij) (hdisj_R j)
    · subst hj; exact Disjoint.union_right (hDisj hij) (hdisj_R i).symm
    · exact hDisj hij
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    by_cases hx : x ∈ ⋃ i, S i
    · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      dsimp only [P]
      split_ifs with hi
      · subst hi; exact Or.inl hxi
      · exact hxi
    · exact Set.mem_iUnion.mpr ⟨i₀, by simp only [P, ↓reduceIte]; exact Or.inr hx⟩
  · intro i
    dsimp only [P]
    split_ifs
    · exact (hStat i₀).mono Set.subset_union_left
    · exact hStat i

private lemma nonempty_ord_toType_of_pos {κ : Cardinal.{u}} (hκ : 0 < κ) :
    Nonempty κ.ord.ToType :=
  Cardinal.mk_ne_zero_iff.mp ((mk_ord_toType κ).symm ▸ hκ.ne')

/-- For every column `α : (ℵ₁ : Cardinal.{u}).ord.ToType`, the countable union of the entries
of `Set.ulamMatrixAlephOne` equals the open terminal ray `Set.Ioi α`. -/
theorem iUnion_ulamMatrixAlephOne_eq_Ioi (α : (ℵ₁ : Cardinal.{u}).ord.ToType) :
    (⋃ n : ℕ, Set.ulamMatrixAlephOne.{u} n α) = Set.Ioi α := by
  rw [← compl_compl (⋃ n : ℕ, Set.ulamMatrixAlephOne.{u} n α),
    Set.compl_iUnion_ulamMatrixAlephOne]
  ext β; simp

/-- For every column `α : (ℵ₁ : Cardinal.{u}).ord.ToType`, the union
`⋃ n : ℕ, Set.ulamMatrixAlephOne n α` is a club subset. -/
theorem isClubSet_iUnion_ulamMatrixAlephOne (α : (ℵ₁ : Cardinal.{u}).ord.ToType) :
    IsClubSet (⋃ n : ℕ, Set.ulamMatrixAlephOne.{u} n α) := by
  have := noMaxOrder_ord_toType (le_of_lt aleph0_lt_aleph_one)
  rw [iUnion_ulamMatrixAlephOne_eq_Ioi]
  exact isClubSet_Ioi α

/-- For every `α : (ℵ₁ : Cardinal.{u}).ord.ToType`, there exists a row `n : ℕ` such that
`Set.ulamMatrixAlephOne n α` is stationary. -/
theorem exists_isStationarySet_ulamMatrixAlephOne (α : (ℵ₁ : Cardinal.{u}).ord.ToType) :
    ∃ n : ℕ, IsStationarySet (Set.ulamMatrixAlephOne.{u} n α) := by
  have := nonempty_ord_toType_of_pos (aleph0_pos.trans aleph0_lt_aleph_one)
  have hstat : IsStationarySet (⋃ n : ℕ, Set.ulamMatrixAlephOne.{u} n α) :=
    (isClubSet_iUnion_ulamMatrixAlephOne α).isStationarySet
      Order.cof_aleph_one_ord_toType_ne_aleph0
  exact (isStationary_iUnion_iff_of_countable
    Order.cof_aleph_one_ord_toType_ne_aleph0).mp hstat

/-- There exists a row `n₀ : ℕ` of `Set.ulamMatrixAlephOne` whose stationary columns have
cardinality `ℵ₁`. -/
theorem exists_row_aleph_one_stationary_ulamMatrixAlephOne :
    ∃ n₀ : ℕ, #{α : (ℵ₁ : Cardinal.{u}).ord.ToType |
      IsStationarySet (Set.ulamMatrixAlephOne.{u} n₀ α)} = ℵ₁ := by
  let T : ℕ → Set (ℵ₁ : Cardinal.{u}).ord.ToType :=
    fun n ↦ {α | IsStationarySet (Set.ulamMatrixAlephOne.{u} n α)}
  have huniv : (⋃ n : ℕ, T n) = Set.univ :=
    Set.eq_univ_of_forall fun α ↦ Set.mem_iUnion.mpr (exists_isStationarySet_ulamMatrixAlephOne α)
  have hex : ∃ n₀ : ℕ, ¬ (T n₀).Countable := by
    by_contra! hcnt
    have huniv_cnt : (Set.univ : Set (ℵ₁ : Cardinal.{u}).ord.ToType).Countable :=
      huniv ▸ Set.countable_iUnion hcnt
    have hle : #(Set.univ : Set (ℵ₁ : Cardinal.{u}).ord.ToType) ≤ ℵ₀ :=
      Cardinal.le_aleph0_iff_set_countable.mpr huniv_cnt
    rw [Cardinal.mk_univ, mk_ord_toType] at hle
    exact aleph0_lt_aleph_one.not_ge hle
  obtain ⟨n₀, hn₀⟩ := hex
  refine ⟨n₀, le_antisymm ?_ ?_⟩
  · exact (Cardinal.mk_set_le (T n₀)).trans (mk_ord_toType ℵ₁).le
  · rw [Cardinal.aleph_one_le_iff]
    exact lt_of_not_ge fun hle ↦ hn₀ (le_aleph0_iff_set_countable.mp hle)

/-- **Ulam's Stationary Decomposition of `ω₁`**: `(ℵ₁ : Cardinal.{u}).ord.ToType` admits an
`ℵ₁`-indexed family of pairwise disjoint stationary subsets. -/
theorem ulam_aleph_one_stationary_decomposition :
    ∃ S : (ℵ₁ : Cardinal.{u}).ord.ToType → Set (ℵ₁ : Cardinal.{u}).ord.ToType,
      (Pairwise fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i, IsStationarySet (S i)) := by
  obtain ⟨n₀, hn₀⟩ := exists_row_aleph_one_stationary_ulamMatrixAlephOne.{u}
  have heq : #(ℵ₁ : Cardinal.{u}).ord.ToType =
      #{α : (ℵ₁ : Cardinal.{u}).ord.ToType |
        IsStationarySet (Set.ulamMatrixAlephOne.{u} n₀ α)} :=
    (mk_ord_toType ℵ₁).trans hn₀.symm
  obtain ⟨e⟩ := Cardinal.eq.mp heq
  refine ⟨fun i ↦ Set.ulamMatrixAlephOne.{u} n₀ (e i).1, fun i j hij ↦ ?_, fun i ↦ (e i).2⟩
  exact Set.pairwise_disjoint_ulamMatrixAlephOne n₀
    (fun hval ↦ hij (e.injective (Subtype.ext hval)))

/-- **Ulam's Stationary Partition of `ω₁`**: `(ℵ₁ : Cardinal.{u}).ord.ToType` partitions into
`ℵ₁` pairwise disjoint stationary subsets whose union is `Set.univ`. -/
theorem ulam_aleph_one_stationary_partition :
    ∃ P : (ℵ₁ : Cardinal.{u}).ord.ToType → Set (ℵ₁ : Cardinal.{u}).ord.ToType,
      (Pairwise fun i j ↦ Disjoint (P i) (P j)) ∧
      (⋃ i, P i) = Set.univ ∧
      (∀ i, IsStationarySet (P i)) := by
  have := nonempty_ord_toType_of_pos (aleph0_pos.trans aleph0_lt_aleph_one)
  obtain ⟨S, hDisj, hStat⟩ := ulam_aleph_one_stationary_decomposition.{u}
  exact stationary_partition_of_pairwise_disjoint hDisj hStat

/-- Chosen injection from the strict initial segment `Set.Iio β` of `(Order.succ μ).ord.ToType`
into `μ.ord.ToType`. -/
noncomputable def ulamSuccPredecessorInj (μ : Cardinal.{u})
    (β : (Order.succ μ).ord.ToType) : Set.Iio β ↪ μ.ord.ToType :=
  have hlt : #(Set.Iio β) < Order.succ μ := by
    have h := Cardinal.mk_Iio_lt β (by rw [mk_ord_toType, Ordinal.type_toType])
    rwa [mk_ord_toType] at h
  have hle : #(Set.Iio β) ≤ #μ.ord.ToType :=
    (Order.lt_succ_iff.mp hlt).trans (mk_ord_toType μ).symm.le
  have hne : #(Set.Iio β ↪ μ.ord.ToType) ≠ 0 := by
    rw [ne_eq, Cardinal.mk_embedding_eq_zero_iff_lt (α := Set.Iio β) (β := μ.ord.ToType)]
    exact hle.not_gt
  (Cardinal.mk_ne_zero_iff.mp hne).some

/-- Unfolding equation for `ulamSuccPredecessorInj`. -/
theorem ulamSuccPredecessorInj_def (μ : Cardinal.{u})
    (β : (Order.succ μ).ord.ToType) :
    ulamSuccPredecessorInj μ β =
      (Cardinal.mk_ne_zero_iff.mp (by
        have hlt : #(Set.Iio β) < Order.succ μ := by
          have h := Cardinal.mk_Iio_lt β (by rw [mk_ord_toType, Ordinal.type_toType])
          rwa [mk_ord_toType] at h
        have hle : #(Set.Iio β) ≤ #μ.ord.ToType :=
          (Order.lt_succ_iff.mp hlt).trans (mk_ord_toType μ).symm.le
        rw [ne_eq, Cardinal.mk_embedding_eq_zero_iff_lt (α := Set.Iio β) (β := μ.ord.ToType)]
        exact hle.not_gt : #(Set.Iio β ↪ μ.ord.ToType) ≠ 0)).some := by rfl

/-- `ulamSuccPredecessorInj μ β` is injective on `Set.Iio β`. -/
theorem injective_ulamSuccPredecessorInj (μ : Cardinal.{u})
    (β : (Order.succ μ).ord.ToType) :
    Function.Injective (ulamSuccPredecessorInj μ β) :=
  (ulamSuccPredecessorInj μ β).injective

/-- General `μ × μ⁺` Ulam matrix on `(Order.succ μ).ord.ToType`: entry `(ξ, α)` consists of all
`β > α` whose chosen predecessor map sends `α` to `ξ`. -/
noncomputable def ulamMatrixSucc (μ : Cardinal.{u}) :
    μ.ord.ToType → (Order.succ μ).ord.ToType → Set (Order.succ μ).ord.ToType :=
  fun ξ α ↦ {β | ∃ h : α < β, ulamSuccPredecessorInj μ β ⟨α, h⟩ = ξ}

/-- Unfolding equation for `ulamMatrixSucc`. -/
theorem ulamMatrixSucc_def (μ : Cardinal.{u}) (ξ : μ.ord.ToType)
    (α : (Order.succ μ).ord.ToType) :
    ulamMatrixSucc μ ξ α = {β | ∃ h : α < β, ulamSuccPredecessorInj μ β ⟨α, h⟩ = ξ} := by rfl

/-- Membership characterization of `ulamMatrixSucc`. -/
@[simp, grind =]
theorem mem_ulamMatrixSucc_iff {μ : Cardinal.{u}} {ξ : μ.ord.ToType}
    {α β : (Order.succ μ).ord.ToType} :
    β ∈ ulamMatrixSucc μ ξ α ↔ ∃ h : α < β, ulamSuccPredecessorInj μ β ⟨α, h⟩ = ξ := by rfl

/-- In each row `ξ : μ.ord.ToType`, the sets `ulamMatrixSucc μ ξ α` are pairwise disjoint across
columns `α : (Order.succ μ).ord.ToType`. -/
theorem pairwise_disjoint_ulamMatrixSucc (μ : Cardinal.{u}) (ξ : μ.ord.ToType) :
    Pairwise fun α₁ α₂ ↦ Disjoint (ulamMatrixSucc μ ξ α₁) (ulamMatrixSucc μ ξ α₂) := by
  intro α₁ α₂ hne
  rw [Set.disjoint_left]
  rintro β ⟨h₁, heq₁⟩ ⟨h₂, heq₂⟩
  exact hne (congrArg Subtype.val
    (injective_ulamSuccPredecessorInj μ β (heq₁.trans heq₂.symm)))

/-- In each column `α : (Order.succ μ).ord.ToType`, the union of `ulamMatrixSucc μ ξ α` over all
`ξ : μ.ord.ToType` equals the open terminal ray `Set.Ioi α`. -/
@[simp]
theorem iUnion_ulamMatrixSucc_eq_Ioi (μ : Cardinal.{u}) (α : (Order.succ μ).ord.ToType) :
    (⋃ ξ : μ.ord.ToType, ulamMatrixSucc μ ξ α) = Set.Ioi α := by
  ext β
  simp only [Set.mem_iUnion, Set.mem_Ioi]
  exact ⟨fun ⟨_, hlt, _⟩ ↦ hlt, fun hlt ↦ ⟨ulamSuccPredecessorInj μ β ⟨α, hlt⟩, hlt, rfl⟩⟩

/-- For an infinite cardinal `μ` (`ℵ₀ ≤ μ`), every column union `⋃ ξ, ulamMatrixSucc μ ξ α` is
a club subset of `(Order.succ μ).ord.ToType`. -/
theorem isClubSet_iUnion_ulamMatrixSucc {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    (α : (Order.succ μ).ord.ToType) :
    IsClubSet (⋃ ξ : μ.ord.ToType, ulamMatrixSucc μ ξ α) := by
  have := noMaxOrder_ord_toType (hμ.trans (Order.le_succ μ))
  rw [iUnion_ulamMatrixSucc_eq_Ioi]
  exact isClubSet_Ioi α

/-- For an infinite cardinal `μ` (`ℵ₀ ≤ μ`) and every column `α : (Order.succ μ).ord.ToType`,
there exists a row `ξ : μ.ord.ToType` such that `ulamMatrixSucc μ ξ α` is stationary. -/
theorem exists_isStationarySet_ulamMatrixSucc {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    (α : (Order.succ μ).ord.ToType) :
    ∃ ξ : μ.ord.ToType, IsStationarySet (ulamMatrixSucc μ ξ α) := by
  have hreg : (Order.succ μ).IsRegular := Cardinal.isRegular_succ hμ
  have hunc : ℵ₀ < Order.succ μ := hμ.trans_lt (Order.lt_succ μ)
  have := isRegularCardinalOrder_ord_toType hreg
  have := nonempty_ord_toType_of_pos (aleph0_pos.trans hunc)
  have hcof : Order.cof (Order.succ μ).ord.ToType ≠ ℵ₀ := cof_ord_toType_ne_aleph0 hreg hunc
  have hstat : IsStationarySet (⋃ ξ : μ.ord.ToType, ulamMatrixSucc μ ξ α) :=
    (isClubSet_iUnion_ulamMatrixSucc hμ α).isStationarySet hcof
  have hlt : Cardinal.lift.{u, u} #μ.ord.ToType <
      Cardinal.lift.{u, u} (Order.cof (Order.succ μ).ord.ToType) := by
    rw [Cardinal.lift_id, Cardinal.lift_id, Order.cof_eq_cardinalMk,
      mk_ord_toType, mk_ord_toType]
    exact Order.lt_succ μ
  exact (isStationary_iUnion_iff hcof hlt).mp hstat

/-- For every infinite cardinal `μ`, there exists a row `ξ₀ : μ.ord.ToType` of `ulamMatrixSucc`
whose stationary columns have cardinality `Order.succ μ`. -/
theorem exists_row_succ_stationary_ulamMatrixSucc {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    ∃ ξ₀ : μ.ord.ToType, #{α : (Order.succ μ).ord.ToType |
      IsStationarySet (ulamMatrixSucc μ ξ₀ α)} = Order.succ μ := by
  let T : μ.ord.ToType → Set (Order.succ μ).ord.ToType :=
    fun ξ ↦ {α | IsStationarySet (ulamMatrixSucc μ ξ α)}
  have huniv : (⋃ ξ : μ.ord.ToType, T ξ) = Set.univ :=
    Set.eq_univ_of_forall fun α ↦ Set.mem_iUnion.mpr (exists_isStationarySet_ulamMatrixSucc hμ α)
  have hex : ∃ ξ₀ : μ.ord.ToType, Order.succ μ ≤ #(T ξ₀) := by
    by_contra! hlt
    have hle : ∀ ξ : μ.ord.ToType, #(T ξ) ≤ μ := fun ξ ↦ Order.lt_succ_iff.mp (hlt ξ)
    have hcard : Order.succ μ ≤ μ := by
      calc
        Order.succ μ = #(Order.succ μ).ord.ToType := (mk_ord_toType (Order.succ μ)).symm
        _ = #(Set.univ : Set (Order.succ μ).ord.ToType) := by simp
        _ = #(⋃ ξ : μ.ord.ToType, T ξ) := by rw [huniv]
        _ ≤ Cardinal.sum (fun ξ : μ.ord.ToType ↦ #(T ξ)) := Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum (fun _ : μ.ord.ToType ↦ μ) := Cardinal.sum_le_sum _ _ hle
        _ = #μ.ord.ToType * μ := by simp only [Cardinal.sum_const, Cardinal.lift_id]
        _ = μ * μ := by rw [mk_ord_toType]
        _ = μ := Cardinal.mul_eq_self hμ
    exact (Order.lt_succ μ).not_ge hcard
  obtain ⟨ξ₀, hξ₀⟩ := hex
  exact ⟨ξ₀, le_antisymm ((Cardinal.mk_set_le (T ξ₀)).trans (mk_ord_toType (Order.succ μ)).le) hξ₀⟩

/-- **Ulam's Stationary Decomposition for Successor Cardinals**: for every infinite cardinal `μ`,
`(Order.succ μ).ord.ToType` admits an `Order.succ μ`-indexed family of pairwise disjoint
stationary subsets. -/
theorem ulam_succ_stationary_decomposition {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    ∃ S : (Order.succ μ).ord.ToType → Set (Order.succ μ).ord.ToType,
      (Pairwise fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i, IsStationarySet (S i)) := by
  obtain ⟨ξ₀, hξ₀⟩ := exists_row_succ_stationary_ulamMatrixSucc hμ
  have heq : #(Order.succ μ).ord.ToType =
      #{α : (Order.succ μ).ord.ToType | IsStationarySet (ulamMatrixSucc μ ξ₀ α)} :=
    (mk_ord_toType (Order.succ μ)).trans hξ₀.symm
  obtain ⟨e⟩ := Cardinal.eq.mp heq
  refine ⟨fun i ↦ ulamMatrixSucc μ ξ₀ (e i).1, fun i j hij ↦ ?_, fun i ↦ (e i).2⟩
  exact pairwise_disjoint_ulamMatrixSucc μ ξ₀
    (fun hval ↦ hij (e.injective (Subtype.ext hval)))

/-- **Ulam's Stationary Partition Theorem for Successor Cardinals**: for every infinite cardinal
`μ`, `(Order.succ μ).ord.ToType` partitions into `Order.succ μ` pairwise disjoint stationary
subsets whose union is `Set.univ`. -/
theorem ulam_succ_stationary_partition {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    ∃ P : (Order.succ μ).ord.ToType → Set (Order.succ μ).ord.ToType,
      (Pairwise fun i j ↦ Disjoint (P i) (P j)) ∧
      (⋃ i, P i) = Set.univ ∧
      (∀ i, IsStationarySet (P i)) := by
  have := nonempty_ord_toType_of_pos (aleph0_pos.trans (hμ.trans_lt (Order.lt_succ μ)))
  obtain ⟨S, hDisj, hStat⟩ := ulam_succ_stationary_decomposition hμ
  exact stationary_partition_of_pairwise_disjoint hDisj hStat

end UlamStationaryDecomposition

/-! ### Section 5: Non-Vacuity Witnesses and Sharpness Counterexamples -/

section WitnessesAndSharpness

/-- Positive witness on `ω₁`: the set of limit elements of `(ℵ₁ : Cardinal.{u}).ord.ToType` is a
club subset. -/
theorem isClubSet_isLimitElement_aleph_one :
    IsClubSet {a : (ℵ₁ : Cardinal.{u}).ord.ToType | Order.IsLimitElement a} :=
  isClubSet_isLimitElement_ord_toType isRegular_aleph_one aleph0_lt_aleph_one

/-- Positive witness on `ω₁`: the set of limit elements of `(ℵ₁ : Cardinal.{u}).ord.ToType` is a
stationary subset. -/
theorem isStationarySet_isLimitElement_aleph_one :
    IsStationarySet {a : (ℵ₁ : Cardinal.{u}).ord.ToType | Order.IsLimitElement a} :=
  have := nonempty_ord_toType_of_pos (aleph0_pos.trans aleph0_lt_aleph_one)
  IsClubSet.isStationarySet Order.cof_aleph_one_ord_toType_ne_aleph0
    isClubSet_isLimitElement_aleph_one

/-- Positive witness on `ω₁`: the closure points of `Order.succ` in `(ℵ₁ : Cardinal.{u}).ord.ToType`
form a club subset. -/
theorem isClubSet_closurePoints_succ_aleph_one :
    IsClubSet (closurePoints (Order.succ : (ℵ₁ : Cardinal.{u}).ord.ToType →
      (ℵ₁ : Cardinal.{u}).ord.ToType)) := by
  have := isRegularCardinalOrder_ord_toType isRegular_aleph_one
  have := noMaxOrder_ord_toType (le_of_lt aleph0_lt_aleph_one)
  exact isClubSet_closurePoints Order.cof_aleph_one_ord_toType_ne_aleph0 Order.succ

/-- Negative witness on `ω₁`: for every `α : (ℵ₁ : Cardinal.{u}).ord.ToType`, the bounded
initial segment `Set.Iio α` is non-stationary (witnessed by the disjoint club `Set.Ici α`). -/
theorem not_isStationarySet_Iio_aleph_one (α : (ℵ₁ : Cardinal.{u}).ord.ToType) :
    ¬ IsStationarySet (Set.Iio α) := by
  rw [not_isStationarySet_iff]
  exact ⟨Set.Ici α, isClubSet_Ici α, Set.Iio_disjoint_Ici le_rfl⟩

/-- Non-stationary ideal witness on `ω₁`: every initial segment `Set.Iio α` belongs to
`nonStationaryIdeal (ℵ₁ : Cardinal.{u}).ord.ToType Order.cof_aleph_one_ord_toType_ne_aleph0`. -/
theorem mem_nonStationaryIdeal_Iio_aleph_one (α : (ℵ₁ : Cardinal.{u}).ord.ToType) :
    Set.Iio α ∈ nonStationaryIdeal (ℵ₁ : Cardinal.{u}).ord.ToType
      Order.cof_aleph_one_ord_toType_ne_aleph0 :=
  mem_nonStationaryIdeal_iff.mpr (not_isStationarySet_Iio_aleph_one α)

private lemma dirSupClosed_nat (S : Set ℕ) : DirSupClosed S := by
  rw [dirSupClosed_iff_of_linearOrder]
  intro t ht ⟨y₀, hy₀⟩ x hxlub
  by_cases hxt : x ∈ t
  · exact ht hxt
  · exfalso
    rcases x with _ | k
    · exact hxt ((le_zero_iff.mp (hxlub.1 hy₀)) ▸ hy₀)
    · have hnot : ¬ ∀ y ∈ t, y ≤ k := fun h ↦ Nat.not_succ_le_self k (hxlub.2 h)
      push Not at hnot
      obtain ⟨y, hyt, hky⟩ := hnot
      exact hxt ((le_antisymm (hxlub.1 hyt) hky) ▸ hyt)

/-- Sharpness witness on `ℕ`: `{n : ℕ | Even n}` is a club subset of `ℕ`. -/
theorem isClubSet_even_nat : IsClubSet {n : ℕ | Even n} :=
  ⟨dirSupClosed_nat _, fun n ↦ ⟨2 * n, even_two_mul n, by omega⟩⟩

/-- Sharpness witness on `ℕ`: `{n : ℕ | Odd n}` is a club subset of `ℕ`. -/
theorem isClubSet_odd_nat : IsClubSet {n : ℕ | Odd n} :=
  ⟨dirSupClosed_nat _, fun n ↦ ⟨2 * n + 1, odd_two_mul_add_one n, by omega⟩⟩

/-- Disjointness of `{n : ℕ | Even n}` and `{n : ℕ | Odd n}`. -/
theorem disjoint_even_odd_nat : Disjoint {n : ℕ | Even n} {n : ℕ | Odd n} := by
  rw [Set.disjoint_left]
  intro n hev hod
  exact (Nat.not_odd_iff_even.mpr hev) hod

/-- The intersection `{n : ℕ | Even n} ∩ {n : ℕ | Odd n}` is not a club subset of `ℕ`. -/
theorem not_isClubSet_inter_even_odd_nat :
    ¬ IsClubSet ({n : ℕ | Even n} ∩ {n : ℕ | Odd n}) := by
  rw [disjoint_even_odd_nat.inter_eq, isClubSet_def, isClub_empty_iff]
  exact not_isEmpty_of_nonempty ℕ

/-- Sharpness of `Order.cof α ≠ ℵ₀` for binary and countable intersections of clubs: on `ℕ`
(a nonempty regular cardinal order with `Order.cof ℕ = ℵ₀`), the sets of even and odd natural
numbers are both clubs whose intersection is empty (and hence not a club). -/
theorem sharpness_cof_ne_aleph0_club_inter :
    Order.cof ℕ = ℵ₀ ∧
      IsClubSet {n : ℕ | Even n} ∧
      IsClubSet {n : ℕ | Odd n} ∧
      {n : ℕ | Even n} ∩ {n : ℕ | Odd n} = ∅ ∧
      ¬ IsClubSet ({n : ℕ | Even n} ∩ {n : ℕ | Odd n}) :=
  ⟨(Order.cof_eq_cardinalMk (α := ℕ)).trans Cardinal.mk_nat, isClubSet_even_nat,
    isClubSet_odd_nat, disjoint_even_odd_nat.inter_eq, not_isClubSet_inter_even_odd_nat⟩

/-- Sharpness of `Order.cof α ≠ ℵ₀` for Fodor's pressing-down lemma: on `ℕ`, `Nat.pred` is
regressive on the club `Set.Ioi (0 : ℕ)`, yet every fiber `Set.Ioi (0 : ℕ) ∩ Nat.pred ⁻¹' {a}`
is non-stationary (disjoint from the club `Set.Ici (a + 2)`). -/
theorem sharpness_cof_ne_aleph0_fodor_nat :
    IsClubSet (Set.Ioi (0 : ℕ)) ∧
      Set.IsRegressiveOn Nat.pred (Set.Ioi (0 : ℕ)) ∧
      ¬ ∃ a : ℕ, IsStationarySet (Set.Ioi (0 : ℕ) ∩ Nat.pred ⁻¹' {a}) := by
  refine ⟨isClubSet_Ioi 0, Set.isRegressiveOn_pred_Ioi_zero, ?_⟩
  rintro ⟨a, ha⟩
  obtain ⟨n, ⟨hn0, hn⟩, hle⟩ := ha (isClubSet_Ici (a + 2))
  simp only [Set.mem_Ioi] at hn0
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hn
  simp only [Set.mem_Ici] at hle
  rw [Nat.pred_eq_sub_one] at hn
  omega

end WitnessesAndSharpness

end LogicSetTheory.ClubRealizability

end
