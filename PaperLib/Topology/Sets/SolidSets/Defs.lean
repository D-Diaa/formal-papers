module

public import PaperLib.Topology.Compactness.LimitPointCompact
public import PaperLib.Topology.Connected.TopologicalTree
public import TauCeti.Topology.FilledHull

import TauCeti.Topology.ConnectedComponents

/-!
# Solid Sets, Semisolid Sets, Solid Hulls, and Complementary Components

This module defines the foundational topological families and operators used in the theory of solid
sets and topological measures on compact and locally compact spaces: open-or-closed sets
(`PaperLib.TopologicalSpace.IsOpenOrClosed`), bounded open sets
(`PaperLib.TopologicalSpace.IsBoundedOpen`), open-or-compact sets
(`PaperLib.TopologicalSpace.IsOpenOrCompact`), bounded and unbounded complementary connected
components (`PaperLib.TopologicalSpace.boundedComplComponents`,
`PaperLib.TopologicalSpace.unboundedComplComponents`, refining `TopologicalSpace.complComponents`
from `PaperLib.Topology.Connected.TopologicalTree`), semisolid sets
(`PaperLib.TopologicalSpace.IsSemisolid`), solid sets (`PaperLib.TopologicalSpace.IsSolid`), solid
hulls (`PaperLib.TopologicalSpace.solidHull`), and finite unions of compact connected sets
(`PaperLib.TopologicalSpace.IsFiniteCompactConnected`).

## Main definitions

- `PaperLib.TopologicalSpace.IsOpenOrClosed`, `PaperLib.TopologicalSpace.IsBoundedOpen`,
  `PaperLib.TopologicalSpace.IsOpenOrCompact`,
  `PaperLib.TopologicalSpace.IsBoundedOpenOrCompact`: predicates for open-or-closed, relatively
  compact open, open-or-compact, and bounded-open-or-compact subsets.
- `PaperLib.TopologicalSpace.boundedComplComponents`,
  `PaperLib.TopologicalSpace.unboundedComplComponents`: partition of
  `TopologicalSpace.complComponents` into relatively compact and non-relatively-compact
  complementary components.
- `PaperLib.TopologicalSpace.IsSemisolid`, `PaperLib.TopologicalSpace.IsSolid`,
  `PaperLib.TopologicalSpace.solidHull`: semisolid sets, solid sets (covering both compact and
  noncompact ambient spaces), and the solid hull operator.
- `PaperLib.TopologicalSpace.IsFiniteCompactConnected`: compact subsets with finitely many
  connected components.

## Main results

- `PaperLib.TopologicalSpace.isOpenOrClosed_iff`, `PaperLib.TopologicalSpace.isBoundedOpen_iff`,
  `PaperLib.TopologicalSpace.isOpenOrCompact_iff`,
  `PaperLib.TopologicalSpace.isBoundedOpenOrCompact_iff`,
  `PaperLib.TopologicalSpace.isBoundedOpenOrCompact_iff_isOpenOrClosed_and_isRelCompact`,
  `PaperLib.TopologicalSpace.isBoundedOpenOrCompact_iff_isOpenOrClosed`: characterizations and
  permanence properties of the base set families.
- `PaperLib.TopologicalSpace.solidHull_eq_filledHull`,
  `PaperLib.TopologicalSpace.solidHull_idempotent`,
  `PaperLib.TopologicalSpace.solidHull_eq_self_iff_isSolid`,
  `PaperLib.TopologicalSpace.solidHull_eq_union_sUnion_boundedComplComponents`: identification with
  `TauCeti.filledHull` under `Bornology.relativelyCompact X`, idempotence, solid fixed-point
  characterization, and complementary-component union decomposition.
- `PaperLib.TopologicalSpace.isFiniteCompactConnected_iff_exists_finset_isConnected`,
  `PaperLib.TopologicalSpace.isFiniteCompactConnected_iff_exists_finset`: equivalence of
  `IsFiniteCompactConnected` with finite pairwise-disjoint unions of compact connected or
  preconnected sets.
- Examples on $\mathbb{R}$: `PaperLib.TopologicalSpace.isSolid_Icc_real`,
  `PaperLib.TopologicalSpace.isBoundedOpen_Ioo_real`,
  `PaperLib.TopologicalSpace.not_isSolid_pair_real`, and
  `PaperLib.TopologicalSpace.isFiniteCompactConnected_pair_real`.

All results in this module are proved under standard Lean axioms.

## References

- J. F. Aarnes, *Quasi-states and quasi-measures*, Adv. Math. **86** (1991), 41–67,
  doi:10.1016/0001-8708(91)90035-6.
- G. T. Whyburn, *Analytic Topology*, Amer. Math. Soc. Colloq. Publ. **28**, 1942,
  doi:10.1090/coll/028.
- N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*, Hermann / Addison-Wesley, 1966,
  doi:10.1007/978-3-642-61701-0.
-/

public section

open Bornology Filter Function Set Topology TopologicalSpace

namespace PaperLib.TopologicalSpace

/-! ### Open-or-closed, bounded open, and open-or-compact families -/

section SetFamilies

variable {X : Type*} [TopologicalSpace X] {s t : Set X}

/-- A subset $s$ of a topological space $X$ is *open or closed* if it is either open or closed in
$X$. -/
@[expose] def IsOpenOrClosed (s : Set X) : Prop :=
  IsOpen s ∨ IsClosed s

/-- Explicit equational unfolding of `PaperLib.TopologicalSpace.IsOpenOrClosed`. -/
lemma isOpenOrClosed_def (s : Set X) : IsOpenOrClosed s = (IsOpen s ∨ IsClosed s) :=
  rfl

/-- A subset is open or closed if and only if it is open or closed. -/
@[simp, grind =]
theorem isOpenOrClosed_iff : IsOpenOrClosed s ↔ IsOpen s ∨ IsClosed s :=
  Iff.rfl

/-- Every open subset is open or closed. -/
theorem isOpenOrClosed_of_isOpen (hs : IsOpen s) : IsOpenOrClosed s :=
  Or.inl hs

/-- Every closed subset is open or closed. -/
theorem isOpenOrClosed_of_isClosed (hs : IsClosed s) : IsOpenOrClosed s :=
  Or.inr hs

/-- The empty set is open or closed. -/
theorem isOpenOrClosed_empty : IsOpenOrClosed (∅ : Set X) :=
  isOpenOrClosed_of_isOpen isOpen_empty

/-- The whole space `Set.univ` is open or closed. -/
theorem isOpenOrClosed_univ : IsOpenOrClosed (univ : Set X) :=
  isOpenOrClosed_of_isOpen isOpen_univ

/-- Complementation preserves the property of being open or closed. -/
theorem IsOpenOrClosed.compl (hs : IsOpenOrClosed s) : IsOpenOrClosed sᶜ :=
  hs.elim (fun h ↦ isOpenOrClosed_of_isClosed h.isClosed_compl)
    (fun h ↦ isOpenOrClosed_of_isOpen h.isOpen_compl)

/-- A subset's complement is open or closed if and only if the subset is open or closed. -/
theorem isOpenOrClosed_compl_iff : IsOpenOrClosed sᶜ ↔ IsOpenOrClosed s :=
  ⟨fun h ↦ compl_compl s ▸ h.compl, IsOpenOrClosed.compl⟩

/-- A subset $s$ of a topological space $X$ is *bounded open* if it is open and relatively compact
(i.e., its closure is compact). -/
@[expose] def IsBoundedOpen (s : Set X) : Prop :=
  IsOpen s ∧ IsRelCompact s

/-- Explicit equational unfolding of `PaperLib.TopologicalSpace.IsBoundedOpen`. -/
lemma isBoundedOpen_def (s : Set X) : IsBoundedOpen s = (IsOpen s ∧ IsRelCompact s) :=
  rfl

/-- A subset is bounded open if and only if it is open and relatively compact. -/
@[grind =]
theorem isBoundedOpen_iff : IsBoundedOpen s ↔ IsOpen s ∧ IsRelCompact s :=
  Iff.rfl

/-- A bounded open subset is open. -/
theorem IsBoundedOpen.isOpen (hs : IsBoundedOpen s) : IsOpen s :=
  hs.1

/-- A bounded open subset is relatively compact. -/
theorem IsBoundedOpen.isRelCompact (hs : IsBoundedOpen s) : IsRelCompact s :=
  hs.2

/-- A bounded open subset is open or closed. -/
theorem IsBoundedOpen.isOpenOrClosed (hs : IsBoundedOpen s) : IsOpenOrClosed s :=
  isOpenOrClosed_of_isOpen hs.1

/-- The empty set is bounded open. -/
theorem isBoundedOpen_empty : IsBoundedOpen (∅ : Set X) :=
  ⟨isOpen_empty, isRelCompact_empty⟩

/-- The intersection of two bounded open sets is bounded open. -/
theorem IsBoundedOpen.inter (hs : IsBoundedOpen s) (ht : IsBoundedOpen t) :
    IsBoundedOpen (s ∩ t) :=
  ⟨hs.1.inter ht.1, hs.2.mono inter_subset_left⟩

/-- The union of two bounded open sets is bounded open. -/
theorem IsBoundedOpen.union (hs : IsBoundedOpen s) (ht : IsBoundedOpen t) :
    IsBoundedOpen (s ∪ t) := by
  refine ⟨hs.1.union ht.1, ?_⟩
  rw [isRelCompact_iff, closure_union]
  exact (isRelCompact_iff.mp hs.2).union (isRelCompact_iff.mp ht.2)

/-- A subset $s$ of a topological space $X$ is *open or compact* if it is either open or compact in
$X$. -/
@[expose] def IsOpenOrCompact (s : Set X) : Prop :=
  IsOpen s ∨ IsCompact s

/-- Explicit equational unfolding of `PaperLib.TopologicalSpace.IsOpenOrCompact`. -/
lemma isOpenOrCompact_def (s : Set X) : IsOpenOrCompact s = (IsOpen s ∨ IsCompact s) :=
  rfl

/-- A subset is open or compact if and only if it is open or compact. -/
@[simp, grind =]
theorem isOpenOrCompact_iff : IsOpenOrCompact s ↔ IsOpen s ∨ IsCompact s :=
  Iff.rfl

/-- Every open subset is open or compact. -/
theorem isOpenOrCompact_of_isOpen (hs : IsOpen s) : IsOpenOrCompact s :=
  Or.inl hs

/-- Every compact subset is open or compact. -/
theorem isOpenOrCompact_of_isCompact (hs : IsCompact s) : IsOpenOrCompact s :=
  Or.inr hs

/-- Every bounded open subset is open or compact. -/
theorem IsBoundedOpen.isOpenOrCompact (hs : IsBoundedOpen s) : IsOpenOrCompact s :=
  Or.inl hs.1

/-- The empty set is open or compact. -/
theorem isOpenOrCompact_empty : IsOpenOrCompact (∅ : Set X) :=
  isOpenOrCompact_of_isOpen isOpen_empty

/-- In a Hausdorff space, every open or compact subset is open or closed. -/
theorem IsOpenOrCompact.isOpenOrClosed [T2Space X] (hs : IsOpenOrCompact s) :
    IsOpenOrClosed s :=
  hs.elim isOpenOrClosed_of_isOpen fun h ↦ isOpenOrClosed_of_isClosed h.isClosed

/-- In a compact space, every open or compact subset is relatively compact. -/
theorem IsOpenOrCompact.isRelCompact [CompactSpace X] (hs : IsOpenOrCompact s) :
    IsRelCompact s := by
  rw [isRelCompact_iff]
  rcases hs with _ | _ <;> exact isClosed_closure.isCompact

/-- A subset $s$ of a topological space $X$ belongs to $\mathscr{A}^*(X)$ (*bounded open or
compact*) if it is either bounded open or compact in $X$. -/
@[expose] def IsBoundedOpenOrCompact (s : Set X) : Prop :=
  IsBoundedOpen s ∨ IsCompact s

/-- Explicit equational unfolding of `PaperLib.TopologicalSpace.IsBoundedOpenOrCompact`. -/
lemma isBoundedOpenOrCompact_def (s : Set X) :
    IsBoundedOpenOrCompact s = (IsBoundedOpen s ∨ IsCompact s) :=
  rfl

/-- A subset is bounded open or compact if and only if it is bounded open or compact. -/
@[simp, grind =]
theorem isBoundedOpenOrCompact_iff : IsBoundedOpenOrCompact s ↔ IsBoundedOpen s ∨ IsCompact s :=
  Iff.rfl

/-- Every bounded open subset is bounded open or compact. -/
theorem IsBoundedOpen.isBoundedOpenOrCompact (hs : IsBoundedOpen s) : IsBoundedOpenOrCompact s :=
  Or.inl hs

/-- Every compact subset is bounded open or compact. -/
theorem isBoundedOpenOrCompact_of_isCompact (hs : IsCompact s) : IsBoundedOpenOrCompact s :=
  Or.inr hs

/-- The empty set is bounded open or compact. -/
theorem isBoundedOpenOrCompact_empty : IsBoundedOpenOrCompact (∅ : Set X) :=
  isBoundedOpen_empty.isBoundedOpenOrCompact

/-- Every bounded open or compact subset is open or compact. -/
theorem IsBoundedOpenOrCompact.isOpenOrCompact (hs : IsBoundedOpenOrCompact s) :
    IsOpenOrCompact s :=
  hs.elim (fun h ↦ isOpenOrCompact_of_isOpen h.1) isOpenOrCompact_of_isCompact

/-- In a Hausdorff space, every bounded open or compact subset is open or closed. -/
theorem IsBoundedOpenOrCompact.isOpenOrClosed [T2Space X] (hs : IsBoundedOpenOrCompact s) :
    IsOpenOrClosed s :=
  hs.isOpenOrCompact.isOpenOrClosed

/-- In an $R_1$ space (in particular, any Hausdorff space), every bounded open or compact subset is
relatively compact. -/
theorem IsBoundedOpenOrCompact.isRelCompact [R1Space X] (hs : IsBoundedOpenOrCompact s) :
    IsRelCompact s :=
  hs.elim IsBoundedOpen.isRelCompact IsCompact.isRelCompact

/-- In a Hausdorff space, a subset is bounded open or compact if and only if it is open or closed
and relatively compact. -/
theorem isBoundedOpenOrCompact_iff_isOpenOrClosed_and_isRelCompact [T2Space X] :
    IsBoundedOpenOrCompact s ↔ IsOpenOrClosed s ∧ IsRelCompact s :=
  ⟨fun h ↦ ⟨h.isOpenOrClosed, h.isRelCompact⟩,
    fun ⟨hoc, hrc⟩ ↦ hoc.elim (fun ho ↦ IsBoundedOpen.isBoundedOpenOrCompact ⟨ho, hrc⟩)
      fun hc ↦ isBoundedOpenOrCompact_of_isCompact (hrc.isCompact_of_isClosed hc)⟩

/-- In a compact Hausdorff space, `IsBoundedOpenOrCompact s` coincides with `IsOpenOrClosed s`. -/
theorem isBoundedOpenOrCompact_iff_isOpenOrClosed [CompactSpace X] [T2Space X] :
    IsBoundedOpenOrCompact s ↔ IsOpenOrClosed s :=
  ⟨IsBoundedOpenOrCompact.isOpenOrClosed,
    fun h ↦ h.elim (fun ho ↦ IsBoundedOpen.isBoundedOpenOrCompact ⟨ho, isClosed_closure.isCompact⟩)
      fun hc ↦ isBoundedOpenOrCompact_of_isCompact hc.isCompact⟩

end SetFamilies

/-! ### Complementary connected components -/

section ComplComponents

variable {X : Type*} [TopologicalSpace X] {s B B₁ B₂ : Set X}

/-- Every member of `complComponents s` is preconnected. -/
theorem isPreconnected_of_mem_complComponents (hB : B ∈ complComponents s) : IsPreconnected B := by
  rcases mem_complComponents_iff.mp hB with ⟨x, -, rfl⟩
  exact isPreconnected_connectedComponentIn

/-- Every member of `complComponents s` is nonempty. -/
theorem nonempty_of_mem_complComponents (hB : B ∈ complComponents s) : B.Nonempty := by
  rcases mem_complComponents_iff.mp hB with ⟨x, hx, rfl⟩
  exact connectedComponentIn_nonempty_iff.mpr hx

/-- Every member of `complComponents s` is contained in $s^c$. -/
theorem subset_compl_of_mem_complComponents (hB : B ∈ complComponents s) : B ⊆ sᶜ := by
  rcases mem_complComponents_iff.mp hB with ⟨x, -, rfl⟩
  exact connectedComponentIn_subset sᶜ x

/-- Distinct members of `complComponents s` are disjoint. -/
theorem disjoint_of_mem_complComponents (hB₁ : B₁ ∈ complComponents s)
    (hB₂ : B₂ ∈ complComponents s) (hne : B₁ ≠ B₂) : Disjoint B₁ B₂ := by
  rcases mem_complComponents_iff.mp hB₁ with ⟨x₁, -, rfl⟩
  rcases mem_complComponents_iff.mp hB₂ with ⟨x₂, -, rfl⟩
  refine disjoint_left.mpr fun y hy₁ hy₂ ↦ hne ?_
  exact (connectedComponentIn_eq hy₁).trans (connectedComponentIn_eq hy₂).symm

/-- The complementary components of $s$ are pairwise disjoint. -/
theorem pairwiseDisjoint_complComponents (s : Set X) :
    (complComponents s).PairwiseDisjoint id :=
  fun _ hB₁ _ hB₂ hne ↦ disjoint_of_mem_complComponents hB₁ hB₂ hne

/-- The union of all complementary components of $s$ is $s^c$. -/
@[simp]
theorem sUnion_complComponents (s : Set X) : ⋃₀ complComponents s = sᶜ := by
  ext x
  constructor
  · rintro ⟨B, hB, hxB⟩
    exact subset_compl_of_mem_complComponents hB hxB
  · intro hx
    exact ⟨connectedComponentIn sᶜ x, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩

/-- There are finitely many complementary components of $s$ if and only if `ConnectedComponents ↥sᶜ`
is finite. -/
theorem finite_complComponents_iff (s : Set X) :
    (complComponents s).Finite ↔ Finite (ConnectedComponents ↥sᶜ) := by
  classical
  let f : ConnectedComponents ↥sᶜ → Set X :=
    fun c ↦ connectedComponentIn sᶜ (Quotient.out c).1
  have hf_inj : Injective f := by
    intro c₁ c₂ h
    have heq := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
      (Quotient.out c₁).2 (Quotient.out c₂).2).mpr h
    exact (Quotient.out_eq' c₁).symm.trans (heq.trans (Quotient.out_eq' c₂))
  have hf_range : range f = complComponents s := by
    ext B
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨(Quotient.out c).1, (Quotient.out c).2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      let c : ConnectedComponents ↥sᶜ := ConnectedComponents.mk ⟨x, hx⟩
      refine ⟨c, ?_⟩
      have hcoe : ((Quotient.out c : ↥sᶜ) : ConnectedComponents ↥sᶜ) =
          ConnectedComponents.mk ⟨x, hx⟩ :=
        Quotient.out_eq' c
      exact (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
        (Quotient.out c).2 hx).mp hcoe
  rw [← hf_range]
  exact finite_range_iff hf_inj

/-- The relatively compact (bounded) connected components of $s^c$. -/
@[expose] noncomputable def boundedComplComponents (s : Set X) : Set (Set X) :=
  {B ∈ complComponents s | IsRelCompact B}

/-- Explicit equational unfolding of `PaperLib.TopologicalSpace.boundedComplComponents`. -/
lemma boundedComplComponents_def (s : Set X) :
    boundedComplComponents s = {B ∈ complComponents s | IsRelCompact B} :=
  rfl

/-- A set belongs to `boundedComplComponents s` if and only if it is a relatively compact
complementary component of $s$. -/
@[grind =]
theorem mem_boundedComplComponents_iff :
    B ∈ boundedComplComponents s ↔ B ∈ complComponents s ∧ IsRelCompact B :=
  Iff.rfl

/-- The unbounded (non-relatively-compact) connected components of $s^c$. -/
@[expose] noncomputable def unboundedComplComponents (s : Set X) : Set (Set X) :=
  {B ∈ complComponents s | ¬ IsRelCompact B}

/-- Explicit equational unfolding of `PaperLib.TopologicalSpace.unboundedComplComponents`. -/
lemma unboundedComplComponents_def (s : Set X) :
    unboundedComplComponents s = {B ∈ complComponents s | ¬ IsRelCompact B} :=
  rfl

/-- A set belongs to `unboundedComplComponents s` if and only if it is an unbounded complementary
component of $s$. -/
@[grind =]
theorem mem_unboundedComplComponents_iff :
    B ∈ unboundedComplComponents s ↔ B ∈ complComponents s ∧ ¬ IsRelCompact B :=
  Iff.rfl

/-- The families of bounded and unbounded complementary components of $s$ are disjoint. -/
theorem disjoint_boundedComplComponents_unboundedComplComponents (s : Set X) :
    Disjoint (boundedComplComponents s) (unboundedComplComponents s) :=
  disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2

/-- The bounded and unbounded complementary components partition `complComponents s`. -/
@[simp]
theorem boundedComplComponents_union_unboundedComplComponents (s : Set X) :
    boundedComplComponents s ∪ unboundedComplComponents s = complComponents s := by
  ext B
  simp only [mem_union, mem_boundedComplComponents_iff, mem_unboundedComplComponents_iff]
  tauto

/-- The unions of the bounded and unbounded complementary components cover $s^c$. -/
@[simp]
theorem sUnion_boundedComplComponents_union_sUnion_unboundedComplComponents (s : Set X) :
    ⋃₀ boundedComplComponents s ∪ ⋃₀ unboundedComplComponents s = sᶜ := by
  rw [← sUnion_union, boundedComplComponents_union_unboundedComplComponents, sUnion_complComponents]

/-- The union of all bounded complementary components is disjoint from the union of all unbounded
complementary components. -/
theorem disjoint_sUnion_boundedComplComponents_sUnion_unboundedComplComponents (s : Set X) :
    Disjoint (⋃₀ boundedComplComponents s) (⋃₀ unboundedComplComponents s) := by
  refine disjoint_left.mpr ?_
  rintro x ⟨B₁, hB₁, hx₁⟩ ⟨B₂, hB₂, hx₂⟩
  by_cases h : B₁ = B₂
  · subst h
    exact hB₂.2 hB₁.2
  · exact disjoint_left.mp (disjoint_of_mem_complComponents hB₁.1 hB₂.1 h) hx₁ hx₂

end ComplComponents

/-! ### Semisolid sets, solid sets, and solid hulls -/

section SolidAndHull

variable {X : Type*} [TopologicalSpace X] {s t : Set X} {x y : X}

/-- A subset $s$ of a topological space $X$ is *semisolid* if $s$ is preconnected and its complement
$s^c$ has finitely many connected components. -/
@[expose] def IsSemisolid (s : Set X) : Prop :=
  IsPreconnected s ∧ Finite (ConnectedComponents ↥sᶜ)

/-- Explicit equational unfolding of `PaperLib.TopologicalSpace.IsSemisolid`. -/
lemma isSemisolid_def (s : Set X) :
    IsSemisolid s = (IsPreconnected s ∧ Finite (ConnectedComponents ↥sᶜ)) :=
  rfl

/-- A subset is semisolid if and only if it is preconnected and its complement has finitely many
connected components. -/
@[grind =]
theorem isSemisolid_iff :
    IsSemisolid s ↔ IsPreconnected s ∧ Finite (ConnectedComponents ↥sᶜ) :=
  Iff.rfl

/-- A semisolid subset is preconnected. -/
theorem IsSemisolid.isPreconnected (hs : IsSemisolid s) : IsPreconnected s :=
  hs.1

/-- The complement of a semisolid subset has finitely many connected components. -/
theorem IsSemisolid.finite_connectedComponents_compl (hs : IsSemisolid s) :
    Finite (ConnectedComponents ↥sᶜ) :=
  hs.2

/-- A semisolid subset has finitely many complementary components. -/
theorem IsSemisolid.finite_complComponents (hs : IsSemisolid s) : (complComponents s).Finite :=
  (finite_complComponents_iff s).mpr hs.2

/-- A subset is semisolid if and only if it is preconnected and `complComponents s` is finite. -/
theorem isSemisolid_iff_finite_complComponents :
    IsSemisolid s ↔ IsPreconnected s ∧ (complComponents s).Finite := by
  rw [isSemisolid_iff, finite_complComponents_iff]

/-- In a space with finitely many connected components, the empty set is semisolid. -/
theorem isSemisolid_empty [Finite (ConnectedComponents X)] : IsSemisolid (∅ : Set X) := by
  refine ⟨isPreconnected_empty, ?_⟩
  have heq : (∅ : Set X)ᶜ = univ := compl_empty
  rw [heq]
  classical
  refine Finite.of_surjective
    (fun c : ConnectedComponents X ↦
      ConnectedComponents.mk (⟨Quotient.out c, mem_univ _⟩ : ↥(univ : Set X)))
    fun c ↦ ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe c
  refine ⟨ConnectedComponents.mk x, ?_⟩
  rw [ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (mem_univ _) hx,
    connectedComponentIn_univ, connectedComponentIn_univ, ← ConnectedComponents.coe_eq_coe]
  exact Quotient.out_eq' (ConnectedComponents.mk x)

/-- In a preconnected space, `Set.univ` is semisolid. -/
theorem isSemisolid_univ [PreconnectedSpace X] : IsSemisolid (univ : Set X) := by
  refine ⟨isPreconnected_univ, ?_⟩
  have : IsEmpty ↥(univ : Set X)ᶜ := ⟨fun x ↦ x.2 (mem_univ x.1)⟩
  have : IsEmpty (ConnectedComponents ↥(univ : Set X)ᶜ) :=
    ConnectedComponents.isEmpty_iff_isEmpty.mpr inferInstance
  infer_instance

/-- A subset $s$ of a topological space $X$ is *solid* if $s$ is preconnected, $s^c$ is preconnected
whenever $X$ is compact, and every connected component of $s^c$ is non-relatively-compact whenever
$X$ is noncompact. -/
@[expose] def IsSolid (s : Set X) : Prop :=
  IsPreconnected s ∧
    (CompactSpace X → IsPreconnected sᶜ) ∧
    (NoncompactSpace X → ∀ x ∈ sᶜ, ¬ IsRelCompact (connectedComponentIn sᶜ x))

/-- Explicit equational unfolding of `PaperLib.TopologicalSpace.IsSolid`. -/
lemma isSolid_def (s : Set X) :
    IsSolid s =
      (IsPreconnected s ∧ (CompactSpace X → IsPreconnected sᶜ) ∧
        (NoncompactSpace X → ∀ x ∈ sᶜ, ¬ IsRelCompact (connectedComponentIn sᶜ x))) :=
  rfl

/-- Characterization of `PaperLib.TopologicalSpace.IsSolid` by its defining conditions. -/
@[grind =]
theorem isSolid_iff :
    IsSolid s ↔ IsPreconnected s ∧ (CompactSpace X → IsPreconnected sᶜ) ∧
      (NoncompactSpace X → ∀ x ∈ sᶜ, ¬ IsRelCompact (connectedComponentIn sᶜ x)) :=
  Iff.rfl

/-- In a compact space, a subset is solid if and only if both it and its complement are
preconnected. -/
theorem isSolid_iff_of_compactSpace [CompactSpace X] :
    IsSolid s ↔ IsPreconnected s ∧ IsPreconnected sᶜ := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1 inferInstance⟩, fun h ↦ ⟨h.1, fun _ ↦ h.2, fun hnc ↦ ?_⟩⟩
  exact False.elim (not_compactSpace_iff.mpr hnc inferInstance)

/-- In a noncompact space, a subset is solid if and only if it is preconnected and no connected
component of its complement is relatively compact. -/
theorem isSolid_iff_of_noncompactSpace [NoncompactSpace X] :
    IsSolid s ↔ IsPreconnected s ∧ ∀ x ∈ sᶜ, ¬ IsRelCompact (connectedComponentIn sᶜ x) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.2 inferInstance⟩, fun h ↦ ⟨h.1, fun hc ↦ ?_, fun _ ↦ h.2⟩⟩
  exact False.elim (not_compactSpace_iff.mpr inferInstance hc)

/-- A solid subset is preconnected. -/
theorem IsSolid.isPreconnected (hs : IsSolid s) : IsPreconnected s :=
  hs.1

/-- In a compact space, the complement of a solid subset is preconnected. -/
theorem IsSolid.isPreconnected_compl [CompactSpace X] (hs : IsSolid s) : IsPreconnected sᶜ :=
  hs.2.1 inferInstance

/-- In a noncompact space, no complementary component of a solid subset is relatively compact. -/
theorem IsSolid.not_isRelCompact_connectedComponentIn [NoncompactSpace X] (hs : IsSolid s)
    (hx : x ∈ sᶜ) : ¬ IsRelCompact (connectedComponentIn sᶜ x) :=
  hs.2.2 inferInstance x hx

/-- In a compact space, every solid subset is semisolid. -/
theorem IsSolid.isSemisolid_of_compactSpace [CompactSpace X] (hs : IsSolid s) : IsSemisolid s := by
  refine ⟨hs.1, ?_⟩
  have : PreconnectedSpace ↥sᶜ := isPreconnected_iff_preconnectedSpace.mp hs.isPreconnected_compl
  infer_instance

/-- In a compact space, the complement of a solid subset is solid. -/
theorem IsSolid.compl_of_compactSpace [CompactSpace X] (hs : IsSolid s) : IsSolid sᶜ :=
  isSolid_iff_of_compactSpace.mpr
    ⟨hs.isPreconnected_compl, by simpa only [compl_compl] using hs.isPreconnected⟩

/-- In a preconnected space, the empty set is solid. -/
theorem isSolid_empty [PreconnectedSpace X] : IsSolid (∅ : Set X) := by
  refine ⟨isPreconnected_empty, fun _ ↦ by simpa using isPreconnected_univ, fun hnc x _ hrc ↦ ?_⟩
  rw [compl_empty, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ,
    isRelCompact_iff, closure_univ] at hrc
  exact noncompact_univ X hrc

/-- In a preconnected space, `Set.univ` is solid. -/
theorem isSolid_univ [PreconnectedSpace X] : IsSolid (univ : Set X) :=
  ⟨isPreconnected_univ, fun _ ↦ by simpa using isPreconnected_empty,
    fun _ x hx ↦ False.elim (hx (mem_univ x))⟩

/-- The *solid hull* of a subset $s \subseteq X$ is the set of points whose connected component in
$s^c$ is relatively compact in $X$. Equivalently, it is the union of $s$ with all relatively
compact connected components of $s^c$. -/
@[expose] noncomputable def solidHull (s : Set X) : Set X :=
  {x | IsRelCompact (connectedComponentIn sᶜ x)}

/-- Explicit equational unfolding of `PaperLib.TopologicalSpace.solidHull`. -/
lemma solidHull_def (s : Set X) :
    solidHull s = {x | IsRelCompact (connectedComponentIn sᶜ x)} :=
  rfl

/-- A point belongs to `solidHull s` if and only if its connected component in $s^c$ is relatively
compact. -/
@[simp, grind =]
theorem mem_solidHull_iff : x ∈ solidHull s ↔ IsRelCompact (connectedComponentIn sᶜ x) :=
  Iff.rfl

/-- In an $R_0$ topological space (in particular, any $T_1$ or Hausdorff space), the solid hull
agrees with `TauCeti.filledHull` with respect to the bornology of relatively compact sets. -/
theorem solidHull_eq_filledHull [R0Space X] (s : Set X) :
    let : Bornology X := .relativelyCompact X
    solidHull s = TauCeti.filledHull s := by
  let : Bornology X := .relativelyCompact X
  ext x
  simp [mem_solidHull_iff, TauCeti.mem_filledHull_iff,
    Bornology.relativelyCompact.isBounded_iff, isRelCompact_iff]

/-- Membership in `solidHull s` is invariant across points in the same connected component of
$s^c$. -/
theorem mem_solidHull_iff_of_mem_connectedComponentIn (hy : y ∈ connectedComponentIn sᶜ x) :
    y ∈ solidHull s ↔ x ∈ solidHull s := by
  rw [mem_solidHull_iff, mem_solidHull_iff, connectedComponentIn_eq hy]

/-- Every subset is contained in its solid hull. -/
theorem subset_solidHull : s ⊆ solidHull s := fun x hx ↦ by
  simp [mem_solidHull_iff, connectedComponentIn_eq_empty (notMem_compl_iff.mpr hx)]

/-- The solid hull operator is monotone with respect to inclusion. -/
@[gcongr]
theorem solidHull_mono (hst : s ⊆ t) : solidHull s ⊆ solidHull t := fun _ hx ↦
  mem_solidHull_iff.mpr <|
    (mem_solidHull_iff.mp hx).mono (connectedComponentIn_mono _ (compl_subset_compl.mpr hst))

/-- The solid hull operator is idempotent unconditionally in every topological space. -/
@[simp]
theorem solidHull_idempotent (s : Set X) : solidHull (solidHull s) = solidHull s := by
  refine Subset.antisymm (fun x hx ↦ ?_) subset_solidHull
  by_contra hx'
  have hx's : x ∈ sᶜ := fun hxs ↦ hx' (subset_solidHull hxs)
  have hcomp : connectedComponentIn sᶜ x ⊆ (solidHull s)ᶜ := by
    intro y hy hyH
    exact hx' ((mem_solidHull_iff_of_mem_connectedComponentIn hy).mp hyH)
  have heq : connectedComponentIn (solidHull s)ᶜ x = connectedComponentIn sᶜ x :=
    (connectedComponentIn_mono x (compl_subset_compl.mpr subset_solidHull)).antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx's) hcomp)
  exact hx' (mem_solidHull_iff.mpr (heq ▸ mem_solidHull_iff.mp hx))

/-- In a compact space, the solid hull of any subset is the entire space `Set.univ`. -/
@[simp]
theorem solidHull_eq_univ_of_compactSpace [CompactSpace X] (s : Set X) :
    solidHull s = univ := by
  refine eq_univ_iff_forall.mpr fun x ↦ ?_
  rw [mem_solidHull_iff, isRelCompact_iff]
  exact isClosed_closure.isCompact

/-- In a noncompact space, a preconnected set equals its solid hull if and only if it is solid. -/
theorem solidHull_eq_self_iff_isSolid [NoncompactSpace X] (hs : IsPreconnected s) :
    solidHull s = s ↔ IsSolid s := by
  rw [isSolid_iff_of_noncompactSpace]
  constructor
  · intro heq
    refine ⟨hs, fun x hx hrc ↦ ?_⟩
    have hxH : x ∈ solidHull s := mem_solidHull_iff.mpr hrc
    exact hx (heq ▸ hxH)
  · rintro ⟨-, h⟩
    refine Subset.antisymm (fun x hx ↦ ?_) subset_solidHull
    by_contra hxc
    exact h x hxc (mem_solidHull_iff.mp hx)

/-- In a noncompact space, every solid set equals its own solid hull. -/
theorem IsSolid.solidHull_eq [NoncompactSpace X] (hs : IsSolid s) : solidHull s = s :=
  (solidHull_eq_self_iff_isSolid hs.isPreconnected).mpr hs

/-- The solid hull of $s$ is the union of $s$ and all bounded complementary components of $s$. -/
theorem solidHull_eq_union_sUnion_boundedComplComponents (s : Set X) :
    solidHull s = s ∪ ⋃₀ boundedComplComponents s := by
  ext x
  constructor
  · intro hx
    by_cases hxs : x ∈ s
    · exact Or.inl hxs
    · exact Or.inr ⟨connectedComponentIn sᶜ x,
        ⟨⟨x, hxs, rfl⟩, mem_solidHull_iff.mp hx⟩, mem_connectedComponentIn hxs⟩
  · rintro (hxs | ⟨B, ⟨⟨y, _, rfl⟩, hB⟩, hxB⟩)
    · exact subset_solidHull hxs
    · exact (mem_solidHull_iff_of_mem_connectedComponentIn hxB).mpr (mem_solidHull_iff.mpr hB)

/-- Every subset is disjoint from the union of its bounded complementary components. -/
theorem disjoint_self_sUnion_boundedComplComponents (s : Set X) :
    Disjoint s (⋃₀ boundedComplComponents s) := by
  refine disjoint_left.mpr ?_
  rintro x hx ⟨B, hB, hxB⟩
  exact subset_compl_of_mem_complComponents hB.1 hxB hx

/-- In a preconnected noncompact space, the solid hull of the empty set is empty. -/
@[simp]
theorem solidHull_empty_of_noncompactSpace [PreconnectedSpace X] [NoncompactSpace X] :
    solidHull (∅ : Set X) = ∅ :=
  isSolid_empty.solidHull_eq

/-- The solid hull of `Set.univ` is `Set.univ`. -/
@[simp]
theorem solidHull_univ : solidHull (univ : Set X) = univ :=
  eq_univ_of_univ_subset subset_solidHull

end SolidAndHull

/-! ### Finite unions of compact connected sets -/

section FiniteCompactConnected

variable {X : Type*} [TopologicalSpace X] {s t : Set X}

/-- A subset $s$ of a topological space $X$ belongs to the collection $\mathscr{K}_0(X)$ of
finite compact-connected sets if $s$ is compact and has finitely many connected components. -/
@[expose] def IsFiniteCompactConnected (s : Set X) : Prop :=
  IsCompact s ∧ Finite (ConnectedComponents s)

/-- Explicit equational unfolding of `PaperLib.TopologicalSpace.IsFiniteCompactConnected`. -/
lemma isFiniteCompactConnected_def (s : Set X) :
    IsFiniteCompactConnected s = (IsCompact s ∧ Finite (ConnectedComponents s)) :=
  rfl

/-- A subset satisfies `IsFiniteCompactConnected` if and only if it is compact and has finitely many
connected components. -/
@[grind =]
theorem isFiniteCompactConnected_iff :
    IsFiniteCompactConnected s ↔ IsCompact s ∧ Finite (ConnectedComponents s) :=
  Iff.rfl

/-- A set in `IsFiniteCompactConnected` is compact. -/
theorem IsFiniteCompactConnected.isCompact (hs : IsFiniteCompactConnected s) : IsCompact s :=
  hs.1

/-- A set in `IsFiniteCompactConnected` has finitely many connected components. -/
theorem IsFiniteCompactConnected.finite_connectedComponents (hs : IsFiniteCompactConnected s) :
    Finite (ConnectedComponents s) :=
  hs.2

/-- The empty set satisfies `IsFiniteCompactConnected`. -/
theorem isFiniteCompactConnected_empty : IsFiniteCompactConnected (∅ : Set X) := by
  refine ⟨isCompact_empty, ?_⟩
  have : IsEmpty (∅ : Set X) := ⟨fun x ↦ x.2⟩
  have : IsEmpty (ConnectedComponents (∅ : Set X)) :=
    ConnectedComponents.isEmpty_iff_isEmpty.mpr inferInstance
  infer_instance

/-- Every compact preconnected subset satisfies `IsFiniteCompactConnected`. -/
theorem isFiniteCompactConnected_of_isCompact_of_isPreconnected (hs : IsCompact s)
    (hsc : IsPreconnected s) : IsFiniteCompactConnected s := by
  refine ⟨hs, ?_⟩
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hsc
  infer_instance

private lemma image_preimage_connectedComponents_mk {s : Set X} {x : X} (hx : x ∈ s) :
    ((↑) : s → X) '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (⟨x, hx⟩ : s)}) =
      connectedComponentIn s x := by
  rw [connectedComponents_preimage_singleton, ← connectedComponentIn_eq_image hx]

/-- A set in `IsFiniteCompactConnected` has finitely many connected components in the ambient
space. -/
theorem IsFiniteCompactConnected.finite_connectedComponentIn_image
    (hs : IsFiniteCompactConnected s) : (connectedComponentIn s '' s).Finite := by
  have hfin : Finite (ConnectedComponents s) := hs.2
  have himg : connectedComponentIn s '' s =
      range fun c : ConnectedComponents s ↦
        ((↑) : s → X) '' (ConnectedComponents.mk ⁻¹' {c}) := by
    ext A
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨ConnectedComponents.mk ⟨x, hx⟩, image_preimage_connectedComponents_mk hx⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe c
      exact ⟨x, hx, (image_preimage_connectedComponents_mk hx).symm⟩
  rw [himg]
  exact finite_range _

private lemma finite_connectedComponents_of_finite_connectedComponentIn_image {s : Set X}
    (hfin : (connectedComponentIn s '' s).Finite) : Finite (ConnectedComponents s) := by
  classical
  let j : ConnectedComponents s → Set X := fun c ↦ connectedComponentIn s (Quotient.out c).1
  have hj : Injective j := by
    intro c₁ c₂ h
    have heq := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
      (Quotient.out c₁).2 (Quotient.out c₂).2).mpr h
    exact (Quotient.out_eq' c₁).symm.trans (heq.trans (Quotient.out_eq' c₂))
  have hrange : (range j).Finite := hfin.subset <| by
    rintro _ ⟨c, rfl⟩
    exact ⟨(Quotient.out c).1, (Quotient.out c).2, rfl⟩
  exact (finite_range_iff hj).mp hrange

/-- A compact subset has finitely many connected components if and only if it is a finite
pairwise-disjoint union of compact connected sets. -/
theorem isFiniteCompactConnected_iff_exists_finset_isConnected :
    IsFiniteCompactConnected s ↔
      ∃ F : Finset (Set X), (F : Set (Set X)).PairwiseDisjoint id ∧
        (∀ k ∈ F, IsCompact k ∧ IsConnected k) ∧ s = ⋃ k ∈ F, k := by
  classical
  constructor
  · intro hs
    have : Fintype (ConnectedComponents s) := @Fintype.ofFinite _ hs.2
    let compImg : ConnectedComponents s → Set X :=
      fun c ↦ ((↑) : s → X) '' (ConnectedComponents.mk ⁻¹' {c})
    have hcompImg_compact : ∀ c, IsCompact (compImg c) := fun c ↦ by
      have : CompactSpace s := isCompact_iff_compactSpace.mp hs.1
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      dsimp only [compImg]
      rw [connectedComponents_preimage_singleton]
      exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
    have hcompImg_conn : ∀ c, IsConnected (compImg c) := fun c ↦ by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      dsimp only [compImg]
      rw [connectedComponents_preimage_singleton]
      exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
    refine ⟨Finset.univ.image compImg, ?_, ?_, ?_⟩
    · intro k₁ hk₁ k₂ hk₂ hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hk₁) with ⟨c₁, -, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hk₂) with ⟨c₂, -, rfl⟩
      refine disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
      rcases hx₁ with ⟨y₁, hy₁, rfl⟩
      rcases hx₂ with ⟨y₂, hy₂, hy⟩
      have heq : y₁ = y₂ := Subtype.ext hy.symm
      exact congrArg compImg (hy₁.symm.trans (heq ▸ hy₂))
    · intro k hk
      rcases Finset.mem_image.mp hk with ⟨c, -, rfl⟩
      exact ⟨hcompImg_compact c, hcompImg_conn c⟩
    · ext x
      simp only [mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and, exists_prop, compImg]
      constructor
      · intro hx
        exact ⟨_, ⟨ConnectedComponents.mk ⟨x, hx⟩, rfl⟩, ⟨⟨x, hx⟩, rfl, rfl⟩⟩
      · rintro ⟨_, ⟨c, rfl⟩, y, -, rfl⟩
        exact y.2
  · rintro ⟨F, -, hF, rfl⟩
    refine ⟨F.isCompact_biUnion fun k hk ↦ (hF k hk).1, ?_⟩
    refine finite_connectedComponents_of_finite_connectedComponentIn_image ?_
    have heq : (⋃ k ∈ F, k) = ⋃₀ (F : Set (Set X)) := by
      rw [sUnion_eq_biUnion]
      rfl
    rw [heq]
    exact (Finset.finite_toSet F).image_connectedComponentIn_sUnion
      (fun k hk ↦ (hF k hk).2.isPreconnected) subset_rfl

/-- A compact subset has finitely many connected components if and only if it is a finite
pairwise-disjoint union of compact preconnected sets. -/
theorem isFiniteCompactConnected_iff_exists_finset :
    IsFiniteCompactConnected s ↔
      ∃ F : Finset (Set X), (F : Set (Set X)).PairwiseDisjoint id ∧
        (∀ k ∈ F, IsCompact k ∧ IsPreconnected k) ∧ s = ⋃ k ∈ F, k := by
  classical
  constructor
  · intro hs
    rcases isFiniteCompactConnected_iff_exists_finset_isConnected.mp hs with
      ⟨F, hdisj, hF, rfl⟩
    exact ⟨F, hdisj, fun k hk ↦ ⟨(hF k hk).1, (hF k hk).2.isPreconnected⟩, rfl⟩
  · rintro ⟨F, -, hF, rfl⟩
    refine ⟨F.isCompact_biUnion fun k hk ↦ (hF k hk).1, ?_⟩
    refine finite_connectedComponents_of_finite_connectedComponentIn_image ?_
    have heq : (⋃ k ∈ F, k) = ⋃₀ (F : Set (Set X)) := by
      rw [sUnion_eq_biUnion]
      rfl
    rw [heq]
    exact (Finset.finite_toSet F).image_connectedComponentIn_sUnion
      (fun k hk ↦ (hF k hk).2) subset_rfl

/-- The union of two sets in `IsFiniteCompactConnected` belongs to `IsFiniteCompactConnected`. -/
theorem IsFiniteCompactConnected.union (hs : IsFiniteCompactConnected s)
    (ht : IsFiniteCompactConnected t) : IsFiniteCompactConnected (s ∪ t) := by
  classical
  rcases isFiniteCompactConnected_iff_exists_finset.mp hs with ⟨Fs, -, hFs, rfl⟩
  rcases isFiniteCompactConnected_iff_exists_finset.mp ht with ⟨Ft, -, hFt, rfl⟩
  refine ⟨(Fs.isCompact_biUnion fun k hk ↦ (hFs k hk).1).union
    (Ft.isCompact_biUnion fun k hk ↦ (hFt k hk).1), ?_⟩
  refine finite_connectedComponents_of_finite_connectedComponentIn_image ?_
  have heq : (⋃ k ∈ Fs, k) ∪ (⋃ k ∈ Ft, k) = ⋃₀ ↑(Fs ∪ Ft) := by
    rw [sUnion_eq_biUnion]
    ext x
    simp only [mem_union, mem_iUnion, Finset.mem_coe, Finset.mem_union, exists_prop]
    exact ⟨fun | .inl ⟨i, hi, hxi⟩ => ⟨i, .inl hi, hxi⟩ | .inr ⟨i, hi, hxi⟩ => ⟨i, .inr hi, hxi⟩,
      fun | ⟨i, .inl hi, hxi⟩ => .inl ⟨i, hi, hxi⟩ | ⟨i, .inr hi, hxi⟩ => .inr ⟨i, hi, hxi⟩⟩
  rw [heq]
  refine (Finset.finite_toSet (Fs ∪ Ft)).image_connectedComponentIn_sUnion (fun k hk ↦ ?_)
    subset_rfl
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hk) with hk | hk
  · exact (hFs k hk).2
  · exact (hFt k hk).2

/-- The disjoint union of two sets in `IsFiniteCompactConnected` belongs to
`IsFiniteCompactConnected`. -/
theorem IsFiniteCompactConnected.union_of_disjoint (hs : IsFiniteCompactConnected s)
    (ht : IsFiniteCompactConnected t) (hst : Disjoint s t) :
    IsFiniteCompactConnected (s ∪ t) := by
  classical
  rcases isFiniteCompactConnected_iff_exists_finset.mp hs with ⟨Fs, hFs_disj, hFs, rfl⟩
  rcases isFiniteCompactConnected_iff_exists_finset.mp ht with ⟨Ft, hFt_disj, hFt, rfl⟩
  refine isFiniteCompactConnected_iff_exists_finset.mpr ⟨Fs ∪ Ft, ?_, ?_, ?_⟩
  · intro k₁ hk₁ k₂ hk₂ hne
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hk₁) with hk₁ | hk₁ <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hk₂) with hk₂ | hk₂
    · exact hFs_disj hk₁ hk₂ hne
    · exact hst.mono (subset_biUnion_of_mem hk₁) (subset_biUnion_of_mem hk₂)
    · exact (hst.mono (subset_biUnion_of_mem hk₂) (subset_biUnion_of_mem hk₁)).symm
    · exact hFt_disj hk₁ hk₂ hne
  · intro k hk
    rcases Finset.mem_union.mp hk with hk | hk
    · exact hFs k hk
    · exact hFt k hk
  · ext x
    simp only [mem_union, mem_iUnion, Finset.mem_union, exists_prop]
    exact ⟨fun | .inl ⟨i, hi, hxi⟩ => ⟨i, .inl hi, hxi⟩ | .inr ⟨i, hi, hxi⟩ => ⟨i, .inr hi, hxi⟩,
      fun | ⟨i, .inl hi, hxi⟩ => .inl ⟨i, hi, hxi⟩ | ⟨i, .inr hi, hxi⟩ => .inr ⟨i, hi, hxi⟩⟩

/-- A finite indexed union of sets in `IsFiniteCompactConnected` belongs to
`IsFiniteCompactConnected`. -/
theorem IsFiniteCompactConnected.biUnion {ι : Type*} {f : ι → Set X} {u : Finset ι}
    (h : ∀ i ∈ u, IsFiniteCompactConnected (f i)) :
    IsFiniteCompactConnected (⋃ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simpa using isFiniteCompactConnected_empty
  | @insert a u _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self a u)).union
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

end FiniteCompactConnected

/-! ### Examples on $\mathbb{R}$ -/

section Witnesses

/-- The closed unit interval $[0, 1]$ is a solid subset of $\mathbb{R}$. -/
theorem isSolid_Icc_real : IsSolid (Icc (0 : ℝ) 1) := by
  rw [isSolid_iff_of_noncompactSpace]
  refine ⟨isPreconnected_Icc, fun x hx hrc ↦ ?_⟩
  rw [mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
  rcases hx with hlt | hgt
  · have hcomp := TauCeti.connectedComponentIn_compl_Icc_eq_Iio (zero_le_one' ℝ) hlt
    rw [hcomp, isRelCompact_iff, closure_Iio] at hrc
    rcases hrc.bddBelow with ⟨m, hm⟩
    exact not_lt_of_ge (hm (mem_Iic.mpr (min_le_right (m - 1) 0)))
      (lt_of_le_of_lt (min_le_left (m - 1) 0) (sub_one_lt m))
  · have hlt : (1 : ℝ) < x := not_le.mp hgt
    have hcomp := TauCeti.connectedComponentIn_compl_Icc_eq_Ioi (zero_le_one' ℝ) hlt
    rw [hcomp, isRelCompact_iff, closure_Ioi] at hrc
    rcases hrc.bddAbove with ⟨M, hM⟩
    exact not_lt_of_ge (hM (mem_Ici.mpr (le_max_right (M + 1) 1)))
      (lt_of_lt_of_le (lt_add_one M) (le_max_left (M + 1) 1))

/-- The open unit interval $(0, 1)$ is a bounded open subset of $\mathbb{R}$. -/
theorem isBoundedOpen_Ioo_real : IsBoundedOpen (Ioo (0 : ℝ) 1) := by
  refine ⟨isOpen_Ioo, ?_⟩
  rw [isRelCompact_iff, closure_Ioo zero_ne_one]
  exact isCompact_Icc

/-- The two-point set $\{0, 2\} \subseteq \mathbb{R}$ is not solid (and not preconnected). -/
theorem not_isSolid_pair_real : ¬ IsSolid ({0, 2} : Set ℝ) := by
  intro hs
  have hpre := hs.isPreconnected
  obtain ⟨x, -, hx₁, hx₂⟩ := hpre (Iio 1) (Ioi 1) isOpen_Iio isOpen_Ioi
    (fun y hy ↦ by
      rcases hy with rfl | rfl
      · exact Or.inl (by norm_num)
      · exact Or.inr (by norm_num))
    ⟨0, Or.inl rfl, by norm_num⟩ ⟨2, Or.inr rfl, by norm_num⟩
  exact lt_asymm hx₁ hx₂

/-- The two-point set $\{0, 2\} \subseteq \mathbb{R}$ belongs to `IsFiniteCompactConnected`. -/
theorem isFiniteCompactConnected_pair_real : IsFiniteCompactConnected ({0, 2} : Set ℝ) := by
  refine ⟨(finite_singleton 2 |>.insert 0).isCompact, ?_⟩
  have : Finite ({0, 2} : Set ℝ) := (finite_singleton 2 |>.insert 0).to_subtype
  exact Finite.of_surjective _ ConnectedComponents.surjective_coe

end Witnesses

end PaperLib.TopologicalSpace
