module

public import Mathlib.ModelTheory.Types
public import Mathlib.Topology.Basic

/-!
# Type-Definable Subsets, Logic Topology, and Parameter Type Equivalence

This file develops first-order type-definable subsets of Cartesian powers `α → M` over a
parameter set `A : Set M` in a structure `M` for a first-order language `L`, the closed-set
logic topology whose closed sets are the `A`-type-definable subsets, the parameter
type-equivalence setoid identifying tuples indistinguishable by `A`-definable sets, its bridge
to `FirstOrder.Language.Theory.typeOf` over `∅`, and concrete separation and nontriviality
witnesses on `Fin 3` over `FirstOrder.Language.empty`.

## Main definitions

* `PaperLib.FirstOrder.Language.IsTypeDefinable`: predicate asserting that `S : Set (α → M)` is
  an intersection of `A`-definable subsets.
* `PaperLib.FirstOrder.Language.typeDefinableTopology`: topology on `α → M` whose closed sets
  are the `A`-type-definable subsets.
* `PaperLib.FirstOrder.Language.typeEquivSetoid`: equivalence relation on `α → M` identifying
  tuples that belong to the same `A`-definable sets.

## Main results

* `PaperLib.FirstOrder.Language.isTypeDefinable_iff_sInter_definable` and
  `PaperLib.FirstOrder.Language.isTypeDefinable_iff_exists_formula_set`: closure and
  formula-set characterizations of `A`-type-definable subsets.
* `PaperLib.FirstOrder.Language.isClosed_typeDefinableTopology_iff`,
  `PaperLib.FirstOrder.Language.isOpen_typeDefinableTopology_iff`, and
  `PaperLib.Set.Definable.isClopen_typeDefinableTopology`: closed, open, and clopen sets in the
  type-definable logic topology.
* `PaperLib.FirstOrder.Language.typeEquivSetoid_iff_forall_formula`,
  `PaperLib.FirstOrder.Language.Theory.typeOf_eq_iff_typeEquivSetoid_empty`, and
  `PaperLib.FirstOrder.Language.Theory.ker_typeOf_eq_typeEquivSetoid_empty`: syntactic
  characterization of parameter type equivalence and its identification with the kernel of
  `T.typeOf` over `∅`.
* `PaperLib.FirstOrder.Language.isTypeDefinable_empty_diagonal_finThree` and
  `PaperLib.FirstOrder.Language.not_isTypeDefinable_empty_singleton_zero_finThree`: concrete
  positive and automorphism-based negative separation witnesses over `FirstOrder.Language.empty`
  on `Fin 3`.

## References

* Katrin Tent and Martin Ziegler, *A Course in Model Theory*, Cambridge University Press, 2012,
  DOI `10.1017/CBO9781139015417`.
* Wilfrid Hodges, *A Shorter Model Theory*, Cambridge University Press, 1997,
  ISBN `0521587131`.
* Ludomir Newelski, *Topological dynamics of definable group actions*, The Journal of Symbolic
  Logic, 2009, DOI `10.2178/jsl/1231082302`.
* Ludomir Newelski, *Bounded orbits and measures on a group*, Israel Journal of Mathematics,
  2011, DOI `10.1007/s11856-011-0081-x`.
-/

public section

universe u v w u₁

namespace PaperLib

open _root_.FirstOrder _root_.FirstOrder.Language

namespace FirstOrder.Language

section IsTypeDefinable

variable (L : _root_.FirstOrder.Language.{u, v}) {M : Type w} [L.Structure M] (A : Set M)
  {B : Set M} {α : Type u₁}

/-- A subset `S : Set (α → M)` is type-definable over `A : Set M` in the language `L` if it is
the intersection of a family of `A`-definable subsets of `α → M`. -/
def IsTypeDefinable (S : Set (α → M)) : Prop :=
  ∃ 𝒟 : Set (Set (α → M)), (∀ D ∈ 𝒟, A.Definable L D) ∧ S = ⋂₀ 𝒟

variable {L A}

/-- Logical characterization of `PaperLib.FirstOrder.Language.IsTypeDefinable` as an
intersection of `A`-definable subsets. -/
@[grind =]
theorem isTypeDefinable_iff {S : Set (α → M)} :
    IsTypeDefinable L A S ↔
      ∃ 𝒟 : Set (Set (α → M)), (∀ D ∈ 𝒟, A.Definable L D) ∧ S = ⋂₀ 𝒟 :=
  Iff.rfl

/-- Every `A`-definable subset of `α → M` is `A`-type-definable. -/
theorem IsTypeDefinable.of_definable {D : Set (α → M)} (hD : A.Definable L D) :
    IsTypeDefinable L A D :=
  ⟨{D}, fun _ h ↦ h ▸ hD, (Set.sInter_singleton D).symm⟩

/-- Type-definability is monotone in the parameter set `A`. -/
theorem IsTypeDefinable.mono {S : Set (α → M)} (hS : IsTypeDefinable L A S) (hAB : A ⊆ B) :
    IsTypeDefinable L B S := by
  rcases hS with ⟨𝒟, h𝒟, rfl⟩
  exact ⟨𝒟, fun D hD ↦ (h𝒟 D hD).mono hAB, rfl⟩

/-- A subset `S : Set (α → M)` is `A`-type-definable if and only if it equals the intersection
of all `A`-definable sets containing `S`. -/
theorem isTypeDefinable_iff_sInter_definable {S : Set (α → M)} :
    IsTypeDefinable L A S ↔ S = ⋂₀ {D : Set (α → M) | A.Definable L D ∧ S ⊆ D} := by
  constructor
  · rintro ⟨𝒟, h𝒟, rfl⟩
    apply Set.Subset.antisymm
    · exact Set.subset_sInter fun _ hD ↦ hD.2
    · exact Set.sInter_subset_sInter fun D hD ↦ ⟨h𝒟 D hD, Set.sInter_subset_of_mem hD⟩
  · intro hS
    exact ⟨{D : Set (α → M) | A.Definable L D ∧ S ⊆ D}, fun _ hD ↦ hD.1, hS⟩

/-- A subset `S : Set (α → M)` is `A`-type-definable if and only if it is the common locus of a
set of `L[[A]]`-formulas in variables `α`. -/
theorem isTypeDefinable_iff_exists_formula_set {S : Set (α → M)} :
    IsTypeDefinable L A S ↔
      ∃ Φ : Set (L[[A]].Formula α), S = {x : α → M | ∀ φ ∈ Φ, φ.Realize x} := by
  constructor
  · rintro ⟨𝒟, h𝒟, rfl⟩
    refine ⟨{φ : L[[A]].Formula α | Set.ofPred φ.Realize ∈ 𝒟}, ?_⟩
    ext x
    simp only [Set.mem_sInter, Set.mem_ofPred_eq]
    constructor
    · intro hx φ hφ
      exact hx (Set.ofPred φ.Realize) hφ
    · intro hx D hD
      obtain ⟨φ, rfl⟩ := h𝒟 D hD
      exact hx φ hD
  · rintro ⟨Φ, rfl⟩
    refine ⟨(fun φ : L[[A]].Formula α ↦ Set.ofPred φ.Realize) '' Φ, ?_, ?_⟩
    · rintro _ ⟨φ, _, rfl⟩
      exact ⟨φ, rfl⟩
    · ext x
      simp only [Set.mem_ofPred_eq, Set.mem_sInter, Set.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]

variable (L A)

/-- The empty subset of `α → M` is `A`-type-definable. -/
@[simp]
theorem isTypeDefinable_empty : IsTypeDefinable L A (∅ : Set (α → M)) :=
  IsTypeDefinable.of_definable Set.definable_empty

/-- The whole space `Set.univ : Set (α → M)` is `A`-type-definable. -/
@[simp]
theorem isTypeDefinable_univ : IsTypeDefinable L A (Set.univ : Set (α → M)) :=
  IsTypeDefinable.of_definable Set.definable_univ

/-- Arbitrary set intersections of `A`-type-definable subsets are `A`-type-definable. -/
theorem isTypeDefinable_sInter {𝒜 : Set (Set (α → M))}
    (h𝒜 : ∀ S ∈ 𝒜, IsTypeDefinable L A S) :
    IsTypeDefinable L A (⋂₀ 𝒜) := by
  refine ⟨{D : Set (α → M) | A.Definable L D ∧ ∃ S ∈ 𝒜, S ⊆ D}, fun _ hD ↦ hD.1, ?_⟩
  apply Set.Subset.antisymm
  · refine Set.subset_sInter fun D ⟨_, S, hS, hSD⟩ ↦ ?_
    exact (Set.sInter_subset_of_mem hS).trans hSD
  · refine Set.subset_sInter fun S hS ↦ ?_
    rcases h𝒜 S hS with ⟨𝒟, h𝒟, hS_eq⟩
    rw [hS_eq]
    refine Set.sInter_subset_sInter fun D hD ↦ ⟨h𝒟 D hD, S, hS, ?_⟩
    rw [hS_eq]
    exact Set.sInter_subset_of_mem hD

/-- Arbitrary indexed intersections of `A`-type-definable subsets are `A`-type-definable. -/
theorem isTypeDefinable_iInter {ι : Sort*} {f : ι → Set (α → M)}
    (hf : ∀ i, IsTypeDefinable L A (f i)) :
    IsTypeDefinable L A (⋂ i, f i) :=
  isTypeDefinable_sInter L A (Set.forall_mem_range.2 hf)

variable {L A}

/-- Binary intersections of `A`-type-definable subsets are `A`-type-definable. -/
theorem IsTypeDefinable.inter {S₁ S₂ : Set (α → M)} (h₁ : IsTypeDefinable L A S₁)
    (h₂ : IsTypeDefinable L A S₂) : IsTypeDefinable L A (S₁ ∩ S₂) := by
  rcases h₁ with ⟨𝒟₁, h𝒟₁, rfl⟩
  rcases h₂ with ⟨𝒟₂, h𝒟₂, rfl⟩
  refine ⟨𝒟₁ ∪ 𝒟₂, ?_, (Set.sInter_union 𝒟₁ 𝒟₂).symm⟩
  rintro D (hD | hD)
  · exact h𝒟₁ D hD
  · exact h𝒟₂ D hD

/-- Binary unions of `A`-type-definable subsets are `A`-type-definable. -/
theorem IsTypeDefinable.union {S₁ S₂ : Set (α → M)} (h₁ : IsTypeDefinable L A S₁)
    (h₂ : IsTypeDefinable L A S₂) : IsTypeDefinable L A (S₁ ∪ S₂) := by
  rcases h₁ with ⟨𝒟₁, h𝒟₁, rfl⟩
  rcases h₂ with ⟨𝒟₂, h𝒟₂, rfl⟩
  refine ⟨{D : Set (α → M) | ∃ D₁ ∈ 𝒟₁, ∃ D₂ ∈ 𝒟₂, D = D₁ ∪ D₂}, ?_, ?_⟩
  · rintro _ ⟨D₁, hD₁, D₂, hD₂, rfl⟩
    exact (h𝒟₁ D₁ hD₁).union (h𝒟₂ D₂ hD₂)
  · ext x
    simp only [Set.mem_union, Set.mem_sInter, Set.mem_ofPred_eq]
    constructor
    · rintro (hx₁ | hx₂) _ ⟨D₁, hD₁, D₂, hD₂, rfl⟩
      · exact Or.inl (hx₁ D₁ hD₁)
      · exact Or.inr (hx₂ D₂ hD₂)
    · intro hx
      by_cases hx₁ : ∀ D₁ ∈ 𝒟₁, x ∈ D₁
      · exact Or.inl hx₁
      · obtain ⟨D₁, hD₁⟩ := Classical.not_forall.1 hx₁
        obtain ⟨hD₁_mem, hxD₁⟩ := Classical.not_imp.1 hD₁
        refine Or.inr fun D₂ hD₂ ↦ ?_
        have hxU : x ∈ D₁ ∪ D₂ := hx (D₁ ∪ D₂) ⟨D₁, hD₁_mem, D₂, hD₂, rfl⟩
        exact hxU.resolve_left hxD₁

end IsTypeDefinable

section Topology

/-- The type-definable logic topology on `α → M` over `A : Set M`, whose closed sets are
precisely the `A`-type-definable subsets of `α → M`. -/
@[instance_reducible]
def typeDefinableTopology (L : _root_.FirstOrder.Language.{u, v}) (M : Type w) [L.Structure M]
    (A : Set M) (α : Type u₁) : TopologicalSpace (α → M) :=
  TopologicalSpace.ofClosed {F : Set (α → M) | IsTypeDefinable L A F}
    (isTypeDefinable_empty L A)
    (fun _ h𝒜 ↦ isTypeDefinable_sInter L A h𝒜)
    (fun _ h₁ _ h₂ ↦ h₁.union h₂)

/-- A subset `U : Set (α → M)` is open in `typeDefinableTopology L M A α` if and only if its
complement `Uᶜ` is `A`-type-definable. -/
@[simp]
theorem isOpen_typeDefinableTopology_iff {L : _root_.FirstOrder.Language.{u, v}} {M : Type w}
    [L.Structure M] {A : Set M} {α : Type u₁} {U : Set (α → M)} :
    @IsOpen (α → M) (typeDefinableTopology L M A α) U ↔ IsTypeDefinable L A Uᶜ :=
  Iff.rfl

/-- A subset `F : Set (α → M)` is closed in `typeDefinableTopology L M A α` if and only if `F`
is `A`-type-definable. -/
theorem isClosed_typeDefinableTopology_iff {L : _root_.FirstOrder.Language.{u, v}} {M : Type w}
    [L.Structure M] {A : Set M} {α : Type u₁} {F : Set (α → M)} :
    @IsClosed (α → M) (typeDefinableTopology L M A α) F ↔ IsTypeDefinable L A F := by
  rw [← @isOpen_compl_iff _ F (typeDefinableTopology L M A α),
    isOpen_typeDefinableTopology_iff, compl_compl]

end Topology

end FirstOrder.Language

section SetDefinable

variable {L : _root_.FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M] {A : Set M}
  {α : Type u₁}

/-- Every `A`-definable subset of `α → M` is closed in `typeDefinableTopology L M A α`. -/
theorem Set.Definable.isClosed_typeDefinableTopology {D : Set (α → M)} (hD : A.Definable L D) :
    @IsClosed (α → M) (FirstOrder.Language.typeDefinableTopology L M A α) D :=
  (FirstOrder.Language.isClosed_typeDefinableTopology_iff (L := L) (A := A)).2
    (FirstOrder.Language.IsTypeDefinable.of_definable hD)

/-- Every `A`-definable subset of `α → M` is open in `typeDefinableTopology L M A α`. -/
theorem Set.Definable.isOpen_typeDefinableTopology {D : Set (α → M)} (hD : A.Definable L D) :
    @IsOpen (α → M) (FirstOrder.Language.typeDefinableTopology L M A α) D :=
  (FirstOrder.Language.isOpen_typeDefinableTopology_iff (L := L) (A := A)).2
    (FirstOrder.Language.IsTypeDefinable.of_definable hD.compl)

/-- Every `A`-definable subset of `α → M` is clopen in `typeDefinableTopology L M A α`. -/
theorem Set.Definable.isClopen_typeDefinableTopology {D : Set (α → M)} (hD : A.Definable L D) :
    @IsClopen (α → M) (FirstOrder.Language.typeDefinableTopology L M A α) D :=
  ⟨Set.Definable.isClosed_typeDefinableTopology hD,
    Set.Definable.isOpen_typeDefinableTopology hD⟩

end SetDefinable

namespace FirstOrder.Language

section TypeEquivSetoid

/-- The parameter type-equivalence setoid on `α → M` over `A : Set M`, relating two tuples when
they belong to exactly the same `A`-definable subsets of `α → M`. -/
def typeEquivSetoid (L : _root_.FirstOrder.Language.{u, v}) (M : Type w) [L.Structure M]
    (A : Set M) (α : Type u₁) : Setoid (α → M) where
  r x y := ∀ D : Set (α → M), A.Definable L D → (x ∈ D ↔ y ∈ D)
  iseqv :=
    { refl := fun _ _ _ ↦ Iff.rfl
      symm := fun h D hD ↦ (h D hD).symm
      trans := fun h₁ h₂ D hD ↦ (h₁ D hD).trans (h₂ D hD) }

/-- Characterization of the relation of `PaperLib.FirstOrder.Language.typeEquivSetoid` via
`A`-definable subsets. -/
theorem typeEquivSetoid_rel {L : _root_.FirstOrder.Language.{u, v}} {M : Type w}
    [L.Structure M] {A : Set M} {α : Type u₁} (x y : α → M) :
    (typeEquivSetoid L M A α) x y ↔
      ∀ D : Set (α → M), A.Definable L D → (x ∈ D ↔ y ∈ D) :=
  Iff.rfl

/-- Two tuples are related by `typeEquivSetoid L M A α` if and only if they realize the same
`L[[A]]`-formulas in variables `α`. -/
theorem typeEquivSetoid_iff_forall_formula {L : _root_.FirstOrder.Language.{u, v}} {M : Type w}
    [L.Structure M] {A : Set M} {α : Type u₁} (x y : α → M) :
    (typeEquivSetoid L M A α) x y ↔ ∀ φ : L[[A]].Formula α, φ.Realize x ↔ φ.Realize y := by
  rw [typeEquivSetoid_rel]
  constructor
  · intro h φ
    exact h (Set.ofPred φ.Realize) ⟨φ, rfl⟩
  · rintro h _ ⟨φ, rfl⟩
    exact h φ

/-- Over the empty parameter set `∅`, two tuples are related by `typeEquivSetoid L M ∅ α` if and
only if they realize the same `L`-formulas in variables `α`. -/
theorem typeEquivSetoid_empty_iff_forall_formula {L : _root_.FirstOrder.Language.{u, v}}
    {M : Type w} [L.Structure M] {α : Type u₁} (x y : α → M) :
    (typeEquivSetoid L M (∅ : Set M) α) x y ↔
      ∀ φ : L.Formula α, φ.Realize x ↔ φ.Realize y := by
  rw [typeEquivSetoid_rel]
  constructor
  · intro h φ
    exact h (Set.ofPred φ.Realize) (Set.empty_definable_iff.2 ⟨φ, rfl⟩)
  · intro h D hD
    obtain ⟨φ, rfl⟩ := Set.empty_definable_iff.1 hD
    exact h φ

/-- Enlarging the parameter set refines `PaperLib.FirstOrder.Language.typeEquivSetoid`. -/
theorem typeEquivSetoid_anti {L : _root_.FirstOrder.Language.{u, v}} {M : Type w}
    [L.Structure M] {A B : Set M} {α : Type u₁} (hAB : A ⊆ B) :
    typeEquivSetoid L M B α ≤ typeEquivSetoid L M A α :=
  fun _ _ hxy D hD ↦ hxy D (hD.mono hAB)

end TypeEquivSetoid

namespace Theory

/-- Two tuples in a nonempty model `M` of `T` have the same complete type `T.typeOf` if and only
if they are related by `typeEquivSetoid L M ∅ α`. -/
theorem typeOf_eq_iff_typeEquivSetoid_empty {L : _root_.FirstOrder.Language.{u, v}}
    {T : L.Theory} {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] {α : Type u₁}
    (x y : α → M) :
    T.typeOf x = T.typeOf y ↔ (typeEquivSetoid L M (∅ : Set M) α) x y := by
  rw [SetLike.ext_iff, typeEquivSetoid_empty_iff_forall_formula]
  constructor
  · intro h φ
    simpa only [_root_.FirstOrder.Language.Theory.CompleteType.formula_mem_typeOf] using
      h (Formula.equivSentence φ)
  · intro h ψ
    simpa only [_root_.FirstOrder.Language.Theory.CompleteType.mem_typeOf] using
      h (Formula.equivSentence.symm ψ)

/-- The setoid kernel of `T.typeOf : (α → M) → T.CompleteType α` coincides with
`typeEquivSetoid L M ∅ α`. -/
theorem ker_typeOf_eq_typeEquivSetoid_empty {L : _root_.FirstOrder.Language.{u, v}}
    (T : L.Theory) (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] (α : Type u₁) :
    Setoid.ker (T.typeOf : (α → M) → T.CompleteType α) = typeEquivSetoid L M (∅ : Set M) α :=
  Setoid.ext fun x y ↦ typeOf_eq_iff_typeEquivSetoid_empty (T := T) x y

end Theory

section EmptyLanguageWitnesses

attribute [local instance] _root_.FirstOrder.Language.emptyStructure

/-- On `Fin 3` equipped with the unique `FirstOrder.Language.empty`-structure, the diagonal in
`Fin 2 → Fin 3` is nonempty, proper, and `∅`-type-definable. -/
theorem isTypeDefinable_empty_diagonal_finThree :
    ({x : Fin 2 → Fin 3 | x 0 = x 1} : Set (Fin 2 → Fin 3)).Nonempty ∧
      ({x : Fin 2 → Fin 3 | x 0 = x 1} : Set (Fin 2 → Fin 3)) ≠ Set.univ ∧
      IsTypeDefinable _root_.FirstOrder.Language.empty (∅ : Set (Fin 3))
        {x : Fin 2 → Fin 3 | x 0 = x 1} := by
  refine ⟨⟨fun _ ↦ 0, rfl⟩, ?_, ?_⟩
  · intro h
    have hmem : (fun i : Fin 2 ↦ if i = 0 then (0 : Fin 3) else 1) ∈
        ({x : Fin 2 → Fin 3 | x 0 = x 1} : Set (Fin 2 → Fin 3)) :=
      h.symm ▸ Set.mem_univ _
    have h01 : (0 : Fin 3) = 1 := hmem
    nomatch h01
  · refine IsTypeDefinable.of_definable (Set.empty_definable_iff.2 ?_)
    refine ⟨(Term.var 0).equal (Term.var 1), ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Formula.realize_equal, Term.realize_var]

/-- On `Fin 3` equipped with the unique `FirstOrder.Language.empty`-structure, the singleton of
the constant zero tuple in `Fin 2 → Fin 3` is not `∅`-type-definable because `Equiv.swap 0 1`
preserves all parameter-free formulas. -/
theorem not_isTypeDefinable_empty_singleton_zero_finThree :
    ¬ IsTypeDefinable _root_.FirstOrder.Language.empty (∅ : Set (Fin 3))
        ({fun _ : Fin 2 ↦ (0 : Fin 3)} : Set (Fin 2 → Fin 3)) := by
  rintro ⟨𝒟, h𝒟, h_eq⟩
  let g : _root_.Equiv.Perm (Fin 3) := _root_.Equiv.swap (0 : Fin 3) 1
  have h1mem : (fun _ : Fin 2 ↦ (1 : Fin 3)) ∈ ⋂₀ 𝒟 := by
    refine Set.mem_sInter.2 fun D hD ↦ ?_
    obtain ⟨φ, rfl⟩ := Set.empty_definable_iff.1 (h𝒟 D hD)
    have h0S : (fun _ : Fin 2 ↦ (0 : Fin 3)) ∈ ⋂₀ 𝒟 := by
      rw [← h_eq]
      exact Set.mem_singleton _
    have h0D : φ.Realize (fun _ : Fin 2 ↦ (0 : Fin 3)) :=
      Eq.mp Set.mem_ofPred_eq (Set.mem_sInter.1 h0S _ hD)
    have hg : g ∘ (fun _ : Fin 2 ↦ (0 : Fin 3)) = fun _ : Fin 2 ↦ (1 : Fin 3) := by
      funext _
      exact _root_.Equiv.swap_apply_left (0 : Fin 3) 1
    rw [Set.mem_ofPred_eq, ← hg]
    exact (StrongHomClass.realize_formula g φ).2 h0D
  rw [← h_eq, Set.mem_singleton_iff] at h1mem
  have h10 : (1 : Fin 3) = 0 := congrFun h1mem 0
  nomatch h10

/-- There exists a nontrivial `FirstOrder.Language.empty`-structure carrying a nonempty proper
`∅`-type-definable subset of `Fin 2 → M`. -/
theorem exists_nontrivial_isTypeDefinable :
    ∃ (M : Type) (_ : Nontrivial M) (_ : _root_.FirstOrder.Language.empty.Structure M)
      (S : Set (Fin 2 → M)),
      S.Nonempty ∧ S ≠ Set.univ ∧
        IsTypeDefinable _root_.FirstOrder.Language.empty (∅ : Set M) S :=
  ⟨Fin 3, inferInstance, _root_.FirstOrder.Language.emptyStructure,
    {x : Fin 2 → Fin 3 | x 0 = x 1}, isTypeDefinable_empty_diagonal_finThree⟩

/-- There exists a nontrivial `FirstOrder.Language.empty`-structure carrying a subset of
`Fin 2 → M` that is not `∅`-type-definable. -/
theorem exists_nontrivial_not_isTypeDefinable :
    ∃ (M : Type) (_ : Nontrivial M) (_ : _root_.FirstOrder.Language.empty.Structure M)
      (S : Set (Fin 2 → M)),
      ¬ IsTypeDefinable _root_.FirstOrder.Language.empty (∅ : Set M) S :=
  ⟨Fin 3, inferInstance, _root_.FirstOrder.Language.emptyStructure,
    {fun _ : Fin 2 ↦ (0 : Fin 3)}, not_isTypeDefinable_empty_singleton_zero_finThree⟩

end EmptyLanguageWitnesses

end FirstOrder.Language

end PaperLib
