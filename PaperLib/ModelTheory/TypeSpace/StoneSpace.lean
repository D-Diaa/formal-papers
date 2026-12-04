module

public import PaperLib.Topology.Constructions.Quotient.Saturation
public import PaperLib.ModelTheory.TypeSpace.TypeDefinable
public import Mathlib.ModelTheory.Topology.Types

import Mathlib.Topology.Connected.Separation

/-!
# Saturation under Parameter Type Equivalence and Stone-Space Comparison

This file proves saturation of definable, type-definable, closed, and open subsets of Cartesian
powers `α → M` under the parameter type-equivalence setoid
`PaperLib.FirstOrder.Language.typeEquivSetoid`, and constructs the canonical Stone-space
comparison map from the empty-parameter type-equivalence quotient
`Quotient (typeEquivSetoid L M ∅ α)` into `FirstOrder.Language.Theory.CompleteType`.

## Main definitions

* `PaperLib.FirstOrder.Language.Theory.quotientTypeEquivToCompleteType`: canonical comparison
  map `Quotient (typeEquivSetoid L M ∅ α) → T.CompleteType α` factoring `T.typeOf`.

## Main results

* `PaperLib.Set.Definable.isSaturated_typeEquivSetoid`,
  `PaperLib.FirstOrder.Language.IsTypeDefinable.isSaturated_typeEquivSetoid`,
  `PaperLib.FirstOrder.Language.isSaturated_typeEquivSetoid_of_isClosed`, and
  `PaperLib.FirstOrder.Language.isSaturated_typeEquivSetoid_of_isOpen`: every `A`-definable,
  `A`-type-definable, closed, or open subset in `typeDefinableTopology L M A α` is saturated
  for `typeEquivSetoid L M A α`.
* `PaperLib.FirstOrder.Language.Theory.continuous_typeOf_typeDefinableTopology`: continuity of
  `T.typeOf` from `typeDefinableTopology L M ∅ α` to `T.CompleteType α`.
* `PaperLib.FirstOrder.Language.Theory.injective_quotientTypeEquivToCompleteType`,
  `PaperLib.FirstOrder.Language.Theory.range_quotientTypeEquivToCompleteType`, and
  `PaperLib.FirstOrder.Language.Theory.continuous_quotientTypeEquivToCompleteType`:
  injectivity, range identification with `T.realizedTypes M α`, and continuity of
  `quotientTypeEquivToCompleteType`.
* `PaperLib.FirstOrder.Language.Theory.isClosedEmbedding_quotientTypeEquivToCompleteType`:
  closed topological embedding into `T.CompleteType α` when
  `(α → M, typeDefinableTopology L M ∅ α)` is compact.
* `PaperLib.FirstOrder.Language.Theory.nontrivial_quotientTypeEquiv_finThree`,
  `PaperLib.FirstOrder.Language.Theory.isClosedEmbedding_quotientTypeEquivToCompleteType_finThree`,
  and `PaperLib.FirstOrder.Language.Theory.exists_nontrivial_quotientTypeEquiv_isClosedEmbedding`:
  concrete nontrivial closed-embedding witnesses on `Fin 2 → Fin 3` over
  `FirstOrder.Language.empty`.

## References

* Katrin Tent and Martin Ziegler, *A Course in Model Theory*, Cambridge University Press, 2012,
  DOI `10.1017/CBO9781139015417`.
* Wilfrid Hodges, *A Shorter Model Theory*, Cambridge University Press, 1997,
  ISBN `0521587131`.
* Ryszard Engelking, *General Topology*, Heldermann Verlag, 1989, ISBN `3-88538-006-4`.
* Marshall H. Stone, *Topological representations of distributive lattices and Brouwerian
  logics*, Časopis pro pěstování matematiky a fysiky **67** (1938), no. 1,
  `http://dml.cz/dmlcz/124080`.
* Ludomir Newelski, *Topological dynamics of definable group actions*, The Journal of Symbolic
  Logic, 2009, DOI `10.2178/jsl/1231082302`.
-/

public section

universe u v w u₁

namespace PaperLib

open _root_.FirstOrder _root_.FirstOrder.Language

/-- Every `A`-definable subset of `α → M` is saturated with respect to
`PaperLib.FirstOrder.Language.typeEquivSetoid L M A α`. -/
theorem Set.Definable.isSaturated_typeEquivSetoid {L : _root_.FirstOrder.Language.{u, v}}
    {M : Type w} [L.Structure M] {A : Set M} {α : Type u₁} {D : Set (α → M)}
    (hD : A.Definable L D) :
    PaperLib.Setoid.IsSaturated (FirstOrder.Language.typeEquivSetoid L M A α) D :=
  PaperLib.Setoid.isSaturated_iff.mpr fun x y hxy hx ↦
    ((FirstOrder.Language.typeEquivSetoid_rel x y).mp hxy D hD).mp hx

namespace FirstOrder.Language

section Saturation

variable {L : _root_.FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M] {A : Set M}
  {α : Type u₁}

/-- Every `A`-type-definable subset of `α → M` is saturated with respect to
`typeEquivSetoid L M A α`. -/
theorem IsTypeDefinable.isSaturated_typeEquivSetoid {S : Set (α → M)}
    (hS : IsTypeDefinable L A S) :
    PaperLib.Setoid.IsSaturated (typeEquivSetoid L M A α) S := by
  obtain ⟨𝒟, h𝒟, rfl⟩ := isTypeDefinable_iff.mp hS
  exact PaperLib.Setoid.isSaturated_sInter (typeEquivSetoid L M A α)
    (fun D hD ↦ PaperLib.Set.Definable.isSaturated_typeEquivSetoid (h𝒟 D hD))

/-- Every closed subset of `α → M` in `typeDefinableTopology L M A α` is saturated with respect
to `typeEquivSetoid L M A α`. -/
theorem isSaturated_typeEquivSetoid_of_isClosed {F : Set (α → M)}
    (hF : @IsClosed (α → M) (typeDefinableTopology L M A α) F) :
    PaperLib.Setoid.IsSaturated (typeEquivSetoid L M A α) F :=
  (isClosed_typeDefinableTopology_iff.mp hF).isSaturated_typeEquivSetoid

/-- Every open subset of `α → M` in `typeDefinableTopology L M A α` is saturated with respect
to `typeEquivSetoid L M A α`. -/
theorem isSaturated_typeEquivSetoid_of_isOpen {U : Set (α → M)}
    (hU : @IsOpen (α → M) (typeDefinableTopology L M A α) U) :
    PaperLib.Setoid.IsSaturated (typeEquivSetoid L M A α) U :=
  (PaperLib.Setoid.isSaturated_compl_iff (typeEquivSetoid L M A α) U).mp
    (isOpen_typeDefinableTopology_iff.mp hU).isSaturated_typeEquivSetoid

end Saturation

namespace Theory

section StoneComparison

variable {L : _root_.FirstOrder.Language.{u, v}} (T : L.Theory) (M : Type w) [L.Structure M]
  [Nonempty M] [M ⊨ T] (α : Type u₁)

/-- For a nonempty model `M` of `T`, the type-assignment map `T.typeOf` is continuous from
`(α → M, typeDefinableTopology L M ∅ α)` to the Stone space `T.CompleteType α`. -/
theorem continuous_typeOf_typeDefinableTopology :
    @Continuous (α → M) (T.CompleteType α) (typeDefinableTopology L M (∅ : Set M) α)
      inferInstance T.typeOf := by
  let _ : TopologicalSpace (α → M) := typeDefinableTopology L M (∅ : Set M) α
  rw [(_root_.CompleteType.isTopologicalBasis_range_typesWith (T := T) (α := α)).continuous_iff]
  rintro _ ⟨φ, rfl⟩
  have hpre : (T.typeOf (M := M) (α := α)) ⁻¹' T.typesWith φ =
      Set.ofPred (Formula.equivSentence.symm φ).Realize := by
    ext v
    simp only [Set.mem_preimage,
      _root_.FirstOrder.Language.Theory.CompleteType.mem_typesWith_iff,
      _root_.FirstOrder.Language.Theory.CompleteType.mem_typeOf, Set.mem_ofPred_eq]
  rw [hpre]
  exact PaperLib.Set.Definable.isOpen_typeDefinableTopology
    (Set.empty_definable_iff.mpr ⟨Formula.equivSentence.symm φ, rfl⟩)

/-- Canonical comparison map factoring `T.typeOf : (α → M) → T.CompleteType α` through the
empty-parameter type-equivalence quotient `Quotient (typeEquivSetoid L M ∅ α)`. -/
def quotientTypeEquivToCompleteType :
    Quotient (typeEquivSetoid L M (∅ : Set M) α) → T.CompleteType α :=
  Quotient.lift T.typeOf fun x y hxy ↦
    (typeOf_eq_iff_typeEquivSetoid_empty (T := T) x y).mpr hxy

variable {T M α} in
/-- Evaluating `PaperLib.FirstOrder.Language.Theory.quotientTypeEquivToCompleteType` at the
quotient equivalence class of a tuple `v : α → M` returns `T.typeOf v`. -/
@[simp, grind =]
theorem quotientTypeEquivToCompleteType_mk (v : α → M) :
    quotientTypeEquivToCompleteType T M α
      (Quotient.mk (typeEquivSetoid L M (∅ : Set M) α) v) = T.typeOf v := by
  rfl

/-- The canonical comparison map
`PaperLib.FirstOrder.Language.Theory.quotientTypeEquivToCompleteType` into `T.CompleteType α`
is injective. -/
theorem injective_quotientTypeEquivToCompleteType :
    Function.Injective (quotientTypeEquivToCompleteType T M α) := by
  refine Quotient.ind₂ fun x y hxy ↦ Quotient.sound ?_
  exact (typeOf_eq_iff_typeEquivSetoid_empty (T := T) x y).mp hxy

/-- The range of `PaperLib.FirstOrder.Language.Theory.quotientTypeEquivToCompleteType` equals
the set `T.realizedTypes M α` of complete `T`-types realized in `M`. -/
@[simp, grind =]
theorem range_quotientTypeEquivToCompleteType :
    Set.range (quotientTypeEquivToCompleteType T M α) = T.realizedTypes M α := by
  ext p
  simp only [Set.mem_range, _root_.FirstOrder.Language.Theory.realizedTypes, Quotient.exists,
    quotientTypeEquivToCompleteType_mk]

/-- Equipped with the quotient topology coinduced from `typeDefinableTopology L M ∅ α`, the
comparison map `PaperLib.FirstOrder.Language.Theory.quotientTypeEquivToCompleteType` into the
Stone space `T.CompleteType α` is continuous. -/
theorem continuous_quotientTypeEquivToCompleteType :
    @Continuous (Quotient (typeEquivSetoid L M (∅ : Set M) α)) (T.CompleteType α)
      (@instTopologicalSpaceQuotient (α → M) (typeEquivSetoid L M (∅ : Set M) α)
        (typeDefinableTopology L M (∅ : Set M) α))
      inferInstance (quotientTypeEquivToCompleteType T M α) := by
  let _ : TopologicalSpace (α → M) := typeDefinableTopology L M (∅ : Set M) α
  exact (continuous_typeOf_typeDefinableTopology T M α).quotient_lift
    fun x y hxy ↦ (typeOf_eq_iff_typeEquivSetoid_empty (T := T) x y).mpr hxy

/-- When `(α → M, typeDefinableTopology L M ∅ α)` is compact, the comparison map
`PaperLib.FirstOrder.Language.Theory.quotientTypeEquivToCompleteType` is a closed topological
embedding from the quotient logic space into the Stone space `T.CompleteType α`. -/
theorem isClosedEmbedding_quotientTypeEquivToCompleteType
    (hcomp : @CompactSpace (α → M) (typeDefinableTopology L M (∅ : Set M) α)) :
    @Topology.IsClosedEmbedding (Quotient (typeEquivSetoid L M (∅ : Set M) α))
      (T.CompleteType α)
      (@instTopologicalSpaceQuotient (α → M) (typeEquivSetoid L M (∅ : Set M) α)
        (typeDefinableTopology L M (∅ : Set M) α))
      inferInstance (quotientTypeEquivToCompleteType T M α) := by
  let _ : TopologicalSpace (α → M) := typeDefinableTopology L M (∅ : Set M) α
  have : CompactSpace (α → M) := hcomp
  exact (continuous_quotientTypeEquivToCompleteType T M α).isClosedEmbedding
    (injective_quotientTypeEquivToCompleteType T M α)

end StoneComparison

section Witness

attribute [local instance] _root_.FirstOrder.Language.emptyStructure

private instance instModelsEmptyTheoryFinThree :
    (Fin 3) ⊨ (∅ : _root_.FirstOrder.Language.empty.Theory) := by
  rw [_root_.FirstOrder.Language.Theory.model_iff]
  rintro _ ⟨⟩

/-- On `Fin 3` over `FirstOrder.Language.empty`, the empty-parameter type-equivalence quotient
of `Fin 2 → Fin 3` is nontrivial, since diagonal and off-diagonal pairs are separated by the
equality formula `v₀ = v₁`. -/
theorem nontrivial_quotientTypeEquiv_finThree :
    Nontrivial (Quotient
      (typeEquivSetoid _root_.FirstOrder.Language.empty (Fin 3) (∅ : Set (Fin 3)) (Fin 2))) := by
  refine ⟨Quotient.mk _ (fun _ ↦ 0),
    Quotient.mk _ (fun i : Fin 2 ↦ if i = 0 then 0 else 1), ?_⟩
  intro h
  have hrel := Quotient.exact h
  have hdiag : Set.Definable (∅ : Set (Fin 3)) _root_.FirstOrder.Language.empty
      {x : Fin 2 → Fin 3 | x 0 = x 1} := by
    refine Set.empty_definable_iff.mpr ⟨(Term.var 0).equal (Term.var 1), ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, Formula.realize_equal, Term.realize_var]
  have h01 : (0 : Fin 3) = 1 :=
    ((typeEquivSetoid_rel _ _).mp hrel _ hdiag).mp rfl
  nomatch h01

/-- On the nontrivial finite structure `Fin 3` over `FirstOrder.Language.empty`, compactness of
the finite tuple space `Fin 2 → Fin 3` makes `quotientTypeEquivToCompleteType` for the empty
theory a closed topological embedding into
`(∅ : FirstOrder.Language.empty.Theory).CompleteType (Fin 2)`. -/
theorem isClosedEmbedding_quotientTypeEquivToCompleteType_finThree :
    @Topology.IsClosedEmbedding
      (Quotient
        (typeEquivSetoid _root_.FirstOrder.Language.empty (Fin 3) (∅ : Set (Fin 3)) (Fin 2)))
      ((∅ : _root_.FirstOrder.Language.empty.Theory).CompleteType (Fin 2))
      (@instTopologicalSpaceQuotient (Fin 2 → Fin 3)
        (typeEquivSetoid _root_.FirstOrder.Language.empty (Fin 3) (∅ : Set (Fin 3)) (Fin 2))
        (typeDefinableTopology _root_.FirstOrder.Language.empty (Fin 3) (∅ : Set (Fin 3))
          (Fin 2)))
      inferInstance
      (quotientTypeEquivToCompleteType (∅ : _root_.FirstOrder.Language.empty.Theory)
        (Fin 3) (Fin 2)) := by
  let _ : TopologicalSpace (Fin 2 → Fin 3) :=
    typeDefinableTopology _root_.FirstOrder.Language.empty (Fin 3) (∅ : Set (Fin 3)) (Fin 2)
  exact isClosedEmbedding_quotientTypeEquivToCompleteType
    (∅ : _root_.FirstOrder.Language.empty.Theory) (Fin 3) (Fin 2) Finite.compactSpace

/-- Nontrivial witness for
`PaperLib.FirstOrder.Language.Theory.isClosedEmbedding_quotientTypeEquivToCompleteType`: there
exists a nontrivial `FirstOrder.Language.empty`-structure `M` whose quotient of `Fin 2 → M` by
`typeEquivSetoid FirstOrder.Language.empty M ∅ (Fin 2)` is nontrivial and embeds as a closed
subspace of `(∅ : FirstOrder.Language.empty.Theory).CompleteType (Fin 2)` via
`quotientTypeEquivToCompleteType`. -/
theorem exists_nontrivial_quotientTypeEquiv_isClosedEmbedding :
    ∃ (M : Type) (_ : Nontrivial M) (instS : _root_.FirstOrder.Language.empty.Structure M)
      (instN : Nonempty M)
      (instM : @_root_.FirstOrder.Language.Theory.Model _ M instS
        (∅ : _root_.FirstOrder.Language.empty.Theory)),
      Nontrivial (@Quotient (Fin 2 → M)
        (@typeEquivSetoid _ M instS (∅ : Set M) (Fin 2))) ∧
      @Topology.IsClosedEmbedding
        (@Quotient (Fin 2 → M) (@typeEquivSetoid _ M instS (∅ : Set M) (Fin 2)))
        ((∅ : _root_.FirstOrder.Language.empty.Theory).CompleteType (Fin 2))
        (@instTopologicalSpaceQuotient (Fin 2 → M)
          (@typeEquivSetoid _ M instS (∅ : Set M) (Fin 2))
          (@typeDefinableTopology _ M instS (∅ : Set M) (Fin 2)))
        inferInstance
        (@quotientTypeEquivToCompleteType _ (∅ : _root_.FirstOrder.Language.empty.Theory) M
          instS instN instM (Fin 2)) :=
  ⟨Fin 3, inferInstance, _root_.FirstOrder.Language.emptyStructure, inferInstance,
    instModelsEmptyTheoryFinThree, nontrivial_quotientTypeEquiv_finThree,
    isClosedEmbedding_quotientTypeEquivToCompleteType_finThree⟩

end Witness

end Theory

end FirstOrder.Language

end PaperLib
