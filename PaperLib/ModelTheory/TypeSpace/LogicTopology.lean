module

public import PaperLib.Topology.Constructions.Quotient.SaturatedSeparation
public import PaperLib.ModelTheory.TypeSpace.TypeDefinable

import PaperLib.ModelTheory.TypeSpace.StoneSpace

/-!
# Hausdorff Quotient Logic Topologies and Definable Descent

This file establishes saturated open separation, Hausdorff (`T₂`) and compact normal (`T₄`)
separation properties, and clopen/open/closed quotient projections for the model-theoretic
quotient logic topology on `Quotient (typeEquivSetoid L M A α)` coinduced from
`typeDefinableTopology L M A α`.

## Main definitions

This module contains no new definitions; it builds on
`PaperLib.FirstOrder.Language.typeDefinableTopology`,
`PaperLib.FirstOrder.Language.typeEquivSetoid`, and
`PaperLib.Setoid.HasSaturatedOpenSeparation`.

## Main results

* `PaperLib.FirstOrder.Language.hasSaturatedOpenSeparation_typeEquivSetoid`: saturated open
  separation of `typeEquivSetoid L M A α` on `(α → M, typeDefinableTopology L M A α)`.
* `PaperLib.FirstOrder.Language.t2Space_quotient_typeEquivSetoid`: Hausdorff (`T₂`) separation
  of the quotient logic space `Quotient (typeEquivSetoid L M A α)`.
* `PaperLib.FirstOrder.Language.t4Space_quotient_typeEquivSetoid_of_compactSpace`: normal
  (`T₄`) separation of `Quotient (typeEquivSetoid L M A α)` when
  `(α → M, typeDefinableTopology L M A α)` is compact.
* `PaperLib.FirstOrder.Language.t2Setoid_le_typeEquivSetoid`: containment of `t2Setoid` in
  `typeEquivSetoid L M A α` for `typeDefinableTopology L M A α`.
* `PaperLib.Set.Definable.isClopen_image_quotientMk_typeEquivSetoid`,
  `PaperLib.Set.Definable.isOpen_image_quotientMk_typeEquivSetoid`, and
  `PaperLib.Set.Definable.isClosed_image_quotientMk_typeEquivSetoid`: clopen, open, and closed
  descent of `A`-definable sets to `Quotient (typeEquivSetoid L M A α)`.
* `PaperLib.FirstOrder.Language.IsTypeDefinable.isClosed_image_quotientMk_typeEquivSetoid`:
  closed descent of `A`-type-definable sets to `Quotient (typeEquivSetoid L M A α)`.
* `PaperLib.FirstOrder.Language.t4Space_quotient_typeEquivSetoid_finThree` and
  `PaperLib.FirstOrder.Language.exists_nontrivial_t4Space_quotient_typeEquivSetoid`: concrete
  nontrivial `T₄` quotient logic topology witnesses on `Fin 3` over
  `FirstOrder.Language.empty`.

## References

* Katrin Tent and Martin Ziegler, *A Course in Model Theory*, Cambridge University Press, 2012,
  DOI `10.1017/CBO9781139015417`.
* Wilfrid Hodges, *A Shorter Model Theory*, Cambridge University Press, 1997,
  ISBN `0521587131`.
* Ryszard Engelking, *General Topology*, Heldermann Verlag, 1989, ISBN `3-88538-006-4`.
* Ludomir Newelski, *Topological dynamics of definable group actions*, The Journal of Symbolic
  Logic, 2009, DOI `10.2178/jsl/1231082302`.
-/

public section

universe u v w u₁

namespace PaperLib

open _root_.FirstOrder _root_.FirstOrder.Language

namespace FirstOrder.Language

section Separation

/-- On `α → M` equipped with `typeDefinableTopology L M A α`, the parameter type-equivalence
setoid `typeEquivSetoid L M A α` satisfies saturated open separation. -/
theorem hasSaturatedOpenSeparation_typeEquivSetoid (L : _root_.FirstOrder.Language.{u, v})
    (M : Type w) [L.Structure M] (A : Set M) (α : Type u₁) :
    @PaperLib.Setoid.HasSaturatedOpenSeparation (α → M) (typeDefinableTopology L M A α)
      (typeEquivSetoid L M A α) := by
  let _ : TopologicalSpace (α → M) := typeDefinableTopology L M A α
  refine (PaperLib.Setoid.hasSaturatedOpenSeparation_iff
    (typeEquivSetoid L M A α)).mpr fun x y hxy ↦ ?_
  rw [typeEquivSetoid_rel] at hxy
  obtain ⟨D, hD_imp⟩ := Classical.not_forall.mp hxy
  obtain ⟨hD, hnotiff⟩ := Classical.not_imp.mp hD_imp
  by_cases hx : x ∈ D
  · have hy : y ∉ D := fun hy ↦ hnotiff ⟨fun _ ↦ hy, fun _ ↦ hx⟩
    exact ⟨D, Dᶜ, PaperLib.Set.Definable.isOpen_typeDefinableTopology hD,
      PaperLib.Set.Definable.isOpen_typeDefinableTopology hD.compl,
      PaperLib.Set.Definable.isSaturated_typeEquivSetoid hD,
      PaperLib.Set.Definable.isSaturated_typeEquivSetoid hD.compl,
      hx, Set.mem_compl hy, disjoint_compl_right⟩
  · have hy : y ∈ D :=
      Classical.byContradiction fun hy ↦
        hnotiff ⟨fun h ↦ False.elim (hx h), fun h ↦ False.elim (hy h)⟩
    exact ⟨Dᶜ, D, PaperLib.Set.Definable.isOpen_typeDefinableTopology hD.compl,
      PaperLib.Set.Definable.isOpen_typeDefinableTopology hD,
      PaperLib.Set.Definable.isSaturated_typeEquivSetoid hD.compl,
      PaperLib.Set.Definable.isSaturated_typeEquivSetoid hD,
      Set.mem_compl hx, hy, disjoint_compl_left⟩

/-- Equipped with the quotient topology coinduced from `typeDefinableTopology L M A α`, the
type quotient `Quotient (typeEquivSetoid L M A α)` is Hausdorff ($\mathrm{T}_2$). -/
theorem t2Space_quotient_typeEquivSetoid (L : _root_.FirstOrder.Language.{u, v}) (M : Type w)
    [L.Structure M] (A : Set M) (α : Type u₁) :
    @T2Space (Quotient (typeEquivSetoid L M A α))
      (@instTopologicalSpaceQuotient (α → M) (typeEquivSetoid L M A α)
        (typeDefinableTopology L M A α)) := by
  let _ : TopologicalSpace (α → M) := typeDefinableTopology L M A α
  exact (hasSaturatedOpenSeparation_typeEquivSetoid L M A α).t2Space_quotient

/-- When `(α → M, typeDefinableTopology L M A α)` is compact, the quotient logic space
`Quotient (typeEquivSetoid L M A α)` is normal ($\mathrm{T}_4$). -/
theorem t4Space_quotient_typeEquivSetoid_of_compactSpace
    (L : _root_.FirstOrder.Language.{u, v}) (M : Type w) [L.Structure M] (A : Set M)
    (α : Type u₁) (hcomp : @CompactSpace (α → M) (typeDefinableTopology L M A α)) :
    @T4Space (Quotient (typeEquivSetoid L M A α))
      (@instTopologicalSpaceQuotient (α → M) (typeEquivSetoid L M A α)
        (typeDefinableTopology L M A α)) := by
  let _ : TopologicalSpace (α → M) := typeDefinableTopology L M A α
  have : CompactSpace (α → M) := hcomp
  exact (hasSaturatedOpenSeparation_typeEquivSetoid L M A α).t4Space_quotient

/-- On `(α → M, typeDefinableTopology L M A α)`, the minimal Hausdorff quotient setoid
`t2Setoid` is contained in `typeEquivSetoid L M A α`. -/
theorem t2Setoid_le_typeEquivSetoid (L : _root_.FirstOrder.Language.{u, v}) (M : Type w)
    [L.Structure M] (A : Set M) (α : Type u₁) :
    @t2Setoid (α → M) (typeDefinableTopology L M A α) ≤ typeEquivSetoid L M A α := by
  let _ : TopologicalSpace (α → M) := typeDefinableTopology L M A α
  exact (hasSaturatedOpenSeparation_typeEquivSetoid L M A α).t2Setoid_le

end Separation

end FirstOrder.Language

section SetDefinable

variable {L : _root_.FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M] {A : Set M}
  {α : Type u₁}

/-- For every `A`-definable subset `D : Set (α → M)`, its quotient image under
`Quotient.mk (typeEquivSetoid L M A α)` is clopen in the quotient logic topology. -/
theorem Set.Definable.isClopen_image_quotientMk_typeEquivSetoid {D : Set (α → M)}
    (hD : A.Definable L D) :
    @IsClopen (Quotient (FirstOrder.Language.typeEquivSetoid L M A α))
      (@instTopologicalSpaceQuotient (α → M) (FirstOrder.Language.typeEquivSetoid L M A α)
        (FirstOrder.Language.typeDefinableTopology L M A α))
      (Quotient.mk (FirstOrder.Language.typeEquivSetoid L M A α) '' D) := by
  let _ : TopologicalSpace (α → M) := FirstOrder.Language.typeDefinableTopology L M A α
  exact (Set.Definable.isSaturated_typeEquivSetoid hD).isClopen_image_quotientMk_iff.mpr
    (Set.Definable.isClopen_typeDefinableTopology hD)

/-- For every `A`-definable subset `D : Set (α → M)`, its quotient image under
`Quotient.mk (typeEquivSetoid L M A α)` is open in the quotient logic topology. -/
theorem Set.Definable.isOpen_image_quotientMk_typeEquivSetoid {D : Set (α → M)}
    (hD : A.Definable L D) :
    @IsOpen (Quotient (FirstOrder.Language.typeEquivSetoid L M A α))
      (@instTopologicalSpaceQuotient (α → M) (FirstOrder.Language.typeEquivSetoid L M A α)
        (FirstOrder.Language.typeDefinableTopology L M A α))
      (Quotient.mk (FirstOrder.Language.typeEquivSetoid L M A α) '' D) := by
  let _ : TopologicalSpace (α → M) := FirstOrder.Language.typeDefinableTopology L M A α
  exact (Set.Definable.isSaturated_typeEquivSetoid hD).isOpen_image_quotientMk_iff.mpr
    (Set.Definable.isOpen_typeDefinableTopology hD)

/-- For every `A`-definable subset `D : Set (α → M)`, its quotient image under
`Quotient.mk (typeEquivSetoid L M A α)` is closed in the quotient logic topology. -/
theorem Set.Definable.isClosed_image_quotientMk_typeEquivSetoid {D : Set (α → M)}
    (hD : A.Definable L D) :
    @IsClosed (Quotient (FirstOrder.Language.typeEquivSetoid L M A α))
      (@instTopologicalSpaceQuotient (α → M) (FirstOrder.Language.typeEquivSetoid L M A α)
        (FirstOrder.Language.typeDefinableTopology L M A α))
      (Quotient.mk (FirstOrder.Language.typeEquivSetoid L M A α) '' D) := by
  let _ : TopologicalSpace (α → M) := FirstOrder.Language.typeDefinableTopology L M A α
  exact (Set.Definable.isSaturated_typeEquivSetoid hD).isClosed_image_quotientMk_iff.mpr
    (Set.Definable.isClosed_typeDefinableTopology hD)

end SetDefinable

namespace FirstOrder.Language

section TypeDefinableDescent

variable {L : _root_.FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M] {A : Set M}
  {α : Type u₁}

/-- For every `A`-type-definable subset `S : Set (α → M)`, its quotient image under
`Quotient.mk (typeEquivSetoid L M A α)` is closed in the quotient logic topology. -/
theorem IsTypeDefinable.isClosed_image_quotientMk_typeEquivSetoid {S : Set (α → M)}
    (hS : IsTypeDefinable L A S) :
    @IsClosed (Quotient (typeEquivSetoid L M A α))
      (@instTopologicalSpaceQuotient (α → M) (typeEquivSetoid L M A α)
        (typeDefinableTopology L M A α))
      (Quotient.mk (typeEquivSetoid L M A α) '' S) := by
  let _ : TopologicalSpace (α → M) := typeDefinableTopology L M A α
  exact hS.isSaturated_typeEquivSetoid.isClosed_image_quotientMk_iff.mpr
    (isClosed_typeDefinableTopology_iff.mpr hS)

end TypeDefinableDescent

section EmptyLanguageWitnesses

attribute [local instance] _root_.FirstOrder.Language.emptyStructure

/-- On `Fin 3` over `FirstOrder.Language.empty`, the empty-parameter type-equivalence quotient
of `Fin 2 → Fin 3` equipped with the quotient logic topology is normal ($\mathrm{T}_4$). -/
theorem t4Space_quotient_typeEquivSetoid_finThree :
    @T4Space
      (Quotient
        (typeEquivSetoid _root_.FirstOrder.Language.empty (Fin 3) (∅ : Set (Fin 3)) (Fin 2)))
      (@instTopologicalSpaceQuotient (Fin 2 → Fin 3)
        (typeEquivSetoid _root_.FirstOrder.Language.empty (Fin 3) (∅ : Set (Fin 3)) (Fin 2))
        (typeDefinableTopology _root_.FirstOrder.Language.empty (Fin 3) (∅ : Set (Fin 3))
          (Fin 2))) := by
  let _ : TopologicalSpace (Fin 2 → Fin 3) :=
    typeDefinableTopology _root_.FirstOrder.Language.empty (Fin 3) (∅ : Set (Fin 3)) (Fin 2)
  exact t4Space_quotient_typeEquivSetoid_of_compactSpace _root_.FirstOrder.Language.empty
    (Fin 3) (∅ : Set (Fin 3)) (Fin 2) Finite.compactSpace

/-- Nontrivial witness for
`PaperLib.FirstOrder.Language.t4Space_quotient_typeEquivSetoid_of_compactSpace`: there exists a
nontrivial `FirstOrder.Language.empty`-structure `M` whose empty-parameter type-equivalence
quotient on `Fin 2 → M` is nontrivial and normal ($\mathrm{T}_4$) in the quotient logic
topology. -/
theorem exists_nontrivial_t4Space_quotient_typeEquivSetoid :
    ∃ (M : Type) (_ : Nontrivial M) (s : _root_.FirstOrder.Language.empty.Structure M),
      Nontrivial (Quotient (@typeEquivSetoid _root_.FirstOrder.Language.empty M s ∅ (Fin 2))) ∧
        @T4Space
          (Quotient (@typeEquivSetoid _root_.FirstOrder.Language.empty M s ∅ (Fin 2)))
          (@instTopologicalSpaceQuotient (Fin 2 → M)
            (@typeEquivSetoid _root_.FirstOrder.Language.empty M s ∅ (Fin 2))
            (@typeDefinableTopology _root_.FirstOrder.Language.empty M s ∅ (Fin 2))) :=
  ⟨Fin 3, inferInstance, _root_.FirstOrder.Language.emptyStructure,
    Theory.nontrivial_quotientTypeEquiv_finThree,
    t4Space_quotient_typeEquivSetoid_finThree⟩

end EmptyLanguageWitnesses

end FirstOrder.Language

end PaperLib
