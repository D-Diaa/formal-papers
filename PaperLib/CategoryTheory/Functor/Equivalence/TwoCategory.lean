/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.Bicategory.Homotopy
public import Mathlib.Algebra.Group.Int.Defs

/-!
# Two-Categorical Coherence, Bi-Invertible Functors, and Two-Out-of-Six

This module develops the two-categorical structure of categories of equivalences `C ≌ D`, coherent
adjoint zig-zag laws for composable equivalences, the universe-polymorphic characterization of
equivalences via independent left and right quasi-inverses
(`PaperLib.CategoryTheory.Functor.IsBiQuasiInvertible`) together with its same-universe bridge to
`CategoryTheory.Bicategory.IsBiInvertible` and `CategoryTheory.Bicategory.IsEquivalence` in
`Cat.{v, u}`, and the two-out-of-six closure theorem for equivalences of categories:

1. **Full subcategory embedding and groupoid dichotomy**:
   `Equivalence.functorFunctor C D : (C ≌ D) ⥤ C ⥤ D` is fully faithful and reflects isomorphisms,
   characterizing isomorphisms in `C ≌ D` via `Equivalence.asNatTrans` and componentwise, and
   transferring `IsGroupoid` across `C ≌ D` from either `C` or `D`. On nontrivial single-object
   categories, `SingleObj (Multiplicative ℤ) ≌ SingleObj (Multiplicative ℤ)` is a groupoid whereas
   `SingleObj ℕ ≌ SingleObj ℕ` is not (witnessed by multiplication by `2`).
2. **Bicategorical coherence and adjoint zig-zag identities**:
   horizontal composition `PaperLib.CategoryTheory.Equivalence.hcomp`, left and right whiskering
   `PaperLib.CategoryTheory.Equivalence.whiskerLeft` and
   `PaperLib.CategoryTheory.Equivalence.whiskerRight`, horizontal isomorphism composition
   `PaperLib.CategoryTheory.Equivalence.transIso`, middle-four interchange
   `PaperLib.CategoryTheory.Equivalence.hcomp_comp`, unitors
   `PaperLib.CategoryTheory.Equivalence.reflTransIso` and
   `PaperLib.CategoryTheory.Equivalence.transReflIso`, associator
   `PaperLib.CategoryTheory.Equivalence.transAssocIso`, Mac Lane's triangle and pentagon
   identities, involutivity `PaperLib.CategoryTheory.Equivalence.symm_symm`, cancellation
   isomorphisms `PaperLib.CategoryTheory.Equivalence.transSymmIso` and
   `PaperLib.CategoryTheory.Equivalence.symmTransIso`, and both coherent zig-zag equations (note:
   `e.trans f` has forward functor `e.functor ⋙ f.functor`, corresponding to $f \diamond e$ in
   functional composition order).
3. **Bi-quasi-invertible functors, two-out-of-six, and the `Cat` bicategory bridge**:
   universe-polymorphic left and right quasi-invertibility
   (`PaperLib.CategoryTheory.Functor.HasLeftQuasiInv`,
   `PaperLib.CategoryTheory.Functor.HasRightQuasiInv`), bi-quasi-invertibility
   `PaperLib.CategoryTheory.Functor.IsBiQuasiInvertible`, canonical comparison
   `PaperLib.CategoryTheory.Functor.leftRightQuasiInvIso` (`L ≅ R`), promotion
   `PaperLib.CategoryTheory.Functor.equivalenceOfBiQuasiInvertible`, equivalence characterization
   `PaperLib.CategoryTheory.Functor.isEquivalence_iff_isBiQuasiInvertible`, separation witnesses
   on `Discrete ℤ` and `Discrete (ℤ × ℤ)`, two-out-of-six closure for composable triples, and exact
   same-universe comparison theorems in the strict bicategory `Cat.{v, u}` bridging to
   `CategoryTheory.Bicategory.{HasLeftQuasiInverse, HasRightQuasiInverse, IsBiInvertible,
   IsEquivalence}`.

## Main definitions

- `PaperLib.CategoryTheory.Equivalence.fullyFaithfulFunctorFunctor`,
  `PaperLib.CategoryTheory.Equivalence.singleObjNatMulTwoEnd`: fully faithful witness for
  `Equivalence.functorFunctor` and non-invertible endomorphism of `Equivalence.refl` on
  `SingleObj ℕ`.
- `PaperLib.CategoryTheory.Equivalence.hcomp`, `PaperLib.CategoryTheory.Equivalence.whiskerLeft`,
  `PaperLib.CategoryTheory.Equivalence.whiskerRight`,
  `PaperLib.CategoryTheory.Equivalence.transIso`,
  `PaperLib.CategoryTheory.Equivalence.reflTransIso`,
  `PaperLib.CategoryTheory.Equivalence.transReflIso`,
  `PaperLib.CategoryTheory.Equivalence.transAssocIso`,
  `PaperLib.CategoryTheory.Equivalence.transSymmIso`,
  `PaperLib.CategoryTheory.Equivalence.symmTransIso`: bicategorical operations, unitors,
  associator, and cancellation isomorphisms on `C ≌ D`.
- `PaperLib.CategoryTheory.Functor.HasLeftQuasiInv`,
  `PaperLib.CategoryTheory.Functor.HasRightQuasiInv`,
  `PaperLib.CategoryTheory.Functor.IsBiQuasiInvertible`: universe-polymorphic left, right, and
  two-sided quasi-invertibility classes for functors.
- `PaperLib.CategoryTheory.Functor.leftRightQuasiInvIso`,
  `PaperLib.CategoryTheory.Functor.equivalenceOfBiQuasiInvertible`,
  `PaperLib.CategoryTheory.Functor.discreteIntInclFst`,
  `PaperLib.CategoryTheory.Functor.discreteIntProdFst`: quasi-inverse comparison, promotion of
  bi-quasi-invertible functors to equivalences, and discrete separation functors on `ℤ` and
  `ℤ × ℤ`.

## Main results

- `PaperLib.CategoryTheory.Equivalence.isIso_iff_isIso_asNatTrans`,
  `PaperLib.CategoryTheory.Equivalence.isIso_iff_isIso_app`,
  `PaperLib.CategoryTheory.Equivalence.inv_asNatTrans`,
  `PaperLib.CategoryTheory.Equivalence.isGroupoid_iff`,
  `PaperLib.CategoryTheory.Equivalence.isGroupoid_of_right`,
  `PaperLib.CategoryTheory.Equivalence.isGroupoid_of_left`,
  `PaperLib.CategoryTheory.Equivalence.not_isIso_singleObjNatMulTwoEnd`,
  `PaperLib.CategoryTheory.Equivalence.not_isGroupoid_singleObj_nat_equiv`: isomorphism
  reflection and groupoid transfer/obstruction for categories of equivalences.
- `PaperLib.CategoryTheory.Equivalence.hcomp_comp`,
  `PaperLib.CategoryTheory.Equivalence.triangle`,
  `PaperLib.CategoryTheory.Equivalence.pentagon`,
  `PaperLib.CategoryTheory.Equivalence.symm_symm`,
  `PaperLib.CategoryTheory.Equivalence.transAssocIso_whiskerLeft_symmTransIso_transReflIso`,
  `PaperLib.CategoryTheory.Equivalence.transAssocIso_whiskerLeft_transSymmIso_transReflIso`:
  interchange, Mac Lane triangle and pentagon coherence, double symmetry, and adjoint zig-zag
  equations.
- `PaperLib.CategoryTheory.Functor.isEquivalence_iff_isBiQuasiInvertible`,
  `PaperLib.CategoryTheory.Functor.isEquivalence_middle_of_two_out_of_six`,
  `PaperLib.CategoryTheory.Functor.isEquivalence_left_of_two_out_of_six`,
  `PaperLib.CategoryTheory.Functor.isEquivalence_right_of_two_out_of_six`,
  `PaperLib.CategoryTheory.Functor.isEquivalence_triple_of_two_out_of_six`,
  `PaperLib.CategoryTheory.Functor.isEquivalence_of_two_out_of_six`,
  `PaperLib.CategoryTheory.Functor.isEquivalence_of_two_out_of_six_iso`,
  `PaperLib.CategoryTheory.Functor.not_hasRightQuasiInv_discreteIntInclFst`,
  `PaperLib.CategoryTheory.Functor.not_hasLeftQuasiInv_discreteIntProdFst`,
  `PaperLib.CategoryTheory.Functor.hasLeftQuasiInv_iff_bicategory_hasRightQuasiInverse`,
  `PaperLib.CategoryTheory.Functor.hasRightQuasiInv_iff_bicategory_hasLeftQuasiInverse`,
  `PaperLib.CategoryTheory.Functor.isBiQuasiInvertible_iff_bicategory_isBiInvertible`,
  `PaperLib.CategoryTheory.Functor.isEquivalence_iff_bicategory_isEquivalence`: bi-invertibility
  criterion, separation witnesses, two-out-of-six closure, and `Cat` bicategory bridge.

## References

* [F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*][borceux-vol1]
  (1994), Cambridge University Press, Ch. 3, Section 3.4; Ch. 7, Sections 7.1–7.7.
* Saunders Mac Lane, *Categories for the Working Mathematician* (1998), 2nd ed., Springer,
  Ch. IV, Section 4; Ch. XII, Section 3.
* [E. Riehl, *Category Theory in Context*][riehl2017] (2017), Dover Publications, Ch. 1, Section
  1.5; Ch. 2 & Ch. 4, ISBN 048680903X.
-/

public section

open CategoryTheory
open CategoryTheory.Equivalence (functorFunctor mkHom asNatTrans mkIso counit_app_functor
  unitInv_app_inverse)
open CategoryTheory.Functor (isEquivalence_of_comp_right isEquivalence_of_comp_left
  isEquivalence_of_iso)

namespace PaperLib.CategoryTheory

namespace Equivalence

/-! ### Full Subcategory Embedding and Groupoid Dichotomy -/

section EmbeddingAndGroupoid

variable {C D : Type*} [Category* C] [Category* D]

/-- The forgetful functor `Equivalence.functorFunctor C D : (C ≌ D) ⥤ C ⥤ D` sending an
equivalence to its forward functor is fully faithful, with morphism preimage `Equivalence.mkHom`. -/
@[expose]
def fullyFaithfulFunctorFunctor (C D : Type*) [Category* C] [Category* D] :
    (functorFunctor C D).FullyFaithful where
  preimage η := mkHom η

/-- The preimage of `η : e₁.functor ⟶ e₂.functor` under `fullyFaithfulFunctorFunctor C D` is
`Equivalence.mkHom η`. -/
@[simp, grind =]
theorem fullyFaithfulFunctorFunctor_preimage {e₁ e₂ : C ≌ D} (η : e₁.functor ⟶ e₂.functor) :
    (fullyFaithfulFunctorFunctor C D).preimage η = mkHom η :=
  rfl

/-- The forgetful functor `Equivalence.functorFunctor C D : (C ≌ D) ⥤ C ⥤ D` is full. -/
scoped instance instFullFunctorFunctor : (functorFunctor C D).Full :=
  (fullyFaithfulFunctorFunctor C D).full

/-- The forgetful functor `Equivalence.functorFunctor C D : (C ≌ D) ⥤ C ⥤ D` is faithful. -/
scoped instance instFaithfulFunctorFunctor : (functorFunctor C D).Faithful :=
  (fullyFaithfulFunctorFunctor C D).faithful

/-- The forgetful functor `Equivalence.functorFunctor C D : (C ≌ D) ⥤ C ⥤ D` reflects
isomorphisms. -/
scoped instance instReflectsIsomorphismsFunctorFunctor :
    (functorFunctor C D).ReflectsIsomorphisms :=
  (fullyFaithfulFunctorFunctor C D).reflectsIsomorphisms

/-- If `α : e₁ ⟶ e₂` is an isomorphism in `C ≌ D`, its underlying natural transformation
`Equivalence.asNatTrans α` is a natural isomorphism. -/
scoped instance instIsIsoAsNatTrans {e₁ e₂ : C ≌ D} (α : e₁ ⟶ e₂) [IsIso α] :
    IsIso (asNatTrans α) :=
  inferInstanceAs (IsIso ((functorFunctor C D).map α))

/-- A morphism `α : e₁ ⟶ e₂` in `C ≌ D` is an isomorphism if and only if its underlying natural
transformation `Equivalence.asNatTrans α` is an isomorphism in `C ⥤ D`. -/
@[scoped grind =]
theorem isIso_iff_isIso_asNatTrans {e₁ e₂ : C ≌ D} (α : e₁ ⟶ e₂) :
    IsIso α ↔ IsIso (asNatTrans α) := by
  change IsIso α ↔ IsIso ((functorFunctor C D).map α)
  exact (isIso_iff_of_reflects_iso α (functorFunctor C D)).symm

/-- A morphism `α : e₁ ⟶ e₂` in `C ≌ D` is an isomorphism if and only if each component
`(Equivalence.asNatTrans α).app X` is an isomorphism in `D`. -/
theorem isIso_iff_isIso_app {e₁ e₂ : C ≌ D} (α : e₁ ⟶ e₂) :
    IsIso α ↔ ∀ X : C, IsIso ((asNatTrans α).app X) := by
  rw [isIso_iff_isIso_asNatTrans, NatTrans.isIso_iff_isIso_app]

/-- The underlying natural transformation of the inverse of an isomorphism `α : e₁ ⟶ e₂` in
`C ≌ D` coincides with the inverse of `Equivalence.asNatTrans α` in `C ⥤ D`. -/
@[scoped simp]
theorem inv_asNatTrans {e₁ e₂ : C ≌ D} (α : e₁ ⟶ e₂) [IsIso α] :
    asNatTrans (inv α) = inv (asNatTrans α) := by
  change (functorFunctor C D).map (inv α) = inv ((functorFunctor C D).map α)
  exact Functor.map_inv (functorFunctor C D) α

/-- Promoting the identity natural isomorphism of `e.functor` via `Equivalence.mkIso` recovers
`Iso.refl e`. -/
@[scoped simp]
theorem mkIso_refl (e : C ≌ D) : mkIso (Iso.refl e.functor) = Iso.refl e := by
  ext
  rfl

/-- Promoting a symmetric natural isomorphism via `Equivalence.mkIso` commutes with `Iso.symm`. -/
@[scoped simp]
theorem mkIso_symm {e₁ e₂ : C ≌ D} (η : e₁.functor ≅ e₂.functor) :
    mkIso η.symm = (mkIso η).symm := by
  ext
  rfl

/-- Promoting a composite of natural isomorphisms via `Equivalence.mkIso` commutes with
`Iso.trans`. -/
@[scoped simp]
theorem mkIso_trans {e₁ e₂ e₃ : C ≌ D} (η₁ : e₁.functor ≅ e₂.functor)
    (η₂ : e₂.functor ≅ e₃.functor) :
    mkIso (η₁ ≪≫ η₂) = mkIso η₁ ≪≫ mkIso η₂ := by
  ext
  rfl

/-- Across any equivalence `e : C ≌ D`, `C` is a groupoid if and only if `D` is a groupoid. -/
theorem isGroupoid_iff (e : C ≌ D) : IsGroupoid C ↔ IsGroupoid D :=
  ⟨fun _ ↦ isGroupoid_of_reflects_iso e.inverse,
   fun _ ↦ isGroupoid_of_reflects_iso e.functor⟩

/-- Whenever the target category `D` is a groupoid, the category of equivalences `C ≌ D` is a
groupoid. -/
scoped instance isGroupoid_of_right [IsGroupoid D] : IsGroupoid (C ≌ D) where
  all_isIso α := (isIso_iff_isIso_app α).mpr fun _ ↦ inferInstance

/-- Whenever the source category `C` is a groupoid, the category of equivalences `C ≌ D` is a
groupoid. -/
theorem isGroupoid_of_left [IsGroupoid C] : IsGroupoid (C ≌ D) where
  all_isIso {e₁ _} α := by
    have : IsGroupoid D := (isGroupoid_iff e₁).mp inferInstance
    exact (isIso_iff_isIso_app α).mpr fun _ ↦ inferInstance

end EmbeddingAndGroupoid

section SingleObjWitnesses

/-- Positive groupoid witness on a nontrivial single-object category: for the infinite cyclic group
`Multiplicative ℤ`, the category of autoequivalences
`SingleObj (Multiplicative ℤ) ≌ SingleObj (Multiplicative ℤ)` is a groupoid. -/
theorem instIsGroupoidSingleObjMultiplicativeIntEquiv :
    IsGroupoid (SingleObj (Multiplicative ℤ) ≌ SingleObj (Multiplicative ℤ)) :=
  inferInstance

private lemma not_isIso_two_in_singleObj_nat :
    ¬ IsIso ((SingleObj.toEnd ℕ 2).asHom : SingleObj.star ℕ ⟶ SingleObj.star ℕ) := by
  rw [← isUnit_iff_isIso (SingleObj.toEnd ℕ 2), MulEquiv.isUnit_map]
  rintro ⟨u, hu⟩
  have hk : u.inv * 2 = 1 := by
    have h1 := u.inv_val
    rwa [hu] at h1
  omega

/-- The endomorphism of `Equivalence.refl (C := SingleObj ℕ)` whose single natural-transformation
component on `SingleObj ℕ` (over the multiplicative monoid `ℕ`) is multiplication by `2`. -/
def singleObjNatMulTwoEnd :
    CategoryTheory.Equivalence.refl (C := SingleObj ℕ) ⟶
      CategoryTheory.Equivalence.refl (C := SingleObj ℕ) :=
  mkHom (SingleObj.natTrans (F := 𝟭 (SingleObj ℕ)) (G := 𝟭 (SingleObj ℕ))
    (SingleObj.toEnd ℕ 2).asHom fun a ↦ by
      simp only [Functor.id_map, SingleObj.toEnd_def, SingleObj.comp_as_mul]
      exact Nat.mul_comm 2 a)

/-- Component of `asNatTrans singleObjNatMulTwoEnd` at the unique object `SingleObj.star ℕ`. -/
@[simp, grind =]
theorem asNatTrans_singleObjNatMulTwoEnd_app :
    (asNatTrans singleObjNatMulTwoEnd).app (SingleObj.star ℕ) =
      (SingleObj.toEnd ℕ 2).asHom := by
  rfl

/-- Multiplication by `2 : ℕ` defines a non-invertible endomorphism of
`Equivalence.refl (C := SingleObj ℕ)`. -/
theorem not_isIso_singleObjNatMulTwoEnd : ¬ IsIso singleObjNatMulTwoEnd := by
  rw [isIso_iff_isIso_app]
  intro h
  exact not_isIso_two_in_singleObj_nat (h (SingleObj.star ℕ))

/-- Negative groupoid witness on a nontrivial single-object category: for the multiplicative monoid
`ℕ`, the category `SingleObj ℕ ≌ SingleObj ℕ` is not a groupoid. -/
theorem not_isGroupoid_singleObj_nat_equiv :
    ¬ IsGroupoid (SingleObj ℕ ≌ SingleObj ℕ) := by
  intro h
  exact not_isIso_singleObjNatMulTwoEnd (IsGroupoid.all_isIso singleObjNatMulTwoEnd)

end SingleObjWitnesses

/-! ### Bicategorical Coherence and Adjoint Zig-Zag Identities -/

section BicategoricalCoherence

variable {C D E F G : Type*} [Category* C] [Category* D] [Category* E]
  [Category* F] [Category* G]

/-- Horizontal composition of morphisms `α : e₁ ⟶ e₂` in `C ≌ D` and `β : f₁ ⟶ f₂` in `D ≌ E`,
producing a morphism `e₁.trans f₁ ⟶ e₂.trans f₂` in `C ≌ E` via horizontal composition of their
underlying natural transformations. -/
@[expose]
def hcomp {e₁ e₂ : C ≌ D} {f₁ f₂ : D ≌ E} (α : e₁ ⟶ e₂) (β : f₁ ⟶ f₂) :
    e₁.trans f₁ ⟶ e₂.trans f₂ :=
  mkHom (asNatTrans α ◫ asNatTrans β)

/-- Underlying natural transformation of `hcomp α β`. -/
@[simp, grind =]
theorem asNatTrans_hcomp {e₁ e₂ : C ≌ D} {f₁ f₂ : D ≌ E} (α : e₁ ⟶ e₂) (β : f₁ ⟶ f₂) :
    asNatTrans (hcomp α β) = asNatTrans α ◫ asNatTrans β :=
  rfl

/-- Horizontal composition preserves identity morphisms on equivalences. -/
@[simp]
theorem hcomp_id (e : C ≌ D) (f : D ≌ E) :
    hcomp (𝟙 e) (𝟙 f) = 𝟙 (e.trans f) := by
  ext X
  simp

/-- Middle-four interchange law for vertical and horizontal composition of morphisms in categories
of equivalences. -/
theorem hcomp_comp {e₁ e₂ e₃ : C ≌ D} {f₁ f₂ f₃ : D ≌ E}
    (α₁ : e₁ ⟶ e₂) (α₂ : e₂ ⟶ e₃) (β₁ : f₁ ⟶ f₂) (β₂ : f₂ ⟶ f₃) :
    hcomp (α₁ ≫ α₂) (β₁ ≫ β₂) = hcomp α₁ β₁ ≫ hcomp α₂ β₂ := by
  ext X
  simp [NatTrans.exchange]

/-- Left whiskering of a morphism `β : f₁ ⟶ f₂` in `D ≌ E` along `e : C ≌ D`, producing a morphism
`e.trans f₁ ⟶ e.trans f₂` in `C ≌ E`. -/
@[expose]
def whiskerLeft (e : C ≌ D) {f₁ f₂ : D ≌ E} (β : f₁ ⟶ f₂) :
    e.trans f₁ ⟶ e.trans f₂ :=
  mkHom (Functor.whiskerLeft e.functor (asNatTrans β))

/-- Underlying natural transformation of `whiskerLeft e β`. -/
@[simp, grind =]
theorem asNatTrans_whiskerLeft (e : C ≌ D) {f₁ f₂ : D ≌ E} (β : f₁ ⟶ f₂) :
    asNatTrans (whiskerLeft e β) = Functor.whiskerLeft e.functor (asNatTrans β) :=
  rfl

/-- Left whiskering preserves identity morphisms. -/
@[simp]
theorem whiskerLeft_id (e : C ≌ D) (f : D ≌ E) :
    whiskerLeft e (𝟙 f) = 𝟙 (e.trans f) :=
  rfl

/-- Left whiskering preserves vertical composition. -/
@[simp, reassoc]
theorem whiskerLeft_comp (e : C ≌ D) {f₁ f₂ f₃ : D ≌ E}
    (β₁ : f₁ ⟶ f₂) (β₂ : f₂ ⟶ f₃) :
    whiskerLeft e (β₁ ≫ β₂) = whiskerLeft e β₁ ≫ whiskerLeft e β₂ :=
  rfl

/-- Horizontal composition with an identity morphism on the left agrees with `whiskerLeft`. -/
theorem id_hcomp (e : C ≌ D) {f₁ f₂ : D ≌ E} (β : f₁ ⟶ f₂) :
    hcomp (𝟙 e) β = whiskerLeft e β := by
  ext X
  simp

/-- Right whiskering of a morphism `α : e₁ ⟶ e₂` in `C ≌ D` along `f : D ≌ E`, producing a morphism
`e₁.trans f ⟶ e₂.trans f` in `C ≌ E`. -/
@[expose]
def whiskerRight {e₁ e₂ : C ≌ D} (α : e₁ ⟶ e₂) (f : D ≌ E) :
    e₁.trans f ⟶ e₂.trans f :=
  mkHom (Functor.whiskerRight (asNatTrans α) f.functor)

/-- Underlying natural transformation of `whiskerRight α f`. -/
@[simp, grind =]
theorem asNatTrans_whiskerRight {e₁ e₂ : C ≌ D} (α : e₁ ⟶ e₂) (f : D ≌ E) :
    asNatTrans (whiskerRight α f) = Functor.whiskerRight (asNatTrans α) f.functor :=
  rfl

/-- Right whiskering preserves identity morphisms. -/
@[simp]
theorem whiskerRight_id (e : C ≌ D) (f : D ≌ E) :
    whiskerRight (𝟙 e) f = 𝟙 (e.trans f) := by
  ext X
  simp

/-- Right whiskering preserves vertical composition. -/
@[simp, reassoc]
theorem whiskerRight_comp {e₁ e₂ e₃ : C ≌ D}
    (α₁ : e₁ ⟶ e₂) (α₂ : e₂ ⟶ e₃) (f : D ≌ E) :
    whiskerRight (α₁ ≫ α₂) f = whiskerRight α₁ f ≫ whiskerRight α₂ f := by
  ext X
  simp

/-- Horizontal composition with an identity morphism on the right agrees with `whiskerRight`. -/
theorem hcomp_id_right {e₁ e₂ : C ≌ D} (α : e₁ ⟶ e₂) (f : D ≌ E) :
    hcomp α (𝟙 f) = whiskerRight α f := by
  ext X
  simp

/-- Factorization of `hcomp α β` as `whiskerLeft e₁ β ≫ whiskerRight α f₂`. -/
theorem hcomp_eq_whiskerLeft_comp_whiskerRight {e₁ e₂ : C ≌ D} {f₁ f₂ : D ≌ E}
    (α : e₁ ⟶ e₂) (β : f₁ ⟶ f₂) :
    hcomp α β = whiskerLeft e₁ β ≫ whiskerRight α f₂ := by
  ext X
  simp

/-- Factorization of `hcomp α β` as `whiskerRight α f₁ ≫ whiskerLeft e₂ β`. -/
theorem hcomp_eq_whiskerRight_comp_whiskerLeft {e₁ e₂ : C ≌ D} {f₁ f₂ : D ≌ E}
    (α : e₁ ⟶ e₂) (β : f₁ ⟶ f₂) :
    hcomp α β = whiskerRight α f₁ ≫ whiskerLeft e₂ β := by
  ext X
  simp

/-- Horizontal composition of isomorphisms `α : e₁ ≅ e₂` in `C ≌ D` and `β : f₁ ≅ f₂` in `D ≌ E`,
yielding an isomorphism `e₁.trans f₁ ≅ e₂.trans f₂` in `C ≌ E`. -/
@[expose]
def transIso {e₁ e₂ : C ≌ D} {f₁ f₂ : D ≌ E} (α : e₁ ≅ e₂) (β : f₁ ≅ f₂) :
    e₁.trans f₁ ≅ e₂.trans f₂ :=
  mkIso (NatIso.hcomp ((functorFunctor C D).mapIso α) ((functorFunctor D E).mapIso β))

/-- The forward morphism of `transIso α β` is `hcomp α.hom β.hom`. -/
@[simp]
theorem transIso_hom {e₁ e₂ : C ≌ D} {f₁ f₂ : D ≌ E} (α : e₁ ≅ e₂) (β : f₁ ≅ f₂) :
    (transIso α β).hom = hcomp α.hom β.hom :=
  rfl

/-- The inverse morphism of `transIso α β` is `hcomp α.inv β.inv`. -/
@[simp]
theorem transIso_inv {e₁ e₂ : C ≌ D} {f₁ f₂ : D ≌ E} (α : e₁ ≅ e₂) (β : f₁ ≅ f₂) :
    (transIso α β).inv = hcomp α.inv β.inv :=
  rfl

/-- Horizontal composition of identity isomorphisms recovers `Iso.refl (e.trans f)`. -/
@[simp]
theorem transIso_refl (e : C ≌ D) (f : D ≌ E) :
    transIso (Iso.refl e) (Iso.refl f) = Iso.refl (e.trans f) := by
  ext X
  simp

/-- Horizontal composition of isomorphisms commutes with `Iso.symm`. -/
@[simp]
theorem transIso_symm {e₁ e₂ : C ≌ D} {f₁ f₂ : D ≌ E} (α : e₁ ≅ e₂) (β : f₁ ≅ f₂) :
    (transIso α β).symm = transIso α.symm β.symm :=
  rfl

/-- Interchange law for `transIso` and `Iso.trans`. -/
@[simp]
theorem transIso_trans {e₁ e₂ e₃ : C ≌ D} {f₁ f₂ f₃ : D ≌ E}
    (α₁ : e₁ ≅ e₂) (α₂ : e₂ ≅ e₃) (β₁ : f₁ ≅ f₂) (β₂ : f₂ ≅ f₃) :
    transIso (α₁ ≪≫ α₂) (β₁ ≪≫ β₂) = transIso α₁ β₁ ≪≫ transIso α₂ β₂ := by
  ext X
  simp [NatTrans.exchange]

/-- Left bicategorical unitor `(Equivalence.refl (C := C)).trans e ≅ e` in `C ≌ D` lifting
`Functor.leftUnitor e.functor` (corresponding to $\rho_e : e \diamond \mathrm{Id}_{\mathcal{C}}
\xrightarrow{\sim} e$ in functional composition order). -/
@[expose]
def reflTransIso (e : C ≌ D) : (CategoryTheory.Equivalence.refl (C := C)).trans e ≅ e :=
  mkIso (e := (CategoryTheory.Equivalence.refl (C := C)).trans e) (f := e)
    (Functor.leftUnitor e.functor)

/-- Forward component of `reflTransIso e` at `X : C`. -/
@[simp, grind =]
theorem asNatTrans_reflTransIso_hom_app (e : C ≌ D) (X : C) :
    (asNatTrans (reflTransIso e).hom).app X = 𝟙 (e.functor.obj X) :=
  rfl

/-- Inverse component of `reflTransIso e` at `X : C`. -/
@[simp, grind =]
theorem asNatTrans_reflTransIso_inv_app (e : C ≌ D) (X : C) :
    (asNatTrans (reflTransIso e).inv).app X = 𝟙 (e.functor.obj X) :=
  rfl

/-- Right bicategorical unitor `e.trans (Equivalence.refl (C := D)) ≅ e` in `C ≌ D` lifting
`Functor.rightUnitor e.functor` (corresponding to $\lambda_e : \mathrm{Id}_{\mathcal{D}} \diamond e
\xrightarrow{\sim} e$ in functional composition order). -/
@[expose]
def transReflIso (e : C ≌ D) : e.trans (CategoryTheory.Equivalence.refl (C := D)) ≅ e :=
  mkIso (e := e.trans (CategoryTheory.Equivalence.refl (C := D))) (f := e)
    (Functor.rightUnitor e.functor)

/-- Forward component of `transReflIso e` at `X : C`. -/
@[simp, grind =]
theorem asNatTrans_transReflIso_hom_app (e : C ≌ D) (X : C) :
    (asNatTrans (transReflIso e).hom).app X = 𝟙 (e.functor.obj X) :=
  rfl

/-- Inverse component of `transReflIso e` at `X : C`. -/
@[simp, grind =]
theorem asNatTrans_transReflIso_inv_app (e : C ≌ D) (X : C) :
    (asNatTrans (transReflIso e).inv).app X = 𝟙 (e.functor.obj X) :=
  rfl

/-- Bicategorical associator `(e.trans f).trans g ≅ e.trans (f.trans g)` in `C ≌ F` lifting
`Functor.associator e.functor f.functor g.functor`. -/
@[expose]
def transAssocIso (e : C ≌ D) (f : D ≌ E) (g : E ≌ F) :
    (e.trans f).trans g ≅ e.trans (f.trans g) :=
  mkIso (e := (e.trans f).trans g) (f := e.trans (f.trans g))
    (Functor.associator e.functor f.functor g.functor)

/-- Forward component of `transAssocIso e f g` at `X : C`. -/
@[simp, grind =]
theorem asNatTrans_transAssocIso_hom_app (e : C ≌ D) (f : D ≌ E) (g : E ≌ F) (X : C) :
    (asNatTrans (transAssocIso e f g).hom).app X =
      𝟙 (g.functor.obj (f.functor.obj (e.functor.obj X))) :=
  rfl

/-- Inverse component of `transAssocIso e f g` at `X : C`. -/
@[simp, grind =]
theorem asNatTrans_transAssocIso_inv_app (e : C ≌ D) (f : D ≌ E) (g : E ≌ F) (X : C) :
    (asNatTrans (transAssocIso e f g).inv).app X =
      𝟙 (g.functor.obj (f.functor.obj (e.functor.obj X))) :=
  rfl

/-- Mac Lane's triangle identity for composable equivalences `e : C ≌ D` and `f : D ≌ E` in
`C ≌ E`. -/
@[reassoc]
theorem triangle (e : C ≌ D) (f : D ≌ E) :
    (transAssocIso e (CategoryTheory.Equivalence.refl (C := D)) f).hom ≫
      whiskerLeft e (reflTransIso f).hom =
      whiskerRight (transReflIso e).hom f := by
  ext X
  simp

/-- Mac Lane's pentagon identity for four composable equivalences `e : C ≌ D`, `f : D ≌ E`,
`g : E ≌ F`, and `h : F ≌ G` in `C ≌ G`. -/
@[reassoc]
theorem pentagon (e : C ≌ D) (f : D ≌ E) (g : E ≌ F) (h : F ≌ G) :
    whiskerRight (transAssocIso e f g).hom h ≫
      (transAssocIso e (f.trans g) h).hom ≫
        whiskerLeft e (transAssocIso f g h).hom =
      (transAssocIso (e.trans f) g h).hom ≫
        (transAssocIso e f (g.trans h)).hom := by
  ext X
  simp

/-- Double symmetry on equivalences of categories is strictly involutive: `e.symm.symm = e`. -/
@[scoped simp]
theorem symm_symm (e : C ≌ D) : e.symm.symm = e :=
  rfl

/-- Right cancellation isomorphism `e.trans e.symm ≅ Equivalence.refl (C := C)` in `C ≌ C`
induced by the inverse unit `e.unitIso.symm` (corresponding to $\tau_e : e^{\mathrm{symm}} \diamond
e \xrightarrow{\sim} \mathrm{Id}_{\mathcal{C}}$ in functional composition order). -/
@[expose]
def transSymmIso (e : C ≌ D) : e.trans e.symm ≅ CategoryTheory.Equivalence.refl (C := C) :=
  mkIso (e := e.trans e.symm) (f := CategoryTheory.Equivalence.refl (C := C)) e.unitIso.symm

/-- Forward component of `transSymmIso e` at `X : C`. -/
@[simp, grind =]
theorem asNatTrans_transSymmIso_hom_app (e : C ≌ D) (X : C) :
    (asNatTrans (transSymmIso e).hom).app X = e.unitInv.app X :=
  rfl

/-- Inverse component of `transSymmIso e` at `X : C`. -/
@[simp, grind =]
theorem asNatTrans_transSymmIso_inv_app (e : C ≌ D) (X : C) :
    (asNatTrans (transSymmIso e).inv).app X = e.unit.app X :=
  rfl

/-- Left cancellation isomorphism `e.symm.trans e ≅ Equivalence.refl (C := D)` in `D ≌ D`
induced by the counit `e.counitIso` (corresponding to $\sigma_e : e \diamond e^{\mathrm{symm}}
\xrightarrow{\sim} \mathrm{Id}_{\mathcal{D}}$ in functional composition order). -/
@[expose]
def symmTransIso (e : C ≌ D) : e.symm.trans e ≅ CategoryTheory.Equivalence.refl (C := D) :=
  mkIso (e := e.symm.trans e) (f := CategoryTheory.Equivalence.refl (C := D)) e.counitIso

/-- Forward component of `symmTransIso e` at `Y : D`. -/
@[simp, grind =]
theorem asNatTrans_symmTransIso_hom_app (e : C ≌ D) (Y : D) :
    (asNatTrans (symmTransIso e).hom).app Y = e.counit.app Y :=
  rfl

/-- Inverse component of `symmTransIso e` at `Y : D`. -/
@[simp, grind =]
theorem asNatTrans_symmTransIso_inv_app (e : C ≌ D) (Y : D) :
    (asNatTrans (symmTransIso e).inv).app Y = e.counitInv.app Y :=
  rfl

/-- First coherent adjoint zig-zag identity in `C ≌ D`: cancelling `e.symm.trans e` on the right of
`(e.trans e.symm).trans e` via `symmTransIso e` agrees with cancelling `e.trans e.symm` on the left
via `transSymmIso e`. -/
@[reassoc]
theorem transAssocIso_whiskerLeft_symmTransIso_transReflIso (e : C ≌ D) :
    (transAssocIso e e.symm e).hom ≫
      whiskerLeft e (symmTransIso e).hom ≫
        (transReflIso e).hom =
      whiskerRight (transSymmIso e).hom e ≫
        (reflTransIso e).hom := by
  ext X
  simp [counit_app_functor]

/-- Second coherent adjoint zig-zag identity in `D ≌ C`: cancelling `e.symm.trans e` on the left of
`(e.symm.trans e).trans e.symm` via `symmTransIso e` agrees with cancelling `e.trans e.symm` on the
right via `transSymmIso e`. -/
@[reassoc]
theorem transAssocIso_whiskerLeft_transSymmIso_transReflIso (e : C ≌ D) :
    whiskerRight (symmTransIso e).hom e.symm ≫
      (reflTransIso e.symm).hom =
      (transAssocIso e.symm e e.symm).hom ≫
        whiskerLeft e.symm (transSymmIso e).hom ≫
          (transReflIso e.symm).hom := by
  ext Y
  simp [unitInv_app_inverse]

end BicategoricalCoherence

end Equivalence

namespace Functor

/-! ### Bi-Quasi-Invertible Functors, Two-Out-of-Six Closure, and `Cat` Bridge -/

section BiQuasiInvertibleAndTwoOutOfSix

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]

/-- A functor `G : B ⥤ C` admits a left quasi-inverse (retraction up to natural isomorphism,
in functional composition order) if there exists a functor `L : C ⥤ B` together with a natural
isomorphism `G ⋙ L ≅ 𝟭 B`. -/
class HasLeftQuasiInv (G : B ⥤ C) : Prop where
  /-- Existence of a left quasi-inverse `L : C ⥤ B` with `G ⋙ L ≅ 𝟭 B`. -/
  exists_leftQuasiInv : ∃ L : C ⥤ B, Nonempty (G ⋙ L ≅ 𝟭 B)

/-- A functor `G : B ⥤ C` admits a right quasi-inverse (section up to natural isomorphism,
in functional composition order) if there exists a functor `R : C ⥤ B` together with a natural
isomorphism `R ⋙ G ≅ 𝟭 C`. -/
class HasRightQuasiInv (G : B ⥤ C) : Prop where
  /-- Existence of a right quasi-inverse `R : C ⥤ B` with `R ⋙ G ≅ 𝟭 C`. -/
  exists_rightQuasiInv : ∃ R : C ⥤ B, Nonempty (R ⋙ G ≅ 𝟭 C)

/-- A functor `G : B ⥤ C` is bi-quasi-invertible up to natural isomorphism if it admits both a
left quasi-inverse (`G ⋙ L ≅ 𝟭 B`) and a right quasi-inverse (`R ⋙ G ≅ 𝟭 C`). -/
class IsBiQuasiInvertible (G : B ⥤ C) : Prop extends
  HasLeftQuasiInv G, HasRightQuasiInv G

/-- Characterization of `HasLeftQuasiInv G` via existence of a left quasi-inverse. -/
@[grind =]
theorem hasLeftQuasiInv_iff (G : B ⥤ C) :
    HasLeftQuasiInv G ↔ ∃ L : C ⥤ B, Nonempty (G ⋙ L ≅ 𝟭 B) :=
  ⟨fun h ↦ h.exists_leftQuasiInv, fun h ↦ ⟨h⟩⟩

/-- Characterization of `HasRightQuasiInv G` via existence of a right quasi-inverse. -/
@[grind =]
theorem hasRightQuasiInv_iff (G : B ⥤ C) :
    HasRightQuasiInv G ↔ ∃ R : C ⥤ B, Nonempty (R ⋙ G ≅ 𝟭 C) :=
  ⟨fun h ↦ h.exists_rightQuasiInv, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsBiQuasiInvertible G` as having both left and right quasi-inverses. -/
@[grind =]
theorem isBiQuasiInvertible_iff (G : B ⥤ C) :
    IsBiQuasiInvertible G ↔ HasLeftQuasiInv G ∧ HasRightQuasiInv G :=
  ⟨fun h ↦ ⟨h.toHasLeftQuasiInv, h.toHasRightQuasiInv⟩,
   fun ⟨hL, hR⟩ ↦ { toHasLeftQuasiInv := hL, toHasRightQuasiInv := hR }⟩

/-- Canonical natural isomorphism `L ≅ R` between any left quasi-inverse `(L, eL : G ⋙ L ≅ 𝟭 B)`
and any right quasi-inverse `(R, eR : R ⋙ G ≅ 𝟭 C)` of `G : B ⥤ C`, formed by whiskering
`L ≅ (R ⋙ G) ⋙ L ≅ R ⋙ (G ⋙ L) ≅ R`. -/
@[expose]
def leftRightQuasiInvIso {G : B ⥤ C} {L R : C ⥤ B}
    (eL : G ⋙ L ≅ 𝟭 B) (eR : R ⋙ G ≅ 𝟭 C) : L ≅ R :=
  (CategoryTheory.Functor.leftUnitor L).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight eR.symm L ≪≫
      CategoryTheory.Functor.associator R G L ≪≫
        CategoryTheory.Functor.isoWhiskerLeft R eL ≪≫
          CategoryTheory.Functor.rightUnitor R

/-- Forward component of `leftRightQuasiInvIso eL eR` at `X : C`. -/
@[simp, grind =]
theorem leftRightQuasiInvIso_hom_app {G : B ⥤ C} {L R : C ⥤ B}
    (eL : G ⋙ L ≅ 𝟭 B) (eR : R ⋙ G ≅ 𝟭 C) (X : C) :
    (leftRightQuasiInvIso eL eR).hom.app X =
      L.map (eR.inv.app X) ≫ eL.hom.app (R.obj X) := by
  simp [leftRightQuasiInvIso]

/-- Inverse component of `leftRightQuasiInvIso eL eR` at `X : C`. -/
@[simp, grind =]
theorem leftRightQuasiInvIso_inv_app {G : B ⥤ C} {L R : C ⥤ B}
    (eL : G ⋙ L ≅ 𝟭 B) (eR : R ⋙ G ≅ 𝟭 C) (X : C) :
    (leftRightQuasiInvIso eL eR).inv.app X =
      eL.inv.app (R.obj X) ≫ L.map (eR.hom.app X) := by
  simp [leftRightQuasiInvIso]

/-- Explicit promotion of a functor `G : B ⥤ C` equipped with a left quasi-inverse
`(L, eL : G ⋙ L ≅ 𝟭 B)` and a right quasi-inverse `(R, eR : R ⋙ G ≅ 𝟭 C)` to a half-adjoint
equivalence `B ≌ C` with forward functor `G` and inverse functor `L`. -/
@[expose]
def equivalenceOfBiQuasiInvertible (G : B ⥤ C) (L R : C ⥤ B)
    (eL : G ⋙ L ≅ 𝟭 B) (eR : R ⋙ G ≅ 𝟭 C) : B ≌ C :=
  CategoryTheory.Equivalence.mk G L eL.symm
    (CategoryTheory.Functor.isoWhiskerRight (leftRightQuasiInvIso eL eR) G ≪≫ eR)

/-- The forward functor of `equivalenceOfBiQuasiInvertible G L R eL eR` is `G`. -/
@[simp]
theorem equivalenceOfBiQuasiInvertible_functor (G : B ⥤ C) (L R : C ⥤ B)
    (eL : G ⋙ L ≅ 𝟭 B) (eR : R ⋙ G ≅ 𝟭 C) :
    (equivalenceOfBiQuasiInvertible G L R eL eR).functor = G :=
  rfl

/-- The inverse functor of `equivalenceOfBiQuasiInvertible G L R eL eR` is `L`. -/
@[simp]
theorem equivalenceOfBiQuasiInvertible_inverse (G : B ⥤ C) (L R : C ⥤ B)
    (eL : G ⋙ L ≅ 𝟭 B) (eR : R ⋙ G ≅ 𝟭 C) :
    (equivalenceOfBiQuasiInvertible G L R eL eR).inverse = L :=
  rfl

/-- Every bi-quasi-invertible functor `G : B ⥤ C` is an equivalence of categories. -/
theorem isEquivalence_of_isBiQuasiInvertible (G : B ⥤ C) [IsBiQuasiInvertible G] :
    G.IsEquivalence := by
  obtain ⟨L, ⟨eL⟩⟩ := HasLeftQuasiInv.exists_leftQuasiInv (G := G)
  obtain ⟨R, ⟨eR⟩⟩ := HasRightQuasiInv.exists_rightQuasiInv (G := G)
  exact (equivalenceOfBiQuasiInvertible G L R eL eR).isEquivalence_functor

/-- Every equivalence of categories `G : B ⥤ C` is bi-quasi-invertible. -/
instance instIsBiQuasiInvertibleOfIsEquivalence (G : B ⥤ C) [G.IsEquivalence] :
    IsBiQuasiInvertible G where
  exists_leftQuasiInv := ⟨G.inv, ⟨G.asEquivalence.unitIso.symm⟩⟩
  exists_rightQuasiInv := ⟨G.inv, ⟨G.asEquivalence.counitIso⟩⟩

/-- A functor `G : B ⥤ C` is an equivalence of categories if and only if it is bi-quasi-invertible
up to natural isomorphism. -/
theorem isEquivalence_iff_isBiQuasiInvertible (G : B ⥤ C) :
    G.IsEquivalence ↔ IsBiQuasiInvertible G :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ isEquivalence_of_isBiQuasiInvertible G⟩

/-- Two-out-of-six for the middle functor: if `F ⋙ G` and `G ⋙ H` are equivalences of categories,
then `G` is an equivalence of categories. -/
theorem isEquivalence_middle_of_two_out_of_six (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ D)
    [(F ⋙ G).IsEquivalence] [(G ⋙ H).IsEquivalence] : G.IsEquivalence := by
  have : IsBiQuasiInvertible G :=
    { exists_leftQuasiInv :=
        ⟨H ⋙ (G ⋙ H).inv,
          ⟨(Functor.associator G H (G ⋙ H).inv).symm ≪≫
            (G ⋙ H).asEquivalence.unitIso.symm⟩⟩
      exists_rightQuasiInv :=
        ⟨(F ⋙ G).inv ⋙ F,
          ⟨Functor.associator (F ⋙ G).inv F G ≪≫
            (F ⋙ G).asEquivalence.counitIso⟩⟩ }
  exact isEquivalence_of_isBiQuasiInvertible G

/-- Two-out-of-six for the first functor: if `F ⋙ G` and `G ⋙ H` are equivalences of categories,
then `F` is an equivalence of categories. -/
theorem isEquivalence_left_of_two_out_of_six (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ D)
    [(F ⋙ G).IsEquivalence] [(G ⋙ H).IsEquivalence] : F.IsEquivalence := by
  have : G.IsEquivalence := isEquivalence_middle_of_two_out_of_six F G H
  exact isEquivalence_of_comp_right F G

/-- Two-out-of-six for the third functor: if `F ⋙ G` and `G ⋙ H` are equivalences of categories,
then `H` is an equivalence of categories. -/
theorem isEquivalence_right_of_two_out_of_six (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ D)
    [(F ⋙ G).IsEquivalence] [(G ⋙ H).IsEquivalence] : H.IsEquivalence := by
  have : G.IsEquivalence := isEquivalence_middle_of_two_out_of_six F G H
  exact isEquivalence_of_comp_left G H

/-- Two-out-of-six for the triple composite: if `F ⋙ G` and `G ⋙ H` are equivalences of
categories, then `F ⋙ G ⋙ H` is an equivalence of categories. -/
theorem isEquivalence_triple_of_two_out_of_six (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ D)
    [(F ⋙ G).IsEquivalence] [(G ⋙ H).IsEquivalence] : (F ⋙ G ⋙ H).IsEquivalence := by
  have : F.IsEquivalence := isEquivalence_left_of_two_out_of_six F G H
  infer_instance

/-- Full two-out-of-six closure: if `F ⋙ G` and `G ⋙ H` are equivalences of categories, then all
four functors `F`, `G`, `H`, and `F ⋙ G ⋙ H` are equivalences of categories. -/
theorem isEquivalence_of_two_out_of_six (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ D)
    [(F ⋙ G).IsEquivalence] [(G ⋙ H).IsEquivalence] :
    F.IsEquivalence ∧ G.IsEquivalence ∧ H.IsEquivalence ∧ (F ⋙ G ⋙ H).IsEquivalence :=
  ⟨isEquivalence_left_of_two_out_of_six F G H,
   isEquivalence_middle_of_two_out_of_six F G H,
   isEquivalence_right_of_two_out_of_six F G H,
   isEquivalence_triple_of_two_out_of_six F G H⟩

/-- Natural-isomorphism form of two-out-of-six: if `F ⋙ G ≅ E₁` and `G ⋙ H ≅ E₂` for equivalences
`E₁ : A ⥤ C` and `E₂ : B ⥤ D`, then `F`, `G`, `H`, and `F ⋙ G ⋙ H` are all equivalences of
categories. -/
theorem isEquivalence_of_two_out_of_six_iso (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ D)
    {E₁ : A ⥤ C} {E₂ : B ⥤ D} (e₁ : F ⋙ G ≅ E₁) (e₂ : G ⋙ H ≅ E₂)
    [E₁.IsEquivalence] [E₂.IsEquivalence] :
    F.IsEquivalence ∧ G.IsEquivalence ∧ H.IsEquivalence ∧ (F ⋙ G ⋙ H).IsEquivalence := by
  have : (F ⋙ G).IsEquivalence := isEquivalence_of_iso e₁.symm
  have : (G ⋙ H).IsEquivalence := isEquivalence_of_iso e₂.symm
  exact isEquivalence_of_two_out_of_six F G H

end BiQuasiInvertibleAndTwoOutOfSix

section DiscreteSeparationWitnesses

/-- The discrete inclusion functor `Discrete ℤ ⥤ Discrete (ℤ × ℤ)` sending `n` to `(n, 0)`. -/
@[expose]
def discreteIntInclFst : Discrete ℤ ⥤ Discrete (ℤ × ℤ) :=
  Discrete.functor fun n : ℤ ↦ Discrete.mk (n, (0 : ℤ))

/-- Object action of `discreteIntInclFst`. -/
@[simp, grind =]
theorem discreteIntInclFst_obj (n : ℤ) :
    discreteIntInclFst.obj ⟨n⟩ = ⟨(n, 0)⟩ :=
  rfl

/-- The discrete first-projection functor `Discrete (ℤ × ℤ) ⥤ Discrete ℤ` sending `(n, m)` to
`n`. -/
@[expose]
def discreteIntProdFst : Discrete (ℤ × ℤ) ⥤ Discrete ℤ :=
  Discrete.functor fun p : ℤ × ℤ ↦ Discrete.mk p.1

/-- Object action of `discreteIntProdFst`. -/
@[simp, grind =]
theorem discreteIntProdFst_obj (p : ℤ × ℤ) :
    discreteIntProdFst.obj ⟨p⟩ = ⟨p.1⟩ :=
  rfl

/-- `discreteIntProdFst` is a strict retraction of `discreteIntInclFst`. -/
@[simp, grind =]
theorem discreteIntInclFst_comp_discreteIntProdFst :
    discreteIntInclFst ⋙ discreteIntProdFst = 𝟭 (Discrete ℤ) := by
  ext n
  rfl

/-- `discreteIntInclFst` admits a left quasi-inverse (`discreteIntProdFst`). -/
scoped instance instHasLeftQuasiInvDiscreteIntInclFst :
    HasLeftQuasiInv discreteIntInclFst :=
  ⟨⟨discreteIntProdFst, ⟨eqToIso discreteIntInclFst_comp_discreteIntProdFst⟩⟩⟩

/-- `discreteIntProdFst` admits a right quasi-inverse (`discreteIntInclFst`). -/
scoped instance instHasRightQuasiInvDiscreteIntProdFst :
    HasRightQuasiInv discreteIntProdFst :=
  ⟨⟨discreteIntInclFst, ⟨eqToIso discreteIntInclFst_comp_discreteIntProdFst⟩⟩⟩

/-- `discreteIntInclFst` admits no right quasi-inverse because `⟨(0, 1)⟩` lies outside its
essential image. -/
theorem not_hasRightQuasiInv_discreteIntInclFst :
    ¬ HasRightQuasiInv discreteIntInclFst := by
  rintro ⟨R, ⟨eR⟩⟩
  have h := Discrete.eq_of_hom (eR.hom.app ⟨(0, 1)⟩)
  have h2 : (0 : ℤ) = 1 := congrArg (fun p : ℤ × ℤ ↦ p.2) h
  exact absurd h2 (by decide)

/-- Having a left quasi-inverse alone does not make `discreteIntInclFst` an equivalence of
categories. -/
theorem not_isEquivalence_discreteIntInclFst :
    ¬ discreteIntInclFst.IsEquivalence := by
  rw [isEquivalence_iff_isBiQuasiInvertible, isBiQuasiInvertible_iff]
  rintro ⟨-, hR⟩
  exact not_hasRightQuasiInv_discreteIntInclFst hR

/-- `discreteIntProdFst` admits no left quasi-inverse because it identifies the non-isomorphic
objects `⟨(0, 0)⟩` and `⟨(0, 1)⟩`. -/
theorem not_hasLeftQuasiInv_discreteIntProdFst :
    ¬ HasLeftQuasiInv discreteIntProdFst := by
  rintro ⟨L, ⟨eL⟩⟩
  have h0 := Discrete.eq_of_hom (eL.hom.app ⟨(0, 0)⟩)
  have h1 := Discrete.eq_of_hom (eL.hom.app ⟨(0, 1)⟩)
  have h01 : ((0 : ℤ), (0 : ℤ)) = (0, 1) := h0.symm.trans h1
  have h01' : (0 : ℤ) = 1 := congrArg (fun p : ℤ × ℤ ↦ p.2) h01
  exact absurd h01' (by decide)

/-- Having a right quasi-inverse alone does not make `discreteIntProdFst` an equivalence of
categories. -/
theorem not_isEquivalence_discreteIntProdFst :
    ¬ discreteIntProdFst.IsEquivalence := by
  rw [isEquivalence_iff_isBiQuasiInvertible, isBiQuasiInvertible_iff]
  rintro ⟨hL, -⟩
  exact not_hasLeftQuasiInv_discreteIntProdFst hL

end DiscreteSeparationWitnesses

section BicategoryCatBridge

universe v u

variable {B C : Type u} [Category.{v} B] [Category.{v} C]

/-- Same-universe bridge to `Bicategory.HasRightQuasiInverse` in the strict bicategory `Cat.{v, u}`:
a functor `G : B ⥤ C` admits a left quasi-inverse (`G ⋙ L ≅ 𝟭 B`, functional composition order) if
and only if `G.toCatHom : Cat.of B ⟶ Cat.of C` admits a diagrammatic right quasi-inverse
(`G.toCatHom ≫ h ≅ 𝟙 (Cat.of B)`) in `Cat.{v, u}`. -/
theorem hasLeftQuasiInv_iff_bicategory_hasRightQuasiInverse (G : B ⥤ C) :
    HasLeftQuasiInv G ↔ Bicategory.HasRightQuasiInverse G.toCatHom := by
  rw [hasLeftQuasiInv_iff, Bicategory.hasRightQuasiInverse_iff]
  refine ⟨fun ⟨L, ⟨eL⟩⟩ ↦ ⟨L.toCatHom, ⟨Cat.Hom.isoMk eL⟩⟩,
    fun ⟨h, ⟨e⟩⟩ ↦ ⟨h.toFunctor, ⟨Cat.Hom.toNatIso e⟩⟩⟩

/-- Same-universe bridge to `Bicategory.HasLeftQuasiInverse` in the strict bicategory `Cat.{v, u}`:
a functor `G : B ⥤ C` admits a right quasi-inverse (`R ⋙ G ≅ 𝟭 C`, functional composition order) if
and only if `G.toCatHom : Cat.of B ⟶ Cat.of C` admits a diagrammatic left quasi-inverse
(`g ≫ G.toCatHom ≅ 𝟙 (Cat.of C)`) in `Cat.{v, u}`. -/
theorem hasRightQuasiInv_iff_bicategory_hasLeftQuasiInverse (G : B ⥤ C) :
    HasRightQuasiInv G ↔ Bicategory.HasLeftQuasiInverse G.toCatHom := by
  rw [hasRightQuasiInv_iff, Bicategory.hasLeftQuasiInverse_iff]
  refine ⟨fun ⟨R, ⟨eR⟩⟩ ↦ ⟨R.toCatHom, ⟨Cat.Hom.isoMk eR⟩⟩,
    fun ⟨g, ⟨e⟩⟩ ↦ ⟨g.toFunctor, ⟨Cat.Hom.toNatIso e⟩⟩⟩

/-- Same-universe bridge to `Bicategory.IsBiInvertible` in the strict bicategory `Cat.{v, u}`:
a functor `G : B ⥤ C` is bi-quasi-invertible if and only if `G.toCatHom : Cat.of B ⟶ Cat.of C` is
bi-invertible in `Cat.{v, u}`. -/
theorem isBiQuasiInvertible_iff_bicategory_isBiInvertible (G : B ⥤ C) :
    IsBiQuasiInvertible G ↔ Bicategory.IsBiInvertible G.toCatHom := by
  rw [isBiQuasiInvertible_iff, Bicategory.isBiInvertible_iff,
    hasLeftQuasiInv_iff_bicategory_hasRightQuasiInverse,
    hasRightQuasiInv_iff_bicategory_hasLeftQuasiInverse, and_comm]

/-- Same-universe bridge to `Bicategory.IsEquivalence` in the strict bicategory `Cat.{v, u}`:
a functor `G : B ⥤ C` is an equivalence of categories if and only if
`G.toCatHom : Cat.of B ⟶ Cat.of C` is an internal equivalence in `Cat.{v, u}`. -/
theorem isEquivalence_iff_bicategory_isEquivalence (G : B ⥤ C) :
    G.IsEquivalence ↔ Bicategory.IsEquivalence G.toCatHom := by
  rw [isEquivalence_iff_isBiQuasiInvertible, Bicategory.isEquivalence_iff_isBiInvertible,
    isBiQuasiInvertible_iff_bicategory_isBiInvertible]

end BicategoryCatBridge

end Functor

end PaperLib.CategoryTheory
