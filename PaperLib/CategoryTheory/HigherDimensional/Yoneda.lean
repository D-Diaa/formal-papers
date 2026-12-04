/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Bicategory.Yoneda
public import PaperLib.CategoryTheory.HigherDimensional.Biequivalence

/-!
# The Bicategorical Yoneda Lemma and Local Equivalence of the 2-Yoneda Embedding

Building on the bicategorical Yoneda lemma in `PaperLib.CategoryTheory.Bicategory.Yoneda`
(`yonedaEval`, `yonedaLift`, `yonedaLemmaUnitComponentIso`, `yonedaLemmaUnitIso`,
`yonedaLemmaCounitIso`, `yonedaLemmaEquiv`, `yonedaMapFunctorCompEvalIso`,
`yoneda_mapFunctor_isEquivalence`), this module packages the contravariant `2`-Yoneda
pseudofunctor `Bicategory.yoneda : B ⥤ᵖ Bᵒᵖ ⥤ᵖ Cat` as a `Pseudofunctor.IsLocalEquivalence`
(deducing conservativity on internal equivalences and object equivalences) and separates
`IsLocalEquivalence` from `IsBiessSurj` and `IsBiequivalence` for `Bicategory.yoneda` on a
`[Nontrivial]` bicategory.

## Main declarations

* `CategoryTheory.Bicategory.instIsLocalEquivalenceYoneda`,
  `CategoryTheory.Bicategory.isEquivalence_yoneda_map_iff`,
  `CategoryTheory.Bicategory.nonempty_yoneda_obj_equivalence_iff`: local equivalence instance
  (from `yoneda_mapFunctor_isEquivalence`) and reflection of internal equivalences and object
  equivalences for `Bicategory.yoneda`.
* `CategoryTheory.Bicategory.constEmptyCatPseudofunctor`,
  `CategoryTheory.Bicategory.isLocalEquivalence_yoneda_discreteFin2`,
  `CategoryTheory.Bicategory.not_isBiessSurj_yoneda_discreteFin2`,
  `CategoryTheory.Bicategory.not_isBiequivalence_yoneda_discreteFin2`: `[Nontrivial]` separation
  witness showing that `Bicategory.yoneda` on `LocallyDiscrete (Discrete (Fin 2))` is a local
  equivalence that is neither biessentially surjective nor a biequivalence.
-/

@[expose] public section

universe w₁ v₁ u₁

namespace CategoryTheory.Bicategory

open Opposite Bicategory.Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section YonedaLocalEquivalence

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- **Local equivalence of the `2`-Yoneda embedding**: for any bicategory `B`, the contravariant
`2`-Yoneda pseudofunctor `Bicategory.yoneda : B ⥤ᵖ Bᵒᵖ ⥤ᵖ Cat` is a local equivalence (and hence
locally full, locally faithful, and locally essentially surjective). -/
instance instIsLocalEquivalenceYoneda : (Bicategory.yoneda (B := B)).IsLocalEquivalence :=
  ⟨yoneda_mapFunctor_isEquivalence⟩

/-- **Conservativity of `2`-Yoneda on `1`-cells**: a `1`-cell `f : a ⟶ b` in `B` is an internal
equivalence if and only if `yoneda.map f` is an internal equivalence in `Bᵒᵖ ⥤ᵖ Cat`. -/
theorem isEquivalence_yoneda_map_iff {a b : B} (f : a ⟶ b) :
    IsEquivalence (yoneda.map f) ↔ IsEquivalence f :=
  yoneda.isEquivalence_map_iff f

/-- **Conservativity of `2`-Yoneda on objects**: two objects `a, b : B` are internally equivalent in
`B` if and only if their representable pseudofunctors `yoneda.obj a` and `yoneda.obj b` are
internally equivalent in `Bᵒᵖ ⥤ᵖ Cat`. -/
@[simp, grind =]
theorem nonempty_yoneda_obj_equivalence_iff (a b : B) :
    Nonempty (yoneda.obj a ≌ yoneda.obj b) ↔ Nonempty (a ≌ b) :=
  yoneda.nonempty_equivalence_obj_iff a b

end YonedaLocalEquivalence

section SeparationWitness

/-- The constant empty-category pseudofunctor `Bᵒᵖ ⥤ᵖ Cat.{w₁, w₁}` sending every object to
`Cat.of (Discrete PEmpty)` and every `1`-cell and `2`-cell to identities. -/
def constEmptyCatPseudofunctor (B : Type u₁) [Bicategory.{w₁, v₁} B] :
    Bᵒᵖ ⥤ᵖ Cat.{w₁, w₁} where
  obj _ := Cat.of (Discrete PEmpty.{w₁ + 1})
  map _ := (𝟭 (Discrete PEmpty.{w₁ + 1})).toCatHom
  map₂ _ := 𝟙 _
  mapId _ := Iso.refl _
  mapComp _ := fun _ ↦ Iso.refl _
  map₂_whisker_left _ _ _ _ := by ext x; exact PEmpty.elim x.as
  map₂_whisker_right _ _ := by ext x; exact PEmpty.elim x.as
  map₂_associator _ _ _ := by ext x; exact PEmpty.elim x.as
  map₂_left_unitor _ := by ext x; exact PEmpty.elim x.as
  map₂_right_unitor _ := by ext x; exact PEmpty.elim x.as

@[simp]
theorem constEmptyCatPseudofunctor_obj {B : Type u₁} [Bicategory.{w₁, v₁} B] (x : Bᵒᵖ) :
    (constEmptyCatPseudofunctor B).obj x = Cat.of (Discrete PEmpty.{w₁ + 1}) := rfl

@[simp]
theorem constEmptyCatPseudofunctor_map {B : Type u₁} [Bicategory.{w₁, v₁} B] {x y : Bᵒᵖ}
    (f : x ⟶ y) :
    (constEmptyCatPseudofunctor B).map f = (𝟭 (Discrete PEmpty.{w₁ + 1})).toCatHom := rfl

/-- Positive `[Nontrivial]` witness: `Bicategory.yoneda` on the `[Nontrivial]` two-object discrete
bicategory `LocallyDiscrete (Discrete (Fin 2))` is a local equivalence. -/
theorem isLocalEquivalence_yoneda_discreteFin2 :
    (Bicategory.yoneda (B := LocallyDiscrete (Discrete (Fin 2)))).IsLocalEquivalence :=
  inferInstance

/-- Negative `[Nontrivial]` witness: `Bicategory.yoneda` on `LocallyDiscrete (Discrete (Fin 2))` is
not biessentially surjective, because the constant empty-category pseudofunctor has empty value at
every object whereas `yoneda.obj a` contains `𝟙 a` at `op a`. -/
theorem not_isBiessSurj_yoneda_discreteFin2 :
    ¬ (Bicategory.yoneda (B := LocallyDiscrete (Discrete (Fin 2)))).IsBiessSurj := by
  rintro ⟨h⟩
  obtain ⟨a, ⟨e⟩⟩ :=
    h (constEmptyCatPseudofunctor (LocallyDiscrete (Discrete (Fin 2))))
  let x : Discrete PEmpty.{1} := (e.hom.app (op a)).toFunctor.obj (𝟙 a)
  exact PEmpty.elim x.as

/-- Consequently, `Bicategory.yoneda` on the `[Nontrivial]` bicategory
`LocallyDiscrete (Discrete (Fin 2))` is not a biequivalence, separating `IsLocalEquivalence` from
`IsBiessSurj` and `IsBiequivalence` on `2`-Yoneda. -/
theorem not_isBiequivalence_yoneda_discreteFin2 :
    ¬ (Bicategory.yoneda (B := LocallyDiscrete (Discrete (Fin 2)))).IsBiequivalence := by
  rw [Pseudofunctor.isBiequivalence_iff]
  exact fun h ↦ not_isBiessSurj_yoneda_discreteFin2 h.1

end SeparationWitness

end CategoryTheory.Bicategory
