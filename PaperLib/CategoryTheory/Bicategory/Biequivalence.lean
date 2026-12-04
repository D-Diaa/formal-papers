/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.HigherDimensional.Strictification
public import Mathlib.Data.ZMod.Defs

/-!
# Postcomposition, Biequivalence Evaluation, Whitehead Witnesses, and Strictification

Two-categorical calculus of functor bicategories and biequivalences on arbitrary bicategories,
unifying onto the canonical declarations in `PaperLib.CategoryTheory.HigherDimensional`
(`InternalEquivalence`, `Biequivalence`, `Strictification`), verified under standard Lean axioms:

1. **Postcomposition pseudofunctor and biequivalence calculus**: right whiskering of modifications
   (`whiskerRight₂`), coherence modifications (`whiskerRightId`, `whiskerRightComp`), the
   postcomposition pseudofunctor `postcomp : (B ⥤ᵖ B') ⥤ᵖ (B ⥤ᵖ C)` extending
   `Pseudofunctor.whiskerRight`, and objectwise unit/counit adjoint equivalences
   (`Biequivalence.{unitObjEquiv, counitObjEquiv}`).
2. **Local equivalence detection**: `Pseudofunctor.nonempty_iso_map_iff` for
   `[F.IsLocalEquivalence]`, complementing `Pseudofunctor.{isEquivalence_map_iff,
   nonempty_equivalence_obj_iff}` and
   `StrongTrans.{equivOfApp, isEquivalence_app, isEquivalence_iff}`.
3. **Independence witnesses for Whitehead's theorem**: concrete `[Nontrivial]` bicategory witnesses
   (`punitToBoolPseudofunctor` and `singleObjZModTwoToPUnitPseudofunctor`) separating
   `Pseudofunctor.IsLocalEquivalence` and `Pseudofunctor.IsBiessSurj` against
   `Pseudofunctor.isBiequivalence_iff`.
4. **Classifying-category equivalence under Yoneda strictification**:
   `Bicategory.yonedaStrictificationHoCatEquivalence : HoCat B ≌ HoCat (YonedaStrictification B)`
   and `instIsEquivalenceMapHoCatToYonedaStrictification`, building on
   `Bicategory.{YonedaStrictification, toYonedaStrictification,
   yonedaStrictificationBiequivalence}`.

## Main definitions

* `CategoryTheory.Pseudofunctor.whiskerRightId`,
  `CategoryTheory.Pseudofunctor.whiskerRightComp`,
  `CategoryTheory.Pseudofunctor.whiskerRight₂`,
  `CategoryTheory.Pseudofunctor.postcomp`: right whiskering of modifications, coherence
  modifications, and postcomposition pseudofunctor `(B ⥤ᵖ B') ⥤ᵖ (B ⥤ᵖ C)`.
* `Biequivalence.unitObjEquiv`, `Biequivalence.counitObjEquiv`: objectwise unit and counit
  adjoint equivalences extracted from a biequivalence.
* `CategoryTheory.Bicategory.punitToBoolFunctor`,
  `CategoryTheory.Bicategory.punitToBoolPseudofunctor`,
  `CategoryTheory.Bicategory.singleObjZModTwoToPUnitFunctor`,
  `CategoryTheory.Bicategory.singleObjZModTwoToPUnitPseudofunctor`: explicit witness functors and
  pseudofunctors separating local equivalence from biessential surjectivity.
* `CategoryTheory.Bicategory.yonedaStrictificationHoCatEquivalence`: classifying-category
  equivalence `HoCat B ≌ HoCat (YonedaStrictification B)` induced by Yoneda strictification.

## Main results

* `CategoryTheory.Pseudofunctor.whiskerRightId_hom_as_app`,
  `CategoryTheory.Pseudofunctor.whiskerRightId_inv_as_app`,
  `CategoryTheory.Pseudofunctor.whiskerRightComp_hom_as_app`,
  `CategoryTheory.Pseudofunctor.whiskerRightComp_inv_as_app`,
  `CategoryTheory.Pseudofunctor.whiskerRight₂_as_app`,
  `CategoryTheory.Pseudofunctor.postcomp_obj`, `CategoryTheory.Pseudofunctor.postcomp_map`,
  `CategoryTheory.Pseudofunctor.postcomp_map₂_as_app`,
  `CategoryTheory.Pseudofunctor.postcomp_mapId`, `CategoryTheory.Pseudofunctor.postcomp_mapComp`:
  component and projection API for `postcomp` and right whiskering.
* `Biequivalence.unitObjEquiv_hom`, `Biequivalence.unitObjEquiv_inv`,
  `Biequivalence.counitObjEquiv_hom`, `Biequivalence.counitObjEquiv_inv`: forward and inverse
  `1`-morphism components of objectwise biequivalence evaluation.
* `CategoryTheory.Pseudofunctor.nonempty_iso_map_iff`: `2`-isomorphism detection for local
  equivalences.
* `CategoryTheory.Bicategory.instNontrivialLocallyDiscreteBool`,
  `CategoryTheory.Bicategory.isLocalEquivalence_punitToBoolPseudofunctor`,
  `CategoryTheory.Bicategory.not_isBiessSurj_punitToBoolPseudofunctor`,
  `CategoryTheory.Bicategory.not_isBiequivalence_punitToBoolPseudofunctor`,
  `CategoryTheory.Bicategory.instNontrivialSingleObjZModTwoHom`,
  `CategoryTheory.Bicategory.isBiessSurj_singleObjZModTwoToPUnitPseudofunctor`,
  `CategoryTheory.Bicategory.not_isLocalEquivalence_singleObjZModTwoToPUnitPseudofunctor`,
  `CategoryTheory.Bicategory.not_isBiequivalence_singleObjZModTwoToPUnitPseudofunctor`:
  independence witnesses separating local equivalence from biessential surjectivity.
* `CategoryTheory.Bicategory.instNontrivialYonedaStrictification`,
  `CategoryTheory.Bicategory.yonedaStrictificationHoCatEquivalence_functor`,
  `CategoryTheory.Bicategory.instIsEquivalenceMapHoCatToYonedaStrictification`: nontriviality
  inheritance and equivalence of classifying categories under `toYonedaStrictification`.

## References

* N. Johnson and D. Yau, *2-Dimensional Categories*, Oxford University Press, 2021,
  `doi:10.1093/oso/9780198871378.001.0001`, `ISBN 978-0-19-887137-8`.
* R. Gordon, A. J. Power, and R. Street, *Coherence for tricategories*, Mem. Amer. Math. Soc.
  **117** (1995), no. 558, `doi:10.1090/memo/0558`.
* S. Lack, *A 2-categories companion*, in *Towards Higher Categories*, IMA Vol. Math. Appl. **152**,
  Springer, New York, 2010, pp. 105–191, `doi:10.1007/978-1-4419-1524-5_4`.
* T. Leinster, *Higher Operads, Higher Categories*, London Math. Soc. Lecture Note Ser. **298**,
  Cambridge University Press, 2004, `doi:10.1017/cbo9780511525896`.
-/

public section

namespace CategoryTheory.Pseudofunctor
open _root_.CategoryTheory.Bicategory StrongTrans

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

/-! ### 1. Right Whiskering, Postcomposition Pseudofunctor, and Biequivalence Calculus -/

section Postcomp

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  {C : Type u₃} [Bicategory.{w₃, v₃} C]

private lemma map₂_associator_inv (Q : B' ⥤ᵖ C) {w x y z : B'}
    (u : w ⟶ x) (v : x ⟶ y) (t : y ⟶ z) :
    Q.map₂ (α_ u v t).inv =
      (Q.mapComp u (v ≫ t)).hom ≫ Q.map u ◁ (Q.mapComp v t).hom ≫
        (α_ (Q.map u) (Q.map v) (Q.map t)).inv ≫ (Q.mapComp u v).inv ▷ Q.map t ≫
        (Q.mapComp (u ≫ v) t).inv := by
  have h := congrArg (· ≫ Q.map₂ (α_ u v t).inv) (Q.map₂_associator u v t)
  simp only [Category.assoc, Q.map₂_hom_inv] at h
  rw [← cancel_epi (Q.mapComp u (v ≫ t)).inv, Iso.inv_hom_id_assoc,
    ← cancel_epi (Q.map u ◁ (Q.mapComp v t).inv), ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
    whiskerLeft_id, Category.id_comp, ← cancel_epi (α_ (Q.map u) (Q.map v) (Q.map t)).hom,
    Iso.hom_inv_id_assoc, ← cancel_epi ((Q.mapComp u v).hom ▷ Q.map t), ← comp_whiskerRight_assoc,
    Iso.hom_inv_id, id_whiskerRight, Category.id_comp, ← cancel_epi (Q.mapComp (u ≫ v) t).hom,
    Iso.hom_inv_id]
  exact h.symm

/-- Invertible modification `whiskerRight (𝟙 F) Q ≅ 𝟙 (F.comp Q)` with components `Q.mapId`. -/
@[expose] def whiskerRightId (F : B ⥤ᵖ B') (Q : B' ⥤ᵖ C) :
    whiskerRight (𝟙 F) Q ≅ 𝟙 (F.comp Q) :=
  isoMk (fun a ↦ Q.mapId (F.obj a)) fun {a b} f ↦ by
    change Q.map (F.map f) ◁ (Q.mapId (F.obj b)).hom ≫
          ((ρ_ (Q.map (F.map f))).hom ≫ (λ_ (Q.map (F.map f))).inv) =
        ((Q.mapComp (F.map f) (𝟙 (F.obj b))).inv ≫
          Q.map₂ ((ρ_ (F.map f)).hom ≫ (λ_ (F.map f)).inv) ≫
          (Q.mapComp (𝟙 (F.obj a)) (F.map f)).hom) ≫
          (Q.mapId (F.obj a)).hom ▷ Q.map (F.map f)
    simp only [PrelaxFunctor.map₂_comp, Q.map₂_right_unitor, Q.whiskerRight_mapId_hom,
      Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Q.map₂_inv_hom_assoc]

/-- The `a`-component of `(whiskerRightId F Q).hom` is `(Q.mapId (F.obj a)).hom`. -/
@[simp, grind =]
theorem whiskerRightId_hom_as_app (F : B ⥤ᵖ B') (Q : B' ⥤ᵖ C) (a : B) :
    (whiskerRightId F Q).hom.as.app a = (Q.mapId (F.obj a)).hom := rfl

/-- The `a`-component of `(whiskerRightId F Q).inv` is `(Q.mapId (F.obj a)).inv`. -/
@[simp, grind =]
theorem whiskerRightId_inv_as_app (F : B ⥤ᵖ B') (Q : B' ⥤ᵖ C) (a : B) :
    (whiskerRightId F Q).inv.as.app a = (Q.mapId (F.obj a)).inv := rfl

/-- Modification `whiskerRight (η ≫ θ) Q ≅ whiskerRight η Q ≫ whiskerRight θ Q` via
`Q.mapComp`. -/
@[expose] def whiskerRightComp {F G H : B ⥤ᵖ B'} (η : F ⟶ G) (θ : G ⟶ H) (Q : B' ⥤ᵖ C) :
    whiskerRight (η ≫ θ) Q ≅ whiskerRight η Q ≫ whiskerRight θ Q :=
  isoMk (fun a ↦ Q.mapComp (η.app a) (θ.app a)) fun {a b} f ↦ by
    change Q.map (F.map f) ◁ (Q.mapComp (η.app b) (θ.app b)).hom ≫
          ((α_ _ _ _).inv ≫
            ((Q.mapComp (F.map f) (η.app b)).inv ≫ Q.map₂ (η.naturality f).hom ≫
              (Q.mapComp (η.app a) (G.map f)).hom) ▷ Q.map (θ.app b) ≫
            (α_ _ _ _).hom ≫
            Q.map (η.app a) ◁ ((Q.mapComp (G.map f) (θ.app b)).inv ≫
              Q.map₂ (θ.naturality f).hom ≫ (Q.mapComp (θ.app a) (H.map f)).hom) ≫
            (α_ _ _ _).inv) =
        ((Q.mapComp (F.map f) (η.app b ≫ θ.app b)).inv ≫
          Q.map₂ ((α_ _ _ _).inv ≫ (η.naturality f).hom ▷ θ.app b ≫ (α_ _ _ _).hom ≫
            η.app a ◁ (θ.naturality f).hom ≫ (α_ _ _ _).inv) ≫
          (Q.mapComp (η.app a ≫ θ.app a) (H.map f)).hom) ≫
          (Q.mapComp (η.app a) (θ.app a)).hom ▷ Q.map (H.map f)
    simp only [PrelaxFunctor.map₂_comp, map₂_associator_inv, Q.map₂_associator,
      Q.map₂_whisker_right, Q.map₂_whisker_left, comp_whiskerRight, whiskerLeft_comp,
      Category.assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight, Category.comp_id]

/-- The `a`-component of `(whiskerRightComp η θ Q).hom` is `(Q.mapComp (η.app a) (θ.app a)).hom`. -/
@[simp, grind =]
theorem whiskerRightComp_hom_as_app {F G H : B ⥤ᵖ B'} (η : F ⟶ G) (θ : G ⟶ H)
    (Q : B' ⥤ᵖ C) (a : B) :
    (whiskerRightComp η θ Q).hom.as.app a = (Q.mapComp (η.app a) (θ.app a)).hom := rfl

/-- The `a`-component of `(whiskerRightComp η θ Q).inv` is `(Q.mapComp (η.app a) (θ.app a)).inv`. -/
@[simp, grind =]
theorem whiskerRightComp_inv_as_app {F G H : B ⥤ᵖ B'} (η : F ⟶ G) (θ : G ⟶ H)
    (Q : B' ⥤ᵖ C) (a : B) :
    (whiskerRightComp η θ Q).inv.as.app a = (Q.mapComp (η.app a) (θ.app a)).inv := rfl

/-- Right whiskering of a modification `Γ : η ⟶ θ` along a pseudofunctor `Q : B' ⥤ᵖ C`. -/
@[expose] def whiskerRight₂ {F G : B ⥤ᵖ B'} {η θ : F ⟶ G} (Γ : η ⟶ θ) (Q : B' ⥤ᵖ C) :
    whiskerRight η Q ⟶ whiskerRight θ Q where
  as.app a := Q.map₂ (Γ.as.app a)
  as.naturality {a b} f := by
    change Q.map (F.map f) ◁ Q.map₂ (Γ.as.app b) ≫
          ((Q.mapComp (F.map f) (θ.app b)).inv ≫ Q.map₂ (θ.naturality f).hom ≫
            (Q.mapComp (θ.app a) (G.map f)).hom) =
        ((Q.mapComp (F.map f) (η.app b)).inv ≫ Q.map₂ (η.naturality f).hom ≫
          (Q.mapComp (η.app a) (G.map f)).hom) ≫
          Q.map₂ (Γ.as.app a) ▷ Q.map (G.map f)
    rw [← Category.assoc, ← cancel_epi (Q.mapComp (F.map f) (η.app b)).hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    calc
      _ = (Q.map₂ (F.map f ◁ Γ.as.app b) ≫ Q.map₂ (θ.naturality f).hom) ≫
            (Q.mapComp (θ.app a) (G.map f)).hom := by
        simp only [Q.map₂_whisker_left, Category.assoc]
      _ = (Q.map₂ (η.naturality f).hom ≫ Q.map₂ (Γ.as.app a ▷ G.map f)) ≫
            (Q.mapComp (θ.app a) (G.map f)).hom := by
        rw [← Q.map₂_comp, Γ.as.naturality f, Q.map₂_comp]
      _ = _ := by
        simp only [Q.map₂_whisker_right, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The `a`-component of `whiskerRight₂ Γ Q` is `Q.map₂ (Γ.as.app a)`. -/
@[simp, grind =]
theorem whiskerRight₂_as_app {F G : B ⥤ᵖ B'} {η θ : F ⟶ G} (Γ : η ⟶ θ)
    (Q : B' ⥤ᵖ C) (a : B) : (whiskerRight₂ Γ Q).as.app a = Q.map₂ (Γ.as.app a) := rfl

/-- Postcomposition with `Q : B' ⥤ᵖ C` as a pseudofunctor `(B ⥤ᵖ B') ⥤ᵖ (B ⥤ᵖ C)`. -/
@[expose] def postcomp (B : Type u₁) [Bicategory.{w₁, v₁} B] (Q : B' ⥤ᵖ C) :
    (B ⥤ᵖ B') ⥤ᵖ (B ⥤ᵖ C) where
  obj F := F.comp Q
  map η := whiskerRight η Q
  map₂ Γ := whiskerRight₂ Γ Q
  map₂_id η := by ext a; exact Q.map₂_id (η.app a)
  map₂_comp Γ Δ := by ext a; exact Q.map₂_comp (Γ.as.app a) (Δ.as.app a)
  mapId F := whiskerRightId F Q
  mapComp η θ := whiskerRightComp η θ Q
  map₂_whisker_left η _ _ Γ := by ext a; exact Q.map₂_whisker_left (η.app a) (Γ.as.app a)
  map₂_whisker_right Γ ι := by ext a; exact Q.map₂_whisker_right (Γ.as.app a) (ι.app a)
  map₂_associator η θ ι := by ext a; exact Q.map₂_associator (η.app a) (θ.app a) (ι.app a)
  map₂_left_unitor η := by ext a; exact Q.map₂_left_unitor (η.app a)
  map₂_right_unitor η := by ext a; exact Q.map₂_right_unitor (η.app a)

/-- On objects, `postcomp B Q` sends `F` to `F.comp Q`. -/
@[simp, grind =]
theorem postcomp_obj (Q : B' ⥤ᵖ C) (F : B ⥤ᵖ B') : (postcomp B Q).obj F = F.comp Q := rfl

/-- On `1`-morphisms, `postcomp B Q` sends `η` to `whiskerRight η Q`. -/
@[simp, grind =]
theorem postcomp_map (Q : B' ⥤ᵖ C) {F G : B ⥤ᵖ B'} (η : F ⟶ G) :
    (postcomp B Q).map η = whiskerRight η Q := rfl

/-- On `2`-morphisms, the `a`-component of `(postcomp B Q).map₂ Γ` is `Q.map₂ (Γ.as.app a)`. -/
@[simp, grind =]
theorem postcomp_map₂_as_app (Q : B' ⥤ᵖ C) {F G : B ⥤ᵖ B'} {η θ : F ⟶ G}
    (Γ : η ⟶ θ) (a : B) : ((postcomp B Q).map₂ Γ).as.app a = Q.map₂ (Γ.as.app a) := rfl

/-- The identity coherence isomorphism `(postcomp B Q).mapId F` is `whiskerRightId F Q`. -/
@[simp, grind =]
theorem postcomp_mapId (Q : B' ⥤ᵖ C) (F : B ⥤ᵖ B') :
    (postcomp B Q).mapId F = whiskerRightId F Q := rfl

/-- The composition coherence isomorphism `(postcomp B Q).mapComp η θ` is
`whiskerRightComp η θ Q`. -/
@[simp, grind =]
theorem postcomp_mapComp (Q : B' ⥤ᵖ C) {F G H : B ⥤ᵖ B'} (η : F ⟶ G) (θ : G ⟶ H) :
    (postcomp B Q).mapComp η θ = whiskerRightComp η θ Q := rfl

end Postcomp

end CategoryTheory.Pseudofunctor

namespace Biequivalence
open _root_.CategoryTheory _root_.CategoryTheory.Bicategory _root_.CategoryTheory.Pseudofunctor
open scoped _root_.CategoryTheory.Pseudofunctor.StrongTrans

universe w₁ w₂ v₁ v₂ u₁ u₂

section EquivalenceCalculus

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Objectwise unit adjoint equivalence `a ≌ e.inverse.obj (e.functor.obj a)` extracted from
`e`. -/
@[expose] def unitObjEquiv (e : TauCeti.Biequivalence B C) (a : B) :
    a ≌ e.inverse.obj (e.functor.obj a) :=
  (TauCeti.CategoryTheory.Pseudofunctor.eval B a).mapEquivalence e.unitEquiv

/-- The forward `1`-morphism of `unitObjEquiv e a` is `e.unitEquiv.hom.app a`. -/
@[simp, grind =]
theorem unitObjEquiv_hom (e : TauCeti.Biequivalence B C) (a : B) :
    (unitObjEquiv e a).hom = e.unitEquiv.hom.app a := rfl

/-- The inverse `1`-morphism of `unitObjEquiv e a` is `e.unitEquiv.inv.app a`. -/
@[simp, grind =]
theorem unitObjEquiv_inv (e : TauCeti.Biequivalence B C) (a : B) :
    (unitObjEquiv e a).inv = e.unitEquiv.inv.app a := rfl

/-- Objectwise counit adjoint equivalence `e.functor.obj (e.inverse.obj c) ≌ c` of `e`. -/
@[expose] def counitObjEquiv (e : TauCeti.Biequivalence B C) (c : C) :
    e.functor.obj (e.inverse.obj c) ≌ c :=
  (TauCeti.CategoryTheory.Pseudofunctor.eval C c).mapEquivalence e.counitEquiv

/-- The forward `1`-morphism of `counitObjEquiv e c` is `e.counitEquiv.hom.app c`. -/
@[simp, grind =]
theorem counitObjEquiv_hom (e : TauCeti.Biequivalence B C) (c : C) :
    (counitObjEquiv e c).hom = e.counitEquiv.hom.app c := rfl

/-- The inverse `1`-morphism of `counitObjEquiv e c` is `e.counitEquiv.inv.app c`. -/
@[simp, grind =]
theorem counitObjEquiv_inv (e : TauCeti.Biequivalence B C) (c : C) :
    (counitObjEquiv e c).inv = e.counitEquiv.inv.app c := rfl

end EquivalenceCalculus

end Biequivalence

/-! ### 2. Local Equivalence Detection Helpers -/

namespace CategoryTheory.Pseudofunctor
open _root_.CategoryTheory.Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

section LocalEquivalenceHelpers

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- A local equivalence detects `2`-isomorphisms between `1`-morphisms. -/
theorem nonempty_iso_map_iff (F : B ⥤ᵖ C) [F.IsLocalEquivalence] {a b : B} (f g : a ⟶ b) :
    Nonempty (F.map f ≅ F.map g) ↔ Nonempty (f ≅ g) :=
  ⟨fun ⟨e⟩ ↦ ⟨(F.mapFunctor a b).preimageIso e⟩, fun ⟨e⟩ ↦ ⟨F.map₂Iso e⟩⟩

end LocalEquivalenceHelpers

end CategoryTheory.Pseudofunctor

/-! ### 3. Independence Witnesses for Whitehead's Theorem -/

namespace CategoryTheory.Bicategory

section IndependenceWitnesses

/-- The locally discrete bicategory on `Discrete Bool` is `[Nontrivial]`. -/
scoped instance instNontrivialLocallyDiscreteBool : Nontrivial (LocallyDiscrete (Discrete Bool)) :=
  ⟨⟨LocallyDiscrete.mk (Discrete.mk false), LocallyDiscrete.mk (Discrete.mk true), fun h ↦
    Bool.false_ne_true (congrArg Discrete.as (congrArg LocallyDiscrete.as h))⟩⟩

/-- Constant `false` functor `Discrete PUnit ⥤ Discrete Bool`. -/
@[expose] def punitToBoolFunctor : Discrete PUnit.{1} ⥤ Discrete Bool :=
  (Functor.const (Discrete PUnit.{1})).obj (Discrete.mk false)

/-- Inclusion `LocallyDiscrete (Discrete PUnit) ⥤ᵖ LocallyDiscrete (Discrete Bool)` at
`false`. -/
@[expose] def punitToBoolPseudofunctor :
    LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ LocallyDiscrete (Discrete Bool) :=
  punitToBoolFunctor.toPseudofunctor

/-- Witness (a1): `punitToBoolPseudofunctor` is a local equivalence. -/
theorem isLocalEquivalence_punitToBoolPseudofunctor :
    punitToBoolPseudofunctor.IsLocalEquivalence where
  isEquivalence_mapFunctor := fun ⟨⟨⟨⟩⟩⟩ ⟨⟨⟨⟩⟩⟩ ↦ Functor.IsEquivalence.mk'
    { obj := fun _ ↦ 𝟙 (LocallyDiscrete.mk (Discrete.mk PUnit.unit)), map := fun _ ↦ 𝟙 _ }
    (NatIso.ofComponents fun _ ↦ eqToIso (Discrete.ext (Subsingleton.elim _ _)))
    (NatIso.ofComponents fun _ ↦ eqToIso (Discrete.ext (Subsingleton.elim _ _)))

/-- Witness (a2): `punitToBoolPseudofunctor` is not biessentially surjective. -/
theorem not_isBiessSurj_punitToBoolPseudofunctor :
    ¬ punitToBoolPseudofunctor.IsBiessSurj := by
  rintro ⟨h⟩
  obtain ⟨_, ⟨e⟩⟩ := h (LocallyDiscrete.mk (Discrete.mk true))
  exact Bool.false_ne_true (Discrete.eq_of_hom e.hom.as)

/-- `punitToBoolPseudofunctor` is not a biequivalence despite being a local equivalence. -/
theorem not_isBiequivalence_punitToBoolPseudofunctor :
    ¬ punitToBoolPseudofunctor.IsBiequivalence := by
  rw [Pseudofunctor.isBiequivalence_iff]
  rintro ⟨hB, -⟩
  exact not_isBiessSurj_punitToBoolPseudofunctor hB

private lemma zmodTwo_zero_ne_one_of_locEq
    (h : (Quiver.Hom.toLoc (Multiplicative.ofAdd (0 : ZMod 2)) :
        LocallyDiscrete.mk (SingleObj.star (Multiplicative (ZMod 2))) ⟶
          LocallyDiscrete.mk (SingleObj.star (Multiplicative (ZMod 2)))) =
      Quiver.Hom.toLoc (Multiplicative.ofAdd (1 : ZMod 2))) : False := by
  have hz : (0 : ZMod 2) = 1 := Multiplicative.toAdd.injective (congrArg (SingleObj.toEnd
    (Multiplicative (ZMod 2))).symm (congrArg End.of (congrArg Discrete.as h)))
  exact absurd hz (by decide)

/-- Nontrivial `1`-endomorphisms in `LocallyDiscrete (SingleObj (Multiplicative (ZMod 2)))`. -/
scoped instance instNontrivialSingleObjZModTwoHom :
    Nontrivial (LocallyDiscrete.mk (SingleObj.star (Multiplicative (ZMod 2))) ⟶
      LocallyDiscrete.mk (SingleObj.star (Multiplicative (ZMod 2)))) :=
  ⟨Quiver.Hom.toLoc (Multiplicative.ofAdd (0 : ZMod 2)),
    Quiver.Hom.toLoc (Multiplicative.ofAdd (1 : ZMod 2)), zmodTwo_zero_ne_one_of_locEq⟩

/-- Terminal projection functor `SingleObj (Multiplicative (ZMod 2)) ⥤ Discrete PUnit`. -/
@[expose] def singleObjZModTwoToPUnitFunctor :
    SingleObj (Multiplicative (ZMod 2)) ⥤ Discrete PUnit.{1} :=
  (Functor.const _).obj (Discrete.mk PUnit.unit)

/-- Terminal projection from `LocallyDiscrete (SingleObj (Multiplicative (ZMod 2)))` to
`PUnit`. -/
@[expose] def singleObjZModTwoToPUnitPseudofunctor :
    LocallyDiscrete (SingleObj (Multiplicative (ZMod 2))) ⥤ᵖ LocallyDiscrete (Discrete PUnit.{1}) :=
  singleObjZModTwoToPUnitFunctor.toPseudofunctor

/-- Witness (b1): `singleObjZModTwoToPUnitPseudofunctor` is biessentially surjective. -/
theorem isBiessSurj_singleObjZModTwoToPUnitPseudofunctor :
    singleObjZModTwoToPUnitPseudofunctor.IsBiessSurj where
  exists_equivalence := fun ⟨⟨⟨⟩⟩⟩ ↦
    ⟨LocallyDiscrete.mk (SingleObj.star (Multiplicative (ZMod 2))), ⟨Equivalence.id _⟩⟩

/-- Witness (b2): `singleObjZModTwoToPUnitPseudofunctor` is not a local equivalence. -/
theorem not_isLocalEquivalence_singleObjZModTwoToPUnitPseudofunctor :
    ¬ singleObjZModTwoToPUnitPseudofunctor.IsLocalEquivalence := by
  intro h
  let x := LocallyDiscrete.mk (SingleObj.star (Multiplicative (ZMod 2)))
  have : (singleObjZModTwoToPUnitPseudofunctor.mapFunctor x x).IsEquivalence :=
    h.isEquivalence_mapFunctor x x
  let f₀ : x ⟶ x := Quiver.Hom.toLoc (Multiplicative.ofAdd (0 : ZMod 2))
  let f₁ : x ⟶ x := Quiver.Hom.toLoc (Multiplicative.ofAdd (1 : ZMod 2))
  let j : f₀ ≅ f₁ := (singleObjZModTwoToPUnitPseudofunctor.mapFunctor x x).preimageIso
    (eqToIso (Discrete.ext (Subsingleton.elim _ _)))
  exact zmodTwo_zero_ne_one_of_locEq (LocallyDiscrete.eq_of_hom j.hom)

/-- `singleObjZModTwoToPUnitPseudofunctor` is not a biequivalence despite being
`IsBiessSurj`. -/
theorem not_isBiequivalence_singleObjZModTwoToPUnitPseudofunctor :
    ¬ singleObjZModTwoToPUnitPseudofunctor.IsBiequivalence := by
  rw [Pseudofunctor.isBiequivalence_iff]
  rintro ⟨-, hL⟩
  exact not_isLocalEquivalence_singleObjZModTwoToPUnitPseudofunctor hL

end IndependenceWitnesses

/-! ### 4. Classifying-Category Equivalence under Yoneda Strictification -/

section StrictificationHoCat

open scoped Pseudofunctor.StrongTrans

universe w v u

/-- `YonedaStrictification B` inherits `[Nontrivial]` from `B`. -/
scoped instance instNontrivialYonedaStrictification (B : Type u) [Bicategory.{w, v} B]
    [Nontrivial B] : Nontrivial (YonedaStrictification B) :=
  inferInstance

/-- Equivalence `HoCat B ≌ HoCat (YonedaStrictification B)` induced by Yoneda strictification. -/
@[expose] noncomputable def yonedaStrictificationHoCatEquivalence (B : Type u)
    [Bicategory.{w, v} B] : HoCat B ≌ HoCat (YonedaStrictification B) :=
  (yonedaStrictificationBiequivalence B).hoCatEquivalence

/-- The forward functor of `yonedaStrictificationHoCatEquivalence B` is
`(toYonedaStrictification B).mapHoCat`. -/
@[simp, grind =]
theorem yonedaStrictificationHoCatEquivalence_functor (B : Type u) [Bicategory.{w, v} B] :
    (yonedaStrictificationHoCatEquivalence B).functor = (toYonedaStrictification B).mapHoCat := by
  rw [yonedaStrictificationHoCatEquivalence, TauCeti.Biequivalence.hoCatEquivalence_functor,
    yonedaStrictificationBiequivalence_functor]

/-- `(toYonedaStrictification B).mapHoCat : HoCat B ⥤ HoCat (YonedaStrictification B)` is an
equivalence of classifying categories. -/
instance instIsEquivalenceMapHoCatToYonedaStrictification (B : Type u) [Bicategory.{w, v} B] :
    (toYonedaStrictification B).mapHoCat.IsEquivalence := by
  rw [← yonedaStrictificationHoCatEquivalence_functor]
  exact (yonedaStrictificationHoCatEquivalence B).isEquivalence_functor

end StrictificationHoCat

end CategoryTheory.Bicategory
