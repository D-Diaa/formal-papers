/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Enriched.TensorCotensor

/-!
# Global Enriched Tensoring and Cotensoring Structures

Building on `PaperLib.CategoryTheory.Enriched.TensorCotensor`, this module develops global
functorial tensoring (copowering) and cotensoring (powering) structures on a `V`-enriched ordinary
category `B` over a monoidal closed base category `V`:

1. **Global enriched tensoring** (`CategoryTheory.Enriched.EnrichedTensorStructure`): a bifunctor
   `tensor : V ⥤ B ⥤ B` equipped with natural representation isomorphisms
   `((tensor.obj W).obj A ⟶[V] X) ≅ (ihom W).obj (A ⟶[V] X)` in `X`, `A`, and `W`, recovering
   pointwise natural enriched tensors (`toEnrichedTensor`, `isNaturalEnrichedTensor`,
   `isTensorMap`) and underlying hom-equivalences (`homEquiv`).
2. **Global enriched cotensoring** (`CategoryTheory.Enriched.EnrichedCotensorStructure`): a
   bifunctor `cotensor : Vᵒᵖ ⥤ B ⥤ B` equipped with natural representation isomorphisms
   `(A ⟶[V] (cotensor.obj (Opposite.op W)).obj X) ≅ (ihom W).obj (A ⟶[V] X)` in `A`, `X`, and `W`,
   recovering pointwise natural enriched cotensors (`toEnrichedCotensor`,
   `isNaturalEnrichedCotensor`, `isCotensorMap`) and underlying hom-equivalences (`homEquiv`).
3. **Compatibility and adjunction** (`CategoryTheory.Enriched.tensorCotensorHomIso`,
   `CategoryTheory.Enriched.tensorCotensorAdjunction`): whenever `B` admits both an enriched tensor
   structure `T` and an enriched cotensor structure `K`, the enriched hom-isomorphisms compose to a
   natural isomorphism `((T.tensor.obj W).obj A ⟶[V] X) ≅ (A ⟶[V] (K.cotensor.obj (op W)).obj X)`
   and induce an ordinary adjunction `T.tensor.obj W ⊣ K.cotensor.obj (Opposite.op W)` for every
   weight `W : V`, compatibly with weight morphisms `u : W₁ ⟶ W₂`.
4. **Self-enrichment models**
   (`CategoryTheory.Enriched.selfEnrichedTensorStructure`,
   `CategoryTheory.Enriched.selfEnrichedCotensorStructure`,
   `CategoryTheory.Enriched.tensorCotensorHomIso_self`): every braided monoidal closed category `V`
   is canonically tensored and cotensored over itself, and its tensor--cotensor comparison
   isomorphism agrees with `MonoidalClosed.ihomCurryIso`.

## Main definitions

* `CategoryTheory.Enriched.EnrichedTensorStructure`,
  `CategoryTheory.Enriched.EnrichedTensorStructure.toEnrichedTensor`,
  `CategoryTheory.Enriched.EnrichedTensorStructure.homEquiv`: global enriched tensoring structure,
  extracted pointwise tensor, and underlying hom-equivalence.
* `CategoryTheory.Enriched.EnrichedCotensorStructure`,
  `CategoryTheory.Enriched.EnrichedCotensorStructure.toEnrichedCotensor`,
  `CategoryTheory.Enriched.EnrichedCotensorStructure.homEquiv`: global enriched cotensoring
  structure, extracted pointwise cotensor, and underlying hom-equivalence.
* `CategoryTheory.Enriched.tensorCotensorHomIso`,
  `CategoryTheory.Enriched.tensorCotensorAdjunction`: comparison isomorphism and induced ordinary
  adjunction between tensoring and cotensoring.
* `CategoryTheory.Enriched.selfEnrichedTensorStructure`,
  `CategoryTheory.Enriched.selfEnrichedCotensorStructure`: canonical global self-enriched
  tensoring and cotensoring structures on a braided monoidal closed category.

## Main results

* `CategoryTheory.Enriched.EnrichedTensorStructure.isNaturalEnrichedTensor`,
  `CategoryTheory.Enriched.EnrichedTensorStructure.isTensorMap`: pointwise naturality and induced
  tensor morphisms for a global enriched tensoring structure.
* `CategoryTheory.Enriched.EnrichedCotensorStructure.isNaturalEnrichedCotensor`,
  `CategoryTheory.Enriched.EnrichedCotensorStructure.isCotensorMap`: pointwise naturality and
  induced cotensor morphisms for a global enriched cotensoring structure.
* `CategoryTheory.Enriched.tensorCotensorHomIso_natural_right`,
  `CategoryTheory.Enriched.tensorCotensorHomIso_natural_left`,
  `CategoryTheory.Enriched.tensorCotensorHomIso_natural_weight`,
  `CategoryTheory.Enriched.tensorCotensorAdjunction_homEquiv`,
  `CategoryTheory.Enriched.tensorCotensorAdjunction_homEquiv_natural_weight`: naturality of the
  tensor--cotensor comparison isomorphism and mate compatibility in the weight object.
* `CategoryTheory.Enriched.tensorCotensorHomIso_self`: identification of the self-enriched
  tensor--cotensor comparison isomorphism with `MonoidalClosed.ihomCurryIso`.

## References

* G. M. Kelly, *Basic Concepts of Enriched Category Theory*, London Mathematical Society Lecture
  Note Series **64**, Cambridge University Press, 1982, ISBN `0-521-28702-2`.
* F. Borceux, *Handbook of Categorical Algebra: Volume 2, Categories and Structures*, Encyclopedia
  of Mathematics and its Applications **51**, Cambridge University Press, 1994,
  ISBN `0-521-44179-X`, `doi:10.1017/cbo9780511525865`.
* E. J. Dubuc, *Kan Extensions in Enriched Category Theory*, Lecture Notes in Mathematics **145**,
  Springer, 1970, `doi:10.1007/bfb0060485`.

## Tags

enriched category, tensored category, cotensored category, copower, power, monoidal closed
-/

public section

namespace CategoryTheory.Enriched

open CategoryTheory MonoidalCategory BraidedCategory
open scoped MonoidalClosed

section TensorStructure

universe v' v u u'

/-- A global *enriched tensoring* (or *copowering*) structure on a `V`-enriched ordinary category
`B` consists of a bifunctor `tensor : V ⥤ B ⥤ B` together with representation isomorphisms
`((tensor.obj W).obj A ⟶[V] X) ≅ (ihom W).obj (A ⟶[V] X)` natural in `X`, `A`, and `W`. -/
structure EnrichedTensorStructure (V : Type u') [Category.{v'} V] [MonoidalCategory V]
    [MonoidalClosed V] (B : Type u) [Category.{v} B] [EnrichedOrdinaryCategory V B] where
  /-- The tensoring (copower) bifunctor `W ⊙ A`. -/
  tensor : V ⥤ B ⥤ B
  /-- The representation isomorphism `((tensor.obj W).obj A ⟶[V] X) ≅ (ihom W).obj (A ⟶[V] X)`. -/
  homIso (W : V) (A X : B) : ((tensor.obj W).obj A ⟶[V] X) ≅ (ihom W).obj (A ⟶[V] X)
  /-- Naturality of `homIso` in the target object `X`. -/
  homIso_natural_right (W : V) (A : B) {X₁ X₂ : B} (g : X₁ ⟶ X₂) :
    eHomWhiskerLeft V ((tensor.obj W).obj A) g ≫ (homIso W A X₂).hom =
      (homIso W A X₁).hom ≫ (ihom W).map (eHomWhiskerLeft V A g)
  /-- Naturality of `homIso` in the tensored object `A`. -/
  homIso_natural_left (W : V) {A₁ A₂ : B} (f : A₁ ⟶ A₂) (X : B) :
    eHomWhiskerRight V ((tensor.obj W).map f) X ≫ (homIso W A₁ X).hom =
      (homIso W A₂ X).hom ≫ (ihom W).map (eHomWhiskerRight V f X)
  /-- Naturality of `homIso` in the weight object `W`. -/
  homIso_natural_weight {W₁ W₂ : V} (u : W₁ ⟶ W₂) (A X : B) :
    eHomWhiskerRight V ((tensor.map u).app A) X ≫ (homIso W₁ A X).hom =
      (homIso W₂ A X).hom ≫ (MonoidalClosed.pre u).app (A ⟶[V] X)

attribute [reassoc] EnrichedTensorStructure.homIso_natural_right
attribute [reassoc] EnrichedTensorStructure.homIso_natural_left
attribute [reassoc] EnrichedTensorStructure.homIso_natural_weight

namespace EnrichedTensorStructure

variable {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [MonoidalClosed V]
variable {B : Type u} [Category.{v} B] [EnrichedOrdinaryCategory V B]

/-- Extract the pointwise `EnrichedTensor V W A` from a global `EnrichedTensorStructure V B`. -/
@[expose] def toEnrichedTensor (T : EnrichedTensorStructure V B) (W : V) (A : B) :
    EnrichedTensor V W A where
  pt := (T.tensor.obj W).obj A
  homIso X := T.homIso W A X

/-- The underlying object of `T.toEnrichedTensor W A` is `(T.tensor.obj W).obj A`. -/
@[simp, grind =] lemma toEnrichedTensor_pt (T : EnrichedTensorStructure V B) (W : V) (A : B) :
    (T.toEnrichedTensor W A).pt = (T.tensor.obj W).obj A := rfl

/-- The representation isomorphism of `T.toEnrichedTensor W A` at `X` is `T.homIso W A X`. -/
@[simp, grind =] lemma toEnrichedTensor_homIso (T : EnrichedTensorStructure V B) (W : V)
    (A X : B) : (T.toEnrichedTensor W A).homIso X = T.homIso W A X := rfl

/-- Every pointwise tensor extracted from an `EnrichedTensorStructure` is natural. -/
lemma isNaturalEnrichedTensor (T : EnrichedTensorStructure V B) (W : V) (A : B) :
    IsNaturalEnrichedTensor V (T.toEnrichedTensor W A) :=
  fun g ↦ T.homIso_natural_right W A g

/-- The functorial action `(T.tensor.obj W).map f` is the induced tensor map for `f : A₁ ⟶ A₂`. -/
lemma isTensorMap (T : EnrichedTensorStructure V B) (W : V) {A₁ A₂ : B} (f : A₁ ⟶ A₂) :
    IsTensorMap V (T.toEnrichedTensor W A₁) (T.toEnrichedTensor W A₂) f
      ((T.tensor.obj W).map f) :=
  fun X ↦ T.homIso_natural_left W f X

/-- Universal underlying hom-equivalence `((T.tensor.obj W).obj A ⟶ X) ≃ (W ⟶ (A ⟶[V] X))`. -/
noncomputable def homEquiv (T : EnrichedTensorStructure V B) (W : V) (A X : B) :
    ((T.tensor.obj W).obj A ⟶ X) ≃ (W ⟶ (A ⟶[V] X)) :=
  (T.toEnrichedTensor W A).homEquiv V X

/-- Definitional formula for `T.homEquiv W A X`. -/
lemma homEquiv_def (T : EnrichedTensorStructure V B) (W : V) (A X : B) :
    T.homEquiv W A X = (T.toEnrichedTensor W A).homEquiv V X := by rfl

/-- Forward evaluation of `T.homEquiv W A X` on `f : (T.tensor.obj W).obj A ⟶ X`. -/
@[simp, grind =] lemma homEquiv_apply (T : EnrichedTensorStructure V B) (W : V) (A X : B)
    (f : (T.tensor.obj W).obj A ⟶ X) :
    T.homEquiv W A X f = MonoidalClosed.uncurry' (eHomEquiv V f ≫ (T.homIso W A X).hom) := by
  rw [homEquiv_def]
  exact EnrichedTensor.homEquiv_apply V (T.toEnrichedTensor W A) X f

/-- Inverse evaluation of `T.homEquiv W A X` on `g : W ⟶ (A ⟶[V] X)`. -/
@[simp, grind =] lemma homEquiv_symm_apply (T : EnrichedTensorStructure V B) (W : V) (A X : B)
    (g : W ⟶ (A ⟶[V] X)) :
    (T.homEquiv W A X).symm g =
      (eHomEquiv V).symm (MonoidalClosed.curry' g ≫ (T.homIso W A X).inv) := by
  rw [homEquiv_def]
  exact EnrichedTensor.homEquiv_symm_apply V (T.toEnrichedTensor W A) X g

end EnrichedTensorStructure

end TensorStructure

section CotensorStructure

universe v' v u u'

/-- A global *enriched cotensoring* (or *powering*) structure on a `V`-enriched ordinary category
`B` consists of a bifunctor `cotensor : Vᵒᵖ ⥤ B ⥤ B` together with representation isomorphisms
`(A ⟶[V] (cotensor.obj (Opposite.op W)).obj X) ≅ (ihom W).obj (A ⟶[V] X)` natural in `A`, `X`,
and `W`. -/
structure EnrichedCotensorStructure (V : Type u') [Category.{v'} V] [MonoidalCategory V]
    [MonoidalClosed V] (B : Type u) [Category.{v} B] [EnrichedOrdinaryCategory V B] where
  /-- The cotensoring (power) bifunctor `W ⋔ X`. -/
  cotensor : Vᵒᵖ ⥤ B ⥤ B
  /-- The representation isomorphism
  `(A ⟶[V] (cotensor.obj (Opposite.op W)).obj X) ≅ (ihom W).obj (A ⟶[V] X)`. -/
  homIso (W : V) (A X : B) :
    (A ⟶[V] (cotensor.obj (Opposite.op W)).obj X) ≅ (ihom W).obj (A ⟶[V] X)
  /-- Naturality of `homIso` in the domain object `A`. -/
  homIso_natural_left (W : V) {A₁ A₂ : B} (f : A₁ ⟶ A₂) (X : B) :
    eHomWhiskerRight V f ((cotensor.obj (Opposite.op W)).obj X) ≫ (homIso W A₁ X).hom =
      (homIso W A₂ X).hom ≫ (ihom W).map (eHomWhiskerRight V f X)
  /-- Naturality of `homIso` in the cotensored object `X`. -/
  homIso_natural_right (W : V) (A : B) {X₁ X₂ : B} (g : X₁ ⟶ X₂) :
    eHomWhiskerLeft V A ((cotensor.obj (Opposite.op W)).map g) ≫ (homIso W A X₂).hom =
      (homIso W A X₁).hom ≫ (ihom W).map (eHomWhiskerLeft V A g)
  /-- Naturality of `homIso` in the weight object `W`. -/
  homIso_natural_weight {W₁ W₂ : V} (u : W₁ ⟶ W₂) (A X : B) :
    eHomWhiskerLeft V A ((cotensor.map u.op).app X) ≫ (homIso W₁ A X).hom =
      (homIso W₂ A X).hom ≫ (MonoidalClosed.pre u).app (A ⟶[V] X)

attribute [reassoc] EnrichedCotensorStructure.homIso_natural_left
attribute [reassoc] EnrichedCotensorStructure.homIso_natural_right
attribute [reassoc] EnrichedCotensorStructure.homIso_natural_weight

namespace EnrichedCotensorStructure

variable {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [MonoidalClosed V]
variable {B : Type u} [Category.{v} B] [EnrichedOrdinaryCategory V B]

/-- Extract the pointwise `EnrichedCotensor V W X` from a global
`EnrichedCotensorStructure V B`. -/
@[expose] def toEnrichedCotensor (K : EnrichedCotensorStructure V B) (W : V) (X : B) :
    EnrichedCotensor V W X where
  pt := (K.cotensor.obj (Opposite.op W)).obj X
  homIso A := K.homIso W A X

/-- The underlying object of `K.toEnrichedCotensor W X` is
`(K.cotensor.obj (Opposite.op W)).obj X`. -/
@[simp, grind =] lemma toEnrichedCotensor_pt (K : EnrichedCotensorStructure V B) (W : V) (X : B) :
    (K.toEnrichedCotensor W X).pt = (K.cotensor.obj (Opposite.op W)).obj X := rfl

/-- The representation isomorphism of `K.toEnrichedCotensor W X` at `A` is `K.homIso W A X`. -/
@[simp, grind =] lemma toEnrichedCotensor_homIso (K : EnrichedCotensorStructure V B) (W : V)
    (A X : B) : (K.toEnrichedCotensor W X).homIso A = K.homIso W A X := rfl

/-- Every pointwise cotensor extracted from an `EnrichedCotensorStructure` is natural. -/
lemma isNaturalEnrichedCotensor (K : EnrichedCotensorStructure V B) (W : V) (X : B) :
    IsNaturalEnrichedCotensor V (K.toEnrichedCotensor W X) :=
  fun f ↦ K.homIso_natural_left W f X

/-- The functorial action `(K.cotensor.obj (Opposite.op W)).map g` is the induced cotensor map for
`g : X₁ ⟶ X₂`. -/
lemma isCotensorMap (K : EnrichedCotensorStructure V B) (W : V) {X₁ X₂ : B} (g : X₁ ⟶ X₂) :
    IsCotensorMap V (K.toEnrichedCotensor W X₁) (K.toEnrichedCotensor W X₂) g
      ((K.cotensor.obj (Opposite.op W)).map g) :=
  fun A ↦ K.homIso_natural_right W A g

/-- Universal underlying hom-equivalence
`(A ⟶ (K.cotensor.obj (Opposite.op W)).obj X) ≃ (W ⟶ (A ⟶[V] X))`. -/
noncomputable def homEquiv (K : EnrichedCotensorStructure V B) (W : V) (A X : B) :
    (A ⟶ (K.cotensor.obj (Opposite.op W)).obj X) ≃ (W ⟶ (A ⟶[V] X)) :=
  (K.toEnrichedCotensor W X).homEquiv V A

/-- Definitional formula for `K.homEquiv W A X`. -/
lemma homEquiv_def (K : EnrichedCotensorStructure V B) (W : V) (A X : B) :
    K.homEquiv W A X = (K.toEnrichedCotensor W X).homEquiv V A := by rfl

/-- Forward evaluation of `K.homEquiv W A X` on
`f : A ⟶ (K.cotensor.obj (Opposite.op W)).obj X`. -/
@[simp, grind =] lemma homEquiv_apply (K : EnrichedCotensorStructure V B) (W : V) (A X : B)
    (f : A ⟶ (K.cotensor.obj (Opposite.op W)).obj X) :
    K.homEquiv W A X f = MonoidalClosed.uncurry' (eHomEquiv V f ≫ (K.homIso W A X).hom) := by
  rw [homEquiv_def]
  exact EnrichedCotensor.homEquiv_apply V (K.toEnrichedCotensor W X) A f

/-- Inverse evaluation of `K.homEquiv W A X` on `g : W ⟶ (A ⟶[V] X)`. -/
@[simp, grind =] lemma homEquiv_symm_apply (K : EnrichedCotensorStructure V B) (W : V) (A X : B)
    (g : W ⟶ (A ⟶[V] X)) :
    (K.homEquiv W A X).symm g =
      (eHomEquiv V).symm (MonoidalClosed.curry' g ≫ (K.homIso W A X).inv) := by
  rw [homEquiv_def]
  exact EnrichedCotensor.homEquiv_symm_apply V (K.toEnrichedCotensor W X) A g

end EnrichedCotensorStructure

end CotensorStructure

section TensorCotensorCompatibility

universe v' v u u'

variable {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [MonoidalClosed V]
variable {B : Type u} [Category.{v} B] [EnrichedOrdinaryCategory V B]

/-- Enriched hom-isomorphism comparing a global tensoring `T` and a global cotensoring `K`:
`((T.tensor.obj W).obj A ⟶[V] X) ≅ (A ⟶[V] (K.cotensor.obj (Opposite.op W)).obj X)`. -/
def tensorCotensorHomIso (T : EnrichedTensorStructure V B) (K : EnrichedCotensorStructure V B)
    (W : V) (A X : B) :
    ((T.tensor.obj W).obj A ⟶[V] X) ≅ (A ⟶[V] (K.cotensor.obj (Opposite.op W)).obj X) :=
  T.homIso W A X ≪≫ (K.homIso W A X).symm

/-- Definitional formula for `tensorCotensorHomIso T K W A X`. -/
lemma tensorCotensorHomIso_def (T : EnrichedTensorStructure V B)
    (K : EnrichedCotensorStructure V B) (W : V) (A X : B) :
    tensorCotensorHomIso T K W A X = T.homIso W A X ≪≫ (K.homIso W A X).symm := by rfl

/-- Forward morphism of `tensorCotensorHomIso T K W A X`. -/
@[simp, grind =] lemma tensorCotensorHomIso_hom (T : EnrichedTensorStructure V B)
    (K : EnrichedCotensorStructure V B) (W : V) (A X : B) :
    (tensorCotensorHomIso T K W A X).hom = (T.homIso W A X).hom ≫ (K.homIso W A X).inv := by rfl

/-- Inverse morphism of `tensorCotensorHomIso T K W A X`. -/
@[simp, grind =] lemma tensorCotensorHomIso_inv (T : EnrichedTensorStructure V B)
    (K : EnrichedCotensorStructure V B) (W : V) (A X : B) :
    (tensorCotensorHomIso T K W A X).inv = (K.homIso W A X).hom ≫ (T.homIso W A X).inv := by rfl

/-- Naturality of `tensorCotensorHomIso` in the target object `X`. -/
@[reassoc]
lemma tensorCotensorHomIso_natural_right (T : EnrichedTensorStructure V B)
    (K : EnrichedCotensorStructure V B) (W : V) (A : B) {X₁ X₂ : B} (g : X₁ ⟶ X₂) :
    eHomWhiskerLeft V ((T.tensor.obj W).obj A) g ≫ (tensorCotensorHomIso T K W A X₂).hom =
      (tensorCotensorHomIso T K W A X₁).hom ≫
        eHomWhiskerLeft V A ((K.cotensor.obj (Opposite.op W)).map g) := by
  simp only [tensorCotensorHomIso_hom]
  rw [← cancel_mono (K.homIso W A X₂).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [T.homIso_natural_right W A g, K.homIso_natural_right W A g, Iso.inv_hom_id_assoc]

/-- Naturality of `tensorCotensorHomIso` in the domain object `A`. -/
@[reassoc]
lemma tensorCotensorHomIso_natural_left (T : EnrichedTensorStructure V B)
    (K : EnrichedCotensorStructure V B) (W : V) {A₁ A₂ : B} (f : A₁ ⟶ A₂) (X : B) :
    eHomWhiskerRight V ((T.tensor.obj W).map f) X ≫ (tensorCotensorHomIso T K W A₁ X).hom =
      (tensorCotensorHomIso T K W A₂ X).hom ≫
        eHomWhiskerRight V f ((K.cotensor.obj (Opposite.op W)).obj X) := by
  simp only [tensorCotensorHomIso_hom]
  rw [← cancel_mono (K.homIso W A₁ X).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [T.homIso_natural_left W f X, K.homIso_natural_left W f X, Iso.inv_hom_id_assoc]

/-- Naturality of `tensorCotensorHomIso` in the weight object `W`. -/
@[reassoc]
lemma tensorCotensorHomIso_natural_weight (T : EnrichedTensorStructure V B)
    (K : EnrichedCotensorStructure V B) {W₁ W₂ : V} (u : W₁ ⟶ W₂) (A X : B) :
    eHomWhiskerRight V ((T.tensor.map u).app A) X ≫ (tensorCotensorHomIso T K W₁ A X).hom =
      (tensorCotensorHomIso T K W₂ A X).hom ≫
        eHomWhiskerLeft V A ((K.cotensor.map u.op).app X) := by
  simp only [tensorCotensorHomIso_hom]
  rw [← cancel_mono (K.homIso W₁ A X).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [T.homIso_natural_weight u A X, K.homIso_natural_weight u A X, Iso.inv_hom_id_assoc]

/-- Ordinary adjunction `T.tensor.obj W ⊣ K.cotensor.obj (Opposite.op W)` derived from the
enriched hom-isomorphisms of a tensor structure `T` and a cotensor structure `K`. -/
noncomputable def tensorCotensorAdjunction (T : EnrichedTensorStructure V B)
    (K : EnrichedCotensorStructure V B) (W : V) :
    T.tensor.obj W ⊣ K.cotensor.obj (Opposite.op W) :=
  Adjunction.mkOfHomEquiv
    { homEquiv A X :=
        { toFun f := (eHomEquiv V).symm (eHomEquiv V f ≫ (tensorCotensorHomIso T K W A X).hom)
          invFun g := (eHomEquiv V).symm (eHomEquiv V g ≫ (tensorCotensorHomIso T K W A X).inv)
          left_inv f := by simp [Category.assoc]
          right_inv g := by simp [Category.assoc] }
      homEquiv_naturality_left_symm {A₁ A₂ X} f g := by
        apply (eHomEquiv V).injective
        simp only [Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
        rw [← eHomEquiv_comp_eHomWhiskerRight, ← eHomEquiv_comp_eHomWhiskerRight,
          Equiv.apply_symm_apply, ← cancel_mono (tensorCotensorHomIso T K W A₁ X).hom]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [tensorCotensorHomIso_natural_left T K W f X, Iso.inv_hom_id_assoc]
      homEquiv_naturality_right {A X₁ X₂} f g := by
        apply (eHomEquiv V).injective
        simp only [Equiv.coe_fn_mk, Equiv.apply_symm_apply]
        rw [← eHomEquiv_comp_eHomWhiskerLeft, ← eHomEquiv_comp_eHomWhiskerLeft,
          Equiv.apply_symm_apply, Category.assoc, tensorCotensorHomIso_natural_right T K W A g,
          Category.assoc] }

/-- Forward evaluation of `(tensorCotensorAdjunction T K W).homEquiv A X`. -/
@[simp, grind =] lemma tensorCotensorAdjunction_homEquiv_apply (T : EnrichedTensorStructure V B)
    (K : EnrichedCotensorStructure V B) (W : V) (A X : B)
    (f : (T.tensor.obj W).obj A ⟶ X) :
    (tensorCotensorAdjunction T K W).homEquiv A X f =
      (eHomEquiv V).symm (eHomEquiv V f ≫ (tensorCotensorHomIso T K W A X).hom) := by
  simp [tensorCotensorAdjunction]

/-- Inverse evaluation of `(tensorCotensorAdjunction T K W).homEquiv A X`. -/
@[simp, grind =] lemma tensorCotensorAdjunction_homEquiv_symm_apply
    (T : EnrichedTensorStructure V B) (K : EnrichedCotensorStructure V B) (W : V) (A X : B)
    (g : A ⟶ (K.cotensor.obj (Opposite.op W)).obj X) :
    ((tensorCotensorAdjunction T K W).homEquiv A X).symm g =
      (eHomEquiv V).symm (eHomEquiv V g ≫ (tensorCotensorHomIso T K W A X).inv) := by
  simp [tensorCotensorAdjunction]

/-- The adjunction hom-equivalence factors as `T.homEquiv W A X` followed by
`(K.homEquiv W A X).symm`. -/
lemma tensorCotensorAdjunction_homEquiv (T : EnrichedTensorStructure V B)
    (K : EnrichedCotensorStructure V B) (W : V) (A X : B) :
    (tensorCotensorAdjunction T K W).homEquiv A X =
      (T.homEquiv W A X).trans (K.homEquiv W A X).symm := by
  ext f
  simp [Category.assoc]

/-- Mate compatibility of `tensorCotensorAdjunction` along a weight morphism `u : W₁ ⟶ W₂`. -/
lemma tensorCotensorAdjunction_homEquiv_natural_weight (T : EnrichedTensorStructure V B)
    (K : EnrichedCotensorStructure V B) {W₁ W₂ : V} (u : W₁ ⟶ W₂) (A X : B)
    (f : (T.tensor.obj W₂).obj A ⟶ X) :
    (tensorCotensorAdjunction T K W₁).homEquiv A X ((T.tensor.map u).app A ≫ f) =
      (tensorCotensorAdjunction T K W₂).homEquiv A X f ≫ (K.cotensor.map u.op).app X := by
  apply (eHomEquiv V).injective
  simp only [tensorCotensorAdjunction_homEquiv_apply, Equiv.apply_symm_apply]
  rw [← eHomEquiv_comp_eHomWhiskerRight, ← eHomEquiv_comp_eHomWhiskerLeft,
    Equiv.apply_symm_apply, Category.assoc, tensorCotensorHomIso_natural_weight, Category.assoc]

end TensorCotensorCompatibility

section SelfEnrichment

universe v' u'

variable (V : Type u') [Category.{v'} V] [MonoidalCategory V] [BraidedCategory V]
  [MonoidalClosed V]

private lemma pre_whiskerRight_comp_braiding {W₁ W₂ : V} (u : W₁ ⟶ W₂) (A X : V) :
    (MonoidalClosed.pre (u ▷ A)).app X ≫ (MonoidalClosed.pre (β_ A W₁).hom).app X =
      (MonoidalClosed.pre (β_ A W₂).hom).app X ≫ (MonoidalClosed.pre (A ◁ u)).app X := by
  rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← braiding_naturality_right,
    MonoidalClosed.pre_map, NatTrans.comp_app]

/-- Every braided monoidal closed category `V` carries a canonical global enriched tensoring
structure over itself given by `MonoidalCategory.curriedTensor V`. -/
@[expose] def selfEnrichedTensorStructure : EnrichedTensorStructure V V where
  tensor := curriedTensor V
  homIso W A X := (selfEnrichedTensor V W A).homIso X
  homIso_natural_right W A _ _ g := isNaturalEnrichedTensor_selfEnrichedTensor V W A g
  homIso_natural_left W _ _ f X := isTensorMap_selfEnrichedTensor V W f X
  homIso_natural_weight {W₁ W₂} u A X := by
    rw [selfEnrichedTensor_homIso, selfEnrichedTensor_homIso, Iso.trans_hom, Iso.trans_hom,
      ihomPreIso_hom, ihomPreIso_hom, MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight]
    dsimp [MonoidalClosed.ihomCurryIso]
    rw [reassoc_of% (pre_whiskerRight_comp_braiding V u A X), pre_ihomCurry]
    simp only [Category.assoc]
    rfl

/-- The underlying bifunctor of `selfEnrichedTensorStructure V` is `curriedTensor V`. -/
@[simp, grind =] lemma selfEnrichedTensorStructure_tensor :
    (selfEnrichedTensorStructure V).tensor = curriedTensor V := rfl

/-- The representation isomorphism of `selfEnrichedTensorStructure V` agrees with
`selfEnrichedTensor`. -/
@[simp, grind =] lemma selfEnrichedTensorStructure_homIso (W A X : V) :
    (selfEnrichedTensorStructure V).homIso W A X = (selfEnrichedTensor V W A).homIso X := rfl

/-- Extracting the pointwise tensor from `selfEnrichedTensorStructure V` recovers
`selfEnrichedTensor V W A`. -/
@[simp, grind =] lemma selfEnrichedTensorStructure_toEnrichedTensor (W A : V) :
    (selfEnrichedTensorStructure V).toEnrichedTensor W A = selfEnrichedTensor V W A := rfl

/-- Every braided monoidal closed category `V` carries a canonical global enriched cotensoring
structure over itself given by `MonoidalClosed.internalHom`. -/
@[expose] def selfEnrichedCotensorStructure : EnrichedCotensorStructure V V where
  cotensor := MonoidalClosed.internalHom
  homIso W A X := (selfEnrichedCotensor V W X).homIso A
  homIso_natural_left W _ _ f X := isNaturalEnrichedCotensor_selfEnrichedCotensor V W X f
  homIso_natural_right W A _ _ g := isCotensorMap_selfEnrichedCotensor V W g A
  homIso_natural_weight {W₁ W₂} u A X := by
    rw [selfEnrichedCotensor_homIso, selfEnrichedCotensor_homIso, Iso.trans_hom, Iso.trans_hom,
      Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, ihomPreIso_hom, ihomPreIso_hom,
      MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft]
    dsimp [MonoidalClosed.ihomCurryIso, MonoidalClosed.internalHom]
    have h₁ : (ihom A).map ((MonoidalClosed.pre u).app X) ≫ MonoidalClosed.ihomUncurry W₁ A X =
        MonoidalClosed.ihomUncurry W₂ A X ≫ (MonoidalClosed.pre (u ▷ A)).app X := by
      have : IsIso (MonoidalClosed.ihomCurry W₂ A X) :=
        (MonoidalClosed.ihomCurryIso W₂ A X).isIso_hom
      rw [← cancel_epi (MonoidalClosed.ihomCurry W₂ A X),
        MonoidalClosed.ihomCurry_ihomUncurry_assoc, ← ihomCurry_naturality_left_assoc,
        MonoidalClosed.ihomCurry_ihomUncurry, Category.comp_id]
    rw [reassoc_of% h₁, reassoc_of% (pre_whiskerRight_comp_braiding V u A X), pre_ihomCurry]
    simp only [Category.assoc]
    rfl

/-- The underlying bifunctor of `selfEnrichedCotensorStructure V` is
`MonoidalClosed.internalHom`. -/
@[simp, grind =] lemma selfEnrichedCotensorStructure_cotensor :
    (selfEnrichedCotensorStructure V).cotensor = MonoidalClosed.internalHom := rfl

/-- The representation isomorphism of `selfEnrichedCotensorStructure V` agrees with
`selfEnrichedCotensor`. -/
@[simp, grind =] lemma selfEnrichedCotensorStructure_homIso (W A X : V) :
    (selfEnrichedCotensorStructure V).homIso W A X = (selfEnrichedCotensor V W X).homIso A := rfl

/-- Extracting the pointwise cotensor from `selfEnrichedCotensorStructure V` recovers
`selfEnrichedCotensor V W X`. -/
@[simp, grind =] lemma selfEnrichedCotensorStructure_toEnrichedCotensor (W X : V) :
    (selfEnrichedCotensorStructure V).toEnrichedCotensor W X = selfEnrichedCotensor V W X := rfl

/-- For a braided monoidal closed category `V` enriched over itself, the comparison isomorphism
between `selfEnrichedTensorStructure V` and `selfEnrichedCotensorStructure V` is precisely
`MonoidalClosed.ihomCurryIso W A X`. -/
@[simp, grind =] lemma tensorCotensorHomIso_self (W A X : V) :
    tensorCotensorHomIso (selfEnrichedTensorStructure V) (selfEnrichedCotensorStructure V)
      W A X = MonoidalClosed.ihomCurryIso W A X := by
  ext
  rw [tensorCotensorHomIso_hom, selfEnrichedTensorStructure_homIso,
    selfEnrichedCotensorStructure_homIso, selfEnrichedTensor_homIso,
    selfEnrichedCotensor_homIso, Iso.trans_hom, Iso.trans_inv, Iso.trans_inv, Iso.symm_inv]
  have h : ((ihomPreIso V (β_ A W) X).hom ≫ (MonoidalClosed.ihomCurryIso A W X).hom) ≫
      ((MonoidalClosed.ihomCurryIso A W X).inv ≫ (ihomPreIso V (β_ A W) X).inv) ≫
        (MonoidalClosed.ihomCurryIso W A X).hom =
      (MonoidalClosed.ihomCurryIso W A X).hom := by
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
  exact h

end SelfEnrichment

end CategoryTheory.Enriched
