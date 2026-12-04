/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.FuzzyOrder.Continuous
public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian

/-!
# Monoidal Closure and Gödel Classification of Yoneda-Complete Fuzzy Domains

The symmetric monoidal closed category `PaperLib.Order.YCCat` of nonempty Yoneda-complete
$T$-fuzzy ordered sets (together with its full subcategories `PaperLib.Order.ContCat` and
`PaperLib.Order.ContCatBot` of continuous and pointed continuous quantitative domains), finite
categorical products in `YCCat`, and the Gödel classification showing that `YCCat` is Cartesian
closed if and only if $T$ is the Gödel t-norm.

## Main definitions

- `PaperLib.Order.YCCat`, `PaperLib.Order.ContCat`, `PaperLib.Order.ContCatBot`: categories of
  nonempty Yoneda-complete, continuous, and pointed continuous $T$-fuzzy ordered sets.
- `PaperLib.Order.YCCat.tensorObj`, `PaperLib.Order.YCCat.tensorUnit`,
  `PaperLib.Order.YCCat.ihomObj`, `PaperLib.Order.YCCat.prodObj`,
  `PaperLib.Order.YCCat.instMonoidalCategory`, `PaperLib.Order.YCCat.instSymmetricCategory`,
  `PaperLib.Order.YCCat.instMonoidalClosed`, `PaperLib.Order.YCCat.curryEquiv`,
  `PaperLib.Order.YCCat.instHasFiniteProducts`: symmetric monoidal closed structure, natural
  currying bijection, and finite products on `YCCat`.
- `PaperLib.Order.IsCartesianClosed`: predicate asserting finite products and left-adjointness
  of every product functor `Limits.prod.functor.obj X`.

## Main results

- `PaperLib.Order.isCartesianClosed_of_cartesianMonoidalClosed`,
  `PaperLib.Order.exists_cartesianMonoidalClosed_of_isCartesianClosed`: equivalence between
  `IsCartesianClosed` and `CartesianMonoidalCategory` + `MonoidalClosed`.
- `PaperLib.Order.YCCat.isCartesianClosed_iff_eq_godel`: Gödel classification theorem proving
  `IsCartesianClosed (YCCat hT) ↔ T = TNorm.godel`.

## References

- Wei Yao, *Quantitative domains via fuzzy sets: Part I: Continuity of fuzzy directed complete
  posets*, Fuzzy Sets and Systems (2009), `doi:10.1016/j.fss.2009.06.018`.
- Wei Yao, *Two cartesian closed subcategories of fuzzy domains*, Fuzzy Sets and Systems (2013),
  `doi:10.1016/j.fss.2013.07.015`.
- Gerhard Gierz, Karl Heinrich Hofmann, Klaus Keimel, Jimmie D. Lawson, Michael W. Mislove, and
  Dana S. Scott, *A Compendium of Continuous Lattices*, Springer-Verlag, Berlin, 1980,
  `doi:10.1007/978-3-642-67678-9`.
-/

public section

open unitInterval CategoryTheory
open scoped MonoidalCategory

universe u

namespace PaperLib.Order

section CategoriesAndMonoidal

namespace FuzzyContHom

section

variable {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) {W X Y Z : Type*} [FuzzyRel W]
  [FuzzyRel X] [FuzzyRel Y]
  [FuzzyRel Z] [IsFuzzyOrder T W] [IsFuzzyOrder T X] [IsFuzzyOrder T Y] [IsFuzzyOrder T Z]

@[simp] lemma comp_id (f : FuzzyContHom T X Y) : f.comp hT (id T X) = f := rfl

@[simp] lemma id_comp (f : FuzzyContHom T X Y) : (id T Y).comp hT f = f := rfl

@[simp] lemma comp_assoc (h : FuzzyContHom T Y Z) (g : FuzzyContHom T X Y)
    (f : FuzzyContHom T W X) : (h.comp hT g).comp hT f = h.comp hT (g.comp hT f) := rfl

end

end FuzzyContHom

/-- The category $\mathrm{YC}_T$ of nonempty Yoneda-complete $T$-fuzzy ordered sets. -/
structure YCCat {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) : Type (u + 1) where
  /-- Construct an object of `YCCat`. -/ of ::
  /-- Underlying carrier. -/ Carrier : Type u
  [nonempty : Nonempty Carrier] [fuzzyRel : FuzzyRel Carrier]
  [isFuzzyOrder : IsFuzzyOrder T Carrier] [isYonedaComplete : IsYonedaComplete T Carrier]

attribute [instance] YCCat.nonempty YCCat.fuzzyRel YCCat.isFuzzyOrder YCCat.isYonedaComplete

instance {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) : CoeSort (YCCat.{u} hT) (Type u) :=
    ⟨YCCat.Carrier⟩

instance {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) : Category.{u} (YCCat.{u} hT) where
  Hom X Y := FuzzyContHom T X.Carrier Y.Carrier; id X := FuzzyContHom.id T X.Carrier
  comp f g := g.comp hT f

@[simp] lemma YCCat.id_eq {T : TNorm} {hT : PaperLib.TNorm.IsContinuous T} (X : YCCat.{u} hT) :
    (𝟙 X : X ⟶ X) = FuzzyContHom.id T X.Carrier := rfl

@[simp] lemma YCCat.comp_eq {T : TNorm} {hT : PaperLib.TNorm.IsContinuous T} {X Y Z : YCCat.{u} hT}
  (f : X ⟶ Y)
    (g : Y ⟶ Z) : (f ≫ g) = FuzzyContHom.comp hT g f := rfl

/-- The category $\mathrm{Cont}_T$ of nonempty continuous quantitative domains. -/
structure ContCat {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) : Type (u + 1) where
  /-- Construct an object of `ContCat`. -/ of ::
  /-- Underlying carrier. -/ Carrier : Type u
  [nonempty : Nonempty Carrier] [fuzzyRel : FuzzyRel Carrier]
  [isFuzzyOrder : IsFuzzyOrder T Carrier] [isYonedaComplete : IsYonedaComplete T Carrier]
  [isContinuous : IsContinuousFuzzyOrder T hT Carrier]

attribute [instance] ContCat.nonempty ContCat.fuzzyRel ContCat.isFuzzyOrder
  ContCat.isYonedaComplete ContCat.isContinuous

instance {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) : CoeSort (ContCat.{u} hT) (Type u) :=
  ⟨ContCat.Carrier⟩

instance {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) : Category.{u} (ContCat.{u} hT) where
  Hom X Y := FuzzyContHom T X.Carrier Y.Carrier; id X := FuzzyContHom.id T X.Carrier
  comp f g := g.comp hT f

/-- The category $\mathrm{Cont}_{T, \bot}$ of pointed nonempty continuous quantitative domains. -/
structure ContCatBot {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) : Type (u + 1) where
  /-- Construct an object of `ContCatBot`. -/ of ::
  /-- Underlying carrier. -/ Carrier : Type u
  [nonempty : Nonempty Carrier] [fuzzyRel : FuzzyRel Carrier]
  [isFuzzyOrder : IsFuzzyOrder T Carrier] [isYonedaComplete : IsYonedaComplete T Carrier]
  [isContinuous : IsContinuousFuzzyOrder T hT Carrier] [isPointed : IsPointedFuzzyOrder Carrier]

attribute [instance] ContCatBot.nonempty ContCatBot.fuzzyRel ContCatBot.isFuzzyOrder
  ContCatBot.isYonedaComplete ContCatBot.isContinuous ContCatBot.isPointed

instance {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) : CoeSort (ContCatBot.{u} hT) (Type u) :=
  ⟨ContCatBot.Carrier⟩

instance {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) : Category.{u} (ContCatBot.{u} hT) where
  Hom X Y := FuzzyContHom T X.Carrier Y.Carrier; id X := FuzzyContHom.id T X.Carrier
  comp f g := g.comp hT f

lemma isYonedaContinuous_of_adj {T : TNorm} {A B : Type*} [FuzzyRel A] [FuzzyRel B]
    [IsFuzzyOrder T A] [IsFuzzyOrder T B] (f : FuzzyOrderHom A B)
    (hadj : ∀ z : B, ∃ a : A, ∀ x : A, FuzzyRel.hom (f x) z = FuzzyRel.hom x a) :
    IsYonedaContinuous T f := fun _ c hc z ↦ by
  obtain ⟨a, ha⟩ := hadj z
  rw [ha c, hc a, show f.inverseImage T (FuzzyLowerSet.principal T z) =
    FuzzyLowerSet.principal T a from FuzzyLowerSet.ext_coe fun x ↦ ha x]

namespace YCCat

section

variable {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)

/-- Tensor product of two objects in `YCCat hT`. -/
@[expose, reducible] noncomputable def tensorObj (X Y : YCCat.{u} hT) : YCCat.{u} hT :=
  let _ : Nonempty (FuzzyTensor T X.Carrier Y.Carrier) :=
    ⟨FuzzyTensor.of (Classical.arbitrary X.Carrier) (Classical.arbitrary Y.Carrier)⟩
  let _ := instIsYonedaCompleteFuzzyTensor hT (A := X.Carrier) (B := Y.Carrier)
  YCCat.of (FuzzyTensor T X.Carrier Y.Carrier)

/-- Tensor unit object `PUnit` in `YCCat hT`. -/
@[expose, reducible] noncomputable def tensorUnit : YCCat.{u} hT :=
  let _ := isYonedaComplete_of_finite hT PUnit.{u + 1}; YCCat.of PUnit.{u + 1}

/-- Internal hom object `[X, Y]_I` in `YCCat hT`. -/
@[expose, reducible] noncomputable def ihomObj (X Y : YCCat.{u} hT) : YCCat.{u} hT :=
  let _ : Nonempty (FuzzyContHom T X.Carrier Y.Carrier) :=
    ⟨FuzzyContHom.const T hT X.Carrier (Classical.arbitrary Y.Carrier)⟩
  let _ := instIsYonedaCompleteFuzzyContHom hT (X := X.Carrier) (Y := Y.Carrier)
  YCCat.of (FuzzyContHom T X.Carrier Y.Carrier)

/-- Cartesian product object `X × Y` in `YCCat hT`. -/
@[expose, reducible] noncomputable def prodObj (X Y : YCCat.{u} hT) : YCCat.{u} hT :=
  let _ : Nonempty (X.Carrier × Y.Carrier) :=
    ⟨(Classical.arbitrary X.Carrier, Classical.arbitrary Y.Carrier)⟩
  let _ := instIsYonedaCompleteProd hT (X := X.Carrier) (Y := Y.Carrier)
  YCCat.of (X.Carrier × Y.Carrier)

/-- Construct a morphism in `YCCat hT` from a map with a right adjoint. -/
@[expose] noncomputable def adjHom {X Y : YCCat.{u} hT} (toFun : X.Carrier → Y.Carrier)
    (hom_le :
      ∀ x₁ x₂ : X.Carrier, FuzzyRel.hom x₁ x₂ ≤ FuzzyRel.hom (toFun x₁) (toFun x₂))
    (hadj : ∀ z : Y.Carrier, ∃ a : X.Carrier,
      ∀ x : X.Carrier, FuzzyRel.hom (toFun x) z = FuzzyRel.hom x a) : X ⟶ Y :=
  FuzzyContHom.mk ⟨toFun, hom_le⟩ (isYonedaContinuous_of_adj ⟨toFun, hom_le⟩ hadj)

/-- Construct an isomorphism in `YCCat hT` from a pair of mutually inverse adjoint maps. -/
@[expose, reducible] noncomputable def adjIso {X Y : YCCat.{u} hT} (toFun : X.Carrier → Y.Carrier)
    (invFun : Y.Carrier → X.Carrier)
    (h1 : ∀ x z, FuzzyRel.hom (toFun x) z = FuzzyRel.hom x (invFun z))
    (h2 : ∀ y w, FuzzyRel.hom (invFun y) w = FuzzyRel.hom y (toFun w))
    (hl : ∀ x, invFun (toFun x) = x) (hr : ∀ y, toFun (invFun y) = y) : X ≅ Y where
  hom := adjHom hT toFun
    (fun _ _ ↦ by rw [← h2, hl]) (fun z ↦ ⟨invFun z, fun x ↦ h1 x z⟩)
  inv := adjHom hT invFun
    (fun _ _ ↦ by rw [← h1, hr]) (fun w ↦ ⟨toFun w, fun y ↦ h2 y w⟩)
  hom_inv_id := FuzzyContHom.ext_coe hl; inv_hom_id := FuzzyContHom.ext_coe hr

/-- Symmetry braiding morphism on `YCCat hT`. -/
@[expose] noncomputable def braidingHom (X Y : YCCat.{u} hT) :
    tensorObj hT X Y ⟶ tensorObj hT Y X :=
  adjHom hT (fun p ↦ FuzzyTensor.of p.snd p.fst)
    (fun _ _ ↦ by simp only [tensor_hom_apply, T.comm, le_rfl])
    (fun z ↦ ⟨FuzzyTensor.of z.snd z.fst, fun _ ↦ by simp only [tensor_hom_apply, T.comm]⟩)

/-- Monoidal category structure on `YCCat hT` given by the $T$-tensor product and `PUnit`. -/
noncomputable instance instMonoidalCategory : MonoidalCategory (YCCat.{u} hT) :=
  let _ : MonoidalCategoryStruct (YCCat.{u} hT) :=
    { tensorObj := tensorObj hT, tensorUnit := tensorUnit hT
      whiskerLeft := fun X {_ _} g ↦ FuzzyContHom.tensorMap T hT (FuzzyContHom.id T X.Carrier) g
      whiskerRight := fun {_ _} f Y ↦ FuzzyContHom.tensorMap T hT f (FuzzyContHom.id T Y.Carrier)
      tensorHom := fun f g ↦ FuzzyContHom.tensorMap T hT f g
      associator := fun _ _ _ ↦ adjIso hT
        (fun p ↦ FuzzyTensor.of p.fst.fst (FuzzyTensor.of p.fst.snd p.snd))
        (fun p ↦ FuzzyTensor.of (FuzzyTensor.of p.fst p.snd.fst) p.snd.snd)
        (fun _ _ ↦ by simp only [tensor_hom_apply, T.assoc])
        (fun _ _ ↦ by simp only [tensor_hom_apply, T.assoc]) (fun _ ↦ rfl) (fun _ ↦ rfl)
      leftUnitor := fun _ ↦ adjIso hT (fun p ↦ p.snd) (fun x ↦ FuzzyTensor.of PUnit.unit x)
        (fun _ _ ↦ by simp only [tensor_hom_apply, pUnit_hom_apply, T.one_left])
        (fun _ _ ↦ by simp only [tensor_hom_apply, pUnit_hom_apply, T.one_left])
        (fun _ ↦ FuzzyTensor.ext (Subsingleton.elim _ _) rfl) (fun _ ↦ rfl)
      rightUnitor := fun _ ↦ adjIso hT (fun p ↦ p.fst) (fun x ↦ FuzzyTensor.of x PUnit.unit)
        (fun _ _ ↦ by simp only [tensor_hom_apply, pUnit_hom_apply, T.one_right])
        (fun _ _ ↦ by simp only [tensor_hom_apply, pUnit_hom_apply, T.one_right])
        (fun _ ↦ FuzzyTensor.ext rfl (Subsingleton.elim _ _)) (fun _ ↦ rfl) }
  MonoidalCategory.ofTensorHom (id_tensorHom_id := by intros; rfl) (id_tensorHom := by intros; rfl)
    (tensorHom_id := by intros; rfl) (tensorHom_comp_tensorHom := by intros; rfl)
    (associator_naturality := by intros; rfl) (leftUnitor_naturality := by intros; rfl)
    (rightUnitor_naturality := by intros; rfl) (pentagon := by intros; rfl)
    (triangle := by intros; rfl)

/-- Braided monoidal category structure on `YCCat hT`. -/
noncomputable instance instBraidedCategory : BraidedCategory (YCCat.{u} hT) where
  braiding X Y := ⟨braidingHom hT X Y, braidingHom hT Y X, rfl, rfl⟩
  braiding_naturality_right := by intros; rfl
  braiding_naturality_left := by intros; rfl
  hexagon_forward := by intros; rfl
  hexagon_reverse := by intros; rfl

/-- Symmetric monoidal category structure on `YCCat hT`. -/
noncomputable instance instSymmetricCategory : SymmetricCategory (YCCat.{u} hT) where
  symmetry := by intros; rfl

/-- Internal hom functor `ihom X` on `YCCat hT`. -/
@[expose, reducible] noncomputable def ihomFunctor (X : YCCat.{u} hT) :
    YCCat.{u} hT ⥤ YCCat.{u} hT where
  obj Y := ihomObj hT X Y; map g := FuzzyContHom.postcomp hT g; map_id _ := rfl; map_comp _ _ := rfl

/-- Monoidal closed structure on `YCCat hT` with internal hom `[X, Y]_I`. -/
noncomputable instance instMonoidalClosed : MonoidalClosed (YCCat.{u} hT) where
  closed X :=
    { rightAdj := ihomFunctor hT X
      adj :=
        { unit := { app := fun Z ↦ @id (Z ⟶ (ihomFunctor hT X).obj (X ⊗ Z))
                      (FuzzyContHom.curry T hT (braidingHom hT Z X)), naturality := by intros; rfl }
          counit := { app := fun Y ↦ @id (X ⊗ (ihomFunctor hT X).obj Y ⟶ Y)
                        ((FuzzyContHom.eval T hT X.Carrier Y.Carrier).comp hT
                          (braidingHom hT X (ihomObj hT X Y))), naturality := by intros; rfl }
          left_triangle_components := by intros; rfl
          right_triangle_components := by intros; rfl } }

/-- Natural currying bijection
$\mathrm{YC}_T(Z \otimes_T X, Y) \simeq \mathrm{YC}_T(Z, [X, Y]_{\mathcal{I}})$. -/
@[expose] noncomputable def curryEquiv (Z X Y : YCCat.{u} hT) :
    (Z ⊗ X ⟶ Y) ≃ (Z ⟶ (ihom X).obj Y) where
  toFun b := @id (Z ⟶ (ihom X).obj Y) (FuzzyContHom.curry T hT b)
  invFun f := @id (Z ⊗ X ⟶ Y) (FuzzyContHom.uncurry T hT f)
  left_inv _ := rfl; right_inv _ := rfl

@[simp] lemma curryEquiv_apply {Z X Y : YCCat.{u} hT} (b : Z ⊗ X ⟶ Y) :
    curryEquiv hT Z X Y b = @id (Z ⟶ (ihom X).obj Y) (FuzzyContHom.curry T hT b) := rfl

@[simp] lemma curryEquiv_symm_apply {Z X Y : YCCat.{u} hT} (f : Z ⟶ (ihom X).obj Y) :
    (curryEquiv hT Z X Y).symm f = @id (Z ⊗ X ⟶ Y) (FuzzyContHom.uncurry T hT f) := rfl

/-- First projection from `prodObj hT X Y` in `YCCat hT`. -/
@[expose] noncomputable def prodFst (X Y : YCCat.{u} hT) : prodObj hT X Y ⟶ X :=
  FuzzyContHom.mk FuzzyOrderHom.fst (isYonedaContinuous_fst hT)

/-- Second projection from `prodObj hT X Y` in `YCCat hT`. -/
@[expose] noncomputable def prodSnd (X Y : YCCat.{u} hT) : prodObj hT X Y ⟶ Y :=
  FuzzyContHom.mk FuzzyOrderHom.snd (isYonedaContinuous_snd hT)

/-- Pairing morphism into `prodObj hT X Y` in `YCCat hT`. -/
@[expose] noncomputable def prodMk {Z X Y : YCCat.{u} hT} (f : Z ⟶ X) (g : Z ⟶ Y) :
    Z ⟶ prodObj hT X Y :=
  FuzzyContHom.mk (FuzzyOrderHom.prodMk f.toOrderHom g.toOrderHom)
    (isYonedaContinuous_prodMk hT f.isContinuous g.isContinuous)

/-- `YCCat hT` has all binary categorical products, given by `X × Y`. -/
noncomputable instance instHasBinaryProducts : Limits.HasBinaryProducts (YCCat.{u} hT) :=
  let _ : ∀ {X Y : YCCat.{u} hT}, Limits.HasLimit (Limits.pair X Y) := fun {X Y} ↦
    ⟨⟨Limits.BinaryFan.mk (prodFst hT X Y) (prodSnd hT X Y),
      Limits.BinaryFan.IsLimit.mk _ (fun f g ↦ prodMk hT f g) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun _f' _g' _m hf hg ↦ FuzzyContHom.ext_coe fun z ↦ Prod.ext
          (congrArg (fun h : FuzzyContHom T _ X.Carrier ↦ h z) hf)
          (congrArg (fun h : FuzzyContHom T _ Y.Carrier ↦ h z) hg))⟩⟩
  Limits.hasBinaryProducts_of_hasLimit_pair (YCCat.{u} hT)

/-- `YCCat hT` has a terminal object, given by `PUnit`. -/
noncomputable instance instHasTerminal : Limits.HasTerminal (YCCat.{u} hT) :=
  (Limits.IsTerminal.ofUniqueHom
    (fun X ↦
      (FuzzyContHom.const T hT X.Carrier (PUnit.unit : PUnit.{u + 1}) : X ⟶ tensorUnit hT))
    (fun _ _ ↦ FuzzyContHom.ext_coe fun _ ↦ rfl)).hasTerminal

/-- `YCCat hT` has all finite categorical products. -/
noncomputable instance instHasFiniteProducts : Limits.HasFiniteProducts (YCCat.{u} hT) :=
  CategoryTheory.hasFiniteProducts_of_has_binary_and_terminal

end

end YCCat

/-- A category `C` is Cartesian closed if it has finite products and every product functor
`Limits.prod.functor.obj X` is a left adjoint. -/
@[expose] def IsCartesianClosed (C : Type*) [Category C] : Prop :=
  ∃ (_ : Limits.HasFiniteProducts C), ∀ X : C, (Limits.prod.functor.obj X).IsLeftAdjoint

/-- Every `CartesianMonoidalCategory` that is `MonoidalClosed` satisfies `IsCartesianClosed`. -/
theorem isCartesianClosed_of_cartesianMonoidalClosed (C : Type*) [Category C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] : IsCartesianClosed C :=
  ⟨inferInstance, fun X ↦ CartesianMonoidalCategory.isLeftAdjoint_prod_functor X⟩

/-- Every category satisfying `IsCartesianClosed` admits `CartesianMonoidalCategory` and
`MonoidalClosed` structures. -/
theorem exists_cartesianMonoidalClosed_of_isCartesianClosed (C : Type*) [Category C]
    (h : IsCartesianClosed C) :
    ∃ (_ : CartesianMonoidalCategory C), Nonempty (MonoidalClosed C) := by
  obtain ⟨hfp, hadj⟩ := h; let cmc : CartesianMonoidalCategory C := .ofHasFiniteProducts
  refine ⟨cmc, ⟨MonoidalClosed.mk fun X ↦ ?_⟩⟩; have _ := hadj X
  exact ⟨(Limits.prod.functor.obj X).rightAdjoint, (Adjunction.ofIsLeftAdjoint
    (Limits.prod.functor.obj X)).ofNatIsoLeft
      (CartesianMonoidalCategory.tensorLeftIsoProd X).symm⟩

section GodelClassification

private inductive YCThreeIdx : Type | bot | x₁ | x₂ deriving DecidableEq

@[ext] private structure YCThree (q : unitInterval) : Type u where toPt : ULift.{u} YCThreeIdx

private def ycBot {q : unitInterval} : YCThree.{u} q := ⟨⟨.bot⟩⟩

private def ycX₁ {q : unitInterval} : YCThree.{u} q := ⟨⟨.x₁⟩⟩

private def ycX₂ {q : unitInterval} : YCThree.{u} q := ⟨⟨.x₂⟩⟩

private instance (q : unitInterval) : Nonempty (YCThree.{u} q) := ⟨ycBot⟩

private instance (q : unitInterval) : Finite (YCThree.{u} q) := Finite.of_surjective
  (fun i : Fin 3 ↦ match i with | 0 => ycBot | 1 => ycX₁ | 2 => ycX₂) (fun p ↦ by
    rcases p with ⟨⟨_ | _ | _⟩⟩ <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩])

private instance (q : unitInterval) : FuzzyRel (YCThree.{u} q) where
  hom x y := match x.toPt.down, y.toPt.down with
    | .bot, _ => 1 | .x₁, .x₁ => 1 | .x₁, .x₂ => q | .x₂, .x₂ => 1 | _, _ => 0

private instance (T : TNorm) (q : unitInterval) : IsFuzzyOrder T (YCThree.{u} q) where
  hom_self x := by rcases x with ⟨⟨_ | _ | _⟩⟩ <;> rfl
  mul_hom_le x y z := by
    rcases x with ⟨⟨_ | _ | _⟩⟩ <;> rcases y with ⟨⟨_ | _ | _⟩⟩ <;> rcases z with ⟨⟨_ | _ | _⟩⟩ <;>
      simp only [FuzzyRel.hom, T.one_left, T.one_right, T.zero_left, T.zero_right, nonneg',
        le_one', le_rfl]
  eq_of_hom_eq_one x y hxy hyx := by
    rcases x with ⟨⟨_ | _ | _⟩⟩ <;> rcases y with ⟨⟨_ | _ | _⟩⟩ <;>
      first | rfl | exact absurd hxy zero_ne_one | exact absurd hyx zero_ne_one

@[ext] private structure YCFive (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) (p : unitInterval)
  : Type u where
  val : ULift.{u} {x : TruthOrder T //
    x.val = 0 ∨ x.val = 1 ∨ x.val = p ∨ x.val = PaperLib.TNorm.pow T p 2 ∨
      x.val = PaperLib.TNorm.pow T p 3}

private def ycFiveMk {T : TNorm} {hT : PaperLib.TNorm.IsContinuous T} {p : unitInterval}
    (v : unitInterval)
    (hv : v = 0 ∨ v = 1 ∨ v = p ∨ v = PaperLib.TNorm.pow T p 2 ∨
      v = PaperLib.TNorm.pow T p 3) : YCFive.{u} T hT p :=
  ⟨⟨⟨⟨v⟩, hv⟩⟩⟩

private def ycFive0 {T : TNorm} {hT : PaperLib.TNorm.IsContinuous T} {p : unitInterval}
    : YCFive.{u} T hT p :=
  ycFiveMk 0 (Or.inl rfl)

private def ycFive1 {T : TNorm} {hT : PaperLib.TNorm.IsContinuous T} {p : unitInterval}
    : YCFive.{u} T hT p :=
  ycFiveMk 1 (Or.inr (Or.inl rfl))

private def ycFiveP {T : TNorm} {hT : PaperLib.TNorm.IsContinuous T} {p : unitInterval}
    : YCFive.{u} T hT p :=
  ycFiveMk p (Or.inr (Or.inr (Or.inl rfl)))

private def ycFiveP2 {T : TNorm} {hT : PaperLib.TNorm.IsContinuous T} {p : unitInterval}
    : YCFive.{u} T hT p :=
  ycFiveMk (PaperLib.TNorm.pow T p 2) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

private def ycFiveP3 {T : TNorm} {hT : PaperLib.TNorm.IsContinuous T} {p : unitInterval}
    : YCFive.{u} T hT p :=
  ycFiveMk (PaperLib.TNorm.pow T p 3) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private instance (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) (p : unitInterval) :
    Nonempty (YCFive.{u} T hT p) := ⟨ycFive0⟩

private instance (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) (p : unitInterval) :
    Finite (YCFive.{u} T hT p) := Finite.of_surjective
  (fun i : Fin 5 ↦ match i with
    | 0 => ycFive0 | 1 => ycFive1 | 2 => ycFiveP | 3 => ycFiveP2 | 4 => ycFiveP3)
  (fun b ↦ by rcases b with ⟨⟨⟨⟨_⟩, h0 | h1 | hp | h2 | h3⟩⟩⟩ <;>
    [exact ⟨0, YCFive.ext (ULift.ext (Subtype.ext (TruthOrder.ext h0.symm)))⟩;
     exact ⟨1, YCFive.ext (ULift.ext (Subtype.ext (TruthOrder.ext h1.symm)))⟩;
     exact ⟨2, YCFive.ext (ULift.ext (Subtype.ext (TruthOrder.ext hp.symm)))⟩;
     exact ⟨3, YCFive.ext (ULift.ext (Subtype.ext (TruthOrder.ext h2.symm)))⟩;
     exact ⟨4, YCFive.ext (ULift.ext (Subtype.ext (TruthOrder.ext h3.symm)))⟩])

private noncomputable instance (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) (p : unitInterval) :
    FuzzyRel (YCFive.{u} T hT p) where hom x y := FuzzyRel.hom x.val.down.1 y.val.down.1

private noncomputable instance ycFiveIsFuzzyOrder (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T)
    (p : unitInterval) : IsFuzzyOrder T (YCFive.{u} T hT p) where
  hom_self x := (TruthOrder.isFuzzyOrder hT).hom_self x.val.down.1
  mul_hom_le x y z := (TruthOrder.isFuzzyOrder hT).mul_hom_le x.val.down.1 y.val.down.1 z.val.down.1
  eq_of_hom_eq_one _ _ h1 h2 :=
    YCFive.ext (ULift.ext (Subtype.ext ((TruthOrder.isFuzzyOrder hT).eq_of_hom_eq_one h1 h2)))

private lemma ycFive_hom (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) (p : unitInterval)
    (x y : YCFive.{u} T hT p) : FuzzyRel.hom x y = T.resid x.val.down.1.val y.val.down.1.val := rfl

private noncomputable def ycMkSlice {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    (p : unitInterval)
    (v₁ v₂ : YCFive.{u} T hT p) (h12 : T p p ≤ FuzzyRel.hom v₁ v₂) :
    FuzzyContHom T (YCThree.{u} (T p p)) (YCFive.{u} T hT p) :=
  let f : FuzzyOrderHom (YCThree.{u} (T p p)) (YCFive.{u} T hT p) :=
    { toFun := fun x ↦ match x.toPt.down with | .bot => ycFive0 | .x₁ => v₁ | .x₂ => v₂
      hom_le_hom' := fun x y ↦ by
        rcases x with ⟨⟨_ | _ | _⟩⟩ <;> rcases y with ⟨⟨_ | _ | _⟩⟩ <;>
          simp only [FuzzyRel.hom, ycFive0, ycFiveMk, hT.zero_resid, le_one'] <;>
          first | exact bot_le | exact h12 | exact ((ycFiveIsFuzzyOrder T hT p).hom_self _).ge }
  FuzzyContHom.mk f (isYonedaContinuous_of_finite hT f)

private noncomputable def ycMkPair {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    (p : unitInterval)
    (f₀ f₁ : FuzzyContHom T (YCThree.{u} (T p p)) (YCFive.{u} T hT p))
    (h01 : ∀ x x' : YCThree.{u} (T p p),
      min p (FuzzyRel.hom x x') ≤ FuzzyRel.hom (f₀ x) (f₁ x')) :
    FuzzyContHom T (YCThree.{u} p × YCThree.{u} (T p p)) (YCFive.{u} T hT p) :=
  let f : FuzzyOrderHom (YCThree.{u} p × YCThree.{u} (T p p)) (YCFive.{u} T hT p) :=
    { toFun := fun q ↦ match q.1.toPt.down with | .bot => ycFive0 | .x₁ => f₀ q.2 | .x₂ => f₁ q.2
      hom_le_hom' := fun ⟨u, x⟩ ⟨u', x'⟩ ↦ by
        rcases u with ⟨⟨_ | _ | _⟩⟩ <;> rcases u' with ⟨⟨_ | _ | _⟩⟩ <;>
          simp only [prod_hom_apply, ycFive_hom, ycFive0, ycFiveMk, hT.zero_resid, le_one'] <;>
          first | exact (min_le_left _ _).trans bot_le | exact h01 x x' |
            exact (min_le_right _ _).trans (f₀.hom_le_hom x x') |
            exact (min_le_right _ _).trans (f₁.hom_le_hom x x') }
  FuzzyContHom.mk f (isYonedaContinuous_of_finite hT f)

private noncomputable def ycSlice₀ {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    (p : unitInterval) :=
  ycMkSlice.{u} hT p ycFive1 ycFiveP (by
    simp only [ycFive_hom, ycFive1, ycFiveP, ycFiveMk, hT.one_resid, T.le_left])

private noncomputable def ycSlice₁ {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    (p : unitInterval) :=
  ycMkSlice.{u} hT p ycFiveP ycFiveP2 (by
    simp only [ycFive_hom, ycFiveP, ycFiveP2, ycFiveMk, hT.le_resid_iff, PaperLib.TNorm.pow_two T]
    exact T.mono (T.le_left p p) le_rfl)

private noncomputable def ycSlice₂ {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    (p : unitInterval) :=
  ycMkSlice.{u} hT p ycFiveP2 ycFiveP3 (by
    simp only [ycFive_hom, ycFiveP2, ycFiveP3, ycFiveMk, hT.le_resid_iff, PaperLib.TNorm.pow_two T,
      PaperLib.TNorm.pow_succ T]
    exact T.mono (T.le_left p p) le_rfl)

private noncomputable def ycPairF {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    (p : unitInterval) :=
  ycMkPair.{u} hT p (ycSlice₀ hT p) (ycSlice₁ hT p) fun x x' ↦ by
    have hmin0 : min p (0 : unitInterval) = 0 := min_eq_right bot_le
    rcases x with ⟨⟨_ | _ | _⟩⟩ <;> rcases x' with ⟨⟨_ | _ | _⟩⟩ <;>
      simp only [FuzzyRel.hom, ycSlice₀, ycSlice₁, ycMkSlice, ycFive0, ycFive1, ycFiveP,
        ycFiveP2, ycFiveMk, FuzzyContHom.coe_mk, FuzzyOrderHom.coe_mk, hT.zero_resid, le_one',
        hT.le_resid_iff, T.one_right, hmin0, T.zero_left] <;> try exact bot_le
    · exact min_le_left p 1
    · rw [PaperLib.TNorm.pow_two T]; exact min_le_right p (T p p)
    · rw [PaperLib.TNorm.pow_two T]; exact T.mono (min_le_left p 1) le_rfl

private noncomputable def ycPairG {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    (p : unitInterval) :=
  ycMkPair.{u} hT p (ycSlice₁ hT p) (ycSlice₂ hT p) fun x x' ↦ by
    have hmin0 : min p (0 : unitInterval) = 0 := min_eq_right bot_le
    rcases x with ⟨⟨_ | _ | _⟩⟩ <;> rcases x' with ⟨⟨_ | _ | _⟩⟩ <;>
      simp only [FuzzyRel.hom, ycSlice₁, ycSlice₂, ycMkSlice, ycFive0, ycFiveP, ycFiveP2,
        ycFiveP3, ycFiveMk, FuzzyContHom.coe_mk, FuzzyOrderHom.coe_mk, hT.zero_resid, le_one',
        hT.le_resid_iff, PaperLib.TNorm.pow_succ T, PaperLib.TNorm.pow_zero T, T.one_right, hmin0,
          T.zero_left] <;>
      try exact bot_le
    · exact T.mono (min_le_left p 1) le_rfl
    · rw [T.comm (min p (T p p)) p]; exact T.mono le_rfl (min_le_right p (T p p))
    · exact T.mono (min_le_left p 1) le_rfl

private theorem exists_pow_two_eq_pow_three_of_prod_adj {T : TNorm}
    (hT : PaperLib.TNorm.IsContinuous T)
    [Limits.HasBinaryProducts (YCCat.{u} hT)] (p : unitInterval)
    (hadj : (Limits.prod.functor.obj (@YCCat.of T hT (YCThree.{u} (T p p)) _ _ _
      (isYonedaComplete_of_finite hT (YCThree.{u} (T p p))))).IsLeftAdjoint) :
    PaperLib.TNorm.pow T p 2 = PaperLib.TNorm.pow T p 3 := by
  let _ := isYonedaComplete_of_finite hT (YCThree.{u} (T p p))
  let _ := isYonedaComplete_of_finite hT (YCThree.{u} p)
  let _ := isYonedaComplete_of_finite hT (YCFive.{u} T hT p)
  let A₀ : YCCat.{u} hT := YCCat.of (YCThree.{u} (T p p))
  let P₀ : YCCat.{u} hT := YCCat.of (YCThree.{u} p)
  let B₀ : YCCat.{u} hT := YCCat.of (YCFive.{u} T hT p)
  let T₀ : YCCat.{u} hT := YCCat.tensorUnit hT
  let adj := Adjunction.ofIsLeftAdjoint (Limits.prod.functor.obj A₀)
  let H : YCCat.{u} hT := (Limits.prod.functor.obj A₀).rightAdjoint.obj B₀
  let swap (X : YCCat.{u} hT) : YCCat.prodObj hT X A₀ ⟶ Limits.prod A₀ X :=
    Limits.prod.lift (YCCat.prodSnd hT X A₀) (YCCat.prodFst hT X A₀)
  let unswap (X : YCCat.{u} hT) : Limits.prod A₀ X ⟶ YCCat.prodObj hT X A₀ :=
    YCCat.prodMk hT Limits.prod.snd Limits.prod.fst
  have hsu : ∀ X, swap X ≫ unswap X = 𝟙 (YCCat.prodObj hT X A₀) := fun X ↦
    FuzzyContHom.ext_coe fun ⟨x, a⟩ ↦ Prod.ext
      (congrArg (fun h : FuzzyContHom T (X.Carrier × A₀.Carrier) X.Carrier ↦ h (x, a))
        (Limits.prod.lift_snd (YCCat.prodSnd hT X A₀) (YCCat.prodFst hT X A₀)))
      (congrArg (fun h : FuzzyContHom T (X.Carrier × A₀.Carrier) A₀.Carrier ↦ h (x, a))
        (Limits.prod.lift_fst (YCCat.prodSnd hT X A₀) (YCCat.prodFst hT X A₀)))
  have hus : ∀ X, unswap X ≫ swap X = 𝟙 (Limits.prod A₀ X) := fun X ↦ Limits.prod.hom_ext
    (by rw [Category.assoc, Limits.prod.lift_fst, Category.id_comp]; rfl)
    (by rw [Category.assoc, Limits.prod.lift_snd, Category.id_comp]; rfl)
  have hsn : ∀ {X Y : YCCat.{u} hT} (u : X ⟶ Y),
      YCCat.prodMk hT (YCCat.prodFst hT X A₀ ≫ u) (YCCat.prodSnd hT X A₀) ≫ swap Y =
        swap X ≫ (Limits.prod.functor.obj A₀).map u := fun u ↦ Limits.prod.hom_ext
    (by simp only [swap, Category.assoc, Limits.prod.functor_obj_map, Limits.prod.map_fst,
          Category.comp_id, Limits.prod.lift_fst]; rfl)
    (by simp only [swap, Category.assoc, Limits.prod.functor_obj_map, Limits.prod.map_snd]
        rw [Limits.prod.lift_snd, ← Category.assoc (Limits.prod.lift _ _), Limits.prod.lift_snd]
        rfl)
  let ev : YCCat.prodObj hT H A₀ ⟶ B₀ := swap H ≫ adj.counit.app B₀
  let ev' : FuzzyContHom T (H.Carrier × A₀.Carrier) B₀.Carrier := ev
  let tr {X : YCCat.{u} hT} (m : YCCat.prodObj hT X A₀ ⟶ B₀) : X ⟶ H :=
    adj.homEquiv X B₀ (unswap X ≫ m)
  have hev : ∀ {X : YCCat.{u} hT} (m : YCCat.prodObj hT X A₀ ⟶ B₀) x a,
      (let tm : FuzzyContHom T X.Carrier H.Carrier := tr m; ev' (tm x, a)) =
        (let m' : FuzzyContHom T (X.Carrier × A₀.Carrier) B₀.Carrier := m; m' (x, a)) :=
    fun {X} m x a ↦ congrArg
      (fun h : FuzzyContHom T (X.Carrier × A₀.Carrier) B₀.Carrier ↦ h (x, a))
      (show YCCat.prodMk hT (YCCat.prodFst hT X A₀ ≫ tr m) (YCCat.prodSnd hT X A₀) ≫ ev =
          m by
        dsimp only [ev]; rw [← Category.assoc, hsn (tr m), Category.assoc,
          (adj.homEquiv_symm_apply X B₀ (tr m)).symm.trans ((adj.homEquiv X B₀).left_inv _),
          ← Category.assoc, hsu X, Category.id_comp])
  let tf : FuzzyContHom T P₀.Carrier H.Carrier :=
    tr (ycPairF hT p : YCCat.prodObj hT P₀ A₀ ⟶ B₀)
  let tg : FuzzyContHom T P₀.Carrier H.Carrier :=
    tr (ycPairG hT p : YCCat.prodObj hT P₀ A₀ ⟶ B₀)
  have hh₁ : tf ycX₂ = tg ycX₁ := by
    let c₁ : T₀ ⟶ H := FuzzyContHom.const T hT T₀.Carrier (tf ycX₂)
    let c₁' : T₀ ⟶ H := FuzzyContHom.const T hT T₀.Carrier (tg ycX₁)
    have hleft := congrArg (unswap T₀ ≫ ·) (show
        swap T₀ ≫ ((Limits.prod.functor.obj A₀).map c₁ ≫ adj.counit.app B₀) =
          swap T₀ ≫ ((Limits.prod.functor.obj A₀).map c₁' ≫ adj.counit.app B₀) by
      rw [← Category.assoc, ← Category.assoc, ← hsn c₁, ← hsn c₁',
        Category.assoc, Category.assoc]
      exact FuzzyContHom.ext_coe fun ⟨_, a⟩ ↦ by
        change ev' (tf ycX₂, a) = ev' (tg ycX₁, a)
        rw [hev (X := P₀) (ycPairF hT p : YCCat.prodObj hT P₀ A₀ ⟶ B₀),
          hev (X := P₀) (ycPairG hT p : YCCat.prodObj hT P₀ A₀ ⟶ B₀)]; rfl)
    simp only [← Category.assoc, hus T₀, Category.id_comp] at hleft
    exact congrArg (fun h : FuzzyContHom T T₀.Carrier H.Carrier ↦ h PUnit.unit)
      ((adj.homEquiv T₀ B₀).symm.injective hleft)
  have h02 : T p p ≤ FuzzyRel.hom (tf ycX₁) (tg ycX₂) :=
    (T.mono (tf.hom_le_hom ycX₁ ycX₂)
      (hh₁ ▸ tg.hom_le_hom ycX₁ ycX₂)).trans
      (IsFuzzyOrder.mul_hom_le (T := T) _ _ _)
  have hev_ab := (le_min h02 le_rfl :
      T p p ≤ FuzzyRel.hom (tf ycX₁, (ycX₁ : A₀.Carrier))
        (tg ycX₂, (ycX₂ : A₀.Carrier))).trans
    (ev'.hom_le_hom (tf ycX₁, (ycX₁ : A₀.Carrier))
      (tg ycX₂, (ycX₂ : A₀.Carrier)))
  rw [hev (X := P₀) (ycPairF.{u} hT p : YCCat.prodObj hT P₀ A₀ ⟶ B₀),
    hev (X := P₀) (ycPairG.{u} hT p : YCCat.prodObj hT P₀ A₀ ⟶ B₀),
    show (ycPairF.{u} hT p) (ycX₁, ycX₁) = ycFive1 from rfl,
    show (ycPairG.{u} hT p) (ycX₂, ycX₂) = ycFiveP3 from rfl,
    ycFive_hom] at hev_ab
  exact le_antisymm
    (by simpa only [ycFive1, ycFiveP3, ycFiveMk, hT.one_resid,
      ← PaperLib.TNorm.pow_two T] using hev_ab)
    (T.le_right p (PaperLib.TNorm.pow T p 2))

/-- `YCCat hT` is Cartesian closed if and only if $T$ is the Gödel t-norm $T_{\mathrm{G}}$. -/
theorem YCCat.isCartesianClosed_iff_eq_godel {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) :
    IsCartesianClosed (YCCat.{u} hT) ↔ T = TNorm.godel := by
  refine ⟨fun hCC ↦ hT.eq_godel_of_pow_two_eq_pow_three fun p ↦ ?_, ?_⟩
  · obtain ⟨hfp, hadj⟩ := hCC; let _ := hfp
    let _ := isYonedaComplete_of_finite hT (YCThree.{u} (T p p))
    exact exists_pow_two_eq_pow_three_of_prod_adj hT p (hadj (YCCat.of (YCThree.{u} (T p p))))
  rintro rfl; refine ⟨inferInstance, fun X ↦ ?_⟩
  let toProd (Y : YCCat.{u} hT) : (X ⊗ Y) ⟶ YCCat.prodObj hT X Y :=
    YCCat.adjHom hT (fun p : FuzzyTensor TNorm.godel X.Carrier Y.Carrier ↦ (p.fst, p.snd))
      (fun _ _ ↦ le_rfl) (fun z ↦ ⟨FuzzyTensor.of z.1 z.2, fun _ ↦ rfl⟩)
  let ofProd (Y : YCCat.{u} hT) : YCCat.prodObj hT X Y ⟶ (X ⊗ Y) :=
    YCCat.adjHom hT (fun p : X.Carrier × Y.Carrier ↦ FuzzyTensor.of p.1 p.2)
      (fun _ _ ↦ le_rfl) (fun z ↦ ⟨(z.fst, z.snd), fun _ ↦ rfl⟩)
  let lf (Y : YCCat.{u} hT) : FuzzyContHom TNorm.godel (X.Carrier × Y.Carrier) X.Carrier :=
    Limits.prod.lift (YCCat.prodFst hT X Y) (YCCat.prodSnd hT X Y) ≫ Limits.prod.fst
  let ls (Y : YCCat.{u} hT) : FuzzyContHom TNorm.godel (X.Carrier × Y.Carrier) Y.Carrier :=
    Limits.prod.lift (YCCat.prodFst hT X Y) (YCCat.prodSnd hT X Y) ≫ Limits.prod.snd
  exact Functor.isLeftAdjoint_of_iso
    (show MonoidalCategory.tensorLeft X ≅ Limits.prod.functor.obj X from
    NatIso.ofComponents (fun Y ↦
      { hom := toProd Y ≫ Limits.prod.lift (YCCat.prodFst hT X Y) (YCCat.prodSnd hT X Y)
        inv := YCCat.prodMk hT Limits.prod.fst Limits.prod.snd ≫ ofProd Y
        hom_inv_id := FuzzyContHom.ext_coe fun _ ↦ FuzzyTensor.ext
          (DFunLike.congr_fun (show lf Y = YCCat.prodFst hT X Y from Limits.prod.lift_fst _ _) _)
          (DFunLike.congr_fun (show ls Y = YCCat.prodSnd hT X Y from Limits.prod.lift_snd _ _) _)
        inv_hom_id := Limits.prod.hom_ext
          (by rw [Category.assoc, Category.assoc, Category.id_comp]; exact FuzzyContHom.ext_coe
                fun _ ↦ DFunLike.congr_fun
                  (show lf Y = YCCat.prodFst hT X Y from Limits.prod.lift_fst _ _) _)
          (by rw [Category.assoc, Category.assoc, Category.id_comp]; exact FuzzyContHom.ext_coe
                fun _ ↦ DFunLike.congr_fun
                  (show ls Y = YCCat.prodSnd hT X Y from Limits.prod.lift_snd _ _) _) })
      (fun {Y₁ Y₂} f ↦ Limits.prod.hom_ext
        (by simp only [Category.assoc, Limits.prod.lift_fst, Limits.prod.functor_obj_map,
              Limits.prod.map_fst, Category.comp_id]; rfl)
        (by simp only [Category.assoc, Limits.prod.lift_snd, Limits.prod.functor_obj_map,
              Limits.prod.map_snd]
            rw [← Category.assoc (Limits.prod.lift _ _), Limits.prod.lift_snd]; rfl)))

end GodelClassification

end CategoriesAndMonoidal

end PaperLib.Order
