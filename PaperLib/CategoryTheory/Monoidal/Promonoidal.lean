module

public import Mathlib.CategoryTheory.Products.Associator
public import Mathlib.CategoryTheory.Profunctor.Comp

/-!
# Promonoidal Categories, Symmetric Promonoidal Categories, and Multiplicative Kernels

Day's theory of promonoidal categories, symmetric promonoidal categories, and multiplicative
kernels (Day 1970, Day 1973):

1. **Coend compositions (`CategoryTheory.Promonoidal`)**: `tensorLeft`, `tensorRight`,
   `presheafCompProf` (with `.map`, `.mapNatTrans`, `.mapNatIso`, `.yonedaIso`),
   `assocLeftProf` / `assocRightProf`, `leftUnitorProf` / `rightUnitorProf`, `TripleAssocRight`
   with `pentagonLeftStep` / `pentagonRightStep`, and `kernelTensorLeftProf` /
   `kernelTensorRightProf` (each with `.mk`, `.mk_eq_of_map`, `.desc`, `.desc_mk`, `.inductionOn`).
2. **Promonoidal & symmetric promonoidal categories**: `PromonoidalCategory`,
   `PromonoidalCategory.ofExplicit`, `SymmetricPromonoidalCategory`, and
   `SymmetricPromonoidalCategory.braidingIso`.
3. **Multiplicative kernels (`CategoryTheory.MultiplicativeKernel`)**: profunctors
   `K : Profunctor.{max u₁ u₂ w₁ w₂ w} C D` with `tensorIso : K ∘ P ≅ Q ∘ (K × K)` and
   `unitIso : K ∘ I ≅ J`, plus `ofComponents`, `ofSameUniv`, `ofIso`, `id`, and `idSmall`.

## Main declarations

* `CategoryTheory.Promonoidal.tensorLeft`, `CategoryTheory.Promonoidal.tensorRight`,
  `CategoryTheory.Promonoidal.presheafCompProf`, `CategoryTheory.Promonoidal.assocLeftProf`,
  `CategoryTheory.Promonoidal.assocRightProf`, `CategoryTheory.Promonoidal.leftUnitorProf`,
  `CategoryTheory.Promonoidal.rightUnitorProf`, `CategoryTheory.Promonoidal.TripleAssocRight`,
  `CategoryTheory.Promonoidal.pentagonLeftStep`, `CategoryTheory.Promonoidal.pentagonRightStep`.
* `CategoryTheory.PromonoidalCategory`, `CategoryTheory.PromonoidalCategory.ofExplicit`,
  `CategoryTheory.Promonoidal.explicitAssocLeftIso`,
  `CategoryTheory.Promonoidal.explicitAssocRightIso`,
  `CategoryTheory.Promonoidal.explicitAssociatorNatIso`.
* `CategoryTheory.SymmetricPromonoidalCategory`,
  `CategoryTheory.SymmetricPromonoidalCategory.braidingIso`.
* `CategoryTheory.Promonoidal.kernelTensorLeftProf`,
  `CategoryTheory.Promonoidal.kernelTensorRightProf`, `CategoryTheory.MultiplicativeKernel`,
  `CategoryTheory.MultiplicativeKernel.ofComponents`,
  `CategoryTheory.MultiplicativeKernel.ofSameUniv`, `CategoryTheory.MultiplicativeKernel.ofIso`,
  `CategoryTheory.MultiplicativeKernel.id`, `CategoryTheory.MultiplicativeKernel.idSmall`.
-/

@[expose] public section

universe w w₁ w₂ v v₁ v₂ u u₁ u₂

namespace CategoryTheory
open Opposite Limits TypeCat

namespace Promonoidal
section CoendComposition

private lemma tensor_map_id_app {C : Type u} [Category.{v} C]
    (P : Profunctor.{w} (C × C) C) (X Y : C) (W : Cᵒᵖ) (p : (P.obj (X, Y)).obj W) :
    (P.map ((𝟙 X, 𝟙 Y) : (X, Y) ⟶ (X, Y))).app W p = p :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (P.map_id (X, Y)) W) p

private lemma tensor_map_comp_left {C : Type u} [Category.{v} C]
    (P : Profunctor.{w} (C × C) C) (X : C) {Y₁ Y₂ Y₃ : C} (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃) :
    P.map ((𝟙 X, f ≫ g) : (X, Y₁) ⟶ (X, Y₃)) =
      P.map ((𝟙 X, f) : (X, Y₁) ⟶ (X, Y₂)) ≫ P.map ((𝟙 X, g) : (X, Y₂) ⟶ (X, Y₃)) := by
  rw [← P.map_comp]; congr 1; exact Prod.ext (Category.id_comp (𝟙 X)).symm rfl

private lemma tensor_map_comp_right {C : Type u} [Category.{v} C]
    (P : Profunctor.{w} (C × C) C) {X₁ X₂ X₃ : C} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (Y : C) :
    P.map ((f ≫ g, 𝟙 Y) : (X₁, Y) ⟶ (X₃, Y)) =
      P.map ((f, 𝟙 Y) : (X₁, Y) ⟶ (X₂, Y)) ≫ P.map ((g, 𝟙 Y) : (X₂, Y) ⟶ (X₃, Y)) := by
  rw [← P.map_comp]; congr 1; exact Prod.ext rfl (Category.id_comp (𝟙 Y)).symm

/-- Left-curried profunctor `Y ↦ P(X, Y; -)` fixing the first argument of `P`. -/
@[simps! obj map]
def tensorLeft {C : Type u} [Category.{v} C] (P : Profunctor.{max u w} (C × C) C) (X : C) :
    Profunctor.{max u w} C C where
  obj Y := P.obj (X, Y)
  map g := P.map (𝟙 X, g)
  map_id Y := P.map_id (X, Y)
  map_comp f g := by exact tensor_map_comp_left P X f g

/-- Right-curried profunctor `X ↦ P(X, Y; -)` fixing the second argument of `P`. -/
@[simps! obj map]
def tensorRight {C : Type u} [Category.{v} C] (P : Profunctor.{max u w} (C × C) C) (Y : C) :
    Profunctor.{max u w} C C where
  obj X := P.obj (X, Y)
  map f := P.map (f, 𝟙 Y)
  map_id X := P.map_id (X, Y)
  map_comp f g := by exact tensor_map_comp_right P f g Y

section PresheafComp
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Coend composition `Y ↦ ∫^ A, F(A) × Q(A; Y)` of a presheaf `F` with a profunctor `Q`. -/
@[simps! obj map]
def presheafCompProf (F : Cᵒᵖ ⥤ Type max u₁ w) (Q : Profunctor.{max u₁ w} C D) :
    Dᵒᵖ ⥤ Type max u₁ w :=
  (Profunctor.comp ((Functor.const PUnit.{u₁ + 1}).obj F) Q).obj PUnit.unit

variable {F F' : Cᵒᵖ ⥤ Type max u₁ w} {Q Q' : Profunctor.{max u₁ w} C D}

/-- Canonical representative `⟦A, x, q⟧` in `(presheafCompProf F Q).obj (op Y)`. -/
def presheafCompProf.mk (Y : D) (A : C) (x : F.obj (op A)) (q : (Q.obj A).obj (op Y)) :
    (presheafCompProf F Q).obj (op Y) := Quot.mk _ ⟨A, x, q⟩

/-- Soundness of the coend relation for `presheafCompProf.mk`. -/
lemma presheafCompProf.mk_eq_of_map {Y : D} {A A' : C} (f : A ⟶ A') (x : F.obj (op A'))
    (q : (Q.obj A).obj (op Y)) :
    presheafCompProf.mk Y A (F.map f.op x) q =
      presheafCompProf.mk Y A' x ((Q.map f).app (op Y) q) :=
  Quot.sound (Types.coendRel.mk
    (F := Profunctor.compDiagram ((Functor.const PUnit.{u₁ + 1}).obj F) Q PUnit.unit Y) f (x, q))

/-- Universal cowedge descent out of `(presheafCompProf F Q).obj (op Y)`. -/
def presheafCompProf.desc {Y : D} {α : Type*}
    (φ : ∀ A : C, F.obj (op A) → (Q.obj A).obj (op Y) → α)
    (hφ : ∀ {A A' : C} (f : A ⟶ A') (x : F.obj (op A')) (q : (Q.obj A).obj (op Y)),
      φ A (F.map f.op x) q = φ A' x ((Q.map f).app (op Y) q)) :
    (presheafCompProf F Q).obj (op Y) → α :=
  Quot.lift (fun ⟨A, x, q⟩ ↦ φ A x q) fun _ _ h ↦ by cases h with | mk f y => exact hφ f y.1 y.2

@[simp] lemma presheafCompProf.desc_mk {Y : D} {α : Type*} {φ hφ} (A : C) (x q) :
    presheafCompProf.desc (F := F) (Q := Q) (Y := Y) (α := α) φ hφ
      (presheafCompProf.mk Y A x q) = φ A x q := rfl

/-- Induction principle on `(presheafCompProf F Q).obj W` avoiding direct unfolding of `Quot`. -/
@[elab_as_elim]
lemma presheafCompProf.inductionOn {W : Dᵒᵖ} {motive : (presheafCompProf F Q).obj W → Prop}
    (z : (presheafCompProf F Q).obj W)
    (h : ∀ (A : C) (x : F.obj (op A)) (q : (Q.obj A).obj W),
      motive (presheafCompProf.mk W.unop A x q)) : motive z :=
  Quot.inductionOn z fun ⟨A, x, q⟩ ↦ h A x q

@[simp] lemma presheafCompProf_map_mk {W W' : Dᵒᵖ} (k : W ⟶ W') (A : C) (x q) :
    (presheafCompProf F Q).map k (presheafCompProf.mk W.unop A x q) =
      presheafCompProf.mk W'.unop A x ((Q.obj A).map k q) := rfl

/-- Functorial action of `presheafCompProf` on natural transformations. -/
def presheafCompProf.map (α : F ⟶ F') (β : Q ⟶ Q') (Y : D) :
    (presheafCompProf F Q).obj (op Y) ⟶ (presheafCompProf F' Q').obj (op Y) :=
  ↾presheafCompProf.desc
    (fun A x q ↦ presheafCompProf.mk Y A ((α.app (op A)) x) (((β.app A).app (op Y)) q))
    (fun {A A'} f x q ↦ by
      have h1 := ConcreteCategory.congr_hom (α.naturality f.op) x
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (β.naturality f) (op Y)) q
      dsimp at h1 h2; rw [h1, h2]
      exact presheafCompProf.mk_eq_of_map f ((α.app (op A')) x) (((β.app A).app (op Y)) q))

@[simp] lemma presheafCompProf.map_mk (α : F ⟶ F') (β : Q ⟶ Q') (Y : D) (A : C) (x q) :
    presheafCompProf.map α β Y (presheafCompProf.mk Y A x q) =
      presheafCompProf.mk Y A ((α.app (op A)) x) (((β.app A).app (op Y)) q) := rfl

/-- Natural transformation `presheafCompProf F Q ⟶ presheafCompProf F' Q'`. -/
@[simps! app]
def presheafCompProf.mapNatTrans (α : F ⟶ F') (β : Q ⟶ Q') :
    presheafCompProf F Q ⟶ presheafCompProf F' Q' where
  app W := presheafCompProf.map α β W.unop
  naturality {W W'} k := by
    ext z; refine presheafCompProf.inductionOn z fun A x q ↦ ?_
    exact congrArg (presheafCompProf.mk (Q := Q') W'.unop A (α.app (op A) x))
      (ConcreteCategory.congr_hom ((β.app A).naturality k) q)

@[simp] lemma presheafCompProf.mapNatTrans_id (F : Cᵒᵖ ⥤ Type max u₁ w)
    (Q : Profunctor.{max u₁ w} C D) :
    presheafCompProf.mapNatTrans (𝟙 F) (𝟙 Q) = 𝟙 (presheafCompProf F Q) := by
  ext W z; refine presheafCompProf.inductionOn z fun _ _ _ ↦ rfl

@[simp] lemma presheafCompProf.mapNatTrans_comp {F₁ F₂ F₃ : Cᵒᵖ ⥤ Type max u₁ w}
    {Q₁ Q₂ Q₃ : Profunctor.{max u₁ w} C D} (α₁ : F₁ ⟶ F₂) (α₂ : F₂ ⟶ F₃)
    (β₁ : Q₁ ⟶ Q₂) (β₂ : Q₂ ⟶ Q₃) :
    presheafCompProf.mapNatTrans (α₁ ≫ α₂) (β₁ ≫ β₂) =
      presheafCompProf.mapNatTrans α₁ β₁ ≫ presheafCompProf.mapNatTrans α₂ β₂ := by
  ext W z; refine presheafCompProf.inductionOn z fun _ _ _ ↦ rfl

/-- Natural isomorphism `presheafCompProf F Q ≅ presheafCompProf F' Q'`. -/
def presheafCompProf.mapNatIso (α : F ≅ F') (β : Q ≅ Q') :
    presheafCompProf F Q ≅ presheafCompProf F' Q' where
  hom := presheafCompProf.mapNatTrans α.hom β.hom
  inv := presheafCompProf.mapNatTrans α.inv β.inv
  hom_inv_id := by
    rw [← presheafCompProf.mapNatTrans_comp, α.hom_inv_id, β.hom_inv_id,
      presheafCompProf.mapNatTrans_id]
  inv_hom_id := by
    rw [← presheafCompProf.mapNatTrans_comp, α.inv_hom_id, β.inv_hom_id,
      presheafCompProf.mapNatTrans_id]
end PresheafComp

variable {C : Type u} [Category.{v} C]
/-- Natural transformation `tensorRight P Y ⟶ tensorRight P Y'` induced by `g : Y ⟶ Y'`. -/
@[simps! app]
def tensorRightMap (P : Profunctor.{max u w} (C × C) C) {Y Y' : C} (g : Y ⟶ Y') :
    tensorRight P Y ⟶ tensorRight P Y' where
  app A := P.map ((𝟙 A, g) : (A, Y) ⟶ (A, Y'))
  naturality {A A'} f := by
    change P.map ((f, 𝟙 Y) : (A, Y) ⟶ (A', Y)) ≫ P.map ((𝟙 A', g) : (A', Y) ⟶ (A', Y')) =
      P.map ((𝟙 A, g) : (A, Y) ⟶ (A, Y')) ≫ P.map ((f, 𝟙 Y') : (A, Y') ⟶ (A', Y'))
    rw [← P.map_comp, ← P.map_comp]; congr 1; exact Prod.ext (by simp) (by simp)

@[simp] lemma tensorRightMap_id (P : Profunctor.{max u w} (C × C) C) (Y : C) :
    tensorRightMap P (𝟙 Y) = 𝟙 (tensorRight P Y) := by ext A : 2; exact P.map_id (A, Y)

@[simp] lemma tensorRightMap_comp (P : Profunctor.{max u w} (C × C) C)
    {Y₁ Y₂ Y₃ : C} (g₁ : Y₁ ⟶ Y₂) (g₂ : Y₂ ⟶ Y₃) :
    tensorRightMap P (g₁ ≫ g₂) = tensorRightMap P g₁ ≫ tensorRightMap P g₂ := by
  ext A : 2; exact tensor_map_comp_left P A g₁ g₂

/-- Natural transformation `tensorLeft P X ⟶ tensorLeft P X'` induced by `f : X ⟶ X'`. -/
@[simps! app]
def tensorLeftMap (P : Profunctor.{max u w} (C × C) C) {X X' : C} (f : X ⟶ X') :
    tensorLeft P X ⟶ tensorLeft P X' where
  app A := P.map ((f, 𝟙 A) : (X, A) ⟶ (X', A))
  naturality {A A'} g := by
    change P.map ((𝟙 X, g) : (X, A) ⟶ (X, A')) ≫ P.map ((f, 𝟙 A') : (X, A') ⟶ (X', A')) =
      P.map ((f, 𝟙 A) : (X, A) ⟶ (X', A)) ≫ P.map ((𝟙 X', g) : (X', A) ⟶ (X', A'))
    rw [← P.map_comp, ← P.map_comp]; congr 1; exact Prod.ext (by simp) (by simp)

@[simp] lemma tensorLeftMap_id (P : Profunctor.{max u w} (C × C) C) (X : C) :
    tensorLeftMap P (𝟙 X) = 𝟙 (tensorLeft P X) := by ext A : 2; exact P.map_id (X, A)

@[simp] lemma tensorLeftMap_comp (P : Profunctor.{max u w} (C × C) C)
    {X₁ X₂ X₃ : C} (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) :
    tensorLeftMap P (f₁ ≫ f₂) = tensorLeftMap P f₁ ≫ tensorLeftMap P f₂ := by
  ext A : 2; exact tensor_map_comp_right P f₁ f₂ A

/-- Left-associated ternary profunctor `((X, Y), Z) ↦ ∫^ A, P(X, Y; A) × P(A, Z; -)`. -/
@[simps! obj map]
def assocLeftProf (P : Profunctor.{max u w} (C × C) C) :
    Profunctor.{max u w} ((C × C) × C) C where
  obj T := presheafCompProf (P.obj T.1) (tensorRight P T.2)
  map f := presheafCompProf.mapNatTrans (P.map f.1) (tensorRightMap P f.2)
  map_id T := by
    change presheafCompProf.mapNatTrans (P.map (𝟙 T.1)) (tensorRightMap P (𝟙 T.2)) = _
    rw [P.map_id, tensorRightMap_id, presheafCompProf.mapNatTrans_id]
  map_comp f g := by
    change presheafCompProf.mapNatTrans (P.map (f.1 ≫ g.1)) (tensorRightMap P (f.2 ≫ g.2)) = _
    rw [P.map_comp, tensorRightMap_comp, presheafCompProf.mapNatTrans_comp]

/-- Canonical representative in `((assocLeftProf P).obj ((X, Y), Z)).obj (op W)`. -/
def assocLeftProf.mk (P : Profunctor.{max u w} (C × C) C) (X Y Z W A : C)
    (pXY : (P.obj (X, Y)).obj (op A)) (pAZ : (P.obj (A, Z)).obj (op W)) :
    ((assocLeftProf P).obj ((X, Y), Z)).obj (op W) :=
  presheafCompProf.mk (Q := tensorRight P Z) W A pXY pAZ
section AssocLeftAPI
variable {P : Profunctor.{max u w} (C × C) C}
/-- Soundness of the coend relation for `assocLeftProf.mk`. -/
lemma assocLeftProf.mk_eq_of_map {X Y Z W A A' : C} (f : A ⟶ A') (pXY pAZ) :
    assocLeftProf.mk P X Y Z W A ((P.obj (X, Y)).map f.op pXY) pAZ =
      assocLeftProf.mk P X Y Z W A' pXY ((P.map (f, 𝟙 Z)).app (op W) pAZ) :=
  presheafCompProf.mk_eq_of_map (Q := tensorRight P Z) f pXY pAZ

/-- Universal cowedge descent out of `((assocLeftProf P).obj ((X, Y), Z)).obj (op W)`. -/
def assocLeftProf.desc {X Y Z W : C} {α : Type*}
    (φ : ∀ A : C, (P.obj (X, Y)).obj (op A) → (P.obj (A, Z)).obj (op W) → α)
    (hφ : ∀ {A A' : C} (f : A ⟶ A') (pXY) (pAZ),
      φ A ((P.obj (X, Y)).map f.op pXY) pAZ = φ A' pXY ((P.map (f, 𝟙 Z)).app (op W) pAZ)) :
    ((assocLeftProf P).obj ((X, Y), Z)).obj (op W) → α :=
  presheafCompProf.desc (Q := tensorRight P Z) φ hφ

@[simp] lemma assocLeftProf.desc_mk {X Y Z W : C} {α : Type*} {φ hφ} (A : C) (pXY pAZ) :
    assocLeftProf.desc (P := P) (α := α) φ hφ (assocLeftProf.mk P X Y Z W A pXY pAZ) =
      φ A pXY pAZ := rfl

/-- Induction principle on `((assocLeftProf P).obj ((X, Y), Z)).obj W`. -/
@[elab_as_elim]
lemma assocLeftProf.inductionOn {X Y Z : C} {W : Cᵒᵖ}
    {motive : ((assocLeftProf P).obj ((X, Y), Z)).obj W → Prop} (z)
    (h : ∀ (A : C) (pXY pAZ), motive (assocLeftProf.mk P X Y Z W.unop A pXY pAZ)) : motive z :=
  presheafCompProf.inductionOn (Q := tensorRight P Z) z h

@[simp] lemma assocLeftProf_obj_map_mk {X Y Z : C} {W W' : Cᵒᵖ} (k : W ⟶ W') (A : C) (pXY pAZ) :
    ((assocLeftProf P).obj ((X, Y), Z)).map k (assocLeftProf.mk P X Y Z W.unop A pXY pAZ) =
      assocLeftProf.mk P X Y Z W'.unop A pXY ((P.obj (A, Z)).map k pAZ) := rfl

@[simp] lemma assocLeftProf_map_app_mk {X X' Y Y' Z Z' W : C} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') (A : C) (pXY pAZ) :
    ((assocLeftProf P).map (((f, g), h) : ((X, Y), Z) ⟶ ((X', Y'), Z'))).app (op W)
        (assocLeftProf.mk P X Y Z W A pXY pAZ) =
      assocLeftProf.mk P X' Y' Z' W A ((P.map (f, g)).app (op A) pXY)
        ((P.map (𝟙 A, h)).app (op W) pAZ) := rfl
end AssocLeftAPI

/-- Right-associated ternary profunctor `(X, (Y, Z)) ↦ ∫^ A, P(Y, Z; A) × P(X, A; -)`. -/
@[simps! obj map]
def assocRightProf (P : Profunctor.{max u w} (C × C) C) :
    Profunctor.{max u w} (C × (C × C)) C where
  obj T := presheafCompProf (P.obj T.2) (tensorLeft P T.1)
  map f := presheafCompProf.mapNatTrans (P.map f.2) (tensorLeftMap P f.1)
  map_id T := by
    change presheafCompProf.mapNatTrans (P.map (𝟙 T.2)) (tensorLeftMap P (𝟙 T.1)) = _
    rw [P.map_id, tensorLeftMap_id, presheafCompProf.mapNatTrans_id]
  map_comp f g := by
    change presheafCompProf.mapNatTrans (P.map (f.2 ≫ g.2)) (tensorLeftMap P (f.1 ≫ g.1)) = _
    rw [P.map_comp, tensorLeftMap_comp, presheafCompProf.mapNatTrans_comp]

/-- Canonical representative in `((assocRightProf P).obj (X, (Y, Z))).obj (op W)`. -/
def assocRightProf.mk (P : Profunctor.{max u w} (C × C) C) (X Y Z W A : C)
    (pYZ : (P.obj (Y, Z)).obj (op A)) (pXA : (P.obj (X, A)).obj (op W)) :
    ((assocRightProf P).obj (X, (Y, Z))).obj (op W) :=
  presheafCompProf.mk (Q := tensorLeft P X) W A pYZ pXA
section AssocRightAPI
variable {P : Profunctor.{max u w} (C × C) C}
/-- Soundness of the coend relation for `assocRightProf.mk`. -/
lemma assocRightProf.mk_eq_of_map {X Y Z W A A' : C} (f : A ⟶ A') (pYZ pXA) :
    assocRightProf.mk P X Y Z W A ((P.obj (Y, Z)).map f.op pYZ) pXA =
      assocRightProf.mk P X Y Z W A' pYZ ((P.map (𝟙 X, f)).app (op W) pXA) :=
  presheafCompProf.mk_eq_of_map (Q := tensorLeft P X) f pYZ pXA

/-- Universal cowedge descent out of `((assocRightProf P).obj (X, (Y, Z))).obj (op W)`. -/
def assocRightProf.desc {X Y Z W : C} {α : Type*}
    (φ : ∀ A : C, (P.obj (Y, Z)).obj (op A) → (P.obj (X, A)).obj (op W) → α)
    (hφ : ∀ {A A' : C} (f : A ⟶ A') (pYZ) (pXA),
      φ A ((P.obj (Y, Z)).map f.op pYZ) pXA = φ A' pYZ ((P.map (𝟙 X, f)).app (op W) pXA)) :
    ((assocRightProf P).obj (X, (Y, Z))).obj (op W) → α :=
  presheafCompProf.desc (Q := tensorLeft P X) φ hφ

@[simp] lemma assocRightProf.desc_mk {X Y Z W : C} {α : Type*} {φ hφ} (A : C) (pYZ pXA) :
    assocRightProf.desc (P := P) (α := α) φ hφ (assocRightProf.mk P X Y Z W A pYZ pXA) =
      φ A pYZ pXA := rfl

/-- Induction principle on `((assocRightProf P).obj (X, (Y, Z))).obj W`. -/
@[elab_as_elim]
lemma assocRightProf.inductionOn {X Y Z : C} {W : Cᵒᵖ}
    {motive : ((assocRightProf P).obj (X, (Y, Z))).obj W → Prop} (z)
    (h : ∀ (A : C) (pYZ pXA), motive (assocRightProf.mk P X Y Z W.unop A pYZ pXA)) : motive z :=
  presheafCompProf.inductionOn (Q := tensorLeft P X) z h

@[simp] lemma assocRightProf_obj_map_mk {X Y Z : C} {W W' : Cᵒᵖ} (k : W ⟶ W') (A : C) (pYZ pXA) :
    ((assocRightProf P).obj (X, (Y, Z))).map k (assocRightProf.mk P X Y Z W.unop A pYZ pXA) =
      assocRightProf.mk P X Y Z W'.unop A pYZ ((P.obj (X, A)).map k pXA) := rfl

@[simp] lemma assocRightProf_map_app_mk {X X' Y Y' Z Z' W : C} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') (A : C) (pYZ pXA) :
    ((assocRightProf P).map ((f, (g, h)) : (X, (Y, Z)) ⟶ (X', (Y', Z')))).app (op W)
        (assocRightProf.mk P X Y Z W A pYZ pXA) =
      assocRightProf.mk P X' Y' Z' W A ((P.map (g, h)).app (op A) pYZ)
        ((P.map (f, 𝟙 A)).app (op W) pXA) := rfl
end AssocRightAPI

/-- Left unit composite profunctor `Y ↦ ∫^ A, J(A) × P(A, Y; -)`. -/
@[simps! obj map]
def leftUnitorProf (P : Profunctor.{max u w} (C × C) C) (J : Cᵒᵖ ⥤ Type max u w) :
    Profunctor.{max u w} C C where
  obj Y := presheafCompProf J (tensorRight P Y)
  map g := presheafCompProf.mapNatTrans (𝟙 J) (tensorRightMap P g)
  map_id Y := by rw [tensorRightMap_id, presheafCompProf.mapNatTrans_id]
  map_comp f g := by rw [← presheafCompProf.mapNatTrans_comp, Category.id_comp, tensorRightMap_comp]

/-- Canonical representative in `((leftUnitorProf P J).obj Y).obj (op W)`. -/
def leftUnitorProf.mk (P : Profunctor.{max u w} (C × C) C) (J : Cᵒᵖ ⥤ Type max u w)
    (Y W A : C) (j : J.obj (op A)) (pAY : (P.obj (A, Y)).obj (op W)) :
    ((leftUnitorProf P J).obj Y).obj (op W) :=
  presheafCompProf.mk (Q := tensorRight P Y) W A j pAY
section LeftUnitorAPI
variable {P : Profunctor.{max u w} (C × C) C} {J : Cᵒᵖ ⥤ Type max u w}
/-- Soundness of the coend relation for `leftUnitorProf.mk`. -/
lemma leftUnitorProf.mk_eq_of_map {Y W A A' : C} (f : A ⟶ A') (j pAY) :
    leftUnitorProf.mk P J Y W A (J.map f.op j) pAY =
      leftUnitorProf.mk P J Y W A' j ((P.map (f, 𝟙 Y)).app (op W) pAY) :=
  presheafCompProf.mk_eq_of_map (Q := tensorRight P Y) f j pAY

/-- Universal cowedge descent out of `((leftUnitorProf P J).obj Y).obj (op W)`. -/
def leftUnitorProf.desc {Y W : C} {α : Type*}
    (φ : ∀ A : C, J.obj (op A) → (P.obj (A, Y)).obj (op W) → α)
    (hφ : ∀ {A A' : C} (f : A ⟶ A') (j pAY),
      φ A (J.map f.op j) pAY = φ A' j ((P.map (f, 𝟙 Y)).app (op W) pAY)) :
    ((leftUnitorProf P J).obj Y).obj (op W) → α :=
  presheafCompProf.desc (Q := tensorRight P Y) φ hφ

@[simp] lemma leftUnitorProf.desc_mk {Y W : C} {α : Type*} {φ hφ} (A : C) (j pAY) :
    leftUnitorProf.desc (P := P) (J := J) (α := α) φ hφ
      (leftUnitorProf.mk P J Y W A j pAY) = φ A j pAY := rfl

/-- Induction principle on `((leftUnitorProf P J).obj Y).obj W`. -/
@[elab_as_elim]
lemma leftUnitorProf.inductionOn {Y : C} {W : Cᵒᵖ}
    {motive : ((leftUnitorProf P J).obj Y).obj W → Prop} (z)
    (h : ∀ (A : C) (j pAY), motive (leftUnitorProf.mk P J Y W.unop A j pAY)) : motive z :=
  presheafCompProf.inductionOn (Q := tensorRight P Y) z h

@[simp] lemma leftUnitorProf_obj_map_mk {Y : C} {W W' : Cᵒᵖ} (k : W ⟶ W') (A : C) (j pAY) :
    ((leftUnitorProf P J).obj Y).map k (leftUnitorProf.mk P J Y W.unop A j pAY) =
      leftUnitorProf.mk P J Y W'.unop A j ((P.obj (A, Y)).map k pAY) := rfl

@[simp] lemma leftUnitorProf_map_app_mk {Y Y' W : C} (g : Y ⟶ Y') (A : C) (j pAY) :
    ((leftUnitorProf P J).map g).app (op W) (leftUnitorProf.mk P J Y W A j pAY) =
      leftUnitorProf.mk P J Y' W A j ((P.map (𝟙 A, g)).app (op W) pAY) := rfl
end LeftUnitorAPI

/-- Right unit composite profunctor `X ↦ ∫^ A, J(A) × P(X, A; -)`. -/
@[simps! obj map]
def rightUnitorProf (P : Profunctor.{max u w} (C × C) C) (J : Cᵒᵖ ⥤ Type max u w) :
    Profunctor.{max u w} C C where
  obj X := presheafCompProf J (tensorLeft P X)
  map f := presheafCompProf.mapNatTrans (𝟙 J) (tensorLeftMap P f)
  map_id X := by rw [tensorLeftMap_id, presheafCompProf.mapNatTrans_id]
  map_comp f g := by rw [← presheafCompProf.mapNatTrans_comp, Category.id_comp, tensorLeftMap_comp]

/-- Canonical representative in `((rightUnitorProf P J).obj X).obj (op W)`. -/
def rightUnitorProf.mk (P : Profunctor.{max u w} (C × C) C) (J : Cᵒᵖ ⥤ Type max u w)
    (X W A : C) (j : J.obj (op A)) (pXA : (P.obj (X, A)).obj (op W)) :
    ((rightUnitorProf P J).obj X).obj (op W) :=
  presheafCompProf.mk (Q := tensorLeft P X) W A j pXA
section RightUnitorAPI
variable {P : Profunctor.{max u w} (C × C) C} {J : Cᵒᵖ ⥤ Type max u w}
/-- Soundness of the coend relation for `rightUnitorProf.mk`. -/
lemma rightUnitorProf.mk_eq_of_map {X W A A' : C} (f : A ⟶ A') (j pXA) :
    rightUnitorProf.mk P J X W A (J.map f.op j) pXA =
      rightUnitorProf.mk P J X W A' j ((P.map (𝟙 X, f)).app (op W) pXA) :=
  presheafCompProf.mk_eq_of_map (Q := tensorLeft P X) f j pXA

/-- Universal cowedge descent out of `((rightUnitorProf P J).obj X).obj (op W)`. -/
def rightUnitorProf.desc {X W : C} {α : Type*}
    (φ : ∀ A : C, J.obj (op A) → (P.obj (X, A)).obj (op W) → α)
    (hφ : ∀ {A A' : C} (f : A ⟶ A') (j pXA),
      φ A (J.map f.op j) pXA = φ A' j ((P.map (𝟙 X, f)).app (op W) pXA)) :
    ((rightUnitorProf P J).obj X).obj (op W) → α :=
  presheafCompProf.desc (Q := tensorLeft P X) φ hφ

@[simp] lemma rightUnitorProf.desc_mk {X W : C} {α : Type*} {φ hφ} (A : C) (j pXA) :
    rightUnitorProf.desc (P := P) (J := J) (α := α) φ hφ
      (rightUnitorProf.mk P J X W A j pXA) = φ A j pXA := rfl

/-- Induction principle on `((rightUnitorProf P J).obj X).obj W`. -/
@[elab_as_elim]
lemma rightUnitorProf.inductionOn {X : C} {W : Cᵒᵖ}
    {motive : ((rightUnitorProf P J).obj X).obj W → Prop} (z)
    (h : ∀ (A : C) (j pXA), motive (rightUnitorProf.mk P J X W.unop A j pXA)) : motive z :=
  presheafCompProf.inductionOn (Q := tensorLeft P X) z h

@[simp] lemma rightUnitorProf_obj_map_mk {X : C} {W W' : Cᵒᵖ} (k : W ⟶ W') (A : C) (j pXA) :
    ((rightUnitorProf P J).obj X).map k (rightUnitorProf.mk P J X W.unop A j pXA) =
      rightUnitorProf.mk P J X W'.unop A j ((P.obj (X, A)).map k pXA) := rfl

@[simp] lemma rightUnitorProf_map_app_mk {X X' W : C} (f : X ⟶ X') (A : C) (j pXA) :
    ((rightUnitorProf P J).map f).app (op W) (rightUnitorProf.mk P J X W A j pXA) =
      rightUnitorProf.mk P J X' W A j ((P.map (f, 𝟙 A)).app (op W) pXA) := rfl
end RightUnitorAPI

/-- Bifunctor `(C × C)ᵒᵖ ⥤ (C × C) ⥤ Type max u w` whose coend is the right-associated
quaternary composition `∫^ (D, E), P(X₃, X₄; D) × P(X₂, D; E) × P(X₁, E; W)`. -/
@[simps! obj_obj obj_map map_app]
def tripleAssocRightDiagram (P : Profunctor.{max u w} (C × C) C) (X₁ X₂ X₃ X₄ W : C) :
    (C × C)ᵒᵖ ⥤ (C × C) ⥤ Type max u w where
  obj U := {
    obj V := ((P.obj (X₃, X₄)).obj (op U.unop.1)) ×
      ((P.obj (X₂, V.1)).obj (op U.unop.2)) × ((P.obj (X₁, V.2)).obj (op W))
    map f := ↾fun ⟨t₁, t₂, r₂⟩ ↦
      ⟨t₁, ((tensorLeft P X₂).map f.1).app (op U.unop.2) t₂,
        ((tensorLeft P X₁).map f.2).app (op W) r₂⟩
    map_id V := by
      ext ⟨t₁, t₂, r₂⟩; · rfl
      · exact tensor_map_id_app P X₂ V.1 (op U.unop.2) t₂
      · exact tensor_map_id_app P X₁ V.2 (op W) r₂
    map_comp f g := by
      ext ⟨t₁, t₂, r₂⟩; · rfl
      · exact ConcreteCategory.congr_hom
          (NatTrans.congr_app ((tensorLeft P X₂).map_comp f.1 g.1) _) t₂
      · exact ConcreteCategory.congr_hom
          (NatTrans.congr_app ((tensorLeft P X₁).map_comp f.2 g.2) _) r₂ }
  map g := {
    app V := ↾fun ⟨t₁, t₂, r₂⟩ ↦
      ⟨(P.obj (X₃, X₄)).map g.unop.1.op t₁, (P.obj (X₂, V.1)).map g.unop.2.op t₂, r₂⟩
    naturality {V₁ V₂} f := by
      ext ⟨t₁, t₂, r₂⟩; · rfl
      · exact (ConcreteCategory.congr_hom
          (((tensorLeft P X₂).map f.1).naturality g.unop.2.op) t₂).symm
      · rfl }
  map_id U := by
    ext V ⟨t₁, t₂, r₂⟩
    · exact ConcreteCategory.congr_hom ((P.obj (X₃, X₄)).map_id _) t₁
    · exact ConcreteCategory.congr_hom ((P.obj (X₂, V.1)).map_id _) t₂
    · rfl
  map_comp f g := by
    ext V ⟨t₁, t₂, r₂⟩
    · exact ConcreteCategory.congr_hom ((P.obj (X₃, X₄)).map_comp f.unop.1.op g.unop.1.op) t₁
    · exact ConcreteCategory.congr_hom ((P.obj (X₂, V.1)).map_comp f.unop.2.op g.unop.2.op) t₂
    · rfl

/-- Right-associated quaternary coend `∫^ (D, E), P(X₃, X₄; D) × P(X₂, D; E) × P(X₁, E; W)`. -/
abbrev TripleAssocRight (P : Profunctor.{max u w} (C × C) C) (X₁ X₂ X₃ X₄ W : C) : Type max u w :=
  Types.coend (tripleAssocRightDiagram P X₁ X₂ X₃ X₄ W)

/-- Canonical representative in `TripleAssocRight P X₁ X₂ X₃ X₄ W`. -/
def TripleAssocRight.mk (P : Profunctor.{max u w} (C × C) C) (X₁ X₂ X₃ X₄ W D E : C)
    (t₁ : (P.obj (X₃, X₄)).obj (op D)) (t₂ : (P.obj (X₂, D)).obj (op E))
    (r₂ : (P.obj (X₁, E)).obj (op W)) : TripleAssocRight P X₁ X₂ X₃ X₄ W :=
  Quot.mk _ ⟨(D, E), (t₁, t₂, r₂)⟩

/-- Soundness of the coend relation for `TripleAssocRight.mk`. -/
lemma TripleAssocRight.mk_eq_of_map {P : Profunctor.{max u w} (C × C) C}
    {X₁ X₂ X₃ X₄ W D D' E E' : C} (f : D ⟶ D') (g : E ⟶ E') (t₁ t₂ r₂) :
    TripleAssocRight.mk P X₁ X₂ X₃ X₄ W D E
        ((P.obj (X₃, X₄)).map f.op t₁) ((P.obj (X₂, D)).map g.op t₂) r₂ =
      TripleAssocRight.mk P X₁ X₂ X₃ X₄ W D' E' t₁
        ((P.map (𝟙 X₂, f)).app (op E') t₂) ((P.map (𝟙 X₁, g)).app (op W) r₂) :=
  Quot.sound (Types.coendRel.mk (F := tripleAssocRightDiagram P X₁ X₂ X₃ X₄ W)
    ((f, g) : (D, E) ⟶ (D', E')) (t₁, t₂, r₂))

private lemma tripleAssocRight_mk_eq_left {P : Profunctor.{max u w} (C × C) C}
    {X₁ X₂ X₃ X₄ W D D' E : C} (f : D ⟶ D') (t₁ t₂ r₂) :
    TripleAssocRight.mk P X₁ X₂ X₃ X₄ W D E ((P.obj (X₃, X₄)).map f.op t₁) t₂ r₂ =
      TripleAssocRight.mk P X₁ X₂ X₃ X₄ W D' E t₁ ((P.map (𝟙 X₂, f)).app (op E) t₂) r₂ := by
  have h := TripleAssocRight.mk_eq_of_map (P := P) (X₁ := X₁) (X₂ := X₂) (X₃ := X₃) (X₄ := X₄)
    (W := W) f (𝟙 E) t₁ t₂ r₂
  rw [op_id, Functor.map_id, ConcreteCategory.id_apply, tensor_map_id_app] at h; exact h

private lemma tripleAssocRight_mk_eq_right {P : Profunctor.{max u w} (C × C) C}
    {X₁ X₂ X₃ X₄ W D E E' : C} (g : E ⟶ E') (t₁ t₂ r₂) :
    TripleAssocRight.mk P X₁ X₂ X₃ X₄ W D E t₁ ((P.obj (X₂, D)).map g.op t₂) r₂ =
      TripleAssocRight.mk P X₁ X₂ X₃ X₄ W D E' t₁ t₂ ((P.map (𝟙 X₁, g)).app (op W) r₂) := by
  have h := TripleAssocRight.mk_eq_of_map (P := P) (X₁ := X₁) (X₂ := X₂) (X₃ := X₃) (X₄ := X₄)
    (W := W) (𝟙 D) g t₁ t₂ r₂
  rw [op_id, Functor.map_id, ConcreteCategory.id_apply, tensor_map_id_app] at h; exact h

/-- Descend an inner right-associated ternary element into `TripleAssocRight`. -/
def TripleAssocRight.ofInner (P : Profunctor.{max u w} (C × C) C) (X₁ X₂ X₃ X₄ W E : C)
    (r₂ : (P.obj (X₁, E)).obj (op W))
    (z : ((assocRightProf P).obj (X₂, (X₃, X₄))).obj (op E)) :
    TripleAssocRight P X₁ X₂ X₃ X₄ W :=
  assocRightProf.desc (fun D t₁ t₂ ↦ TripleAssocRight.mk P X₁ X₂ X₃ X₄ W D E t₁ t₂ r₂)
    (fun f t₁ t₂ ↦ by exact tripleAssocRight_mk_eq_left f t₁ t₂ r₂) z

/-- Helper map evaluating the three-step pentagon path on `assocLeftProf`. -/
def pentagonLeftStep (P : Profunctor.{max u w} (C × C) C)
    (assoc : assocLeftProf P ≅ prod.associator C C C ⋙ assocRightProf P)
    (X₁ X₂ X₃ X₄ W B : C) (lhs₁ : ((assocRightProf P).obj (X₁, (X₂, X₃))).obj (op B))
    (p₃ : (P.obj (B, X₄)).obj (op W)) : TripleAssocRight P X₁ X₂ X₃ X₄ W :=
  assocRightProf.desc
    (fun C' q₁ q₂ ↦
      assocRightProf.desc
        (fun E r₁ r₂ ↦ TripleAssocRight.ofInner P X₁ X₂ X₃ X₄ W E r₂
          (((assoc.hom.app ((X₂, X₃), X₄)).app (op E))
            (assocLeftProf.mk P X₂ X₃ X₄ E C' q₁ r₁)))
        (fun {E E'} f r₁ r₂ ↦ by
          have hnat := ConcreteCategory.congr_hom
            ((assoc.hom.app ((X₂, X₃), X₄)).naturality f.op)
            (assocLeftProf.mk P X₂ X₃ X₄ E' C' q₁ r₁)
          simp only [ConcreteCategory.comp_apply, Functor.comp_obj, prod.associator_obj] at hnat
          change TripleAssocRight.ofInner P X₁ X₂ X₃ X₄ W E r₂
            (((assoc.hom.app ((X₂, X₃), X₄)).app (op E))
              (((assocLeftProf P).obj ((X₂, X₃), X₄)).map f.op
                (assocLeftProf.mk P X₂ X₃ X₄ E' C' q₁ r₁))) = _
          rw [hnat]
          refine assocRightProf.inductionOn (((assoc.hom.app ((X₂, X₃), X₄)).app (op E'))
            (assocLeftProf.mk P X₂ X₃ X₄ E' C' q₁ r₁)) fun D t₁ t₂ ↦
            tripleAssocRight_mk_eq_right f t₁ t₂ r₂)
        (((assoc.hom.app ((X₁, C'), X₄)).app (op W))
          (assocLeftProf.mk P X₁ C' X₄ W B q₂ p₃)))
    (fun {C' C''} f q₁ q₂ ↦ by
      have hnat := ConcreteCategory.congr_hom
        (NatTrans.congr_app (assoc.hom.naturality (((𝟙 X₁, f), 𝟙 X₄) :
          ((X₁, C'), X₄) ⟶ ((X₁, C''), X₄))) (op W))
        (assocLeftProf.mk P X₁ C' X₄ W B q₂ p₃)
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.comp_obj,
        Functor.comp_map, prod.associator_obj, prod.associator_map] at hnat
      have hmk : ((assocLeftProf P).map (((𝟙 X₁, f), 𝟙 X₄) :
            ((X₁, C'), X₄) ⟶ ((X₁, C''), X₄))).app (op W)
          (assocLeftProf.mk P X₁ C' X₄ W B q₂ p₃) =
        assocLeftProf.mk P X₁ C'' X₄ W B ((P.map (𝟙 X₁, f)).app (op B) q₂) p₃ := by
        change assocLeftProf.mk P X₁ C'' X₄ W B ((P.map (𝟙 X₁, f)).app (op B) q₂)
          ((P.map (𝟙 B, 𝟙 X₄)).app (op W) p₃) = _; rw [tensor_map_id_app]
      rw [hmk] at hnat; rw [hnat]
      refine assocRightProf.inductionOn (((assoc.hom.app ((X₁, C'), X₄)).app (op W))
        (assocLeftProf.mk P X₁ C' X₄ W B q₂ p₃)) fun E r₁ r₂ ↦ ?_
      change TripleAssocRight.ofInner P X₁ X₂ X₃ X₄ W E r₂
          (((assoc.hom.app ((X₂, X₃), X₄)).app (op E))
            (assocLeftProf.mk P X₂ X₃ X₄ E C' ((P.obj (X₂, X₃)).map f.op q₁) r₁)) =
        TripleAssocRight.ofInner P X₁ X₂ X₃ X₄ W E ((P.map (𝟙 X₁, 𝟙 E)).app (op W) r₂)
          (((assoc.hom.app ((X₂, X₃), X₄)).app (op E))
            (assocLeftProf.mk P X₂ X₃ X₄ E C'' q₁ ((P.map (f, 𝟙 X₄)).app (op E) r₁)))
      rw [tensor_map_id_app, assocLeftProf.mk_eq_of_map f q₁ r₁])
    lhs₁

/-- Helper map evaluating the two-step pentagon path on `assocLeftProf`. -/
def pentagonRightStep (P : Profunctor.{max u w} (C × C) C)
    (assoc : assocLeftProf P ≅ prod.associator C C C ⋙ assocRightProf P)
    (X₁ X₂ X₃ X₄ W A : C) (p₁ : (P.obj (X₁, X₂)).obj (op A))
    (rhs₁ : ((assocRightProf P).obj (A, (X₃, X₄))).obj (op W)) :
    TripleAssocRight P X₁ X₂ X₃ X₄ W :=
  assocRightProf.desc
    (fun D s₁ s₂ ↦
      assocRightProf.desc (fun E u₁ u₂ ↦ TripleAssocRight.mk P X₁ X₂ X₃ X₄ W D E s₁ u₁ u₂)
        (fun f u₁ u₂ ↦ by exact tripleAssocRight_mk_eq_right f s₁ u₁ u₂)
        (((assoc.hom.app ((X₁, X₂), D)).app (op W))
          (assocLeftProf.mk P X₁ X₂ D W A p₁ s₂)))
    (fun {D D'} f s₁ s₂ ↦ by
      have hnat := ConcreteCategory.congr_hom
        (NatTrans.congr_app (assoc.hom.naturality (((𝟙 X₁, 𝟙 X₂), f) :
          ((X₁, X₂), D) ⟶ ((X₁, X₂), D'))) (op W))
        (assocLeftProf.mk P X₁ X₂ D W A p₁ s₂)
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.comp_obj,
        Functor.comp_map, prod.associator_obj, prod.associator_map] at hnat
      have hmk : ((assocLeftProf P).map (((𝟙 X₁, 𝟙 X₂), f) :
            ((X₁, X₂), D) ⟶ ((X₁, X₂), D'))).app (op W)
          (assocLeftProf.mk P X₁ X₂ D W A p₁ s₂) =
        assocLeftProf.mk P X₁ X₂ D' W A p₁ ((P.map (𝟙 A, f)).app (op W) s₂) := by
        change assocLeftProf.mk P X₁ X₂ D' W A ((P.map (𝟙 X₁, 𝟙 X₂)).app (op A) p₁)
          ((P.map (𝟙 A, f)).app (op W) s₂) = _; rw [tensor_map_id_app]
      rw [hmk] at hnat; rw [hnat]
      refine assocRightProf.inductionOn (((assoc.hom.app ((X₁, X₂), D)).app (op W))
        (assocLeftProf.mk P X₁ X₂ D W A p₁ s₂)) fun E u₁ u₂ ↦ ?_
      change TripleAssocRight.mk P X₁ X₂ X₃ X₄ W D E ((P.obj (X₃, X₄)).map f.op s₁) u₁ u₂ =
        TripleAssocRight.mk P X₁ X₂ X₃ X₄ W D' E s₁
          ((P.map (𝟙 X₂, f)).app (op E) u₁) ((P.map (𝟙 X₁, 𝟙 E)).app (op W) u₂)
      rw [tensor_map_id_app]; exact tripleAssocRight_mk_eq_left f s₁ u₁ u₂)
    rhs₁

end CoendComposition
end Promonoidal

open Promonoidal

/-- A promonoidal category structure on `C` (Day 1970) consists of a binary tensor profunctor
`tensor : Profunctor.{max u w} (C × C) C`, a unit presheaf `unit : Cᵒᵖ ⥤ Type max u w`,
coend associator and unitor natural isomorphisms, and the pentagon and triangle coherence laws. -/
@[pp_with_univ]
class PromonoidalCategory (C : Type u) [Category.{v} C] where
  /-- Binary tensor profunctor `P(X, Y; W)`. -/
  tensor : Profunctor.{max u w} (C × C) C
  /-- Unit presheaf `J(W)`. -/
  unit : Cᵒᵖ ⥤ Type max u w
  /-- Associator `∫^ A, P(X, Y; A) × P(A, Z; W) ≅ ∫^ A, P(Y, Z; A) × P(X, A; W)`. -/
  associator : assocLeftProf tensor ≅ prod.associator C C C ⋙ assocRightProf tensor
  /-- Left unitor `∫^ A, J(A) × P(A, Y; W) ≅ ULift (W ⟶ Y)`. -/
  leftUnitor : (leftUnitorProf tensor unit).ulift.{v} ≅ uliftYoneda.{max u w}
  /-- Right unitor `∫^ A, J(A) × P(X, A; W) ≅ ULift (W ⟶ X)`. -/
  rightUnitor : (rightUnitorProf tensor unit).ulift.{v} ≅ uliftYoneda.{max u w}
  /-- Pentagon coherence law for four objects `X₁, X₂, X₃, X₄` and target `W`. -/
  pentagon : ∀ (X₁ X₂ X₃ X₄ W A B : C) (p₁ : (tensor.obj (X₁, X₂)).obj (op A))
      (p₂ : (tensor.obj (A, X₃)).obj (op B)) (p₃ : (tensor.obj (B, X₄)).obj (op W)),
      pentagonLeftStep tensor associator X₁ X₂ X₃ X₄ W B
        (((associator.hom.app ((X₁, X₂), X₃)).app (op B))
          (assocLeftProf.mk tensor X₁ X₂ X₃ B A p₁ p₂)) p₃ =
      pentagonRightStep tensor associator X₁ X₂ X₃ X₄ W A p₁
        (((associator.hom.app ((A, X₃), X₄)).app (op W))
          (assocLeftProf.mk tensor A X₃ X₄ W B p₂ p₃)) := by cat_disch
  /-- Triangle coherence law for two objects `X, Y` and target `W`. -/
  triangle : ∀ (X Y W A B : C) (j : unit.obj (op A))
      (p₁ : (tensor.obj (X, A)).obj (op B)) (p₂ : (tensor.obj (B, Y)).obj (op W)),
      assocRightProf.desc
        (fun C' q₁ q₂ ↦ (((tensorLeft tensor X).map (((leftUnitor.hom.app Y).app (op C'))
          (ULift.up (leftUnitorProf.mk tensor unit Y C' A j q₁))).down).app (op W)) q₂)
        (fun {C' C''} g q₁ q₂ ↦ by
          let u : ((Profunctor.ulift.{v} (leftUnitorProf tensor unit)).obj Y).obj (op C'') :=
            ULift.up (leftUnitorProf.mk tensor unit Y C'' A j q₁)
          have hdown := congrArg ULift.down
            (ConcreteCategory.congr_hom ((leftUnitor.hom.app Y).naturality g.op) u)
          change (((leftUnitor.hom.app Y).app (op C'))
              (ULift.up (leftUnitorProf.mk tensor unit Y C' A j
                ((tensor.obj (A, Y)).map g.op q₁)))).down =
            g ≫ (((leftUnitor.hom.app Y).app (op C'')) u).down at hdown
          simp only [hdown, (tensorLeft tensor X).map_comp]; rfl)
        (((associator.hom.app ((X, A), Y)).app (op W))
          (assocLeftProf.mk tensor X A Y W B p₁ p₂)) =
      (((tensorRight tensor Y).map (((rightUnitor.hom.app X).app (op B))
        (ULift.up (rightUnitorProf.mk tensor unit X B A j p₁))).down).app (op W)) p₂ := by cat_disch

namespace Promonoidal
section ExplicitConstructor
variable {C : Type u} [Category.{v} C]
/-- Swapped-factor coend diagram `(U, V) ↦ Q(V; W) × F(U)` for `presheafCompProf F Q`. -/
@[simps! obj_obj obj_map map_app]
def swappedCompDiagram (F : Cᵒᵖ ⥤ Type max u w) (Q : Profunctor.{max u w} C C) (W : C) :
    Cᵒᵖ ⥤ C ⥤ Type max u w where
  obj U := {
    obj V := ((Q.obj V).obj (op W)) × (F.obj U)
    map f := ↾fun p ↦ ⟨(Q.map f).app (op W) p.1, p.2⟩
    map_id V := by
      ext p
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app (Q.map_id V) (op W)) p.1
      · rfl
    map_comp f g := by
      ext p
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app (Q.map_comp f g) (op W)) p.1
      · rfl }
  map g := {
    app V := ↾fun p ↦ ⟨p.1, F.map g p.2⟩
    naturality {_ _} _ := by ext p <;> rfl }
  map_id U := by ext V p; · rfl
                 · exact ConcreteCategory.congr_hom (F.map_id U) p.2
  map_comp f g := by ext V p; · rfl
                     · exact ConcreteCategory.congr_hom (F.map_comp f g) p.2

/-- Factor-swap isomorphism
`Types.coend (swappedCompDiagram F Q W) ≅ (presheafCompProf F Q).obj (op W)`. -/
def swappedCompIso (F : Cᵒᵖ ⥤ Type max u w) (Q : Profunctor.{max u w} C C) (W : C) :
    Types.coend (swappedCompDiagram F Q W) ≅ (presheafCompProf F Q).obj (op W) where
  hom := ↾Quot.lift (fun ⟨A, p⟩ ↦ presheafCompProf.mk (F := F) (Q := Q) W A p.2 p.1) fun _ _ h ↦ by
    cases h with | mk f y => exact presheafCompProf.mk_eq_of_map (F := F) (Q := Q) f y.2 y.1
  inv := ↾presheafCompProf.desc (F := F) (Q := Q) (α := Types.coend (swappedCompDiagram F Q W))
    (fun A x q ↦ Quot.mk _ ⟨A, (q, x)⟩) fun f x q ↦
      Quot.sound (Types.coendRel.mk (F := swappedCompDiagram F Q W) f (q, x))
  hom_inv_id := by ext x; refine Quot.inductionOn x fun ⟨_, _, _⟩ ↦ rfl
  inv_hom_id := by ext x; refine presheafCompProf.inductionOn x fun _ _ _ ↦ rfl

/-- Diagram `(A₁, A₂) ↦ P(A₂, Z; W) × P(X, Y; A₁)` for the swapped-factor left associator coend. -/
abbrev explicitAssocLeftDiagram (P : Profunctor.{max u w} (C × C) C) (X Y Z W : C) :
    Cᵒᵖ ⥤ C ⥤ Type max u w :=
  swappedCompDiagram (P.obj (X, Y)) (tensorRight P Z) W

/-- Explicit coend `∫^ A, P(A, Z; W) × P(X, Y; A)` with outer factor first. -/
abbrev ExplicitAssocLeft (P : Profunctor.{max u w} (C × C) C) (X Y Z W : C) : Type max u w :=
  Types.coend (explicitAssocLeftDiagram P X Y Z W)

/-- Diagram `(A₁, A₂) ↦ P(X, A₂; W) × P(Y, Z; A₁)` for the swapped-factor right associator coend. -/
abbrev explicitAssocRightDiagram (P : Profunctor.{max u w} (C × C) C) (X Y Z W : C) :
    Cᵒᵖ ⥤ C ⥤ Type max u w :=
  swappedCompDiagram (P.obj (Y, Z)) (tensorLeft P X) W

/-- Explicit coend `∫^ A, P(X, A; W) × P(Y, Z; A)` with outer factor first. -/
abbrev ExplicitAssocRight (P : Profunctor.{max u w} (C × C) C) (X Y Z W : C) : Type max u w :=
  Types.coend (explicitAssocRightDiagram P X Y Z W)

/-- Factor-swap isomorphism `ExplicitAssocLeft P X Y Z W ≅ assocLeftProf`. -/
def explicitAssocLeftIso (P : Profunctor.{max u w} (C × C) C) (X Y Z W : C) :
    ExplicitAssocLeft P X Y Z W ≅ ((assocLeftProf P).obj ((X, Y), Z)).obj (op W) :=
  swappedCompIso (P.obj (X, Y)) (tensorRight P Z) W

/-- Factor-swap isomorphism `ExplicitAssocRight P X Y Z W ≅ assocRightProf`. -/
def explicitAssocRightIso (P : Profunctor.{max u w} (C × C) C) (X Y Z W : C) :
    ExplicitAssocRight P X Y Z W ≅ ((assocRightProf P).obj (X, (Y, Z))).obj (op W) :=
  swappedCompIso (P.obj (Y, Z)) (tensorLeft P X) W

/-- Assemble a natural associator isomorphism `assocLeftProf tensor ≅ assocRightProf tensor` from
componentwise isomorphisms on `ExplicitAssocLeft` and `ExplicitAssocRight`. -/
def explicitAssociatorNatIso (tensor : Profunctor.{max u w} (C × C) C)
    (associatorIso : ∀ (X Y Z W : C),
      ExplicitAssocLeft tensor X Y Z W ≅ ExplicitAssocRight tensor X Y Z W)
    (associator_naturality : ∀ {X X' Y Y' Z Z' W W' : C}
      (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (k : W' ⟶ W) (A : C)
      (pAZ : (tensor.obj (A, Z)).obj (op W)) (pXY : (tensor.obj (X, Y)).obj (op A)),
      (associatorIso X' Y' Z' W').hom
        (Quot.mk _ ⟨A, ((tensor.map (𝟙 A, h)).app (op W') ((tensor.obj (A, Z)).map k.op pAZ),
          (tensor.map (f, g)).app (op A) pXY)⟩) =
      (explicitAssocRightIso tensor X' Y' Z' W').inv
        ((((assocRightProf tensor).map (f, (g, h))).app (op W')
          (((assocRightProf tensor).obj (X, (Y, Z))).map k.op
            ((explicitAssocRightIso tensor X Y Z W).hom
              ((associatorIso X Y Z W).hom (Quot.mk _ ⟨A, (pAZ, pXY)⟩))))))) :
    assocLeftProf tensor ≅ prod.associator C C C ⋙ assocRightProf tensor :=
  NatIso.ofComponents
    (fun ⟨⟨X, Y⟩, Z⟩ ↦ NatIso.ofComponents
      (fun W' ↦ (explicitAssocLeftIso tensor X Y Z W'.unop).symm ≪≫
        associatorIso X Y Z W'.unop ≪≫ explicitAssocRightIso tensor X Y Z W'.unop)
      fun {W₁ W₂} k ↦ by
        rcases W₁ with ⟨W₁⟩; rcases W₂ with ⟨W₂⟩
        ext x; refine assocLeftProf.inductionOn x fun A' q₂ q₁ ↦ ?_
        have h' := congrArg (explicitAssocRightIso tensor X Y Z W₂).hom
          (associator_naturality (𝟙 X) (𝟙 Y) (𝟙 Z) k.unop A' q₁ q₂)
        have hmap : ((assocRightProf tensor).map
            ((𝟙 X, (𝟙 Y, 𝟙 Z)) : (X, (Y, Z)) ⟶ (X, (Y, Z)))).app (op W₂) = 𝟙 _ :=
          NatTrans.congr_app ((assocRightProf tensor).map_id (X, (Y, Z))) (op W₂)
        rw [Quiver.Hom.op_unop, tensor_map_id_app, tensor_map_id_app, hmap,
          ConcreteCategory.id_apply, Iso.inv_hom_id_apply] at h'; exact h')
    fun {T₁ T₂} f ↦ by
      rcases T₁ with ⟨⟨X₁, Y₁⟩, Z₁⟩; rcases T₂ with ⟨⟨X₂, Y₂⟩, Z₂⟩; rcases f with ⟨⟨f₁, f₂⟩, f₃⟩
      ext ⟨W'⟩ x; refine assocLeftProf.inductionOn x fun A' q₂ q₁ ↦ ?_
      have h' := congrArg (explicitAssocRightIso tensor X₂ Y₂ Z₂ W').hom
        (associator_naturality f₁ f₂ f₃ (𝟙 W') A' q₁ q₂)
      simp only [op_id, Functor.map_id, ConcreteCategory.id_apply, Iso.inv_hom_id_apply] at h'
      exact h'

/-- Assemble `Q.ulift ≅ uliftYoneda` from componentwise bijections `(Q.obj X).obj (op W) ≃ (W ⟶ X)`.
-/
def unitorNatIsoOfEquiv {Q : Profunctor.{max u w} C C}
    (e : ∀ (X W : C), (Q.obj X).obj (op W) ≃ (W ⟶ X))
    (hW : ∀ {X W₁ W₂ : C} (k : W₂ ⟶ W₁) (x : (Q.obj X).obj (op W₁)),
      e X W₂ ((Q.obj X).map k.op x) = k ≫ e X W₁ x)
    (hX : ∀ {X₁ X₂ W : C} (f : X₁ ⟶ X₂) (x : (Q.obj X₁).obj (op W)),
      e X₂ W ((Q.map f).app (op W) x) = e X₁ W x ≫ f) :
    Q.ulift.{v} ≅ uliftYoneda.{max u w} :=
  NatIso.ofComponents
    (fun X ↦ NatIso.ofComponents
      (fun W' ↦ {
        hom := ↾fun x ↦ ULift.up (e X W'.unop x.down)
        inv := ↾fun f ↦ ULift.up ((e X W'.unop).symm f.down)
        hom_inv_id := by ext ⟨x⟩; exact congrArg ULift.up ((e X W'.unop).symm_apply_apply x)
        inv_hom_id := by ext ⟨f⟩; exact congrArg ULift.up ((e X W'.unop).apply_symm_apply f) })
      fun {W₁ W₂} k ↦ by
        rcases W₁ with ⟨W₁⟩; rcases W₂ with ⟨W₂⟩
        ext ⟨x⟩; exact congrArg ULift.up (hW k.unop x))
    fun {X₁ X₂} f ↦ by ext ⟨W'⟩ ⟨x⟩; exact congrArg ULift.up (hX f x)
end ExplicitConstructor
end Promonoidal

section ExplicitConstructor
/-- Construct a `PromonoidalCategory` from explicit componentwise coend isomorphisms
`∫^ A, P(A, Z; W) × P(X, Y; A) ≅ ∫^ A, P(X, A; W) × P(Y, Z; A)` and unit coend equivalences
`∫^ A, J(A) × P(A, Y; W) ≃ (W ⟶ Y)` and `∫^ A, J(A) × P(X, A; W) ≃ (W ⟶ X)`. -/
@[instance_reducible]
def PromonoidalCategory.ofExplicit {C : Type u} [Category.{v} C]
    (tensor : Profunctor.{max u w} (C × C) C) (unit : Cᵒᵖ ⥤ Type max u w)
    (associatorIso : ∀ (X Y Z W : C),
      ExplicitAssocLeft tensor X Y Z W ≅ ExplicitAssocRight tensor X Y Z W)
    (associator_naturality : ∀ {X X' Y Y' Z Z' W W' : C}
      (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (k : W' ⟶ W) (A : C)
      (pAZ : (tensor.obj (A, Z)).obj (op W)) (pXY : (tensor.obj (X, Y)).obj (op A)),
      (associatorIso X' Y' Z' W').hom
        (Quot.mk _ ⟨A, ((tensor.map (𝟙 A, h)).app (op W') ((tensor.obj (A, Z)).map k.op pAZ),
          (tensor.map (f, g)).app (op A) pXY)⟩) =
      (explicitAssocRightIso tensor X' Y' Z' W').inv
        ((((assocRightProf tensor).map (f, (g, h))).app (op W')
          (((assocRightProf tensor).obj (X, (Y, Z))).map k.op
            ((explicitAssocRightIso tensor X Y Z W).hom
              ((associatorIso X Y Z W).hom (Quot.mk _ ⟨A, (pAZ, pXY)⟩)))))))
    (leftUnitorEquiv : ∀ (Y W : C), ((leftUnitorProf tensor unit).obj Y).obj (op W) ≃ (W ⟶ Y))
    (leftUnitor_naturality : ∀ {Y Y' W W' : C} (g : Y ⟶ Y') (k : W' ⟶ W) (A : C) (j pAY),
      leftUnitorEquiv Y' W' (leftUnitorProf.mk tensor unit Y' W' A j
        ((tensor.map (𝟙 A, g)).app (op W') ((tensor.obj (A, Y)).map k.op pAY))) =
      k ≫ leftUnitorEquiv Y W (leftUnitorProf.mk tensor unit Y W A j pAY) ≫ g)
    (rightUnitorEquiv : ∀ (X W : C), ((rightUnitorProf tensor unit).obj X).obj (op W) ≃ (W ⟶ X))
    (rightUnitor_naturality : ∀ {X X' W W' : C} (f : X ⟶ X') (k : W' ⟶ W) (A : C) (j pXA),
      rightUnitorEquiv X' W' (rightUnitorProf.mk tensor unit X' W' A j
        ((tensor.map (f, 𝟙 A)).app (op W') ((tensor.obj (X, A)).map k.op pXA))) =
      k ≫ rightUnitorEquiv X W (rightUnitorProf.mk tensor unit X W A j pXA) ≫ f)
    (pentagon : ∀ (X₁ X₂ X₃ X₄ W A B : C) (p₁ : (tensor.obj (X₁, X₂)).obj (op A))
      (p₂ : (tensor.obj (A, X₃)).obj (op B)) (p₃ : (tensor.obj (B, X₄)).obj (op W)),
      let assoc := Promonoidal.explicitAssociatorNatIso tensor associatorIso associator_naturality
      pentagonLeftStep tensor assoc X₁ X₂ X₃ X₄ W B
        (((assoc.hom.app ((X₁, X₂), X₃)).app (op B))
          (assocLeftProf.mk tensor X₁ X₂ X₃ B A p₁ p₂)) p₃ =
      pentagonRightStep tensor assoc X₁ X₂ X₃ X₄ W A p₁
        (((assoc.hom.app ((A, X₃), X₄)).app (op W))
          (assocLeftProf.mk tensor A X₃ X₄ W B p₂ p₃)))
    (triangle : ∀ (X Y W A B : C) (j : unit.obj (op A))
      (p₁ : (tensor.obj (X, A)).obj (op B)) (p₂ : (tensor.obj (B, Y)).obj (op W)),
      assocRightProf.desc
        (fun C' q₁ q₂ ↦ (((tensorLeft tensor X).map
          (leftUnitorEquiv Y C' (leftUnitorProf.mk tensor unit Y C' A j q₁))).app (op W)) q₂)
        (fun {C' C''} g q₁ q₂ ↦ by
          have h := leftUnitor_naturality (𝟙 Y) g A j q₁
          rw [tensor_map_id_app, Category.comp_id] at h
          rw [h, (tensorLeft tensor X).map_comp]; rfl)
        ((explicitAssocRightIso tensor X A Y W).hom
          ((associatorIso X A Y W).hom (Quot.mk _ ⟨B, (p₂, p₁)⟩))) =
      (((tensorRight tensor Y).map
        (rightUnitorEquiv X B (rightUnitorProf.mk tensor unit X B A j p₁))).app (op W)) p₂) :
    PromonoidalCategory C where
  tensor := tensor
  unit := unit
  associator := Promonoidal.explicitAssociatorNatIso tensor associatorIso associator_naturality
  leftUnitor := unitorNatIsoOfEquiv leftUnitorEquiv
    (fun k x ↦ leftUnitorProf.inductionOn x fun A j pAY ↦ by
      have h := leftUnitor_naturality (𝟙 _) k A j pAY
      rw [tensor_map_id_app, Category.comp_id] at h; exact h)
    (fun g x ↦ leftUnitorProf.inductionOn x fun A j pAY ↦ by
      have h := leftUnitor_naturality g (𝟙 _) A j pAY
      simp only [op_id, Functor.map_id, ConcreteCategory.id_apply, Category.id_comp] at h; exact h)
  rightUnitor := unitorNatIsoOfEquiv rightUnitorEquiv
    (fun k x ↦ rightUnitorProf.inductionOn x fun A j pXA ↦ by
      have h := rightUnitor_naturality (𝟙 _) k A j pXA
      rw [tensor_map_id_app, Category.comp_id] at h; exact h)
    (fun f x ↦ rightUnitorProf.inductionOn x fun A j pXA ↦ by
      have h := rightUnitor_naturality f (𝟙 _) A j pXA
      simp only [op_id, Functor.map_id, ConcreteCategory.id_apply, Category.id_comp] at h; exact h)
  pentagon := pentagon
  triangle := fun X Y W A B j p₁ p₂ ↦ by
    have ht := triangle X Y W A B j p₁ p₂
    dsimp [explicitAssociatorNatIso, explicitAssocLeftIso, swappedCompIso,
      unitorNatIsoOfEquiv] at ht ⊢; exact ht
end ExplicitConstructor

/-- A symmetric promonoidal category extends `PromonoidalCategory` with an involutive symmetry
natural isomorphism `braiding : tensor ≅ (Prod.braiding C C).functor ⋙ tensor` satisfying the
hexagon law. -/
@[pp_with_univ]
class SymmetricPromonoidalCategory (C : Type u) [Category.{v} C] extends
    PromonoidalCategory C where
  /-- Symmetry natural isomorphism `P(X, Y; Z) ≅ P(Y, X; Z)`. -/
  braiding : tensor ≅ (Prod.braiding C C).functor ⋙ tensor
  /-- Involution law `β_{Y,X} ∘ β_{X,Y} = id`. -/
  braiding_braiding : ∀ (X Y : C) (Z : Cᵒᵖ) (p : (tensor.obj (X, Y)).obj Z),
      ((braiding.hom.app (Y, X)).app Z) (((braiding.hom.app (X, Y)).app Z) p) = p := by cat_disch
  /-- Hexagon coherence law relating the symmetry and associator. -/
  hexagon : ∀ (X Y Z W A : C) (p₁ : (tensor.obj (X, Y)).obj (op A))
      (p₂ : (tensor.obj (A, Z)).obj (op W)),
      assocRightProf.desc
        (fun B q₁ q₂ ↦ ((associator.hom.app ((Y, Z), X)).app (op W))
          (assocLeftProf.mk tensor Y Z X W B q₁ (((braiding.hom.app (X, B)).app (op W)) q₂)))
        (fun {B B'} f q₁ q₂ ↦ by
          have hnat := ConcreteCategory.congr_hom
            (NatTrans.congr_app (braiding.hom.naturality ((𝟙 X, f) : (X, B) ⟶ (X, B'))) (op W)) q₂
          simp only [ConcreteCategory.comp_apply, NatTrans.comp_app, Functor.comp_obj,
            Functor.comp_map, Prod.braiding_functor, Prod.swap_obj, Prod.swap_map] at hnat
          change ((associator.hom.app ((Y, Z), X)).app (op W))
              (assocLeftProf.mk tensor Y Z X W B ((tensor.obj (Y, Z)).map f.op q₁)
                (((braiding.hom.app (X, B)).app (op W)) q₂)) = _
          rw [hnat, assocLeftProf.mk_eq_of_map (P := tensor) f q₁])
        (((associator.hom.app ((X, Y), Z)).app (op W))
          (assocLeftProf.mk tensor X Y Z W A p₁ p₂)) =
      assocRightProf.desc
        (fun C' r₁ r₂ ↦
          assocRightProf.mk tensor Y Z X W C' (((braiding.hom.app (X, Z)).app (op C')) r₁) r₂)
        (fun {C' C''} f r₁ r₂ ↦ by
          have hnat := ConcreteCategory.congr_hom ((braiding.hom.app (X, Z)).naturality f.op) r₁
          simp only [ConcreteCategory.comp_apply, Functor.comp_obj,
            Prod.braiding_functor, Prod.swap_obj] at hnat
          change assocRightProf.mk tensor Y Z X W C'
            (((braiding.hom.app (X, Z)).app (op C')) ((tensor.obj (X, Z)).map f.op r₁)) r₂ = _
          rw [hnat]
          exact assocRightProf.mk_eq_of_map (P := tensor) f
            (((braiding.hom.app (X, Z)).app (op C'')) r₁) r₂)
        (((associator.hom.app ((Y, X), Z)).app (op W))
          (assocLeftProf.mk tensor Y X Z W A (((braiding.hom.app (X, Y)).app (op A)) p₁) p₂)) := by
    cat_disch

/-- Componentwise symmetry isomorphism `(tensor.obj (X, Y)).obj Z ≅ (tensor.obj (Y, X)).obj Z`. -/
def SymmetricPromonoidalCategory.braidingIso {C : Type u} [Category.{v} C]
    [SymmetricPromonoidalCategory C] (X Y : C) (Z : Cᵒᵖ) :
    (PromonoidalCategory.tensor.obj (X, Y)).obj Z ≅
      (PromonoidalCategory.tensor.obj (Y, X)).obj Z :=
  (braiding.app (X, Y)).app Z

namespace Promonoidal
section MultiplicativeKernels
variable {C : Type u} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
/-- Product of two presheaves `(X, Y) ↦ F(X) × G(Y)` as a presheaf on `A × B`. -/
@[simps! obj map]
def prodPresheaf {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    (F : Aᵒᵖ ⥤ Type w) (G : Bᵒᵖ ⥤ Type w) : (A × B)ᵒᵖ ⥤ Type w where
  obj p := F.obj (op p.unop.1) × G.obj (op p.unop.2)
  map f := ↾fun x ↦ (F.map f.unop.1.op x.1, G.map f.unop.2.op x.2)
  map_id p := by
    ext x
    · exact ConcreteCategory.congr_hom (F.map_id (op p.unop.1)) x.1
    · exact ConcreteCategory.congr_hom (G.map_id (op p.unop.2)) x.2
  map_comp f g := by
    ext x
    · exact ConcreteCategory.congr_hom (F.map_comp f.unop.1.op g.unop.1.op) x.1
    · exact ConcreteCategory.congr_hom (G.map_comp f.unop.2.op g.unop.2.op) x.2

/-- Natural transformation on `prodPresheaf` induced by `α : F ⟶ F'` and `β : G ⟶ G'`. -/
@[simps! app]
def prodPresheaf.map {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {F F' : Aᵒᵖ ⥤ Type w} {G G' : Bᵒᵖ ⥤ Type w} (α : F ⟶ F') (β : G ⟶ G') :
    prodPresheaf F G ⟶ prodPresheaf F' G' where
  app p := ↾fun x ↦ (α.app (op p.unop.1) x.1, β.app (op p.unop.2) x.2)
  naturality {p q} f := by
    rcases p with ⟨⟨p₁, p₂⟩⟩; rcases q with ⟨⟨q₁, q₂⟩⟩; ext ⟨x₁, x₂⟩; refine Prod.ext ?_ ?_
    · exact ConcreteCategory.congr_hom (α.naturality (f.unop.1.op : op p₁ ⟶ op q₁)) x₁
    · exact ConcreteCategory.congr_hom (β.naturality (f.unop.2.op : op p₂ ⟶ op q₂)) x₂

/-- Natural isomorphism on `prodPresheaf` induced by `α : F ≅ F'` and `β : G ≅ G'`. -/
def prodPresheaf.iso {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {F F' : Aᵒᵖ ⥤ Type w} {G G' : Bᵒᵖ ⥤ Type w} (α : F ≅ F') (β : G ≅ G') :
    prodPresheaf F G ≅ prodPresheaf F' G' where
  hom := prodPresheaf.map α.hom β.hom
  inv := prodPresheaf.map α.inv β.inv
  hom_inv_id := by
    ext ⟨⟨p₁, p₂⟩⟩ ⟨x₁, x₂⟩; refine Prod.ext ?_ ?_
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app α.hom_inv_id (op p₁)) x₁
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app β.hom_inv_id (op p₂)) x₂
  inv_hom_id := by
    ext ⟨⟨p₁, p₂⟩⟩ ⟨x₁, x₂⟩; refine Prod.ext ?_ ?_
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app α.inv_hom_id (op p₁)) x₁
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app β.inv_hom_id (op p₂)) x₂

/-- Left-hand composite profunctor `(X, Y) ↦ ∫^ A, P(X, Y; A) × K(A; -)`. -/
@[simps! obj map]
def kernelTensorLeftProf (P : Profunctor.{max u u₂ w} (C × C) C)
    (K : Profunctor.{max u u₂ w} C D) : Profunctor.{max u u₂ w} (C × C) D where
  obj XY := presheafCompProf.{max u₂ w} (P.obj XY) K
  map f := presheafCompProf.mapNatTrans.{max u₂ w} (P.map f) (𝟙 K)
  map_id XY := by
    change presheafCompProf.mapNatTrans.{max u₂ w} (P.map (𝟙 XY)) (𝟙 K) = _
    rw [P.map_id, presheafCompProf.mapNatTrans_id]
  map_comp f g := by
    change presheafCompProf.mapNatTrans.{max u₂ w} (P.map (f ≫ g)) (𝟙 K) = _
    rw [P.map_comp, ← presheafCompProf.mapNatTrans_comp, Category.id_comp]

/-- Canonical representative in `((kernelTensorLeftProf P K).obj (X, Y)).obj (op W)`. -/
def kernelTensorLeftProf.mk (P : Profunctor.{max u u₂ w} (C × C) C)
    (K : Profunctor.{max u u₂ w} C D) (X Y : C) (W : D) (A : C)
    (pXY : (P.obj (X, Y)).obj (op A)) (kAW : (K.obj A).obj (op W)) :
    ((kernelTensorLeftProf P K).obj (X, Y)).obj (op W) :=
  presheafCompProf.mk.{max u₂ w} (Q := K) W A pXY kAW
section KernelLeftAPI
variable {P : Profunctor.{max u u₂ w} (C × C) C} {K : Profunctor.{max u u₂ w} C D}
/-- Soundness of the coend relation for `kernelTensorLeftProf.mk`. -/
lemma kernelTensorLeftProf.mk_eq_of_map {X Y : C} {W : D} {A A' : C} (f : A ⟶ A') (pXY kAW) :
    kernelTensorLeftProf.mk P K X Y W A ((P.obj (X, Y)).map f.op pXY) kAW =
      kernelTensorLeftProf.mk P K X Y W A' pXY ((K.map f).app (op W) kAW) :=
  presheafCompProf.mk_eq_of_map.{max u₂ w} (Q := K) f pXY kAW

/-- Universal cowedge descent out of `((kernelTensorLeftProf P K).obj (X, Y)).obj (op W)`. -/
def kernelTensorLeftProf.desc {X Y : C} {W : D} {α : Type*}
    (φ : ∀ A : C, (P.obj (X, Y)).obj (op A) → (K.obj A).obj (op W) → α)
    (hφ : ∀ {A A' : C} (f : A ⟶ A') (pXY kAW),
      φ A ((P.obj (X, Y)).map f.op pXY) kAW = φ A' pXY ((K.map f).app (op W) kAW)) :
    ((kernelTensorLeftProf P K).obj (X, Y)).obj (op W) → α :=
  presheafCompProf.desc.{max u₂ w} (Q := K) φ hφ

@[simp] lemma kernelTensorLeftProf.desc_mk {X Y : C} {W : D} {α : Type*} {φ hφ}
    (A : C) (pXY kAW) :
    kernelTensorLeftProf.desc (P := P) (K := K) (α := α) φ hφ
      (kernelTensorLeftProf.mk P K X Y W A pXY kAW) = φ A pXY kAW := rfl

/-- Induction principle on `((kernelTensorLeftProf P K).obj (X, Y)).obj W`. -/
@[elab_as_elim]
lemma kernelTensorLeftProf.inductionOn {X Y : C} {W : Dᵒᵖ}
    {motive : ((kernelTensorLeftProf P K).obj (X, Y)).obj W → Prop} (z)
    (h : ∀ (A : C) (pXY kAW), motive (kernelTensorLeftProf.mk P K X Y W.unop A pXY kAW)) :
    motive z :=
  presheafCompProf.inductionOn.{max u₂ w} (Q := K) z h

@[simp] lemma kernelTensorLeftProf_obj_map_mk {X Y : C} {W W' : Dᵒᵖ} (k : W ⟶ W') (A : C)
    (pXY kAW) :
    ((kernelTensorLeftProf P K).obj (X, Y)).map k
        (kernelTensorLeftProf.mk P K X Y W.unop A pXY kAW) =
      kernelTensorLeftProf.mk P K X Y W'.unop A pXY ((K.obj A).map k kAW) := rfl

@[simp] lemma kernelTensorLeftProf_map_app_mk {X X' Y Y' : C} {W : D} (f : X ⟶ X') (g : Y ⟶ Y')
    (A : C) (pXY kAW) :
    ((kernelTensorLeftProf P K).map ((f, g) : (X, Y) ⟶ (X', Y'))).app (op W)
        (kernelTensorLeftProf.mk P K X Y W A pXY kAW) =
      kernelTensorLeftProf.mk P K X' Y' W A ((P.map (f, g)).app (op A) pXY) kAW := rfl
end KernelLeftAPI

/-- Natural isomorphism on `kernelTensorLeftProf` induced by `α : P ≅ P'` and `β : K ≅ K'`. -/
def kernelTensorLeftProf.mapNatIso {P P' : Profunctor.{max u u₂ w} (C × C) C}
    {K K' : Profunctor.{max u u₂ w} C D} (α : P ≅ P') (β : K ≅ K') :
    kernelTensorLeftProf.{w, v₁, v₂, u, u₂} P K ≅ kernelTensorLeftProf.{w, v₁, v₂, u, u₂} P' K' :=
  NatIso.ofComponents (fun XY ↦ presheafCompProf.mapNatIso.{max u₂ w} (α.app XY) β)
    fun {XY XY'} fg ↦ by
      rcases XY with ⟨X, Y⟩; rcases XY' with ⟨X', Y'⟩; rcases fg with ⟨f, g⟩
      ext ⟨W⟩ z; refine kernelTensorLeftProf.inductionOn.{w} z fun A p k ↦ ?_
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (α.hom.naturality (f, g)) (op A)) p
      dsimp at h; exact congrArg (fun t ↦ kernelTensorLeftProf.mk P' K' X' Y' W A t _) h

/-- Right-hand composite profunctor `(X, Y) ↦ ∫^ (A, B), (K(X; A) × K(Y; B)) × Q(A, B; -)`. -/
@[simps! obj map]
def kernelTensorRightProf (K : Profunctor.{max u u₂ w} C D)
    (Q : Profunctor.{max u u₂ w} (D × D) D) : Profunctor.{max u u₂ w} (C × C) D where
  obj XY := presheafCompProf.{max u w} (prodPresheaf (K.obj XY.1) (K.obj XY.2)) Q
  map f := presheafCompProf.mapNatTrans.{max u w} (prodPresheaf.map (K.map f.1) (K.map f.2)) (𝟙 Q)
  map_id XY := by
    have h : prodPresheaf.map (K.map (𝟙 XY.1)) (K.map (𝟙 XY.2)) = 𝟙 _ := by
      ext ⟨⟨A₁, A₂⟩⟩ ⟨x₁, x₂⟩; refine Prod.ext ?_ ?_
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app (K.map_id XY.1) (op A₁)) x₁
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app (K.map_id XY.2) (op A₂)) x₂
    change presheafCompProf.mapNatTrans.{max u w}
      (prodPresheaf.map (K.map (𝟙 XY.1)) (K.map (𝟙 XY.2))) (𝟙 Q) = _
    rw [h, presheafCompProf.mapNatTrans_id]
  map_comp f g := by
    have h : prodPresheaf.map (K.map (f.1 ≫ g.1)) (K.map (f.2 ≫ g.2)) =
        prodPresheaf.map (K.map f.1) (K.map f.2) ≫ prodPresheaf.map (K.map g.1) (K.map g.2) := by
      ext ⟨⟨A₁, A₂⟩⟩ ⟨x₁, x₂⟩; refine Prod.ext ?_ ?_
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app (K.map_comp f.1 g.1) (op A₁)) x₁
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app (K.map_comp f.2 g.2) (op A₂)) x₂
    change presheafCompProf.mapNatTrans.{max u w}
      (prodPresheaf.map (K.map (f.1 ≫ g.1)) (K.map (f.2 ≫ g.2))) (𝟙 Q) = _
    rw [h, ← presheafCompProf.mapNatTrans_comp, Category.id_comp]

/-- Canonical representative in `((kernelTensorRightProf K Q).obj (X, Y)).obj (op W)`. -/
def kernelTensorRightProf.mk (K : Profunctor.{max u u₂ w} C D)
    (Q : Profunctor.{max u u₂ w} (D × D) D) (X Y : C) (W A B : D)
    (kXA : (K.obj X).obj (op A)) (kYB : (K.obj Y).obj (op B))
    (qAB : (Q.obj (A, B)).obj (op W)) : ((kernelTensorRightProf K Q).obj (X, Y)).obj (op W) :=
  presheafCompProf.mk.{max u w}
    (F := prodPresheaf (K.obj X) (K.obj Y)) (Q := Q) W (A, B) (kXA, kYB) qAB
section KernelRightAPI
variable {K : Profunctor.{max u u₂ w} C D} {Q : Profunctor.{max u u₂ w} (D × D) D}
/-- Soundness of the coend relation for `kernelTensorRightProf.mk`. -/
lemma kernelTensorRightProf.mk_eq_of_map {X Y : C} {W A A' B B' : D} (f : A ⟶ A') (g : B ⟶ B')
    (kXA kYB qAB) :
    kernelTensorRightProf.mk K Q X Y W A B ((K.obj X).map f.op kXA) ((K.obj Y).map g.op kYB) qAB =
      kernelTensorRightProf.mk K Q X Y W A' B' kXA kYB
        ((Q.map ((f, g) : (A, B) ⟶ (A', B'))).app (op W) qAB) :=
  presheafCompProf.mk_eq_of_map.{max u w}
    (F := prodPresheaf (K.obj X) (K.obj Y)) (Q := Q) ((f, g) : (A, B) ⟶ (A', B')) (kXA, kYB) qAB

/-- Universal cowedge descent out of `((kernelTensorRightProf K Q).obj (X, Y)).obj (op W)`. -/
def kernelTensorRightProf.desc {X Y : C} {W : D} {α : Type*}
    (φ : ∀ A B : D, (K.obj X).obj (op A) → (K.obj Y).obj (op B) → (Q.obj (A, B)).obj (op W) → α)
    (hφ : ∀ {A A' B B' : D} (f : A ⟶ A') (g : B ⟶ B') (kXA kYB qAB),
      φ A B ((K.obj X).map f.op kXA) ((K.obj Y).map g.op kYB) qAB =
        φ A' B' kXA kYB ((Q.map ((f, g) : (A, B) ⟶ (A', B'))).app (op W) qAB)) :
    ((kernelTensorRightProf K Q).obj (X, Y)).obj (op W) → α :=
  presheafCompProf.desc.{max u w} (F := prodPresheaf (K.obj X) (K.obj Y)) (Q := Q)
    (fun AB (p : (prodPresheaf (K.obj X) (K.obj Y)).obj (op AB)) qAB ↦ φ AB.1 AB.2 p.1 p.2 qAB)
    (fun {_ _} fg (p : (prodPresheaf (K.obj X) (K.obj Y)).obj (op _)) qAB ↦
      hφ fg.1 fg.2 p.1 p.2 qAB)

@[simp] lemma kernelTensorRightProf.desc_mk {X Y : C} {W : D} {α : Type*} {φ hφ}
    (A B : D) (kXA kYB qAB) :
    kernelTensorRightProf.desc (K := K) (Q := Q) (α := α) φ hφ
      (kernelTensorRightProf.mk K Q X Y W A B kXA kYB qAB) = φ A B kXA kYB qAB := rfl

/-- Induction principle on `((kernelTensorRightProf K Q).obj (X, Y)).obj W`. -/
@[elab_as_elim]
lemma kernelTensorRightProf.inductionOn {X Y : C} {W : Dᵒᵖ}
    {motive : ((kernelTensorRightProf K Q).obj (X, Y)).obj W → Prop} (z)
    (h : ∀ (A B : D) (kXA kYB qAB),
      motive (kernelTensorRightProf.mk K Q X Y W.unop A B kXA kYB qAB)) : motive z :=
  presheafCompProf.inductionOn.{max u w} (F := prodPresheaf (K.obj X) (K.obj Y)) (Q := Q) z
    fun AB p qAB ↦ h AB.1 AB.2 p.1 p.2 qAB

@[simp] lemma kernelTensorRightProf_obj_map_mk {X Y : C} {W W' : Dᵒᵖ} (k : W ⟶ W') (A B : D)
    (kXA kYB qAB) :
    ((kernelTensorRightProf K Q).obj (X, Y)).map k
        (kernelTensorRightProf.mk K Q X Y W.unop A B kXA kYB qAB) =
      kernelTensorRightProf.mk K Q X Y W'.unop A B kXA kYB ((Q.obj (A, B)).map k qAB) := rfl

@[simp] lemma kernelTensorRightProf_map_app_mk {X X' Y Y' : C} {W : D} (f : X ⟶ X') (g : Y ⟶ Y')
    (A B : D) (kXA kYB qAB) :
    ((kernelTensorRightProf K Q).map ((f, g) : (X, Y) ⟶ (X', Y'))).app (op W)
        (kernelTensorRightProf.mk K Q X Y W A B kXA kYB qAB) =
      kernelTensorRightProf.mk K Q X' Y' W A B
        ((K.map f).app (op A) kXA) ((K.map g).app (op B) kYB) qAB := rfl
end KernelRightAPI

/-- Natural isomorphism on `kernelTensorRightProf` induced by `α : K ≅ K'` and `β : Q ≅ Q'`. -/
def kernelTensorRightProf.mapNatIso {K K' : Profunctor.{max u u₂ w} C D}
    {Q Q' : Profunctor.{max u u₂ w} (D × D) D} (α : K ≅ K') (β : Q ≅ Q') :
    kernelTensorRightProf.{w, v₁, v₂, u, u₂} K Q ≅
      kernelTensorRightProf.{w, v₁, v₂, u, u₂} K' Q' :=
  NatIso.ofComponents
    (fun XY ↦ presheafCompProf.mapNatIso.{max u w} (prodPresheaf.iso (α.app XY.1) (α.app XY.2)) β)
    fun {XY XY'} fg ↦ by
      rcases XY with ⟨X, Y⟩; rcases XY' with ⟨X', Y'⟩; rcases fg with ⟨f, g⟩
      ext ⟨W⟩ z; refine kernelTensorRightProf.inductionOn.{w} z fun A B k₁ k₂ qAB ↦ ?_
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (α.hom.naturality f) (op A)) k₁
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (α.hom.naturality g) (op B)) k₂
      dsimp at h1 h2
      change kernelTensorRightProf.mk.{w} K' Q' X' Y' W A B
          ((α.hom.app X').app (op A) ((K.map f).app (op A) k₁))
          ((α.hom.app Y').app (op B) ((K.map g).app (op B) k₂)) _ =
        kernelTensorRightProf.mk.{w} K' Q' X' Y' W A B
          ((K'.map f).app (op A) ((α.hom.app X).app (op A) k₁))
          ((K'.map g).app (op B) ((α.hom.app Y).app (op B) k₂)) _
      rw [h1, h2]; simp

/-- Canonical Yoneda coend unitor `∫^ A, F(A) × ULift (W ⟶ A) ≅ F(W)`. -/
def presheafCompProf.yonedaIso {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type max u v w) :
    presheafCompProf.{max u v w, v, v, u, u} F (uliftYoneda.{max u w} (C := C)) ≅ F :=
  NatIso.ofComponents
    (fun ⟨W⟩ ↦ {
      hom := ↾presheafCompProf.desc.{max u v w} (F := F) (Q := uliftYoneda.{max u w})
        (fun _ x f ↦ F.map f.down.op x)
        (fun g x f ↦ by
          change F.map f.down.op (F.map g.op x) = F.map (f.down ≫ g).op x
          rw [op_comp, Functor.map_comp]; rfl)
      inv := ↾fun x ↦ presheafCompProf.mk.{max u v w} (F := F) (Q := uliftYoneda.{max u w})
        W W x (ULift.up (𝟙 W))
      hom_inv_id := by
        ext z; refine presheafCompProf.inductionOn.{max u v w} z fun A x f ↦ ?_
        have h := presheafCompProf.mk_eq_of_map.{max u v w} (F := F) (Q := uliftYoneda.{max u w})
          f.down x (ULift.up (𝟙 W))
        rwa [show (uliftYoneda.{max u w}.map f.down).app (op W) (ULift.up (𝟙 W)) = f from
          ULift.ext (Category.id_comp f.down)] at h
      inv_hom_id := by ext x; simp })
    fun {W₁ W₂} k ↦ by
      rcases W₁ with ⟨W₁⟩; rcases W₂ with ⟨W₂⟩; ext z
      refine presheafCompProf.inductionOn.{max u v w} z fun A x f ↦ ?_
      change F.map (k.unop ≫ f.down).op x = F.map k (F.map f.down.op x)
      rw [op_comp, Functor.map_comp]; rfl

/-- Canonical Yoneda coend unitor `kernelTensorLeftProf P uliftYoneda ≅ P`. -/
def kernelTensorLeftProf.yonedaIso {C : Type u} [Category.{v} C]
    (P : Profunctor.{max u v w} (C × C) C) :
    kernelTensorLeftProf.{max v w, v, v, u, u} P (uliftYoneda.{max u w} (C := C)) ≅ P :=
  NatIso.ofComponents (fun XY ↦ presheafCompProf.yonedaIso (P.obj XY)) fun {XY XY'} fg ↦ by
    rcases XY with ⟨X, Y⟩; rcases XY' with ⟨X', Y'⟩
    ext ⟨W⟩ z; refine kernelTensorLeftProf.inductionOn.{max v w} z fun A p f ↦ ?_
    exact (ConcreteCategory.congr_hom ((P.map fg).naturality f.down.op) p).symm

/-- Canonical Yoneda coend unitor `kernelTensorRightProf uliftYoneda Q ≅ Q`. -/
def kernelTensorRightProf.yonedaIso {C : Type u} [Category.{v} C]
    (Q : Profunctor.{max u v w} (C × C) C) :
    kernelTensorRightProf.{max v w, v, v, u, u} (uliftYoneda.{max u w} (C := C)) Q ≅ Q :=
  NatIso.ofComponents
    (fun ⟨X, Y⟩ ↦ NatIso.ofComponents
      (fun ⟨W⟩ ↦ {
        hom := ↾kernelTensorRightProf.desc.{max v w} (K := uliftYoneda.{max u w}) (Q := Q)
          (fun _ _ f g q ↦ (Q.map (f.down, g.down)).app (op W) q)
          (fun {A A' B B'} a b f g q ↦ by
            have hc : ((a ≫ f.down, b ≫ g.down) : (A, B) ⟶ (X, Y)) =
                CategoryStruct.comp (Y := (A', B')) (a, b) (f.down, g.down) := rfl
            change (Q.map ((a ≫ f.down, b ≫ g.down) : (A, B) ⟶ (X, Y))).app (op W) q = _
            rw [hc, Q.map_comp]; rfl)
        inv := ↾fun q ↦ kernelTensorRightProf.mk.{max v w} (uliftYoneda.{max u w}) Q
          X Y W X Y (ULift.up (𝟙 X)) (ULift.up (𝟙 Y)) q
        hom_inv_id := by
          ext z; refine kernelTensorRightProf.inductionOn.{max v w} z fun A B f g q ↦ ?_
          have h := kernelTensorRightProf.mk_eq_of_map.{max v w} (K := uliftYoneda.{max u w})
            (Q := Q) f.down g.down (ULift.up (𝟙 X)) (ULift.up (𝟙 Y)) q
          rw [show (uliftYoneda.{max u w}.obj X).map f.down.op (ULift.up (𝟙 X)) = f from
            ULift.ext (Category.comp_id f.down),
            show (uliftYoneda.{max u w}.obj Y).map g.down.op (ULift.up (𝟙 Y)) = g from
            ULift.ext (Category.comp_id g.down)] at h
          exact h.symm
        inv_hom_id := by ext q; exact tensor_map_id_app Q X Y (op W) q })
      fun {W₁ W₂} k ↦ by
        rcases W₁ with ⟨W₁⟩; rcases W₂ with ⟨W₂⟩
        ext z; refine kernelTensorRightProf.inductionOn.{max v w} z fun A B f g q ↦ ?_
        exact ConcreteCategory.congr_hom
          ((Q.map (((f.down : A ⟶ X), (g.down : B ⟶ Y)) : (A, B) ⟶ (X, Y))).naturality k) q)
    fun {XY XY'} fg ↦ by
      rcases XY with ⟨X, Y⟩; rcases XY' with ⟨X', Y'⟩; rcases fg with ⟨f', g'⟩
      ext ⟨W⟩ z; refine kernelTensorRightProf.inductionOn.{max v w} z fun A B f g q ↦ ?_
      have hc : ((f.down ≫ f', g.down ≫ g') : (A, B) ⟶ (X', Y')) =
          CategoryStruct.comp (Y := (X, Y)) (f.down, g.down) (f', g') := rfl
      change (Q.map ((f.down ≫ f', g.down ≫ g') : (A, B) ⟶ (X', Y'))).app (op W) q =
        (Q.map (f', g')).app (op W) ((Q.map ((f.down, g.down) : (A, B) ⟶ (X, Y))).app (op W) q)
      rw [hc, Q.map_comp]; rfl
end MultiplicativeKernels
end Promonoidal

section MultiplicativeKernelSection
/-- A multiplicative kernel (Day 1973) from `(C, P, I)` to `(D, Q, J)` is a profunctor
`K : Profunctor.{max u₁ u₂ w₁ w₂ w} C D` equipped with natural isomorphisms
`K ∘ P ≅ Q ∘ (K × K)` and `K ∘ I ≅ J`. -/
@[pp_with_univ]
structure MultiplicativeKernel
    {C : Type u₁} [Category.{v₁} C] [PromonoidalCategory.{w₁} C]
    {D : Type u₂} [Category.{v₂} D] [PromonoidalCategory.{w₂} D]
    (K : Profunctor.{max u₁ u₂ w₁ w₂ w} C D) where
  /-- Compatibility `∫^ A, P(X, Y; A) × K(A; W) ≅ ∫^ (A, B), K(X; A) × K(Y; B) × Q(A, B; W)`. -/
  tensorIso :
    kernelTensorLeftProf.{max w₁ w₂ w, v₁, v₂, u₁, u₂}
      (Profunctor.ulift.{max u₂ w₂ w} (PromonoidalCategory.tensor (C := C))) K ≅
    kernelTensorRightProf.{max w₁ w₂ w, v₁, v₂, u₁, u₂}
      K (Profunctor.ulift.{max u₁ w₁ w} (PromonoidalCategory.tensor (C := D)))
  /-- Unit compatibility isomorphism `∫^ A, I(A) × K(A; W) ≅ J(W)`. -/
  unitIso :
    presheafCompProf.{max u₂ w₁ w₂ w, v₁, v₂, u₁, u₂}
      ((PromonoidalCategory.unit (C := C)).comp uliftFunctor.{max u₂ w₂ w}) K ≅
    (PromonoidalCategory.unit (C := D)).comp uliftFunctor.{max u₁ w₁ w}

namespace MultiplicativeKernel
/-- Construct a multiplicative kernel from componentwise natural isomorphisms on tensor and
unit coends. -/
def ofComponents
    {C : Type u₁} [Category.{v₁} C] [PromonoidalCategory.{w₁} C]
    {D : Type u₂} [Category.{v₂} D] [PromonoidalCategory.{w₂} D]
    (K : Profunctor.{max u₁ u₂ w₁ w₂ w} C D)
    (tensorComp : ∀ (X Y : C) (W : D),
      ((kernelTensorLeftProf.{max w₁ w₂ w, v₁, v₂, u₁, u₂}
        (Profunctor.ulift.{max u₂ w₂ w} (PromonoidalCategory.tensor (C := C))) K).obj (X, Y)).obj
          (op W) ≅
        ((kernelTensorRightProf.{max w₁ w₂ w, v₁, v₂, u₁, u₂}
          K (Profunctor.ulift.{max u₁ w₁ w} (PromonoidalCategory.tensor (C := D)))).obj
            (X, Y)).obj (op W))
    (tensor_nat_target : ∀ {X Y : C} {W W' : D} (k : W' ⟶ W) (A : C) (pXY) (kAW),
      (tensorComp X Y W').hom (kernelTensorLeftProf.mk.{max w₁ w₂ w, v₁, v₂, u₁, u₂}
        (Profunctor.ulift.{max u₂ w₂ w} (PromonoidalCategory.tensor (C := C))) K X Y W' A
        (ULift.up pXY) ((K.obj A).map k.op kAW)) =
      ((kernelTensorRightProf.{max w₁ w₂ w, v₁, v₂, u₁, u₂} K
        (Profunctor.ulift.{max u₁ w₁ w} (PromonoidalCategory.tensor (C := D)))).obj (X, Y)).map
          k.op ((tensorComp X Y W).hom (kernelTensorLeftProf.mk.{max w₁ w₂ w, v₁, v₂, u₁, u₂}
            (Profunctor.ulift.{max u₂ w₂ w} (PromonoidalCategory.tensor (C := C))) K X Y W A
            (ULift.up pXY) kAW)))
    (tensor_nat_src : ∀ {X X' Y Y' : C} {W : D} (f : X ⟶ X') (g : Y ⟶ Y') (A : C) (pXY) (kAW),
      (tensorComp X' Y' W).hom (kernelTensorLeftProf.mk.{max w₁ w₂ w, v₁, v₂, u₁, u₂}
        (Profunctor.ulift.{max u₂ w₂ w} (PromonoidalCategory.tensor (C := C))) K X' Y' W A
        (ULift.up ((PromonoidalCategory.tensor.map (f, g)).app (op A) pXY)) kAW) =
      ((kernelTensorRightProf.{max w₁ w₂ w, v₁, v₂, u₁, u₂} K
        (Profunctor.ulift.{max u₁ w₁ w} (PromonoidalCategory.tensor (C := D)))).map
          ((f, g) : (X, Y) ⟶ (X', Y'))).app (op W) ((tensorComp X Y W).hom
            (kernelTensorLeftProf.mk.{max w₁ w₂ w, v₁, v₂, u₁, u₂}
              (Profunctor.ulift.{max u₂ w₂ w} (PromonoidalCategory.tensor (C := C))) K X Y W A
              (ULift.up pXY) kAW)))
    (unitComp : ∀ W : D,
      (presheafCompProf.{max u₂ w₁ w₂ w, v₁, v₂, u₁, u₂}
        ((PromonoidalCategory.unit (C := C)).comp uliftFunctor.{max u₂ w₂ w}) K).obj (op W) ≅
        ULift.{max u₁ w₁ w} ((PromonoidalCategory.unit (C := D)).obj (op W)))
    (unit_nat : ∀ {W W' : D} (k : W' ⟶ W) (A : C) (iA) (kAW),
      (unitComp W').hom (presheafCompProf.mk.{max u₂ w₁ w₂ w, v₁, v₂, u₁, u₂} W' A (ULift.up iA)
        ((K.obj A).map k.op kAW)) =
      ULift.up ((PromonoidalCategory.unit (C := D)).map k.op
        ((unitComp W).hom
          (presheafCompProf.mk.{max u₂ w₁ w₂ w, v₁, v₂, u₁, u₂} W A (ULift.up iA) kAW)).down)) :
    MultiplicativeKernel.{w, w₁, w₂, v₁, v₂, u₁, u₂} K where
  tensorIso := NatIso.ofComponents
    (fun ⟨X, Y⟩ ↦ NatIso.ofComponents (fun ⟨W⟩ ↦ tensorComp X Y W) fun {W₁ W₂} k ↦ by
      rcases W₁ with ⟨W₁⟩; rcases W₂ with ⟨W₂⟩
      ext z; exact kernelTensorLeftProf.inductionOn.{max w₁ w₂ w} z fun A ⟨pXY⟩ kAW ↦
        tensor_nat_target k.unop A pXY kAW)
    fun {XY XY'} fg ↦ by
      rcases XY with ⟨X, Y⟩; rcases XY' with ⟨X', Y'⟩; rcases fg with ⟨f, g⟩
      ext ⟨W⟩ z; exact kernelTensorLeftProf.inductionOn.{max w₁ w₂ w} z fun A ⟨pXY⟩ kAW ↦
        tensor_nat_src f g A pXY kAW
  unitIso := NatIso.ofComponents (fun ⟨W⟩ ↦ unitComp W) fun {W₁ W₂} k ↦ by
    rcases W₁ with ⟨W₁⟩; rcases W₂ with ⟨W₂⟩
    ext z; exact presheafCompProf.inductionOn.{max u₂ w₁ w₂ w} z fun A ⟨iA⟩ kAW ↦
      unit_nat k.unop A iA kAW

/-- Construct a multiplicative kernel between promonoidal categories at a common universe level
directly from unlifted tensor and unit coend isomorphisms `K ∘ P ≅ Q ∘ (K × K)` and
`K ∘ I ≅ J`. -/
def ofSameUniv
    {C : Type u} [Category.{v₁} C] [PromonoidalCategory.{w} C]
    {D : Type u} [Category.{v₂} D] [PromonoidalCategory.{w} D]
    (K : Profunctor.{max u w} C D)
    (tensorIso :
      kernelTensorLeftProf.{w, v₁, v₂, u, u} (PromonoidalCategory.tensor (C := C)) K ≅
      kernelTensorRightProf.{w, v₁, v₂, u, u} K (PromonoidalCategory.tensor (C := D)))
    (unitIso :
      presheafCompProf.{max u w, v₁, v₂, u, u} (PromonoidalCategory.unit (C := C)) K ≅
      PromonoidalCategory.unit (C := D)) :
    MultiplicativeKernel.{w, w, w, v₁, v₂, u, u} K :=
  let uFC (F : Cᵒᵖ ⥤ Type max u w) : F.comp uliftFunctor.{max u w} ≅ F :=
    NatIso.ofComponents (fun _ ↦ { hom := ↾ULift.down, inv := ↾ULift.up }) fun _ ↦ rfl
  let uFD (F : Dᵒᵖ ⥤ Type max u w) : F.comp uliftFunctor.{max u w} ≅ F :=
    NatIso.ofComponents (fun _ ↦ { hom := ↾ULift.down, inv := ↾ULift.up }) fun _ ↦ rfl
  let uProfC (P : Profunctor.{max u w} (C × C) C) : Profunctor.ulift.{max u w} P ≅ P :=
    NatIso.ofComponents (fun X ↦ uFC (P.obj X)) fun _ ↦ rfl
  let uProfD (Q : Profunctor.{max u w} (D × D) D) : Profunctor.ulift.{max u w} Q ≅ Q :=
    NatIso.ofComponents (fun X ↦ uFD (Q.obj X)) fun _ ↦ rfl
  { tensorIso :=
      kernelTensorLeftProf.mapNatIso.{w} (uProfC _) (Iso.refl K) ≪≫
        tensorIso ≪≫ kernelTensorRightProf.mapNatIso.{w} (Iso.refl K) (uProfD _).symm
    unitIso := presheafCompProf.mapNatIso.{max u w} (uFC _) (Iso.refl K) ≪≫ unitIso ≪≫
      (uFD _).symm }

/-- Transport a `MultiplicativeKernel` structure along a profunctor isomorphism `K ≅ K'`. -/
def ofIso
    {C : Type u₁} [Category.{v₁} C] [PromonoidalCategory.{w₁} C]
    {D : Type u₂} [Category.{v₂} D] [PromonoidalCategory.{w₂} D]
    {K K' : Profunctor.{max u₁ u₂ w₁ w₂ w} C D}
    (M : MultiplicativeKernel.{w, w₁, w₂, v₁, v₂, u₁, u₂} K) (e : K ≅ K') :
    MultiplicativeKernel.{w, w₁, w₂, v₁, v₂, u₁, u₂} K' where
  tensorIso :=
    kernelTensorLeftProf.mapNatIso.{max w₁ w₂ w} (Iso.refl _) e.symm ≪≫
      M.tensorIso ≪≫ kernelTensorRightProf.mapNatIso.{max w₁ w₂ w} e (Iso.refl _)
  unitIso := presheafCompProf.mapNatIso.{max u₂ w₁ w₂ w} (Iso.refl _) e.symm ≪≫ M.unitIso

/-- The Yoneda identity profunctor `uliftYoneda.{max u w}` is a canonical multiplicative kernel
on any promonoidal category `C : Type u` with `[Category.{v} C]` and `[PromonoidalCategory.{w} C]`.
-/
def id (C : Type u) [Category.{v} C] [PromonoidalCategory.{w} C] :
    MultiplicativeKernel.{v, w, w, v, v, u, u} (C := C) (D := C)
      (uliftYoneda.{max u w} (C := C)) where
  tensorIso := kernelTensorLeftProf.yonedaIso _ ≪≫ (kernelTensorRightProf.yonedaIso _).symm
  unitIso := presheafCompProf.yonedaIso _

/-- Variant of `MultiplicativeKernel.id` for categories with `[Category.{u} C]`. -/
def idSmall (C : Type u) [Category.{u} C] [PromonoidalCategory.{w} C] :
    MultiplicativeKernel.{u, w, w, u, u, u, u} (C := C) (D := C)
      (uliftYoneda.{max u w} (C := C)) :=
  id C
end MultiplicativeKernel
end MultiplicativeKernelSection
end CategoryTheory
