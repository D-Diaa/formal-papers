module

public import PaperLib.CategoryTheory.Monoidal.FreeSymmetric
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Pointwise Monoidal and Symmetric Monoidal Structures on Lax Monoidal and Lax Braided Functors

Following Hyland and Power (2002), when `C` is a monoidal category and `D` is a braided (resp.
symmetric) monoidal category, the category `LaxMonoidalFunctor C D` of lax monoidal functors and
monoidal natural transformations carries a canonical pointwise monoidal (resp. symmetric monoidal)
structure. When both `C` and `D` are symmetric monoidal categories, this pointwise structure
restricts along the fully faithful inclusion `LaxBraidedFunctor.forget` to make
`LaxBraidedFunctor C D` a symmetric monoidal category whose forgetful functor to
`LaxMonoidalFunctor C D` is braided and strict monoidal.

## Main declarations

* `CategoryTheory.SymmetricCategory.tensorμ_braid_swap_gen`,
  `CategoryTheory.SymmetricCategory.tensorμ_braid_natural`: braidedness identities for `tensorμ`
  when `D` is symmetric monoidal.
* `CategoryTheory.LaxMonoidalFunctor.forgetToFunctor`,
  `CategoryTheory.LaxMonoidalFunctor.tensorUnitObj`,
  `CategoryTheory.LaxMonoidalFunctor.tensorObj`,
  `CategoryTheory.LaxMonoidalFunctor.tensorHom`,
  `CategoryTheory.LaxMonoidalFunctor.instMonoidalCategory`,
  `CategoryTheory.LaxMonoidalFunctor.instBraidedCategory`,
  `CategoryTheory.LaxMonoidalFunctor.instSymmetricCategory`: scoped pointwise monoidal and
  symmetric monoidal structures on `LaxMonoidalFunctor C D`.
* `CategoryTheory.LaxBraidedFunctor.tensorUnitObj`,
  `CategoryTheory.LaxBraidedFunctor.tensorObj`,
  `CategoryTheory.LaxBraidedFunctor.tensorHom`,
  `CategoryTheory.LaxBraidedFunctor.instMonoidalCategory`,
  `CategoryTheory.LaxBraidedFunctor.instBraidedCategory`,
  `CategoryTheory.LaxBraidedFunctor.instSymmetricCategory`,
  `CategoryTheory.LaxBraidedFunctor.instMonoidalForget`,
  `CategoryTheory.LaxBraidedFunctor.instStrictMonoidalForget`,
  `CategoryTheory.LaxBraidedFunctor.instBraidedForget`: scoped pointwise symmetric monoidal
  structure on `LaxBraidedFunctor C D` and braided strict monoidality of `LaxBraidedFunctor.forget`.
* `CategoryTheory.LaxBraidedFunctor.constPUnit`,
  `CategoryTheory.LaxBraidedFunctor.constBoolOr`,
  `CategoryTheory.LaxBraidedFunctor.nontrivial_tensorObj_constBoolOr`: concrete non-degenerate
  witnesses in `LaxBraidedFunctor TauCeti.FiniteBijection (Type 0)`.

## References

* J. M. E. Hyland and A. J. Power, *Pseudo-commutative monads and pseudo-closed 2-categories*,
  J. Pure Appl. Algebra 175 (2002), 141–185.
-/

@[expose] public section

namespace CategoryTheory

open Category MonoidalCategory BraidedCategory Functor.LaxMonoidal

universe v₁ v₂ u₁ u₂

/-! ### 1. Braiding Identities for `tensorμ` in Symmetric Monoidal Categories -/

section SymmetricTensor

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D] [SymmetricCategory.{v₂} D]

/-- Four-object symmetry identity relating `tensorμ` and the outer braiding
`β_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)` in a symmetric monoidal category. -/
@[reassoc]
theorem SymmetricCategory.tensorμ_braid_swap_gen (X₁ X₂ Y₁ Y₂ : D) :
    tensorμ X₁ Y₁ X₂ Y₂ ≫ (β_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)).hom =
      ((β_ X₁ Y₁).hom ⊗ₘ (β_ X₂ Y₂).hom) ≫ tensorμ Y₁ X₁ Y₂ X₂ := by
  simp [tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding X₂ Y₁,
    MonoidalCategory.tensorHom_def]

private lemma tensorδ_eq_tensorμ_swap (X₁ X₂ Y₁ Y₂ : D) :
    tensorδ X₁ X₂ Y₁ Y₂ = tensorμ X₁ Y₁ X₂ Y₂ := by
  rw [tensorδ, tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding X₂ Y₁]

/-- In a symmetric monoidal category `D`, `tensorμ` intertwines `(β_ X₁ Y₁).hom ⊗ₘ (β_ X₂ Y₂).hom`
with `(β_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)).hom`. -/
@[reassoc]
theorem SymmetricCategory.tensorμ_braid_natural (X₁ X₂ Y₁ Y₂ : D) :
    tensorμ X₁ X₂ Y₁ Y₂ ≫ ((β_ X₁ Y₁).hom ⊗ₘ (β_ X₂ Y₂).hom) =
      (β_ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)).hom ≫ tensorμ Y₁ Y₂ X₁ X₂ := by
  have h := congrArg (fun k ↦ tensorμ X₁ X₂ Y₁ Y₂ ≫ k ≫ tensorμ Y₁ Y₂ X₁ X₂)
    (SymmetricCategory.tensorμ_braid_swap_gen X₁ X₂ Y₁ Y₂)
  rw [← tensorδ_eq_tensorμ_swap X₁ X₂ Y₁ Y₂, ← tensorδ_eq_tensorμ_swap Y₁ Y₂ X₁ X₂] at h
  simp only [Category.assoc, tensorμ_tensorδ_assoc, tensorδ_tensorμ, Category.comp_id] at h
  exact h.symm

end SymmetricTensor

/-! ### 2. Pointwise Monoidal and Symmetric Structure on `LaxMonoidalFunctor C D` -/

namespace LaxMonoidalFunctor

section Unit

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]

variable (C D) in
/-- Faithful forgetful functor from `LaxMonoidalFunctor C D` to `C ⥤ D`. -/
def forgetToFunctor : LaxMonoidalFunctor C D ⥤ (C ⥤ D) where
  obj F := F.toFunctor
  map α := α.hom

@[simp]
theorem forgetToFunctor_obj (F : LaxMonoidalFunctor C D) :
    (forgetToFunctor C D).obj F = F.toFunctor := rfl

@[simp]
theorem forgetToFunctor_map {F G : LaxMonoidalFunctor C D} (α : F ⟶ G) :
    (forgetToFunctor C D).map α = α.hom := rfl

instance : (forgetToFunctor C D).Faithful where
  map_injective h := hom_ext h

/-- Canonical `LaxMonoidal` structure on the constant functor at `𝟙_ D`. -/
@[instance_reducible]
def constUnitLaxMonoidal : ((Functor.const C).obj (𝟙_ D)).LaxMonoidal where
  ε := 𝟙 (𝟙_ D)
  μ _ _ := (λ_ (𝟙_ D)).hom
  μ_natural_left _ _ := by simp
  μ_natural_right _ _ := by simp
  associativity _ _ _ := by dsimp; monoidal
  left_unitality _ := by dsimp; simp
  right_unitality _ := by dsimp; simp [unitors_equal]

variable (C D) in
/-- The pointwise monoidal unit in `LaxMonoidalFunctor C D`, given by the constant functor at
`𝟙_ D`. -/
def tensorUnitObj : LaxMonoidalFunctor C D :=
  @LaxMonoidalFunctor.of C _ _ D _ _ ((Functor.const C).obj (𝟙_ D)) constUnitLaxMonoidal

@[simp]
theorem tensorUnitObj_toFunctor :
    (tensorUnitObj C D).toFunctor = 𝟙_ (C ⥤ D) := rfl

theorem tensorUnitObj_ε :
    ε (tensorUnitObj C D).toFunctor = 𝟙 (𝟙_ D) := rfl

theorem tensorUnitObj_μ (X Y : C) :
    μ (tensorUnitObj C D).toFunctor X Y = (λ_ (𝟙_ D)).hom := rfl

end Unit

section Monoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D] [BraidedCategory.{v₂} D]

/-- Hyland–Power pointwise `LaxMonoidal` structure on `F.toFunctor ⊗ G.toFunctor`. -/
@[instance_reducible]
def pointwiseLaxMonoidal (F G : LaxMonoidalFunctor C D) :
    (F.toFunctor ⊗ G.toFunctor).LaxMonoidal :=
  (inferInstance : (F.toFunctor.prod' G.toFunctor ⋙ tensor D).LaxMonoidal).copy
    ((λ_ (𝟙_ D)).inv ≫ (ε F.toFunctor ⊗ₘ ε G.toFunctor))
    (fun X Y ↦ tensorμ (F.obj X) (G.obj X) (F.obj Y) (G.obj Y) ≫
      (μ F.toFunctor X Y ⊗ₘ μ G.toFunctor X Y))
    (by simp) (by funext X Y; simp)

/-- The Hyland–Power pointwise tensor product of two lax monoidal functors `F, G : C ⥤ D`. -/
def tensorObj (F G : LaxMonoidalFunctor C D) : LaxMonoidalFunctor C D :=
  @LaxMonoidalFunctor.of C _ _ D _ _ (F.toFunctor ⊗ G.toFunctor) (pointwiseLaxMonoidal F G)

@[simp]
theorem tensorObj_toFunctor (F G : LaxMonoidalFunctor C D) :
    (tensorObj F G).toFunctor = F.toFunctor ⊗ G.toFunctor := rfl

theorem tensorObj_obj (F G : LaxMonoidalFunctor C D) (X : C) :
    (tensorObj F G).obj X = F.obj X ⊗ G.obj X := rfl

theorem tensorObj_map (F G : LaxMonoidalFunctor C D) {X Y : C} (f : X ⟶ Y) :
    (tensorObj F G).map f = F.map f ⊗ₘ G.map f := rfl

theorem tensorObj_ε (F G : LaxMonoidalFunctor C D) :
    ε (tensorObj F G).toFunctor = (λ_ (𝟙_ D)).inv ≫ (ε F.toFunctor ⊗ₘ ε G.toFunctor) := rfl

theorem tensorObj_μ (F G : LaxMonoidalFunctor C D) (X Y : C) :
    μ (tensorObj F G).toFunctor X Y =
      tensorμ (F.obj X) (G.obj X) (F.obj Y) (G.obj Y) ≫
        (μ F.toFunctor X Y ⊗ₘ μ G.toFunctor X Y) := rfl

/-- Pointwise tensor product of monoidal natural transformations is monoidal. -/
lemma isMonoidal_tensorHom {F F' G G' : LaxMonoidalFunctor C D}
    (α : F ⟶ F') (β : G ⟶ G') :
    @NatTrans.IsMonoidal C _ _ D _ _ (tensorObj F G).toFunctor (tensorObj F' G').toFunctor
      (α.hom ⊗ₘ β.hom) (tensorObj F G).laxMonoidal (tensorObj F' G').laxMonoidal where
  unit := by
    change ((λ_ (𝟙_ D)).inv ≫ (ε F.toFunctor ⊗ₘ ε G.toFunctor)) ≫
      (α.hom.app (𝟙_ C) ⊗ₘ β.hom.app (𝟙_ C)) =
      (λ_ (𝟙_ D)).inv ≫ (ε F'.toFunctor ⊗ₘ ε G'.toFunctor)
    rw [Category.assoc, tensorHom_comp_tensorHom, NatTrans.IsMonoidal.unit,
      NatTrans.IsMonoidal.unit]
  tensor X Y := by
    change (tensorμ (F.obj X) (G.obj X) (F.obj Y) (G.obj Y) ≫
        (μ F.toFunctor X Y ⊗ₘ μ G.toFunctor X Y)) ≫
        (α.hom.app (X ⊗ Y) ⊗ₘ β.hom.app (X ⊗ Y)) =
      ((α.hom.app X ⊗ₘ β.hom.app X) ⊗ₘ (α.hom.app Y ⊗ₘ β.hom.app Y)) ≫
        tensorμ (F'.obj X) (G'.obj X) (F'.obj Y) (G'.obj Y) ≫
        (μ F'.toFunctor X Y ⊗ₘ μ G'.toFunctor X Y)
    rw [Category.assoc, tensorHom_comp_tensorHom, NatTrans.IsMonoidal.tensor,
      NatTrans.IsMonoidal.tensor, ← tensorHom_comp_tensorHom, ← tensorμ_natural_assoc]

/-- Pointwise left whiskering of a monoidal natural transformation is monoidal. -/
lemma isMonoidal_whiskerLeft (F : LaxMonoidalFunctor C D) {G G' : LaxMonoidalFunctor C D}
    (β : G ⟶ G') :
    @NatTrans.IsMonoidal C _ _ D _ _ (tensorObj F G).toFunctor (tensorObj F G').toFunctor
      (F.toFunctor ◁ β.hom) (tensorObj F G).laxMonoidal (tensorObj F G').laxMonoidal := by
  have h : (F.toFunctor ◁ β.hom) = Hom.hom (𝟙 F) ⊗ₘ β.hom := (id_tensorHom F.toFunctor β.hom).symm
  exact h ▸ isMonoidal_tensorHom (𝟙 F) β

/-- Pointwise right whiskering of a monoidal natural transformation is monoidal. -/
lemma isMonoidal_whiskerRight {F F' : LaxMonoidalFunctor C D} (α : F ⟶ F')
    (G : LaxMonoidalFunctor C D) :
    @NatTrans.IsMonoidal C _ _ D _ _ (tensorObj F G).toFunctor (tensorObj F' G).toFunctor
      (α.hom ▷ G.toFunctor) (tensorObj F G).laxMonoidal (tensorObj F' G).laxMonoidal := by
  have h : (α.hom ▷ G.toFunctor) = α.hom ⊗ₘ Hom.hom (𝟙 G) := (tensorHom_id α.hom G.toFunctor).symm
  exact h ▸ isMonoidal_tensorHom α (𝟙 G)

/-- Pointwise tensor product of morphisms in `LaxMonoidalFunctor C D`. -/
def tensorHom {F F' G G' : LaxMonoidalFunctor C D} (α : F ⟶ F') (β : G ⟶ G') :
    tensorObj F G ⟶ tensorObj F' G' :=
  let _ := isMonoidal_tensorHom α β
  LaxMonoidalFunctor.homMk (α.hom ⊗ₘ β.hom)

@[simp]
theorem tensorHom_hom {F F' G G' : LaxMonoidalFunctor C D} (α : F ⟶ F') (β : G ⟶ G') :
    (tensorHom α β).hom = α.hom ⊗ₘ β.hom := rfl

/-- The pointwise left unitor is a monoidal natural transformation. -/
lemma isMonoidal_leftUnitor_hom (F : LaxMonoidalFunctor C D) :
    @NatTrans.IsMonoidal C _ _ D _ _ (tensorObj (tensorUnitObj C D) F).toFunctor F.toFunctor
      (λ_ F.toFunctor).hom (tensorObj (tensorUnitObj C D) F).laxMonoidal F.laxMonoidal where
  unit := by
    change ((λ_ (𝟙_ D)).inv ≫ (𝟙 (𝟙_ D) ⊗ₘ ε F.toFunctor)) ≫ (λ_ (F.obj (𝟙_ C))).hom =
      ε F.toFunctor
    rw [Category.assoc, id_tensorHom (𝟙_ D) (ε F.toFunctor), leftUnitor_naturality,
      Iso.inv_hom_id_assoc]
  tensor X Y := by
    change (tensorμ (𝟙_ D) (F.obj X) (𝟙_ D) (F.obj Y) ≫
        ((λ_ (𝟙_ D)).hom ⊗ₘ μ F.toFunctor X Y)) ≫ (λ_ (F.obj (X ⊗ Y))).hom =
      ((λ_ (F.obj X)).hom ⊗ₘ (λ_ (F.obj Y)).hom) ≫ μ F.toFunctor X Y
    rw [MonoidalCategory.tensorHom_def ((λ_ (𝟙_ D)).hom) (μ F.toFunctor X Y),
      Category.assoc, Category.assoc, leftUnitor_naturality, ← leftUnitor_monoidal_assoc]

/-- The pointwise right unitor is a monoidal natural transformation. -/
lemma isMonoidal_rightUnitor_hom (F : LaxMonoidalFunctor C D) :
    @NatTrans.IsMonoidal C _ _ D _ _ (tensorObj F (tensorUnitObj C D)).toFunctor F.toFunctor
      (ρ_ F.toFunctor).hom (tensorObj F (tensorUnitObj C D)).laxMonoidal F.laxMonoidal where
  unit := by
    change ((λ_ (𝟙_ D)).inv ≫ (ε F.toFunctor ⊗ₘ 𝟙 (𝟙_ D))) ≫ (ρ_ (F.obj (𝟙_ C))).hom =
      ε F.toFunctor
    rw [Category.assoc, tensorHom_id (ε F.toFunctor) (𝟙_ D), rightUnitor_naturality,
      ← unitors_equal, Iso.inv_hom_id_assoc]
  tensor X Y := by
    change (tensorμ (F.obj X) (𝟙_ D) (F.obj Y) (𝟙_ D) ≫
        (μ F.toFunctor X Y ⊗ₘ (λ_ (𝟙_ D)).hom)) ≫ (ρ_ (F.obj (X ⊗ Y))).hom =
      ((ρ_ (F.obj X)).hom ⊗ₘ (ρ_ (F.obj Y)).hom) ≫ μ F.toFunctor X Y
    rw [tensorHom_def' (μ F.toFunctor X Y) ((λ_ (𝟙_ D)).hom),
      Category.assoc, Category.assoc, rightUnitor_naturality, ← rightUnitor_monoidal_assoc]

/-- The pointwise associator is a monoidal natural transformation. -/
lemma isMonoidal_associator_hom (F G H : LaxMonoidalFunctor C D) :
    @NatTrans.IsMonoidal C _ _ D _ _
      (tensorObj (tensorObj F G) H).toFunctor (tensorObj F (tensorObj G H)).toFunctor
      (α_ F.toFunctor G.toFunctor H.toFunctor).hom
      (tensorObj (tensorObj F G) H).laxMonoidal (tensorObj F (tensorObj G H)).laxMonoidal where
  unit := by
    change ((λ_ (𝟙_ D)).inv ≫ (((λ_ (𝟙_ D)).inv ≫ (ε F.toFunctor ⊗ₘ ε G.toFunctor)) ⊗ₘ
        ε H.toFunctor)) ≫ (α_ (F.obj (𝟙_ C)) (G.obj (𝟙_ C)) (H.obj (𝟙_ C))).hom =
      (λ_ (𝟙_ D)).inv ≫ (ε F.toFunctor ⊗ₘ ((λ_ (𝟙_ D)).inv ≫ (ε G.toFunctor ⊗ₘ ε H.toFunctor)))
    have hunit : (λ_ (𝟙_ D)).inv ≫ ((λ_ (𝟙_ D)).inv ▷ 𝟙_ D) ≫ (α_ (𝟙_ D) (𝟙_ D) (𝟙_ D)).hom =
        (λ_ (𝟙_ D)).inv ≫ (𝟙_ D ◁ (λ_ (𝟙_ D)).inv) := by monoidal
    nth_rw 1 [← Category.id_comp (ε H.toFunctor)]
    rw [Category.assoc, ← tensorHom_comp_tensorHom_assoc, associator_naturality]
    slice_lhs 1 3 =>
      rw [tensorHom_id ((λ_ (𝟙_ D)).inv) (𝟙_ D), hunit]
    rw [← id_tensorHom (𝟙_ D) ((λ_ (𝟙_ D)).inv), Category.assoc, tensorHom_comp_tensorHom,
      Category.id_comp]
  tensor X Y := by
    change (tensorμ (F.obj X ⊗ G.obj X) (H.obj X) (F.obj Y ⊗ G.obj Y) (H.obj Y) ≫
        ((tensorμ (F.obj X) (G.obj X) (F.obj Y) (G.obj Y) ≫
          (μ F.toFunctor X Y ⊗ₘ μ G.toFunctor X Y)) ⊗ₘ μ H.toFunctor X Y)) ≫
        (α_ (F.obj (X ⊗ Y)) (G.obj (X ⊗ Y)) (H.obj (X ⊗ Y))).hom =
      ((α_ (F.obj X) (G.obj X) (H.obj X)).hom ⊗ₘ (α_ (F.obj Y) (G.obj Y) (H.obj Y)).hom) ≫
        tensorμ (F.obj X) (G.obj X ⊗ H.obj X) (F.obj Y) (G.obj Y ⊗ H.obj Y) ≫
        (μ F.toFunctor X Y ⊗ₘ (tensorμ (G.obj X) (H.obj X) (G.obj Y) (H.obj Y) ≫
          (μ G.toFunctor X Y ⊗ₘ μ H.toFunctor X Y)))
    nth_rw 1 [← Category.id_comp (μ H.toFunctor X Y)]
    rw [← tensorHom_comp_tensorHom, tensorHom_id (tensorμ _ _ _ _) _,
      Category.assoc, Category.assoc, associator_naturality, associator_monoidal_assoc,
      ← id_tensorHom _ (tensorμ _ _ _ _), tensorHom_comp_tensorHom, Category.id_comp]

/-- Scoped `MonoidalCategoryStruct` on `LaxMonoidalFunctor C D`. -/
scoped instance instMonoidalCategoryStruct : MonoidalCategoryStruct (LaxMonoidalFunctor C D) where
  tensorObj := tensorObj
  tensorHom := tensorHom
  whiskerLeft F _ _ β :=
    let _ := isMonoidal_whiskerLeft F β
    LaxMonoidalFunctor.homMk (F.toFunctor ◁ β.hom)
  whiskerRight α G :=
    let _ := isMonoidal_whiskerRight α G
    LaxMonoidalFunctor.homMk (α.hom ▷ G.toFunctor)
  tensorUnit := tensorUnitObj C D
  associator F G H :=
    let _ := isMonoidal_associator_hom F G H
    LaxMonoidalFunctor.isoMk (α_ F.toFunctor G.toFunctor H.toFunctor)
  leftUnitor F :=
    let _ := isMonoidal_leftUnitor_hom F
    LaxMonoidalFunctor.isoMk (λ_ F.toFunctor)
  rightUnitor F :=
    let _ := isMonoidal_rightUnitor_hom F
    LaxMonoidalFunctor.isoMk (ρ_ F.toFunctor)

open scoped CategoryTheory.LaxMonoidalFunctor

@[simp]
theorem tensorUnit_toFunctor :
    (𝟙_ (LaxMonoidalFunctor C D)).toFunctor = 𝟙_ (C ⥤ D) := rfl

@[simp]
theorem tensorObj_def_toFunctor (F G : LaxMonoidalFunctor C D) :
    (F ⊗ G).toFunctor = F.toFunctor ⊗ G.toFunctor := rfl

@[simp]
theorem tensorObj_def_obj (F G : LaxMonoidalFunctor C D) (X : C) :
    (F ⊗ G).obj X = F.obj X ⊗ G.obj X := rfl

@[simp]
theorem tensorHom_def_hom {F F' G G' : LaxMonoidalFunctor C D} (α : F ⟶ F') (β : G ⟶ G') :
    (α ⊗ₘ β).hom = α.hom ⊗ₘ β.hom := rfl

@[simp]
theorem whiskerLeft_hom (F : LaxMonoidalFunctor C D) {G G' : LaxMonoidalFunctor C D}
    (β : G ⟶ G') : (F ◁ β).hom = F.toFunctor ◁ β.hom := rfl

@[simp]
theorem whiskerRight_hom {F F' : LaxMonoidalFunctor C D} (α : F ⟶ F')
    (G : LaxMonoidalFunctor C D) : (α ▷ G).hom = α.hom ▷ G.toFunctor := rfl

@[simp]
theorem associator_hom_hom (F G H : LaxMonoidalFunctor C D) :
    (α_ F G H).hom.hom = (α_ F.toFunctor G.toFunctor H.toFunctor).hom := rfl

@[simp]
theorem leftUnitor_hom_hom (F : LaxMonoidalFunctor C D) :
    (λ_ F).hom.hom = (λ_ F.toFunctor).hom := rfl

@[simp]
theorem rightUnitor_hom_hom (F : LaxMonoidalFunctor C D) :
    (ρ_ F).hom.hom = (ρ_ F.toFunctor).hom := rfl

/-- Scoped `MonoidalCategory` on `LaxMonoidalFunctor C D`, induced along `forgetToFunctor`. -/
scoped instance instMonoidalCategory : MonoidalCategory (LaxMonoidalFunctor C D) :=
  Monoidal.induced (forgetToFunctor C D)
    { μIso := fun _ _ ↦ Iso.refl _
      εIso := Iso.refl _ }

/-- `forgetToFunctor C D` is strong monoidal. -/
scoped instance instMonoidalForgetToFunctor : (forgetToFunctor C D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _ }

@[simp]
theorem forgetToFunctor_ε : ε (forgetToFunctor C D) = 𝟙 (𝟙_ (C ⥤ D)) := rfl

@[simp]
theorem forgetToFunctor_η : Functor.OplaxMonoidal.η (forgetToFunctor C D) = 𝟙 (𝟙_ (C ⥤ D)) := rfl

@[simp]
theorem forgetToFunctor_μ (F G : LaxMonoidalFunctor C D) :
    μ (forgetToFunctor C D) F G = 𝟙 (F.toFunctor ⊗ G.toFunctor) := rfl

@[simp]
theorem forgetToFunctor_δ (F G : LaxMonoidalFunctor C D) :
    Functor.OplaxMonoidal.δ (forgetToFunctor C D) F G = 𝟙 (F.toFunctor ⊗ G.toFunctor) := rfl

end Monoidal

section Symmetric

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D] [SymmetricCategory.{v₂} D]

open scoped CategoryTheory.LaxMonoidalFunctor

/-- The pointwise braiding is a monoidal natural transformation when `D` is symmetric. -/
lemma isMonoidal_braiding_hom (F G : LaxMonoidalFunctor C D) :
    @NatTrans.IsMonoidal C _ _ D _ _
      (tensorObj F G).toFunctor (tensorObj G F).toFunctor
      (β_ F.toFunctor G.toFunctor).hom
      (tensorObj F G).laxMonoidal (tensorObj G F).laxMonoidal where
  unit := by
    change ((λ_ (𝟙_ D)).inv ≫ (ε F.toFunctor ⊗ₘ ε G.toFunctor)) ≫
      (β_ (F.obj (𝟙_ C)) (G.obj (𝟙_ C))).hom =
      (λ_ (𝟙_ D)).inv ≫ (ε G.toFunctor ⊗ₘ ε F.toFunctor)
    rw [Category.assoc, braiding_naturality, ← Category.assoc,
      ← cancel_epi (λ_ (𝟙_ D)).hom, Iso.hom_inv_id_assoc]
    have hb : (β_ (𝟙_ D) (𝟙_ D)).hom = 𝟙 (𝟙_ D ⊗ 𝟙_ D) := by
      rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
    rw [hb]; simp
  tensor X Y := by
    change (tensorμ (F.obj X) (G.obj X) (F.obj Y) (G.obj Y) ≫
        (μ F.toFunctor X Y ⊗ₘ μ G.toFunctor X Y)) ≫
        (β_ (F.obj (X ⊗ Y)) (G.obj (X ⊗ Y))).hom =
      ((β_ (F.obj X) (G.obj X)).hom ⊗ₘ (β_ (F.obj Y) (G.obj Y)).hom) ≫
        tensorμ (G.obj X) (F.obj X) (G.obj Y) (F.obj Y) ≫
        (μ G.toFunctor X Y ⊗ₘ μ F.toFunctor X Y)
    rw [Category.assoc, braiding_naturality,
      SymmetricCategory.tensorμ_braid_swap_gen_assoc (F.obj X) (F.obj Y) (G.obj X) (G.obj Y)]

/-- Scoped `BraidedCategory` on `LaxMonoidalFunctor C D` when `D` is symmetric monoidal. -/
scoped instance instBraidedCategory : BraidedCategory (LaxMonoidalFunctor C D) :=
  .ofFaithful (forgetToFunctor C D)
    (fun F G ↦
      let _ := isMonoidal_braiding_hom F G
      LaxMonoidalFunctor.isoMk (β_ F.toFunctor G.toFunctor))
    (fun _ _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm)

@[simp]
theorem braiding_hom_hom (F G : LaxMonoidalFunctor C D) :
    (β_ F G).hom.hom = (β_ F.toFunctor G.toFunctor).hom := rfl

@[simp]
theorem braiding_inv_hom (F G : LaxMonoidalFunctor C D) :
    (β_ F G).inv.hom = (β_ F.toFunctor G.toFunctor).inv := rfl

/-- `forgetToFunctor C D` is braided when `D` is symmetric monoidal. -/
scoped instance instBraidedForgetToFunctor : (forgetToFunctor C D).Braided where
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

/-- Scoped `SymmetricCategory` on `LaxMonoidalFunctor C D` when `D` is symmetric monoidal. -/
scoped instance instSymmetricCategory : SymmetricCategory (LaxMonoidalFunctor C D) :=
  .ofFaithful (forgetToFunctor C D)

end Symmetric

end LaxMonoidalFunctor

/-! ### 3. Pointwise Symmetric Monoidal Structure on `LaxBraidedFunctor C D` -/

namespace LaxBraidedFunctor

section Symmetric

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [SymmetricCategory.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D] [SymmetricCategory.{v₂} D]

open scoped CategoryTheory.LaxMonoidalFunctor CategoryTheory.LaxBraidedFunctor

/-- Canonical `LaxBraided` structure on the constant functor at `𝟙_ D`. -/
@[instance_reducible]
def constUnitLaxBraided : ((Functor.const C).obj (𝟙_ D)).LaxBraided where
  __ := (LaxMonoidalFunctor.tensorUnitObj C D).laxMonoidal
  braided _ _ := by
    change (λ_ (𝟙_ D)).hom ≫ 𝟙 (𝟙_ D) = (β_ (𝟙_ D) (𝟙_ D)).hom ≫ (λ_ (𝟙_ D)).hom
    rw [Category.comp_id, braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, Category.id_comp]

variable (C D) in
/-- The pointwise monoidal unit in `LaxBraidedFunctor C D`, given by the constant functor at
`𝟙_ D`. -/
def tensorUnitObj : LaxBraidedFunctor C D :=
  @LaxBraidedFunctor.of C _ _ _ D _ _ _ ((Functor.const C).obj (𝟙_ D)) constUnitLaxBraided

@[simp]
theorem tensorUnitObj_toLaxMonoidalFunctor :
    (tensorUnitObj C D).toLaxMonoidalFunctor = LaxMonoidalFunctor.tensorUnitObj C D := rfl

theorem tensorUnitObj_toFunctor :
    (tensorUnitObj C D).toFunctor = 𝟙_ (C ⥤ D) := rfl

/-- Hyland–Power pointwise `LaxBraided` structure on `F.toFunctor ⊗ G.toFunctor`. -/
@[instance_reducible]
def pointwiseLaxBraided (F G : LaxBraidedFunctor C D) :
    (F.toFunctor ⊗ G.toFunctor).LaxBraided where
  __ := (LaxMonoidalFunctor.tensorObj F.toLaxMonoidalFunctor G.toLaxMonoidalFunctor).laxMonoidal
  braided X Y := by
    change (tensorμ (F.obj X) (G.obj X) (F.obj Y) (G.obj Y) ≫
        (μ F.toFunctor X Y ⊗ₘ μ G.toFunctor X Y)) ≫
        (F.map (β_ X Y).hom ⊗ₘ G.map (β_ X Y).hom) =
      (β_ (F.obj X ⊗ G.obj X) (F.obj Y ⊗ G.obj Y)).hom ≫
        tensorμ (F.obj Y) (G.obj Y) (F.obj X) (G.obj X) ≫
        (μ F.toFunctor Y X ⊗ₘ μ G.toFunctor Y X)
    rw [Category.assoc, tensorHom_comp_tensorHom, Functor.LaxBraided.braided,
      Functor.LaxBraided.braided, ← tensorHom_comp_tensorHom,
      SymmetricCategory.tensorμ_braid_natural_assoc]

/-- The Hyland–Power pointwise tensor product of two lax braided functors `F, G : C ⥤ D`. -/
def tensorObj (F G : LaxBraidedFunctor C D) : LaxBraidedFunctor C D :=
  @LaxBraidedFunctor.of C _ _ _ D _ _ _ (F.toFunctor ⊗ G.toFunctor) (pointwiseLaxBraided F G)

@[simp]
theorem tensorObj_toLaxMonoidalFunctor (F G : LaxBraidedFunctor C D) :
    (tensorObj F G).toLaxMonoidalFunctor =
      LaxMonoidalFunctor.tensorObj F.toLaxMonoidalFunctor G.toLaxMonoidalFunctor := rfl

theorem tensorObj_toFunctor (F G : LaxBraidedFunctor C D) :
    (tensorObj F G).toFunctor = F.toFunctor ⊗ G.toFunctor := rfl

theorem tensorObj_obj (F G : LaxBraidedFunctor C D) (X : C) :
    (tensorObj F G).obj X = F.obj X ⊗ G.obj X := rfl

theorem tensorObj_map (F G : LaxBraidedFunctor C D) {X Y : C} (f : X ⟶ Y) :
    (tensorObj F G).map f = F.map f ⊗ₘ G.map f := rfl

/-- Pointwise tensor product of morphisms in `LaxBraidedFunctor C D`. -/
def tensorHom {F F' G G' : LaxBraidedFunctor C D} (α : F ⟶ F') (β : G ⟶ G') :
    tensorObj F G ⟶ tensorObj F' G' :=
  InducedCategory.homMk (α.hom ⊗ₘ β.hom)

@[simp]
theorem tensorHom_hom {F F' G G' : LaxBraidedFunctor C D} (α : F ⟶ F') (β : G ⟶ G') :
    (tensorHom α β).hom = α.hom ⊗ₘ β.hom := rfl

/-- Lift an isomorphism in `LaxMonoidalFunctor C D` along the fully faithful forgetful functor
from `LaxBraidedFunctor C D`. -/
def liftIso {F G : LaxBraidedFunctor C D}
    (e : F.toLaxMonoidalFunctor ≅ G.toLaxMonoidalFunctor) : F ≅ G where
  hom := InducedCategory.homMk e.hom
  inv := InducedCategory.homMk e.inv
  hom_inv_id := InducedCategory.hom_ext e.hom_inv_id
  inv_hom_id := InducedCategory.hom_ext e.inv_hom_id

/-- Scoped `MonoidalCategoryStruct` on `LaxBraidedFunctor C D`. -/
scoped instance instMonoidalCategoryStruct : MonoidalCategoryStruct (LaxBraidedFunctor C D) where
  tensorObj F G := tensorObj F G
  tensorHom α β := InducedCategory.homMk (α.hom ⊗ₘ β.hom)
  whiskerLeft F _ _ β := InducedCategory.homMk (F.toLaxMonoidalFunctor ◁ β.hom)
  whiskerRight α G := InducedCategory.homMk (α.hom ▷ G.toLaxMonoidalFunctor)
  tensorUnit := tensorUnitObj C D
  associator F G H := liftIso
    (α_ F.toLaxMonoidalFunctor G.toLaxMonoidalFunctor H.toLaxMonoidalFunctor)
  leftUnitor F := liftIso (λ_ F.toLaxMonoidalFunctor)
  rightUnitor F := liftIso (ρ_ F.toLaxMonoidalFunctor)

@[simp]
theorem tensorUnit_def_toLaxMonoidalFunctor :
    (𝟙_ (LaxBraidedFunctor C D)).toLaxMonoidalFunctor = 𝟙_ (LaxMonoidalFunctor C D) := rfl

@[simp]
theorem tensorObj_def_toLaxMonoidalFunctor (F G : LaxBraidedFunctor C D) :
    (F ⊗ G).toLaxMonoidalFunctor = F.toLaxMonoidalFunctor ⊗ G.toLaxMonoidalFunctor := rfl

@[simp]
theorem tensorObj_def_obj (F G : LaxBraidedFunctor C D) (X : C) :
    (F ⊗ G).obj X = F.obj X ⊗ G.obj X := rfl

@[simp]
theorem tensorHom_def_hom {F F' G G' : LaxBraidedFunctor C D} (α : F ⟶ F') (β : G ⟶ G') :
    (α ⊗ₘ β).hom = α.hom ⊗ₘ β.hom := rfl

@[simp]
theorem whiskerLeft_hom (F : LaxBraidedFunctor C D) {G G' : LaxBraidedFunctor C D}
    (β : G ⟶ G') : (F ◁ β).hom = F.toLaxMonoidalFunctor ◁ β.hom := rfl

@[simp]
theorem whiskerRight_hom {F F' : LaxBraidedFunctor C D} (α : F ⟶ F')
    (G : LaxBraidedFunctor C D) : (α ▷ G).hom = α.hom ▷ G.toLaxMonoidalFunctor := rfl

@[simp]
theorem associator_hom_hom (F G H : LaxBraidedFunctor C D) :
    (α_ F G H).hom.hom =
      (α_ F.toLaxMonoidalFunctor G.toLaxMonoidalFunctor H.toLaxMonoidalFunctor).hom := rfl

@[simp]
theorem leftUnitor_hom_hom (F : LaxBraidedFunctor C D) :
    (λ_ F).hom.hom = (λ_ F.toLaxMonoidalFunctor).hom := rfl

@[simp]
theorem rightUnitor_hom_hom (F : LaxBraidedFunctor C D) :
    (ρ_ F).hom.hom = (ρ_ F.toLaxMonoidalFunctor).hom := rfl

/-- `LaxBraidedFunctor.forget` is faithful. -/
scoped instance instFaithfulForget : (forget (C := C) (D := D)).Faithful where
  map_injective h := InducedCategory.hom_ext h

@[simp]
theorem forget_obj_eq (F : LaxBraidedFunctor C D) :
    (forget (C := C) (D := D)).obj F = F.toLaxMonoidalFunctor := rfl

@[simp]
theorem forget_map_eq {F G : LaxBraidedFunctor C D} (α : F ⟶ G) :
    (forget (C := C) (D := D)).map α = α.hom := rfl

/-- Scoped `MonoidalCategory` on `LaxBraidedFunctor C D`, induced along `LaxBraidedFunctor.forget`.
-/
scoped instance instMonoidalCategory : MonoidalCategory (LaxBraidedFunctor C D) :=
  Monoidal.induced (forget (C := C) (D := D))
    { μIso := fun _ _ ↦ Iso.refl _
      εIso := Iso.refl _ }

/-- The forgetful functor
`LaxBraidedFunctor.forget : LaxBraidedFunctor C D ⥤ LaxMonoidalFunctor C D` is strong monoidal. -/
scoped instance instMonoidalForget : (forget (C := C) (D := D)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _ }

@[simp]
theorem forget_ε : ε (forget (C := C) (D := D)) = 𝟙 (𝟙_ (LaxMonoidalFunctor C D)) := rfl

@[simp]
theorem forget_η :
    Functor.OplaxMonoidal.η (forget (C := C) (D := D)) = 𝟙 (𝟙_ (LaxMonoidalFunctor C D)) := rfl

@[simp]
theorem forget_μ (F G : LaxBraidedFunctor C D) :
    μ (forget (C := C) (D := D)) F G = 𝟙 (F.toLaxMonoidalFunctor ⊗ G.toLaxMonoidalFunctor) := rfl

@[simp]
theorem forget_δ (F G : LaxBraidedFunctor C D) :
    Functor.OplaxMonoidal.δ (forget (C := C) (D := D)) F G =
      𝟙 (F.toLaxMonoidalFunctor ⊗ G.toLaxMonoidalFunctor) := rfl

/-- The forgetful functor `LaxBraidedFunctor.forget` is strict monoidal. -/
scoped instance instStrictMonoidalForget : (forget (C := C) (D := D)).StrictMonoidal where
  map_tensorUnit := rfl
  map_tensorObj _ _ := rfl
  ε_eqToHom := rfl
  μ_eqToHom _ _ := rfl

/-- Scoped `BraidedCategory` on `LaxBraidedFunctor C D`. -/
scoped instance instBraidedCategory : BraidedCategory (LaxBraidedFunctor C D) :=
  .ofFaithful (forget (C := C) (D := D))
    (fun F G ↦ liftIso (β_ F.toLaxMonoidalFunctor G.toLaxMonoidalFunctor))
    (fun _ _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm)

@[simp]
theorem braiding_hom_hom (F G : LaxBraidedFunctor C D) :
    (β_ F G).hom.hom = (β_ F.toLaxMonoidalFunctor G.toLaxMonoidalFunctor).hom := rfl

@[simp]
theorem braiding_inv_hom (F G : LaxBraidedFunctor C D) :
    (β_ F G).inv.hom = (β_ F.toLaxMonoidalFunctor G.toLaxMonoidalFunctor).inv := rfl

/-- The forgetful functor `LaxBraidedFunctor.forget` is braided. -/
scoped instance instBraidedForget : (forget (C := C) (D := D)).Braided where
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

/-- Scoped `SymmetricCategory` on `LaxBraidedFunctor C D`. -/
scoped instance instSymmetricCategory : SymmetricCategory (LaxBraidedFunctor C D) :=
  .ofFaithful (forget (C := C) (D := D))

end Symmetric

/-! ### 4. Concrete Non-Degenerate Witnesses -/

section Witnesses

open scoped CategoryTheory.LaxMonoidalFunctor CategoryTheory.LaxBraidedFunctor

/-- Constant `PUnit` lax braided functor `TauCeti.FiniteBijection ⥤ Type 0`. -/
def constPUnit : LaxBraidedFunctor TauCeti.FiniteBijection (Type 0) :=
  tensorUnitObj TauCeti.FiniteBijection (Type 0)

/-- `LaxBraided` structure on constant `Bool` functor via disjunction `||` and `false`. -/
@[instance_reducible]
def constBoolOrLaxBraided :
    ((Functor.const TauCeti.FiniteBijection).obj Bool).LaxBraided where
  ε := ↾fun _ ↦ false
  μ _ _ := ↾fun p : Bool × Bool ↦ p.1 || p.2
  μ_natural_left _ _ := rfl
  μ_natural_right _ _ := rfl
  associativity _ _ _ := ConcreteCategory.hom_ext _ _ fun ⟨⟨a, b⟩, c⟩ ↦ by
    change ((a || b) || c) = (a || (b || c))
    exact Bool.or_assoc a b c
  left_unitality _ := ConcreteCategory.hom_ext _ _ fun ⟨_, a⟩ ↦ by
    change a = (false || a)
    exact (Bool.false_or a).symm
  right_unitality _ := ConcreteCategory.hom_ext _ _ fun ⟨a, _⟩ ↦ by
    change a = (a || false)
    exact (Bool.or_false a).symm
  braided _ _ := ConcreteCategory.hom_ext _ _ fun ⟨a, b⟩ ↦ by
    change (a || b) = (b || a)
    exact Bool.or_comm a b

/-- Constant `Bool` lax braided functor `TauCeti.FiniteBijection ⥤ Type 0` equipped with boolean
disjunction `||` as its lax tensorator and `false` as unit. -/
def constBoolOr : LaxBraidedFunctor TauCeti.FiniteBijection (Type 0) :=
  @LaxBraidedFunctor.of _ _ _ _ _ _ _ _
    ((Functor.const TauCeti.FiniteBijection).obj Bool) constBoolOrLaxBraided

/-- The pointwise tensor square `constBoolOr ⊗ constBoolOr` evaluates at `mk 2` to `Bool × Bool`,
which is nontrivial and admits a non-identity swap endomorphism
`(β_ constBoolOr constBoolOr).hom`. -/
theorem nontrivial_tensorObj_constBoolOr :
    Nontrivial ((constBoolOr ⊗ constBoolOr).obj (TauCeti.FiniteBijection.mk 2)) ∧
      (β_ constBoolOr constBoolOr).hom ≠ 𝟙 (constBoolOr ⊗ constBoolOr) := by
  refine ⟨⟨⟨(true, false), (false, true),
      fun h ↦ Bool.false_ne_true (congrArg _root_.Prod.fst h).symm⟩⟩,
    fun h ↦ ?_⟩
  have happ := congrArg (fun φ : constBoolOr ⊗ constBoolOr ⟶ constBoolOr ⊗ constBoolOr ↦
    φ.hom.hom.app (TauCeti.FiniteBijection.mk 2) (true, false)) h
  change (false, true) = (true, false) at happ
  exact Bool.false_ne_true (congrArg _root_.Prod.fst happ)

end Witnesses

end LaxBraidedFunctor

end CategoryTheory
