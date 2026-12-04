module

public import Mathlib.CategoryTheory.Triangulated.Opposite.Triangulated
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart

import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Non-Degeneracy, Heart Closure Properties, and the Opposite `t`-Structure

This module develops the pretriangulated foundations of the heart of a `t`-structure `t` on a
pretriangulated category `C`: non-degeneracy (`IsNonDegenerate`), zero-object, extension, and
finite-biproduct closure of aisles, coaisles, and the heart, negative-shift Hom vanishing on the
heart, cocone bounds for heart morphisms, and the opposite `t`-structure `t.op` on `Cᵒᵖ` with the
canonical additive equivalence `(t.heart.FullSubcategory)ᵒᵖ ≌ t.op.heart.FullSubcategory`
(`heartOpEquivalence`).

## Main declarations

- `CategoryTheory.Triangulated.TStructure.IsNonDegenerate`, `isNonDegenerate_def`,
  `isNonDegenerate_iff`, `IsNonDegenerate.isZero_of_forall_isLE`,
  `IsNonDegenerate.isZero_of_forall_isGE`.
- `CategoryTheory.Triangulated.TStructure.heart_zero`, `heart_biprod`,
  `instHasFiniteBiproductsHeartFullSubcategory`, `heart_hom_shift_neg_eq_zero`,
  `heart_cocone_isLE_and_isGE`.
- `CategoryTheory.Triangulated.TStructure.op`, `op_le`, `op_ge`, `op_isLE_iff`, `op_isGE_iff`,
  `op_heart_iff`, `op_heart`, `op_isNonDegenerate_iff`, `heartOpEquivalence`,
  `instAdditiveHeartOpEquivalenceFunctor`, `instAdditiveHeartOpEquivalenceInverse`.
-/

@[expose] public section

universe v u

open CategoryTheory Category Limits Pretriangulated Triangulated ZeroObject Preadditive
open scoped CategoryTheory.Pretriangulated.Opposite

namespace CategoryTheory.Triangulated.TStructure

/-! ### Non-degeneracy, closure properties, and the opposite `t`-structure -/

section Pretriangulated

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-- A `t`-structure `t` on a pretriangulated category `C` is non-degenerate if every object lying
in `t.le n` for all `n : ℤ` is zero and every object lying in `t.ge n` for all `n : ℤ` is zero. -/
def IsNonDegenerate : Prop :=
  (∀ X : C, (∀ n : ℤ, t.IsLE X n) → IsZero X) ∧
    (∀ X : C, (∀ n : ℤ, t.IsGE X n) → IsZero X)

/-- Definitional unfolding of `t.IsNonDegenerate`. -/
lemma isNonDegenerate_def :
    t.IsNonDegenerate =
      ((∀ X : C, (∀ n : ℤ, t.IsLE X n) → IsZero X) ∧
        (∀ X : C, (∀ n : ℤ, t.IsGE X n) → IsZero X)) := rfl

/-- Characterization of `t.IsNonDegenerate` via objects lying in all aisles or all coaisles. -/
@[grind =]
lemma isNonDegenerate_iff :
    t.IsNonDegenerate ↔
      (∀ X : C, (∀ n : ℤ, t.IsLE X n) → IsZero X) ∧
        (∀ X : C, (∀ n : ℤ, t.IsGE X n) → IsZero X) := Iff.rfl

/-- Under `t.IsNonDegenerate`, any object lying in `t.le n` for all `n : ℤ` is zero. -/
lemma IsNonDegenerate.isZero_of_forall_isLE {t : TStructure C} (ht : t.IsNonDegenerate) {X : C}
    (hX : ∀ n : ℤ, t.IsLE X n) : IsZero X :=
  ht.1 X hX

/-- Under `t.IsNonDegenerate`, any object lying in `t.ge n` for all `n : ℤ` is zero. -/
lemma IsNonDegenerate.isZero_of_forall_isGE {t : TStructure C} (ht : t.IsNonDegenerate) {X : C}
    (hX : ∀ n : ℤ, t.IsGE X n) : IsZero X :=
  ht.2 X hX

/-- Every aisle `t.le n` of a `t`-structure contains the zero object. -/
instance instContainsZeroLE (n : ℤ) : (t.le n).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, (t.le_iff_isLE 0 n).2 inferInstance⟩

/-- Every coaisle `t.ge n` of a `t`-structure contains the zero object. -/
instance instContainsZeroGE (n : ℤ) : (t.ge n).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, (t.ge_iff_isGE 0 n).2 inferInstance⟩

/-- The heart `t.heart` of a `t`-structure contains the zero object. -/
instance instContainsZeroHeart : t.heart.ContainsZero := by
  dsimp [TStructure.heart]; infer_instance

/-- Every aisle `t.le n` is closed under extensions along distinguished triangles. -/
instance instIsTriangulatedClosed₂LE (n : ℤ) : (t.le n).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ ↦ by
    rw [t.le_iff_isLE] at h₁ h₃ ⊢
    exact t.isLE₂ T hT n h₁ h₃

/-- Every coaisle `t.ge n` is closed under extensions along distinguished triangles. -/
instance instIsTriangulatedClosed₂GE (n : ℤ) : (t.ge n).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ ↦ by
    rw [t.ge_iff_isGE] at h₁ h₃ ⊢
    exact t.isGE₂ T hT n h₁ h₃

/-- The heart `t.heart` is closed under extensions along distinguished triangles in `C`. -/
instance instIsTriangulatedClosed₂Heart : t.heart.IsTriangulatedClosed₂ := by
  dsimp [TStructure.heart]; infer_instance

private lemma closedUnderBinaryProducts_of_closed₂ (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₂] :
    P.IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    refine P.prop_of_iso (IsLimit.conePointUniqueUpToIso (prodIsProd _ _)
      ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).2 p.isLimit))
      (P.ext_of_isTriangulatedClosed₂ _ (binaryProductTriangle_distinguished _ _)
        (p.prop_diag_obj (.mk .left)) (p.prop_diag_obj (.mk .right)))

/-- Every aisle `t.le n` is closed under binary products in `C`. -/
instance instIsClosedUnderBinaryProductsLE (n : ℤ) : (t.le n).IsClosedUnderBinaryProducts :=
  closedUnderBinaryProducts_of_closed₂ (t.le n)

/-- Every coaisle `t.ge n` is closed under binary products in `C`. -/
instance instIsClosedUnderBinaryProductsGE (n : ℤ) : (t.ge n).IsClosedUnderBinaryProducts :=
  closedUnderBinaryProducts_of_closed₂ (t.ge n)

/-- The heart `t.heart` is closed under binary products in `C`. -/
instance instIsClosedUnderBinaryProductsHeart : t.heart.IsClosedUnderBinaryProducts :=
  closedUnderBinaryProducts_of_closed₂ t.heart

/-- Every aisle `t.le n` is closed under finite products in `C`. -/
instance instIsClosedUnderFiniteProductsLE (n : ℤ) : (t.le n).IsClosedUnderFiniteProducts := .mk'

/-- Every coaisle `t.ge n` is closed under finite products in `C`. -/
instance instIsClosedUnderFiniteProductsGE (n : ℤ) : (t.ge n).IsClosedUnderFiniteProducts := .mk'

/-- The heart `t.heart` is closed under finite products in `C`. -/
instance instIsClosedUnderFiniteProductsHeart : t.heart.IsClosedUnderFiniteProducts := .mk'

/-- The zero object of `C` lies in `t.heart`. -/
lemma heart_zero : t.heart (0 : C) :=
  t.heart.prop_zero

/-- The heart `t.heart` is closed under binary biproducts in `C`. -/
lemma heart_biprod {X Y : C} (hX : t.heart X) (hY : t.heart Y) : t.heart (X ⊞ Y) :=
  t.heart.prop_of_isLimit_binaryFan (BinaryBiproduct.isLimit X Y) hX hY

/-- The full subcategory `t.heart.FullSubcategory` has finite biproducts. -/
noncomputable instance instHasFiniteBiproductsHeartFullSubcategory :
    HasFiniteBiproducts t.heart.FullSubcategory :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- Negative-shift Hom vanishing on the heart: for any two objects `X, Y` in `t.heart` and any
integer `n < 0`, every morphism `ι X ⟶ (ι Y)⟦n⟧` in `C` vanishes. -/
theorem heart_hom_shift_neg_eq_zero {X Y : t.heart.FullSubcategory} {n : ℤ}
    (f : t.heart.ι.obj X ⟶ (t.heart.ι.obj Y)⟦n⟧) (hn : n < 0) : f = 0 := by
  have : t.IsLE (t.heart.ι.obj X) 0 := ((t.mem_heart_iff X.obj).1 X.2).1
  have : t.IsGE (t.heart.ι.obj Y) 0 := ((t.mem_heart_iff Y.obj).1 Y.2).2
  have : t.IsGE ((t.heart.ι.obj Y)⟦n⟧) (-n) := t.isGE_shift _ 0 n (-n) (by lia)
  exact t.zero f 0 (-n) (by lia)

/-- Completing a morphism in `t.heart.FullSubcategory` to a distinguished triangle
`ι X₁ ⟶ ι X₂ ⟶ X₃ ⟶ (ι X₁)⟦1⟧` in `C` places the cone `X₃` in `C^{≤ 0} ∩ C^{≥ -1}`. -/
theorem heart_cocone_isLE_and_isGE {X₁ X₂ : t.heart.FullSubcategory} (f₁ : X₁ ⟶ X₂)
    {X₃ : C} (f₂ : t.heart.ι.obj X₂ ⟶ X₃) (f₃ : X₃ ⟶ (t.heart.ι.obj X₁)⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (t.heart.ι.map f₁) f₂ f₃ ∈ distTriang C) :
    t.IsLE X₃ 0 ∧ t.IsGE X₃ (-1) := by
  have hX₁ : t.IsLE (t.heart.ι.obj X₁) 0 ∧ t.IsGE (t.heart.ι.obj X₁) 0 :=
    (t.mem_heart_iff X₁.obj).1 X₁.2
  have hX₂ : t.IsLE (t.heart.ι.obj X₂) 0 ∧ t.IsGE (t.heart.ι.obj X₂) 0 :=
    (t.mem_heart_iff X₂.obj).1 X₂.2
  have hrot := rot_of_distTriang _ hT
  have : t.IsLE (t.heart.ι.obj X₁) 0 := hX₁.1
  have : t.IsGE (t.heart.ι.obj X₁) 0 := hX₁.2
  have : t.IsGE (t.heart.ι.obj X₂) 0 := hX₂.2
  have : t.IsLE ((t.heart.ι.obj X₁)⟦(1 : ℤ)⟧) (-1) :=
    t.isLE_shift (t.heart.ι.obj X₁) 0 1 (-1) (by lia)
  exact ⟨t.isLE₂ _ hrot 0 hX₂.1 (t.isLE_of_le ((t.heart.ι.obj X₁)⟦(1 : ℤ)⟧) (-1) 0 (by lia)),
    t.isGE₂ _ hrot (-1) (t.isGE_of_ge (t.heart.ι.obj X₂) (-1) 0 (by lia))
      (t.isGE_shift (t.heart.ι.obj X₁) 0 1 (-1) (by lia))⟩

/-- The opposite `t`-structure `t.op` on the opposite pretriangulated category `Cᵒᵖ`, with
`(Cᵒᵖ)^{≤ n} = {op(X) | X ∈ C^{≥ -n}}` and `(Cᵒᵖ)^{≥ n} = {op(X) | X ∈ C^{≤ -n}}`. -/
noncomputable def op : TStructure Cᵒᵖ where
  le n := (t.ge (-n)).op
  ge n := (t.le (-n)).op
  le_shift n a n' _ X hX := by
    change t.ge (-n') ((shiftFunctor Cᵒᵖ a).obj X).unop
    have e : ((shiftFunctor Cᵒᵖ a).obj X).unop ≅ X.unop⟦-a⟧ :=
      (((shiftFunctorOpIso C a (-a) (add_neg_cancel a)).app X).unop).symm
    have : t.IsGE X.unop (-n) := ⟨hX⟩
    have : t.IsGE (X.unop⟦-a⟧) (-n') := t.isGE_shift X.unop (-n) (-a) (-n') (by lia)
    exact (t.isGE_of_iso e.symm (-n')).ge
  ge_shift n a n' _ X hX := by
    change t.le (-n') ((shiftFunctor Cᵒᵖ a).obj X).unop
    have e : ((shiftFunctor Cᵒᵖ a).obj X).unop ≅ X.unop⟦-a⟧ :=
      (((shiftFunctorOpIso C a (-a) (add_neg_cancel a)).app X).unop).symm
    have : t.IsLE X.unop (-n) := ⟨hX⟩
    have : t.IsLE (X.unop⟦-a⟧) (-n') := t.isLE_shift X.unop (-n) (-a) (-n') (by lia)
    exact (t.isLE_of_iso e.symm (-n')).le
  zero' X Y f hX hY := by
    have : t.IsGE X.unop 0 := ⟨by simpa using hX⟩
    have : t.IsLE Y.unop (-1) := ⟨by simpa using hY⟩
    exact Quiver.Hom.unop_inj (t.zero f.unop (-1) 0 (by lia))
  le_zero_le X hX := by
    simpa using t.ge_antitone (by lia : (-1 : ℤ) ≤ 0) X.unop (by simpa using hX)
  ge_one_le X hX := by
    simpa using t.le_monotone (by lia : (-1 : ℤ) ≤ 0) X.unop (by simpa using hX)
  exists_triangle_zero_one A := by
    let Top := (triangleOpEquivalence C).functor.obj (Opposite.op ((t.triangleLTGE 0).obj A.unop))
    refine ⟨Top.obj₁, Top.obj₃, ?_, ?_, Top.mor₁, Top.mor₂, Top.mor₃,
      op_distinguished _ (t.triangleLTGE_distinguished 0 A.unop)⟩
    · change t.ge (-0) ((t.truncGE 0).obj A.unop)
      rw [neg_zero, t.ge_iff_isGE]; infer_instance
    · change t.le (-1) ((t.truncLT 0).obj A.unop)
      rw [t.le_iff_isLE]; exact t.isLE_truncLT_obj A.unop 0 (-1) (by lia)

/-- The `n`-th aisle of `t.op` is the opposite of the `(-n)`-th coaisle of `t`. -/
@[simp, grind =]
lemma op_le (n : ℤ) : t.op.le n = (t.ge (-n)).op := rfl

/-- The `n`-th coaisle of `t.op` is the opposite of the `(-n)`-th aisle of `t`. -/
@[simp, grind =]
lemma op_ge (n : ℤ) : t.op.ge n = (t.le (-n)).op := rfl

/-- An object `X : Cᵒᵖ` lies in `t.op.le n` if and only if `X.unop` lies in `t.ge (-n)`. -/
@[simp, grind =]
lemma op_isLE_iff (X : Cᵒᵖ) (n : ℤ) : t.op.IsLE X n ↔ t.IsGE X.unop (-n) := by
  rw [← t.op.le_iff_isLE, ← t.ge_iff_isGE, op_le, ObjectProperty.op_iff]

/-- An object `X : Cᵒᵖ` lies in `t.op.ge n` if and only if `X.unop` lies in `t.le (-n)`. -/
@[simp, grind =]
lemma op_isGE_iff (X : Cᵒᵖ) (n : ℤ) : t.op.IsGE X n ↔ t.IsLE X.unop (-n) := by
  rw [← t.op.ge_iff_isGE, ← t.le_iff_isLE, op_ge, ObjectProperty.op_iff]

/-- An object `X : Cᵒᵖ` lies in `t.op.heart` if and only if `X.unop` lies in `t.heart`. -/
@[simp, grind =]
lemma op_heart_iff (X : Cᵒᵖ) : t.op.heart X ↔ t.heart X.unop := by
  rw [t.op.mem_heart_iff, t.mem_heart_iff, op_isLE_iff, op_isGE_iff, neg_zero, and_comm]

/-- The heart object property of `t.op` on `Cᵒᵖ` coincides with `t.heart.op`. -/
theorem op_heart : t.op.heart = t.heart.op := by
  ext X; exact t.op_heart_iff X

/-- The opposite `t`-structure `t.op` is non-degenerate if and only if `t` is non-degenerate. -/
@[simp, grind =]
lemma op_isNonDegenerate_iff : t.op.IsNonDegenerate ↔ t.IsNonDegenerate := by
  simp only [isNonDegenerate_iff, op_isLE_iff, op_isGE_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun X hX ↦ (h₂ (.op X) fun n ↦ hX (-n)).unop,
      fun X hX ↦ (h₁ (.op X) fun n ↦ hX (-n)).unop⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun X hX ↦ (h₂ X.unop fun n ↦ by simpa using hX (-n)).op,
      fun X hX ↦ (h₁ X.unop fun n ↦ by simpa using hX (-n)).op⟩⟩

/-- Canonical equivalence of categories `(t.heart.FullSubcategory)ᵒᵖ ≌ t.op.heart.FullSubcategory`
identifying the opposite of the heart of `t` with the heart of the opposite `t`-structure `t.op`. -/
@[simps]
def heartOpEquivalence : (t.heart.FullSubcategory)ᵒᵖ ≌ t.op.heart.FullSubcategory where
  functor := t.op.heart.lift t.heart.ι.op fun X ↦ (t.op_heart_iff _).2 X.unop.2
  inverse := (t.heart.lift t.op.heart.ι.leftOp fun X ↦ (t.op_heart_iff _).1 X.unop.2).rightOp
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := ObjectProperty.hom_ext _ (by simp)

/-- The forward functor of `t.heartOpEquivalence` is additive. -/
instance instAdditiveHeartOpEquivalenceFunctor : t.heartOpEquivalence.functor.Additive where
  map_add {_ _ _ _} := t.op.heart.ι.map_injective <| by
    rw [t.op.heart.ι.map_add]; exact t.heart.ι.op.map_add

/-- The inverse functor of `t.heartOpEquivalence` is additive. -/
instance instAdditiveHeartOpEquivalenceInverse : t.heartOpEquivalence.inverse.Additive where
  map_add {_ _ _ _} := Quiver.Hom.unop_inj <| t.heart.ι.map_injective <| by
    rw [unop_add, t.heart.ι.map_add]; exact t.op.heart.ι.leftOp.map_add

end Pretriangulated

end CategoryTheory.Triangulated.TStructure
