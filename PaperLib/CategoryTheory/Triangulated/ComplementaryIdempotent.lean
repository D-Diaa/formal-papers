module

public import PaperLib.CategoryTheory.Monoidal.Idempotent
public import PaperLib.CategoryTheory.Triangulated.Semiorthogonal

import Mathlib.Algebra.Homology.SingleHomology

/-!
# Complementary Idempotents in Triangulated Monoidal Categories

Following Hogancamp, Boyarchenko–Drinfeld, and Bergh–Schnürer, this module develops weak
idempotents, complementary idempotent pairs, idempotent triangles, Boyarchenko–Drinfeld monoidal
structures on two-sided idempotent subcategories `E D E`, Hogancamp shifted orthogonality and
endomorphism cohomology, and semiorthogonal decompositions with thick closures and canonical SOD
projection isomorphisms induced by complementary endofunctors and triangulated monoidal actions.

## Main declarations
- `IsWeakIdempotent`, `isWeakIdempotent_iff`, `isWeakIdempotent_tensorUnit`,
  `IsWeakIdempotent.of_iso`, `leftIdemSubcat`, `rightIdemSubcat`, `twoSidedIdemSubcat`,
  `twoSidedIdemSubcat_left`, `twoSidedIdemSubcat_right`.
- `IsIdempotentTriangle`, `IsComplementaryIdempotentPair`,
  `IsIdempotentTriangle.isIdempotentCounit`, `IsIdempotentTriangle.isIdempotentUnit`,
  `IsComplementaryIdempotentPair.iso_right_of_iso_left`,
  `IsComplementaryIdempotentPair.iso_left_of_iso_right`,
  `IsComplementaryIdempotentPair.conjugate`.
- `twoSidedIdemMonoidalOfUnit`, `twoSidedIdemMonoidalOfCounit`.
- `IsComplementaryIdempotentPair.hom_shift_eq_zero`,
  `IsComplementaryIdempotentPair.hom_eq_zero`,
  `IsComplementaryIdempotentPair.homSelfAddEquivHomUnit`,
  `IsComplementaryIdempotentPair.homSelfAddEquivUnitHom`.
- `instIsStableUnderShiftEssImage`, `isSemiorthogonalDecomposition_essImage_of_endofunctor`,
  `isThick_essImage_left_of_endofunctor`, `isThick_essImage_right_of_endofunctor`,
  `thickClosure_essImage_left_of_endofunctor`, `thickClosure_essImage_right_of_endofunctor`,
  `isSemiorthogonalDecomposition_thickClosure_essImage_of_endofunctor`,
  `sodTriangleIsoOfEndofunctor`, `sodRightProjCompIotaIsoOfEndofunctor`,
  `sodLeftProjCompIotaIsoOfEndofunctor`, `isSemiorthogonalDecomposition_essImage_of_act`,
  `isThick_essImage_left_of_act`, `isThick_essImage_right_of_act`,
  `thickClosure_essImage_left_of_act`, `thickClosure_essImage_right_of_act`,
  `isSemiorthogonalDecomposition_thickClosure_essImage_of_act`,
  `sodRightProjCompIotaIsoOfAct`, `sodLeftProjCompIotaIsoOfAct`.
- `isComplementaryIdempotentPair_prod`, `not_isComplementaryIdempotentPair_unit_self`,
  `exists_nontrivial_compIdemPair_periodicVector_rat`,
  `exists_nontrivial_compIdem_homotopyCategory_rat`.
-/
@[expose] public section
universe v₁ v₂ u₁ u₂
namespace CategoryTheory
open MonoidalCategory Limits ZeroObject
/-! ### 1. Weak idempotents and idempotent subcategories -/
section WeakIdempotent
variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
/-- An object `E` in a monoidal category `D` is **weakly idempotent** if `E ⊗ E ≅ E`. -/
class IsWeakIdempotent (E : D) : Prop where
  /-- Existence of a tensor-squaring isomorphism `E ⊗ E ≅ E`. -/
  nonempty_tensor_iso : Nonempty (E ⊗ E ≅ E)

/-- Unfolding characterization of `IsWeakIdempotent`. -/
@[simp, grind =] theorem isWeakIdempotent_iff (E : D) :
    IsWeakIdempotent E ↔ Nonempty (E ⊗ E ≅ E) :=
  ⟨fun h ↦ h.nonempty_tensor_iso, fun h ↦ ⟨h⟩⟩

/-- The monoidal unit `𝟙_ D` is weakly idempotent. -/
instance instIsWeakIdempotentTensorUnit : IsWeakIdempotent (𝟙_ D) := ⟨⟨λ_ (𝟙_ D)⟩⟩

/-- The monoidal unit `𝟙_ D` is weakly idempotent. -/
theorem isWeakIdempotent_tensorUnit : IsWeakIdempotent (𝟙_ D) := inferInstance

/-- Weak idempotence is preserved under isomorphism. -/
theorem IsWeakIdempotent.of_iso {E F : D} [hE : IsWeakIdempotent E] (e : E ≅ F) :
    IsWeakIdempotent F :=
  let ⟨φ⟩ := hE.nonempty_tensor_iso; ⟨⟨(e.symm ⊗ᵢ e.symm) ≪≫ φ ≪≫ e⟩⟩

/-- Weak idempotence is invariant under isomorphism. -/
theorem isWeakIdempotent_iff_of_iso {E F : D} (e : E ≅ F) :
    IsWeakIdempotent E ↔ IsWeakIdempotent F :=
  ⟨fun _ ↦ IsWeakIdempotent.of_iso e, fun _ ↦ IsWeakIdempotent.of_iso e.symm⟩

/-- An idempotent unit arrow `e : 𝟙_ D ⟶ E` forces `E` to be weakly idempotent. -/
theorem isWeakIdempotent_of_isIdempotentUnit {E : D} (e : 𝟙_ D ⟶ E) [IsIdempotentUnit e] :
    IsWeakIdempotent E := ⟨⟨(asIso (e ▷ E)).symm ≪≫ λ_ E⟩⟩

/-- An idempotent counit arrow `c : E ⟶ 𝟙_ D` forces `E` to be weakly idempotent. -/
theorem isWeakIdempotent_of_isIdempotentCounit {E : D} (c : E ⟶ 𝟙_ D) [IsIdempotentCounit c] :
    IsWeakIdempotent E := ⟨⟨asIso (c ▷ E) ≪≫ λ_ E⟩⟩
namespace ObjectProperty
/-- Left idempotent subcategory `E D` of objects `A : D` satisfying `E ⊗ A ≅ A`. -/
def leftIdemSubcat (E : D) : ObjectProperty D := fun A ↦ Nonempty (E ⊗ A ≅ A)

/-- Definitional unfolding of `leftIdemSubcat`. -/
theorem leftIdemSubcat_def (E A : D) : leftIdemSubcat E A = Nonempty (E ⊗ A ≅ A) := rfl

/-- Membership characterization for `leftIdemSubcat`. -/
@[simp, grind =] theorem leftIdemSubcat_iff (E A : D) :
    leftIdemSubcat E A ↔ Nonempty (E ⊗ A ≅ A) := Iff.rfl

/-- Right idempotent subcategory `D E` of objects `A : D` satisfying `A ⊗ E ≅ A`. -/
def rightIdemSubcat (E : D) : ObjectProperty D := fun A ↦ Nonempty (A ⊗ E ≅ A)

/-- Definitional unfolding of `rightIdemSubcat`. -/
theorem rightIdemSubcat_def (E A : D) : rightIdemSubcat E A = Nonempty (A ⊗ E ≅ A) := rfl

/-- Membership characterization for `rightIdemSubcat`. -/
@[simp, grind =] theorem rightIdemSubcat_iff (E A : D) :
    rightIdemSubcat E A ↔ Nonempty (A ⊗ E ≅ A) := Iff.rfl

/-- Two-sided idempotent subcategory `E D E` of objects `A : D` with `E ⊗ A ≅ A` and `A ⊗ E ≅ A`. -/
def twoSidedIdemSubcat (E : D) : ObjectProperty D := leftIdemSubcat E ⊓ rightIdemSubcat E

/-- Definitional unfolding of `twoSidedIdemSubcat`. -/
theorem twoSidedIdemSubcat_def (E A : D) :
    twoSidedIdemSubcat E A = (Nonempty (E ⊗ A ≅ A) ∧ Nonempty (A ⊗ E ≅ A)) := rfl

/-- Membership characterization for `twoSidedIdemSubcat`. -/
@[simp, grind =] theorem twoSidedIdemSubcat_iff (E A : D) :
    twoSidedIdemSubcat E A ↔ Nonempty (E ⊗ A ≅ A) ∧ Nonempty (A ⊗ E ≅ A) := Iff.rfl

/-- Left-absorption projection from `twoSidedIdemSubcat E A` to `leftIdemSubcat E A`. -/
theorem twoSidedIdemSubcat_left {E A : D} (hA : twoSidedIdemSubcat E A) : leftIdemSubcat E A :=
  (leftIdemSubcat_iff E A).mpr ((twoSidedIdemSubcat_iff E A).mp hA).1

/-- Right-absorption projection from `twoSidedIdemSubcat E A` to `rightIdemSubcat E A`. -/
theorem twoSidedIdemSubcat_right {E A : D} (hA : twoSidedIdemSubcat E A) : rightIdemSubcat E A :=
  (rightIdemSubcat_iff E A).mpr ((twoSidedIdemSubcat_iff E A).mp hA).2

/-- `leftIdemSubcat E` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsLeftIdemSubcat (E : D) :
    (leftIdemSubcat E).IsClosedUnderIsomorphisms where
  of_iso e hA := let ⟨φ⟩ := hA; ⟨(Iso.refl E ⊗ᵢ e.symm) ≪≫ φ ≪≫ e⟩

/-- `rightIdemSubcat E` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsRightIdemSubcat (E : D) :
    (rightIdemSubcat E).IsClosedUnderIsomorphisms where
  of_iso e hA := let ⟨φ⟩ := hA; ⟨(e.symm ⊗ᵢ Iso.refl E) ≪≫ φ ≪≫ e⟩

/-- `twoSidedIdemSubcat E` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsTwoSidedIdemSubcat (E : D) :
    (twoSidedIdemSubcat E).IsClosedUnderIsomorphisms :=
  inferInstanceAs (leftIdemSubcat E ⊓ rightIdemSubcat E).IsClosedUnderIsomorphisms

/-- A weak idempotent `E` belongs to `twoSidedIdemSubcat E`. -/
theorem twoSidedIdemSubcat_self_of_isWeakIdempotent (E : D) [hE : IsWeakIdempotent E] :
    twoSidedIdemSubcat E E := ⟨hE.nonempty_tensor_iso, hE.nonempty_tensor_iso⟩

/-- For a unital idempotent `e : 𝟙_ D ⟶ E`, `E` belongs to `twoSidedIdemSubcat E`. -/
theorem twoSidedIdemSubcat_self_of_isIdempotentUnit {E : D} (e : 𝟙_ D ⟶ E) [IsIdempotentUnit e] :
    twoSidedIdemSubcat E E :=
  @twoSidedIdemSubcat_self_of_isWeakIdempotent D _ _ E (isWeakIdempotent_of_isIdempotentUnit e)

/-- For a counital idempotent `c : E ⟶ 𝟙_ D`, `E` belongs to `twoSidedIdemSubcat E`. -/
theorem twoSidedIdemSubcat_self_of_isIdempotentCounit {E : D} (c : E ⟶ 𝟙_ D)
    [IsIdempotentCounit c] : twoSidedIdemSubcat E E :=
  @twoSidedIdemSubcat_self_of_isWeakIdempotent D _ _ E (isWeakIdempotent_of_isIdempotentCounit c)

/-- `twoSidedIdemSubcat E` is closed under tensor product. -/
theorem twoSidedIdemSubcat_prop_tensor {E A B : D} (hA : twoSidedIdemSubcat E A)
    (hB : twoSidedIdemSubcat E B) : twoSidedIdemSubcat E (A ⊗ B) :=
  let ⟨⟨φA⟩, _⟩ := hA; let ⟨_, ⟨ψB⟩⟩ := hB
  ⟨⟨(α_ E A B).symm ≪≫ (φA ⊗ᵢ Iso.refl B)⟩, ⟨α_ A B E ≪≫ (Iso.refl A ⊗ᵢ ψB)⟩⟩

/-- When tensoring with `E` preserves zero morphisms, `twoSidedIdemSubcat E` contains zero. -/
instance instContainsZeroTwoSidedIdemSubcat [HasZeroObject D] [HasZeroMorphisms D] (E : D)
    [(tensorLeft E).PreservesZeroMorphisms] [(tensorRight E).PreservesZeroMorphisms] :
    (twoSidedIdemSubcat E).ContainsZero where
  exists_zero := ⟨0, isZero_zero D,
    ⟨((tensorLeft E).map_isZero (isZero_zero D)).iso (isZero_zero D)⟩,
    ⟨((tensorRight E).map_isZero (isZero_zero D)).iso (isZero_zero D)⟩⟩
end ObjectProperty
end WeakIdempotent
/-! ### 2. Complementary idempotents, idempotent triangles, uniqueness, and conjugation -/
namespace Pretriangulated
section ComplementaryPairs
variable {D : Type u₁} [Category.{v₁} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
/-- A triangle `t : Triangle D` is an **idempotent triangle** if it is distinguished, its middle
vertex is `𝟙_ D`, and both tensor products `t.obj₃ ⊗ t.obj₁` and `t.obj₁ ⊗ t.obj₃` are zero. -/
class IsIdempotentTriangle (t : Triangle D) : Prop where
  /-- The triangle `t` is distinguished in `D`. -/
  distinguished : t ∈ distTriang D
  /-- The middle vertex `t.obj₂` equals the monoidal unit `𝟙_ D`. -/
  obj₂_eq_tensorUnit : t.obj₂ = 𝟙_ D
  /-- Right-left tensor orthogonality `IsZero (t.obj₃ ⊗ t.obj₁)`. -/
  isZero_tensor_right_left : IsZero (t.obj₃ ⊗ t.obj₁)
  /-- Left-right tensor orthogonality `IsZero (t.obj₁ ⊗ t.obj₃)`. -/
  isZero_tensor_left_right : IsZero (t.obj₁ ⊗ t.obj₃)

/-- Unfolding characterization of `IsIdempotentTriangle`. -/
@[simp, grind =] theorem isIdempotentTriangle_iff (t : Triangle D) :
    IsIdempotentTriangle t ↔
      t ∈ distTriang D ∧ t.obj₂ = 𝟙_ D ∧ IsZero (t.obj₃ ⊗ t.obj₁) ∧ IsZero (t.obj₁ ⊗ t.obj₃) :=
  ⟨fun h ↦ ⟨h.distinguished, h.obj₂_eq_tensorUnit, h.isZero_tensor_right_left,
      h.isZero_tensor_left_right⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- `(T, S)` is a **pair of complementary idempotents** in `D` if `IsZero (S ⊗ T)`,
`IsZero (T ⊗ S)`, and there exists a distinguished triangle `T ⟶ 𝟙_ D ⟶ S ⟶ T⟦1⟧`. -/
class IsComplementaryIdempotentPair (T S : D) : Prop where
  /-- Vanishing of `S ⊗ T`. -/
  isZero_right_tensor_left : IsZero (S ⊗ T)
  /-- Vanishing of `T ⊗ S`. -/
  isZero_left_tensor_right : IsZero (T ⊗ S)
  /-- Existence of an idempotent distinguished triangle `T ⟶ 𝟙_ D ⟶ S ⟶ T⟦1⟧`. -/
  exists_distTriang :
    ∃ (eps : T ⟶ 𝟙_ D) (η : 𝟙_ D ⟶ S) (δ : S ⟶ T⟦(1 : ℤ)⟧), Triangle.mk eps η δ ∈ distTriang D

/-- Unfolding characterization of `IsComplementaryIdempotentPair`. -/
@[simp, grind =] theorem isComplementaryIdempotentPair_iff (T S : D) :
    IsComplementaryIdempotentPair T S ↔
      IsZero (S ⊗ T) ∧ IsZero (T ⊗ S) ∧
        ∃ (eps : T ⟶ 𝟙_ D) (η : 𝟙_ D ⟶ S) (δ : S ⟶ T⟦(1 : ℤ)⟧),
          Triangle.mk eps η δ ∈ distTriang D :=
  ⟨fun h ↦ ⟨h.isZero_right_tensor_left, h.isZero_left_tensor_right, h.exists_distTriang⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- An idempotent triangle `t` exhibits `(t.obj₁, t.obj₃)` as a complementary idempotent pair. -/
theorem IsIdempotentTriangle.isComplementaryIdempotentPair {t : Triangle D}
    [ht : IsIdempotentTriangle t] : IsComplementaryIdempotentPair t.obj₁ t.obj₃ where
  isZero_right_tensor_left := ht.isZero_tensor_right_left
  isZero_left_tensor_right := ht.isZero_tensor_left_right
  exists_distTriang := ⟨t.mor₁ ≫ eqToHom ht.obj₂_eq_tensorUnit,
    eqToHom ht.obj₂_eq_tensorUnit.symm ≫ t.mor₂, t.mor₃, isomorphic_distinguished t
      ht.distinguished _ (Triangle.isoMk _ _ (Iso.refl _) (eqToIso ht.obj₂_eq_tensorUnit).symm
        (Iso.refl _) (by simp) (by simp) (by simp))⟩

/-- A complementary idempotent pair `(T, S)` admits an idempotent triangle with `obj₁ = T` and
`obj₃ = S`. -/
theorem IsComplementaryIdempotentPair.exists_isIdempotentTriangle {T S : D}
    [hTS : IsComplementaryIdempotentPair T S] :
    ∃ t : Triangle D, IsIdempotentTriangle t ∧ t.obj₁ = T ∧ t.obj₃ = S :=
  let ⟨eps, η, δ, ht⟩ := hTS.exists_distTriang
  ⟨Triangle.mk eps η δ, ⟨ht, rfl, hTS.isZero_right_tensor_left, hTS.isZero_left_tensor_right⟩,
    rfl, rfl⟩

/-- Complementary idempotent pairs are invariant under isomorphisms in both components. -/
theorem IsComplementaryIdempotentPair.of_iso {T₁ S₁ T₂ S₂ : D}
    [h : IsComplementaryIdempotentPair T₁ S₁] (eT : T₁ ≅ T₂) (eS : S₁ ≅ S₂) :
    IsComplementaryIdempotentPair T₂ S₂ where
  isZero_right_tensor_left := h.isZero_right_tensor_left.of_iso (eS.symm ⊗ᵢ eT.symm)
  isZero_left_tensor_right := h.isZero_left_tensor_right.of_iso (eT.symm ⊗ᵢ eS.symm)
  exists_distTriang :=
    let ⟨eps, η, δ, ht⟩ := h.exists_distTriang
    ⟨eT.inv ≫ eps, η ≫ eS.hom, eS.inv ≫ δ ≫ (eT.hom)⟦(1 : ℤ)⟧', isomorphic_distinguished _ ht _
      (Triangle.isoMk _ _ eT.symm (Iso.refl _) eS.symm (by simp) (by simp) (by simp))⟩
section TriangulatedTensor
variable [∀ X : D, (tensorLeft X).CommShift ℤ] [∀ X : D, (tensorRight X).CommShift ℤ]
  [∀ X : D, (tensorLeft X).IsTriangulated] [∀ X : D, (tensorRight X).IsTriangulated]
/-- In an idempotent distinguished triangle `T --eps--> 𝟙_ D --η--> S --δ--> T⟦1⟧`, `eps` is an
idempotent counit arrow. -/
theorem isIdempotentCounit_of_distTriang {T S : D}
    {eps : T ⟶ 𝟙_ D} {η : 𝟙_ D ⟶ S} {δ : S ⟶ T⟦(1 : ℤ)⟧}
    (ht : Triangle.mk eps η δ ∈ distTriang D) (hST : IsZero (S ⊗ T)) (hTS : IsZero (T ⊗ S)) :
    IsIdempotentCounit eps where
  isIso_whiskerRight :=
    (Triangle.isZero₃_iff_isIso₁ ((tensorRight T).mapTriangle.obj (Triangle.mk eps η δ))
      ((tensorRight T).map_distinguished _ ht)).mp hST
  isIso_whiskerLeft :=
    (Triangle.isZero₃_iff_isIso₁ ((tensorLeft T).mapTriangle.obj (Triangle.mk eps η δ))
      ((tensorLeft T).map_distinguished _ ht)).mp hTS

/-- In an idempotent distinguished triangle `T --eps--> 𝟙_ D --η--> S --δ--> T⟦1⟧`, `η` is an
idempotent unit arrow. -/
theorem isIdempotentUnit_of_distTriang {T S : D}
    {eps : T ⟶ 𝟙_ D} {η : 𝟙_ D ⟶ S} {δ : S ⟶ T⟦(1 : ℤ)⟧}
    (ht : Triangle.mk eps η δ ∈ distTriang D) (hST : IsZero (S ⊗ T)) (hTS : IsZero (T ⊗ S)) :
    IsIdempotentUnit η where
  isIso_whiskerRight :=
    (Triangle.isZero₁_iff_isIso₂ ((tensorRight S).mapTriangle.obj (Triangle.mk eps η δ))
      ((tensorRight S).map_distinguished _ ht)).mp hTS
  isIso_whiskerLeft :=
    (Triangle.isZero₁_iff_isIso₂ ((tensorLeft S).mapTriangle.obj (Triangle.mk eps η δ))
      ((tensorLeft S).map_distinguished _ ht)).mp hST

/-- In an idempotent triangle `t`, `t.mor₁ ≫ eqToHom ht.obj₂_eq_tensorUnit` is an idempotent
counit arrow. -/
theorem IsIdempotentTriangle.isIdempotentCounit {t : Triangle D} [ht : IsIdempotentTriangle t] :
    IsIdempotentCounit (t.mor₁ ≫ eqToHom ht.obj₂_eq_tensorUnit) where
  isIso_whiskerRight := by
    have : IsIso (t.mor₁ ▷ t.obj₁) :=
      (Triangle.isZero₃_iff_isIso₁ ((tensorRight t.obj₁).mapTriangle.obj t)
        ((tensorRight t.obj₁).map_distinguished t ht.distinguished)).mp ht.isZero_tensor_right_left
    rw [comp_whiskerRight]; infer_instance
  isIso_whiskerLeft := by
    have : IsIso (t.obj₁ ◁ t.mor₁) :=
      (Triangle.isZero₃_iff_isIso₁ ((tensorLeft t.obj₁).mapTriangle.obj t)
        ((tensorLeft t.obj₁).map_distinguished t ht.distinguished)).mp ht.isZero_tensor_left_right
    rw [whiskerLeft_comp]; infer_instance

/-- In an idempotent triangle `t`, `eqToHom ht.obj₂_eq_tensorUnit.symm ≫ t.mor₂` is an idempotent
unit arrow. -/
theorem IsIdempotentTriangle.isIdempotentUnit {t : Triangle D} [ht : IsIdempotentTriangle t] :
    IsIdempotentUnit (eqToHom ht.obj₂_eq_tensorUnit.symm ≫ t.mor₂) where
  isIso_whiskerRight := by
    have : IsIso (t.mor₂ ▷ t.obj₃) :=
      (Triangle.isZero₁_iff_isIso₂ ((tensorRight t.obj₃).mapTriangle.obj t)
        ((tensorRight t.obj₃).map_distinguished t ht.distinguished)).mp ht.isZero_tensor_left_right
    rw [comp_whiskerRight]; infer_instance
  isIso_whiskerLeft := by
    have : IsIso (t.obj₃ ◁ t.mor₂) :=
      (Triangle.isZero₁_iff_isIso₂ ((tensorLeft t.obj₃).mapTriangle.obj t)
        ((tensorLeft t.obj₃).map_distinguished t ht.distinguished)).mp ht.isZero_tensor_right_left
    rw [whiskerLeft_comp]; infer_instance

/-- In a complementary idempotent pair `(T, S)`, the left object `T` is weakly idempotent. -/
theorem IsComplementaryIdempotentPair.isWeakIdempotent_left {T S : D}
    [hTS : IsComplementaryIdempotentPair T S] : IsWeakIdempotent T :=
  let ⟨eps, _, _, ht⟩ := hTS.exists_distTriang
  have := isIdempotentCounit_of_distTriang ht hTS.isZero_right_tensor_left
    hTS.isZero_left_tensor_right
  isWeakIdempotent_of_isIdempotentCounit eps

/-- In a complementary idempotent pair `(T, S)`, the right object `S` is weakly idempotent. -/
theorem IsComplementaryIdempotentPair.isWeakIdempotent_right {T S : D}
    [hTS : IsComplementaryIdempotentPair T S] : IsWeakIdempotent S :=
  let ⟨_, η, _, ht⟩ := hTS.exists_distTriang
  have := isIdempotentUnit_of_distTriang ht hTS.isZero_right_tensor_left
    hTS.isZero_left_tensor_right
  isWeakIdempotent_of_isIdempotentUnit η

/-- **Idempotent comonoid promotion** for `T --eps--> 𝟙_ D --η--> S`: `T` carries a canonical
idempotent internal comonoid structure with counit `eps`. -/
theorem isIdempotentComonObj_of_distTriang {T S : D}
    {eps : T ⟶ 𝟙_ D} {η : 𝟙_ D ⟶ S} {δ : S ⟶ T⟦(1 : ℤ)⟧}
    (ht : Triangle.mk eps η δ ∈ distTriang D) (hST : IsZero (S ⊗ T)) (hTS : IsZero (T ⊗ S)) :
    @IsIdempotentComonObj D _ _ T
      (@IsIdempotentCounit.comonObj D _ _ T eps (isIdempotentCounit_of_distTriang ht hST hTS)) :=
  have := isIdempotentCounit_of_distTriang ht hST hTS; IsIdempotentCounit.isIdempotentComonObj eps

/-- **Idempotent monoid promotion** for `T --eps--> 𝟙_ D --η--> S`: `S` carries a canonical
idempotent internal monoid structure with unit `η`. -/
theorem isIdempotentMonObj_of_distTriang {T S : D}
    {eps : T ⟶ 𝟙_ D} {η : 𝟙_ D ⟶ S} {δ : S ⟶ T⟦(1 : ℤ)⟧}
    (ht : Triangle.mk eps η δ ∈ distTriang D) (hST : IsZero (S ⊗ T)) (hTS : IsZero (T ⊗ S)) :
    @IsIdempotentMonObj D _ _ S
      (@IsIdempotentUnit.monObj D _ _ S η (isIdempotentUnit_of_distTriang ht hST hTS)) :=
  have := isIdempotentUnit_of_distTriang ht hST hTS; IsIdempotentUnit.isIdempotentMonObj η

/-- **Uniqueness of complement (right from left)**: if `(T₁, S₁)` and `(T₂, S₂)` are
complementary idempotent pairs and `T₁ ≅ T₂`, then `S₁ ≅ S₂`. -/
theorem IsComplementaryIdempotentPair.iso_right_of_iso_left {T₁ S₁ T₂ S₂ : D}
    [h₁ : IsComplementaryIdempotentPair T₁ S₁] [h₂ : IsComplementaryIdempotentPair T₂ S₂]
    (e : T₁ ≅ T₂) : Nonempty (S₁ ≅ S₂) := by
  obtain ⟨eps₁, η₁, δ₁, ht₁⟩ := h₁.exists_distTriang
  obtain ⟨eps₂, η₂, δ₂, ht₂⟩ := h₂.exists_distTriang
  have hiso₁ : IsIso (η₁ ▷ S₂) :=
    (Triangle.isZero₁_iff_isIso₂ ((tensorRight S₂).mapTriangle.obj (Triangle.mk eps₁ η₁ δ₁))
      ((tensorRight S₂).map_distinguished _ ht₁)).mp
      (h₂.isZero_left_tensor_right.of_iso (e ⊗ᵢ Iso.refl S₂))
  have hiso₂ : IsIso (S₁ ◁ η₂) :=
    (Triangle.isZero₁_iff_isIso₂ ((tensorLeft S₁).mapTriangle.obj (Triangle.mk eps₂ η₂ δ₂))
      ((tensorLeft S₁).map_distinguished _ ht₂)).mp
      (h₁.isZero_right_tensor_left.of_iso (Iso.refl S₁ ⊗ᵢ e.symm))
  exact ⟨(ρ_ S₁).symm ≪≫ asIso (S₁ ◁ η₂) ≪≫ (asIso (η₁ ▷ S₂)).symm ≪≫ λ_ S₂⟩

/-- **Uniqueness of complement (left from right)**: if `(T₁, S₁)` and `(T₂, S₂)` are
complementary idempotent pairs and `S₁ ≅ S₂`, then `T₁ ≅ T₂`. -/
theorem IsComplementaryIdempotentPair.iso_left_of_iso_right {T₁ S₁ T₂ S₂ : D}
    [h₁ : IsComplementaryIdempotentPair T₁ S₁] [h₂ : IsComplementaryIdempotentPair T₂ S₂]
    (e : S₁ ≅ S₂) : Nonempty (T₁ ≅ T₂) := by
  obtain ⟨eps₁, η₁, δ₁, ht₁⟩ := h₁.exists_distTriang
  obtain ⟨eps₂, η₂, δ₂, ht₂⟩ := h₂.exists_distTriang
  have hiso₁ : IsIso (eps₁ ▷ T₂) :=
    (Triangle.isZero₃_iff_isIso₁ ((tensorRight T₂).mapTriangle.obj (Triangle.mk eps₁ η₁ δ₁))
      ((tensorRight T₂).map_distinguished _ ht₁)).mp
      (h₂.isZero_right_tensor_left.of_iso (e ⊗ᵢ Iso.refl T₂))
  have hiso₂ : IsIso (T₁ ◁ eps₂) :=
    (Triangle.isZero₃_iff_isIso₁ ((tensorLeft T₁).mapTriangle.obj (Triangle.mk eps₂ η₂ δ₂))
      ((tensorLeft T₁).map_distinguished _ ht₂)).mp
      (h₁.isZero_left_tensor_right.of_iso (Iso.refl T₁ ⊗ᵢ e.symm))
  exact ⟨(ρ_ T₁).symm ≪≫ (asIso (T₁ ◁ eps₂)).symm ≪≫ asIso (eps₁ ▷ T₂) ≪≫ λ_ T₂⟩

private noncomputable def conjMiddleCancelIso (P Q X Y : D) (eQP : Q ⊗ P ≅ 𝟙_ D) :
    ((P ⊗ X) ⊗ Q) ⊗ ((P ⊗ Y) ⊗ Q) ≅ (P ⊗ (X ⊗ Y)) ⊗ Q :=
  (α_ ((P ⊗ X) ⊗ Q) (P ⊗ Y) Q).symm ≪≫ (α_ (P ⊗ X) Q (P ⊗ Y) ⊗ᵢ Iso.refl Q) ≪≫
    ((Iso.refl (P ⊗ X) ⊗ᵢ ((α_ Q P Y).symm ≪≫ (eQP ⊗ᵢ Iso.refl Y) ≪≫ λ_ Y)) ⊗ᵢ Iso.refl Q) ≪≫
    (α_ P X Y ⊗ᵢ Iso.refl Q)

/-- **Conjugation invariance**: tensoring a complementary idempotent pair `(T, S)` on the left by
`P` and on the right by `Q`, where `P ⊗ Q ≅ 𝟙_ D` and `Q ⊗ P ≅ 𝟙_ D`, yields a complementary
idempotent pair `((P ⊗ T) ⊗ Q, (P ⊗ S) ⊗ Q)`. -/
theorem IsComplementaryIdempotentPair.conjugate [MonoidalPreadditive D] {T S P Q : D}
    [hTS : IsComplementaryIdempotentPair T S] (ePQ : P ⊗ Q ≅ 𝟙_ D) (eQP : Q ⊗ P ≅ 𝟙_ D) :
    IsComplementaryIdempotentPair ((P ⊗ T) ⊗ Q) ((P ⊗ S) ⊗ Q) where
  isZero_right_tensor_left :=
    (show IsZero ((P ⊗ (S ⊗ T)) ⊗ Q) from
      (tensorRight Q).map_isZero ((tensorLeft P).map_isZero hTS.isZero_right_tensor_left)).of_iso
      (conjMiddleCancelIso P Q S T eQP)
  isZero_left_tensor_right :=
    (show IsZero ((P ⊗ (T ⊗ S)) ⊗ Q) from
      (tensorRight Q).map_isZero ((tensorLeft P).map_isZero hTS.isZero_left_tensor_right)).of_iso
      (conjMiddleCancelIso P Q T S eQP)
  exists_distTriang := by
    obtain ⟨eps, η, δ, ht⟩ := hTS.exists_distTriang
    let F : D ⥤ D := tensorLeft P ⋙ tensorRight Q
    let eMid : F.obj (𝟙_ D) ≅ 𝟙_ D := (ρ_ P ⊗ᵢ Iso.refl Q) ≪≫ ePQ
    exact ⟨F.map eps ≫ eMid.hom, eMid.inv ≫ F.map η,
      F.map δ ≫ (F.commShiftIso (1 : ℤ)).hom.app T, isomorphic_distinguished _
        (F.map_distinguished (Triangle.mk eps η δ) ht) _
        (Triangle.isoMk _ _ (Iso.refl _) eMid.symm (Iso.refl _) (by simp) (by simp) (by simp [F]))⟩
end TriangulatedTensor
end ComplementaryPairs
end Pretriangulated
/-! ### 3. Monoidal structure on `E D E` -/
namespace ObjectProperty
section TwoSidedIdemMonoidal
variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]

/-- If `e : 𝟙_ D ⟶ E` is an idempotent unit arrow and `leftIdemSubcat E A`, then `IsIso (e ▷ A)`. -/
theorem isIso_whiskerRight_of_mem_leftIdemSubcat {E : D} (e : 𝟙_ D ⟶ E) [IsIdempotentUnit e]
    {A : D} (hA : leftIdemSubcat E A) : IsIso (e ▷ A) := by
  obtain ⟨φ⟩ := hA
  have : IsIso (e ▷ (E ⊗ A)) := by
    rw [show e ▷ (E ⊗ A) = (α_ (𝟙_ D) E A).inv ≫ ((e ▷ E) ▷ A) ≫ (α_ E E A).hom by simp]
    infer_instance
  rw [show e ▷ A = (𝟙_ D ◁ φ.inv) ≫ (e ▷ (E ⊗ A)) ≫ (E ◁ φ.hom) by
    rw [whisker_exchange_assoc, ← whiskerLeft_comp, φ.inv_hom_id, whiskerLeft_id, Category.comp_id]]
  infer_instance

/-- If `e : 𝟙_ D ⟶ E` is an idempotent unit arrow and `rightIdemSubcat E A`, then
`IsIso (A ◁ e)`. -/
theorem isIso_whiskerLeft_of_mem_rightIdemSubcat {E : D} (e : 𝟙_ D ⟶ E) [IsIdempotentUnit e]
    {A : D} (hA : rightIdemSubcat E A) : IsIso (A ◁ e) := by
  obtain ⟨φ⟩ := hA
  have : IsIso ((A ⊗ E) ◁ e) := by
    rw [show (A ⊗ E) ◁ e = (α_ A E (𝟙_ D)).hom ≫ (A ◁ (E ◁ e)) ≫ (α_ A E E).inv by simp]
    infer_instance
  rw [show A ◁ e = (φ.inv ▷ 𝟙_ D) ≫ ((A ⊗ E) ◁ e) ≫ (φ.hom ▷ E) by
    rw [← whisker_exchange_assoc, ← comp_whiskerRight, φ.inv_hom_id, id_whiskerRight,
      Category.comp_id]]
  infer_instance

/-- If `c : E ⟶ 𝟙_ D` is an idempotent counit arrow and `leftIdemSubcat E A`, then
`IsIso (c ▷ A)`. -/
theorem isIso_whiskerRight_counit_of_mem_leftIdemSubcat {E : D} (c : E ⟶ 𝟙_ D)
    [IsIdempotentCounit c] {A : D} (hA : leftIdemSubcat E A) : IsIso (c ▷ A) := by
  obtain ⟨φ⟩ := hA
  have : IsIso (c ▷ (E ⊗ A)) := by
    rw [show c ▷ (E ⊗ A) = (α_ E E A).inv ≫ ((c ▷ E) ▷ A) ≫ (α_ (𝟙_ D) E A).hom by simp]
    infer_instance
  rw [show c ▷ A = (E ◁ φ.inv) ≫ (c ▷ (E ⊗ A)) ≫ (𝟙_ D ◁ φ.hom) by
    rw [whisker_exchange_assoc, ← whiskerLeft_comp, φ.inv_hom_id, whiskerLeft_id, Category.comp_id]]
  infer_instance

/-- If `c : E ⟶ 𝟙_ D` is an idempotent counit arrow and `rightIdemSubcat E A`, then
`IsIso (A ◁ c)`. -/
theorem isIso_whiskerLeft_counit_of_mem_rightIdemSubcat {E : D} (c : E ⟶ 𝟙_ D)
    [IsIdempotentCounit c] {A : D} (hA : rightIdemSubcat E A) : IsIso (A ◁ c) := by
  obtain ⟨φ⟩ := hA
  have : IsIso ((A ⊗ E) ◁ c) := by
    rw [show (A ⊗ E) ◁ c = (α_ A E E).hom ≫ (A ◁ (E ◁ c)) ≫ (α_ A E (𝟙_ D)).inv by simp]
    infer_instance
  rw [show A ◁ c = (φ.inv ▷ E) ≫ ((A ⊗ E) ◁ c) ≫ (φ.hom ▷ 𝟙_ D) by
    rw [← whisker_exchange_assoc, ← comp_whiskerRight, φ.inv_hom_id, id_whiskerRight,
      Category.comp_id]]
  infer_instance

/-- **Boyarchenko–Drinfeld monoidal structure on `E D E` (unital case)**: for any idempotent unit
arrow `e : 𝟙_ D ⟶ E`, `(twoSidedIdemSubcat E).FullSubcategory` carries a monoidal category
structure with monoidal unit `E`. -/
@[instance_reducible]
noncomputable def twoSidedIdemMonoidalOfUnit {E : D} (e : 𝟙_ D ⟶ E) [IsIdempotentUnit e] :
    MonoidalCategory (twoSidedIdemSubcat E).FullSubcategory where
  tensorObj X Y := ⟨X.obj ⊗ Y.obj, twoSidedIdemSubcat_prop_tensor X.property Y.property⟩
  whiskerLeft X _ _ f := ObjectProperty.homMk (X.obj ◁ f.hom)
  whiskerRight f Y := ObjectProperty.homMk (f.hom ▷ Y.obj)
  tensorHom f g := ObjectProperty.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := ⟨E, twoSidedIdemSubcat_self_of_isIdempotentUnit e⟩
  associator X Y Z := (twoSidedIdemSubcat E).isoMk (α_ X.obj Y.obj Z.obj)
  leftUnitor X := (twoSidedIdemSubcat E).isoMk <|
    (@asIso _ _ _ _ (e ▷ X.obj)
      (isIso_whiskerRight_of_mem_leftIdemSubcat e (twoSidedIdemSubcat_left X.property))).symm ≪≫
      λ_ X.obj
  rightUnitor X := (twoSidedIdemSubcat E).isoMk <|
    (@asIso _ _ _ _ (X.obj ◁ e)
      (isIso_whiskerLeft_of_mem_rightIdemSubcat e (twoSidedIdemSubcat_right X.property))).symm ≪≫
      ρ_ X.obj
  tensorHom_def f g := ObjectProperty.hom_ext _ (MonoidalCategory.tensorHom_def f.hom g.hom)
  id_tensorHom_id X Y := ObjectProperty.hom_ext _ (MonoidalCategory.id_tensorHom_id X.obj Y.obj)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    ObjectProperty.hom_ext _ (MonoidalCategory.tensorHom_comp_tensorHom f₁.hom f₂.hom g₁.hom g₂.hom)
  whiskerLeft_id X Y := ObjectProperty.hom_ext _ (MonoidalCategory.whiskerLeft_id X.obj Y.obj)
  id_whiskerRight X Y := ObjectProperty.hom_ext _ (MonoidalCategory.id_whiskerRight X.obj Y.obj)
  associator_naturality f₁ f₂ f₃ :=
    ObjectProperty.hom_ext _ (MonoidalCategory.associator_naturality f₁.hom f₂.hom f₃.hom)
  leftUnitor_naturality {X Y} f := ObjectProperty.hom_ext _ <| by
    have := isIso_whiskerRight_of_mem_leftIdemSubcat e (twoSidedIdemSubcat_left X.property)
    have := isIso_whiskerRight_of_mem_leftIdemSubcat e (twoSidedIdemSubcat_left Y.property)
    dsimp; simp only [isoMk_hom, homMk_hom, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc]
    rw [← cancel_epi (e ▷ X.obj), ← whisker_exchange_assoc, IsIso.hom_inv_id_assoc,
      leftUnitor_naturality, IsIso.hom_inv_id_assoc]
  rightUnitor_naturality {X Y} f := ObjectProperty.hom_ext _ <| by
    have := isIso_whiskerLeft_of_mem_rightIdemSubcat e (twoSidedIdemSubcat_right X.property)
    have := isIso_whiskerLeft_of_mem_rightIdemSubcat e (twoSidedIdemSubcat_right Y.property)
    dsimp; simp only [isoMk_hom, homMk_hom, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc]
    rw [← cancel_epi (X.obj ◁ e), whisker_exchange_assoc, IsIso.hom_inv_id_assoc,
      rightUnitor_naturality, IsIso.hom_inv_id_assoc]
  pentagon W X Y Z := ObjectProperty.hom_ext _ (MonoidalCategory.pentagon W.obj X.obj Y.obj Z.obj)
  triangle X Y := ObjectProperty.hom_ext _ <| by
    have := isIso_whiskerRight_of_mem_leftIdemSubcat e (twoSidedIdemSubcat_left Y.property)
    have := isIso_whiskerLeft_of_mem_rightIdemSubcat e (twoSidedIdemSubcat_right X.property)
    dsimp; simp only [isoMk_hom, homMk_hom, Iso.trans_hom, Iso.symm_hom, asIso_inv]
    rw [← cancel_epi ((X.obj ◁ e) ▷ Y.obj), associator_naturality_middle_assoc,
      ← whiskerLeft_comp, IsIso.hom_inv_id_assoc, triangle, ← comp_whiskerRight,
      IsIso.hom_inv_id_assoc]

/-- **Boyarchenko–Drinfeld monoidal structure on `E D E` (counital case)**: for any idempotent
counit arrow `c : E ⟶ 𝟙_ D`, `(twoSidedIdemSubcat E).FullSubcategory` carries a monoidal category
structure with monoidal unit `E`. -/
@[instance_reducible]
noncomputable def twoSidedIdemMonoidalOfCounit {E : D} (c : E ⟶ 𝟙_ D) [IsIdempotentCounit c] :
    MonoidalCategory (twoSidedIdemSubcat E).FullSubcategory where
  tensorObj X Y := ⟨X.obj ⊗ Y.obj, twoSidedIdemSubcat_prop_tensor X.property Y.property⟩
  whiskerLeft X _ _ f := ObjectProperty.homMk (X.obj ◁ f.hom)
  whiskerRight f Y := ObjectProperty.homMk (f.hom ▷ Y.obj)
  tensorHom f g := ObjectProperty.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := ⟨E, twoSidedIdemSubcat_self_of_isIdempotentCounit c⟩
  associator X Y Z := (twoSidedIdemSubcat E).isoMk (α_ X.obj Y.obj Z.obj)
  leftUnitor X := (twoSidedIdemSubcat E).isoMk <|
    @asIso _ _ _ _ (c ▷ X.obj)
      (isIso_whiskerRight_counit_of_mem_leftIdemSubcat c (twoSidedIdemSubcat_left X.property)) ≪≫
      λ_ X.obj
  rightUnitor X := (twoSidedIdemSubcat E).isoMk <|
    @asIso _ _ _ _ (X.obj ◁ c)
      (isIso_whiskerLeft_counit_of_mem_rightIdemSubcat c (twoSidedIdemSubcat_right X.property)) ≪≫
      ρ_ X.obj
  tensorHom_def f g := ObjectProperty.hom_ext _ (MonoidalCategory.tensorHom_def f.hom g.hom)
  id_tensorHom_id X Y := ObjectProperty.hom_ext _ (MonoidalCategory.id_tensorHom_id X.obj Y.obj)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    ObjectProperty.hom_ext _ (MonoidalCategory.tensorHom_comp_tensorHom f₁.hom f₂.hom g₁.hom g₂.hom)
  whiskerLeft_id X Y := ObjectProperty.hom_ext _ (MonoidalCategory.whiskerLeft_id X.obj Y.obj)
  id_whiskerRight X Y := ObjectProperty.hom_ext _ (MonoidalCategory.id_whiskerRight X.obj Y.obj)
  associator_naturality f₁ f₂ f₃ :=
    ObjectProperty.hom_ext _ (MonoidalCategory.associator_naturality f₁.hom f₂.hom f₃.hom)
  leftUnitor_naturality {X Y} f := ObjectProperty.hom_ext _ <| by
    dsimp; simp only [isoMk_hom, homMk_hom, Iso.trans_hom, asIso_hom, Category.assoc]
    rw [whisker_exchange_assoc, leftUnitor_naturality]
  rightUnitor_naturality {X Y} f := ObjectProperty.hom_ext _ <| by
    dsimp; simp only [isoMk_hom, homMk_hom, Iso.trans_hom, asIso_hom, Category.assoc]
    rw [← whisker_exchange_assoc, rightUnitor_naturality]
  pentagon W X Y Z := ObjectProperty.hom_ext _ (MonoidalCategory.pentagon W.obj X.obj Y.obj Z.obj)
  triangle X Y := ObjectProperty.hom_ext _ <| by
    dsimp; simp only [isoMk_hom, homMk_hom, Iso.trans_hom, asIso_hom]
    rw [whiskerLeft_comp, ← Category.assoc, ← associator_naturality_middle, Category.assoc,
      triangle, comp_whiskerRight]
end TwoSidedIdemMonoidal
end ObjectProperty
/-! ### 4. Cohomology of complementary idempotents -/
namespace Pretriangulated
section Cohomology
variable {D : Type u₁} [Category.{v₁} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
  [∀ X : D, (tensorLeft X).CommShift ℤ] [∀ X : D, (tensorRight X).CommShift ℤ]
  [∀ X : D, (tensorRight X).IsTriangulated]
private lemma hom_shift_eq_zero_of_distTriang {T S : D}
    {eps : T ⟶ 𝟙_ D} {η : 𝟙_ D ⟶ S} {δ : S ⟶ T⟦(1 : ℤ)⟧}
    (ht : Triangle.mk eps η δ ∈ distTriang D) (hST : IsZero (S ⊗ T)) (hTS : IsZero (T ⊗ S))
    (n : ℤ) (f : T ⟶ S⟦n⟧) : f = 0 := by
  have hTSn : IsZero (T ⊗ (S⟦n⟧)) :=
    ((shiftFunctor D n).map_isZero hTS).of_iso (((tensorLeft T).commShiftIso n).app S)
  have hiso : IsIso (η ▷ (S⟦n⟧)) :=
    (Triangle.isZero₁_iff_isIso₂ ((tensorRight (S⟦n⟧)).mapTriangle.obj (Triangle.mk eps η δ))
      ((tensorRight (S⟦n⟧)).map_distinguished _ ht)).mp hTSn
  have h0 : (𝟙_ D ◁ f) ≫ (η ▷ (S⟦n⟧)) = 0 := by
    rw [whisker_exchange, hST.eq_of_src (S ◁ f) 0, comp_zero]
  have h1 : 𝟙_ D ◁ f = 0 := (cancel_mono (η ▷ (S⟦n⟧))).mp (h0.trans zero_comp.symm)
  have h2 : (λ_ T).inv ≫ (𝟙_ D ◁ f) ≫ (λ_ (S⟦n⟧)).hom = f := by
    rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [← h2, h1, zero_comp, comp_zero]

/-- **Hogancamp shifted orthogonality**: for any complementary idempotent pair `(T, S)` and any
`n : ℤ`, every morphism `T ⟶ S⟦n⟧` vanishes. -/
theorem IsComplementaryIdempotentPair.hom_shift_eq_zero {T S : D}
    [hTS : IsComplementaryIdempotentPair T S] (n : ℤ) (f : T ⟶ S⟦n⟧) : f = 0 :=
  let ⟨_, _, _, ht⟩ := hTS.exists_distTriang
  hom_shift_eq_zero_of_distTriang ht hTS.isZero_right_tensor_left hTS.isZero_left_tensor_right n f

/-- For a complementary idempotent pair `(T, S)` and `n : ℤ`, `T ⟶ S⟦n⟧` is a subsingleton. -/
instance IsComplementaryIdempotentPair.instSubsingletonHomShift {T S : D}
    [IsComplementaryIdempotentPair T S] (n : ℤ) : Subsingleton (T ⟶ S⟦n⟧) :=
  ⟨fun f g ↦ (hom_shift_eq_zero n f).trans (hom_shift_eq_zero n g).symm⟩

/-- For a complementary idempotent pair `(T, S)`, every morphism `T ⟶ S` vanishes. -/
theorem IsComplementaryIdempotentPair.hom_eq_zero {T S : D}
    [hTS : IsComplementaryIdempotentPair T S] (f : T ⟶ S) : f = 0 := by
  have h0 := hTS.hom_shift_eq_zero 0 (f ≫ (shiftFunctorZero D ℤ).inv.app S)
  rw [← cancel_mono ((shiftFunctorZero D ℤ).inv.app S), h0, zero_comp]

/-- For a complementary idempotent pair `(T, S)`, `T ⟶ S` is a subsingleton. -/
instance IsComplementaryIdempotentPair.instSubsingletonHom {T S : D}
    [IsComplementaryIdempotentPair T S] : Subsingleton (T ⟶ S) :=
  ⟨fun f g ↦ (hom_eq_zero f).trans (hom_eq_zero g).symm⟩

/-- Postcomposition with `eps` is bijective on `(T ⟶ T)` for an idempotent triangle. -/
theorem IsComplementaryIdempotentPair.homSelfHomUnit_bijective {T S : D}
    {eps : T ⟶ 𝟙_ D} {η : 𝟙_ D ⟶ S} {δ : S ⟶ T⟦(1 : ℤ)⟧}
    (ht : Triangle.mk eps η δ ∈ distTriang D) (hST : IsZero (S ⊗ T)) (hTS : IsZero (T ⊗ S)) :
    Function.Bijective (fun g : T ⟶ T ↦ g ≫ eps) := by
  have h0 := hom_shift_eq_zero_of_distTriang ht hST hTS
  refine ⟨fun g₁ g₂ hg ↦ ?_, fun h ↦ ?_⟩
  · dsimp at hg
    have hd : (g₁ - g₂) ≫ (Triangle.mk eps η δ).mor₁ = 0 := by
      change (g₁ - g₂) ≫ eps = 0; rw [Preadditive.sub_comp, sub_eq_zero]; exact hg
    obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ ht) (g₁ - g₂) hd
    exact sub_eq_zero.mp (hk.trans ((h0 (-1) k) ▸ zero_comp))
  · have hzero : h ≫ (Triangle.mk eps η δ).mor₂ = 0 :=
      (cancel_mono ((shiftFunctorZero D ℤ).inv.app S)).mp
        ((h0 0 ((h ≫ η) ≫ (shiftFunctorZero D ℤ).inv.app S)).trans zero_comp.symm)
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ ht h hzero
    exact ⟨g, hg.symm⟩

/-- **Hogancamp left endomorphism cohomology**: postcomposition with `eps` defines an additive
equivalence `(T ⟶ T) ≃+ (T ⟶ 𝟙_ D)`. -/
noncomputable def IsComplementaryIdempotentPair.homSelfAddEquivHomUnit {T S : D}
    {eps : T ⟶ 𝟙_ D} {η : 𝟙_ D ⟶ S} {δ : S ⟶ T⟦(1 : ℤ)⟧}
    (ht : Triangle.mk eps η δ ∈ distTriang D) (hST : IsZero (S ⊗ T)) (hTS : IsZero (T ⊗ S)) :
    (T ⟶ T) ≃+ (T ⟶ 𝟙_ D) :=
  { Equiv.ofBijective (fun g : T ⟶ T ↦ g ≫ eps)
      (IsComplementaryIdempotentPair.homSelfHomUnit_bijective ht hST hTS) with
    map_add' := fun g₁ g₂ ↦ Preadditive.add_comp _ _ _ g₁ g₂ eps }

/-- Precomposition with `η` is bijective on `(S ⟶ S)` for an idempotent triangle. -/
theorem IsComplementaryIdempotentPair.homSelfUnitHom_bijective {T S : D}
    {eps : T ⟶ 𝟙_ D} {η : 𝟙_ D ⟶ S} {δ : S ⟶ T⟦(1 : ℤ)⟧}
    (ht : Triangle.mk eps η δ ∈ distTriang D) (hST : IsZero (S ⊗ T)) (hTS : IsZero (T ⊗ S)) :
    Function.Bijective (fun g : S ⟶ S ↦ η ≫ g) := by
  have h0 := hom_shift_eq_zero_of_distTriang ht hST hTS
  refine ⟨fun g₁ g₂ hg ↦ ?_, fun h ↦ ?_⟩
  · dsimp at hg
    have hd : (Triangle.mk eps η δ).mor₂ ≫ (g₁ - g₂) = 0 := by
      change η ≫ (g₁ - g₂) = 0; rw [Preadditive.comp_sub, sub_eq_zero]; exact hg
    obtain ⟨k, hk⟩ := Triangle.yoneda_exact₃ _ ht (g₁ - g₂) hd
    let E := shiftEquiv D (1 : ℤ)
    have hmap0 : E.inverse.map k = 0 := (cancel_epi (E.unitIso.hom.app T)).mp
      ((h0 (-1) (E.unitIso.hom.app T ≫ E.inverse.map k)).trans comp_zero.symm)
    have hk0 : k = 0 := E.inverse.map_injective (hmap0.trans (Functor.map_zero E.inverse _ _).symm)
    exact sub_eq_zero.mp (hk.trans (hk0 ▸ comp_zero))
  · have hzero : (Triangle.mk eps η δ).mor₁ ≫ h = 0 :=
      (cancel_mono ((shiftFunctorZero D ℤ).inv.app S)).mp
        ((h0 0 ((eps ≫ h) ≫ (shiftFunctorZero D ℤ).inv.app S)).trans zero_comp.symm)
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ ht h hzero
    exact ⟨g, hg.symm⟩

/-- **Hogancamp right endomorphism cohomology**: precomposition with `η` defines an additive
equivalence `(S ⟶ S) ≃+ (𝟙_ D ⟶ S)`. -/
noncomputable def IsComplementaryIdempotentPair.homSelfAddEquivUnitHom {T S : D}
    {eps : T ⟶ 𝟙_ D} {η : 𝟙_ D ⟶ S} {δ : S ⟶ T⟦(1 : ℤ)⟧}
    (ht : Triangle.mk eps η δ ∈ distTriang D) (hST : IsZero (S ⊗ T)) (hTS : IsZero (T ⊗ S)) :
    (S ⟶ S) ≃+ (𝟙_ D ⟶ S) :=
  { Equiv.ofBijective (fun g : S ⟶ S ↦ η ≫ g)
      (IsComplementaryIdempotentPair.homSelfUnitHom_bijective ht hST hTS) with
    map_add' := fun g₁ g₂ ↦ Preadditive.comp_add _ _ _ η g₁ g₂ }

/-- Evaluation of `homSelfAddEquivHomUnit` is postcomposition with `eps`. -/
@[simp] theorem IsComplementaryIdempotentPair.homSelfAddEquivHomUnit_apply {T S : D}
    {eps : T ⟶ 𝟙_ D} {η : 𝟙_ D ⟶ S} {δ : S ⟶ T⟦(1 : ℤ)⟧}
    (ht : Triangle.mk eps η δ ∈ distTriang D) (hST : IsZero (S ⊗ T)) (hTS : IsZero (T ⊗ S))
    (g : T ⟶ T) : (homSelfAddEquivHomUnit ht hST hTS) g = g ≫ eps := by
  let _ := (inferInstance : ∀ X : D, (tensorRight X).IsTriangulated); rfl

/-- Evaluation of `homSelfAddEquivUnitHom` is precomposition with `η`. -/
@[simp] theorem IsComplementaryIdempotentPair.homSelfAddEquivUnitHom_apply {T S : D}
    {eps : T ⟶ 𝟙_ D} {η : 𝟙_ D ⟶ S} {δ : S ⟶ T⟦(1 : ℤ)⟧}
    (ht : Triangle.mk eps η δ ∈ distTriang D) (hST : IsZero (S ⊗ T)) (hTS : IsZero (T ⊗ S))
    (g : S ⟶ S) : (homSelfAddEquivUnitHom ht hST hTS) g = η ≫ g := by
  let _ := (inferInstance : ∀ X : D, (tensorRight X).IsTriangulated); rfl
end Cohomology
end Pretriangulated
/-! ### 5. Actions and semiorthogonal decompositions -/
namespace ObjectProperty
/-- The essential image `F.essImage` of a shift-commuting functor `F` is stable under shifts. -/
instance instIsStableUnderShiftEssImage {C : Type*} [Category* C] {D : Type*} [Category* D]
    {A : Type*} [AddMonoid A] [HasShift C A] [HasShift D A] (F : C ⥤ D) [Functor.CommShift F A] :
    F.essImage.IsStableUnderShift A where
  isStableUnderShiftBy a :=
    { le_shift := fun _ ⟨X, ⟨e⟩⟩ ↦
        ⟨X⟦a⟧, ⟨(F.commShiftIso a).app X ≪≫ (shiftFunctor D a).mapIso e⟩⟩ }
section EndofunctorActionSOD
open Pretriangulated
attribute [local instance] endofunctorMonoidalCategory
section DirectEndofunctor
variable {M : Type u₂} [Category.{v₂} M] [HasZeroObject M] [HasShift M ℤ] [Preadditive M]
  [∀ n : ℤ, (shiftFunctor M n).Additive] [Pretriangulated M]
/-- Orthogonality for complementary endofunctors on `M`: if `S ⊗ T` and `T ⊗ S` are zero in
`M ⥤ M` and `T ⟶ 𝟭 M ⟶ S` sits in pointwise distinguished triangles in `M`, then
`(S.essImage, T.essImage)` is a semiorthogonal pair. -/
theorem isSemiorthogonalPair_essImage_of_endofunctor {T S : M ⥤ M}
    (hST : IsZero (S ⊗ T)) (hTS : IsZero (T ⊗ S)) (eps : T ⟶ 𝟙_ (M ⥤ M))
    (η : 𝟙_ (M ⥤ M) ⟶ S) (δ : ∀ X : M, S.obj X ⟶ (T.obj X)⟦(1 : ℤ)⟧)
    (hTri : ∀ X : M, Triangle.mk (eps.app X) (η.app X) (δ X) ∈ distTriang M) :
    IsSemiorthogonalPair S.essImage T.essImage where
  hom_eq_zero {X Y} hTX hSY f := by
    obtain ⟨X₀, ⟨eX⟩⟩ := hTX; obtain ⟨Y₀, ⟨eY⟩⟩ := hSY
    suffices hcore : eX.hom ≫ f ≫ eY.inv = 0 by
      rw [← cancel_epi eX.hom, ← cancel_mono eY.inv, Category.assoc, hcore, comp_zero, zero_comp]
    have hTS0 : IsZero (T.obj (S.obj Y₀)) := ((evaluation M M).obj Y₀).map_isZero hST
    have hST0 : IsZero (S.obj (T.obj X₀)) := ((evaluation M M).obj X₀).map_isZero hTS
    have hiso : IsIso (η.app (S.obj Y₀)) :=
      (Triangle.isZero₁_iff_isIso₂ _ (hTri (S.obj Y₀))).mp hTS0
    have hnat : (eX.hom ≫ f ≫ eY.inv) ≫ η.app (S.obj Y₀) =
        η.app (T.obj X₀) ≫ S.map (eX.hom ≫ f ≫ eY.inv) := η.naturality (eX.hom ≫ f ≫ eY.inv)
    rw [hST0.eq_of_tgt (η.app (T.obj X₀)) 0, zero_comp] at hnat
    exact (cancel_mono (η.app (S.obj Y₀))).mp (hnat.trans zero_comp.symm)

/-- **Semiorthogonal decomposition from complementary endofunctors**: on a pretriangulated
category `M`, endofunctors `T, S : M ⥤ M` with `IsZero (S ⊗ T)`, `IsZero (T ⊗ S)`, and a
pointwise distinguished triangle `T.obj X ⟶ X ⟶ S.obj X ⟶ (T.obj X)⟦1⟧` induce
`IsSemiorthogonalDecomposition S.essImage T.essImage`. -/
theorem isSemiorthogonalDecomposition_essImage_of_endofunctor {T S : M ⥤ M}
    (hST : IsZero (S ⊗ T)) (hTS : IsZero (T ⊗ S)) (eps : T ⟶ 𝟙_ (M ⥤ M))
    (η : 𝟙_ (M ⥤ M) ⟶ S) (δ : ∀ X : M, S.obj X ⟶ (T.obj X)⟦(1 : ℤ)⟧)
    (hTri : ∀ X : M, Triangle.mk (eps.app X) (η.app X) (δ X) ∈ distTriang M) :
    IsSemiorthogonalDecomposition S.essImage T.essImage where
  toIsSemiorthogonalPair := isSemiorthogonalPair_essImage_of_endofunctor hST hTS eps η δ hTri
  exists_distTriang X :=
    ⟨T.obj X, S.obj X, eps.app X, η.app X, δ X, T.obj_mem_essImage X, S.obj_mem_essImage X, hTri X⟩
section ComplementaryEndofunctors
variable {T S : M ⥤ M} (hST : IsZero (S ⊗ T)) (hTS : IsZero (T ⊗ S))
  (eps : T ⟶ 𝟙_ (M ⥤ M)) (η : 𝟙_ (M ⥤ M) ⟶ S)
  (δ : ∀ X : M, S.obj X ⟶ (T.obj X)⟦(1 : ℤ)⟧)
  (hTri : ∀ X : M, Triangle.mk (eps.app X) (η.app X) (δ X) ∈ distTriang M)
include hST hTS eps η δ hTri
/-- For complementary endofunctors `(T, S)` on `M` with `[Functor.CommShift T ℤ]`, the left SOD
factor `S.essImage` is a thick triangulated subcategory of `M`. -/
theorem isThick_essImage_left_of_endofunctor [Functor.CommShift T ℤ] : S.essImage.IsThick := by
  have := isSemiorthogonalDecomposition_essImage_of_endofunctor hST hTS eps η δ hTri
  have : S.essImage.IsTriangulated :=
    (eq_rightOrthogonal_of_isSemiorthogonalDecomposition S.essImage T.essImage).symm ▸ inferInstance
  exact isThick_left_of_isSemiorthogonalDecomposition S.essImage T.essImage

/-- For shift-commuting complementary endofunctors `(T, S)` on `M`, the right SOD factor
`T.essImage` is a thick triangulated subcategory of `M`. -/
theorem isThick_essImage_right_of_endofunctor [Functor.CommShift S ℤ] [Functor.CommShift T ℤ] :
    T.essImage.IsThick := by
  have := isSemiorthogonalDecomposition_essImage_of_endofunctor hST hTS eps η δ hTri
  have : T.essImage.IsTriangulated :=
    (eq_leftOrthogonal_of_isSemiorthogonalDecomposition S.essImage T.essImage).symm ▸ inferInstance
  exact isThick_right_of_isSemiorthogonalDecomposition S.essImage T.essImage

/-- For complementary endofunctors `(T, S)` on `M` with `[Functor.CommShift T ℤ]`, `S.essImage`
equals its own thick closure. -/
theorem thickClosure_essImage_left_of_endofunctor [Functor.CommShift T ℤ] :
    S.essImage.thickClosure = S.essImage :=
  have := isThick_essImage_left_of_endofunctor hST hTS eps η δ hTri
  thickClosure_eq_self S.essImage

/-- For shift-commuting complementary endofunctors `(T, S)` on `M`, `T.essImage` equals its own
thick closure. -/
theorem thickClosure_essImage_right_of_endofunctor [Functor.CommShift S ℤ] [Functor.CommShift T ℤ] :
    T.essImage.thickClosure = T.essImage :=
  have := isThick_essImage_right_of_endofunctor hST hTS eps η δ hTri
  thickClosure_eq_self T.essImage

/-- **Thick-closure semiorthogonal decomposition from complementary endofunctors**: shift-commuting
complementary endofunctors `(T, S)` on `M` induce
`IsSemiorthogonalDecomposition S.essImage.thickClosure T.essImage.thickClosure`. -/
theorem isSemiorthogonalDecomposition_thickClosure_essImage_of_endofunctor
    [Functor.CommShift S ℤ] [Functor.CommShift T ℤ] :
    IsSemiorthogonalDecomposition S.essImage.thickClosure T.essImage.thickClosure := by
  rw [thickClosure_essImage_left_of_endofunctor hST hTS eps η δ hTri,
    thickClosure_essImage_right_of_endofunctor hST hTS eps η δ hTri]
  exact isSemiorthogonalDecomposition_essImage_of_endofunctor hST hTS eps η δ hTri
section ShiftProjections
variable [Functor.CommShift S ℤ] [Functor.CommShift T ℤ]
/-- Canonical isomorphism between the chosen SOD decomposition triangle of `X` for
`(S.essImage, T.essImage)` and `Triangle.mk (eps.app X) (η.app X) (δ X)` over `𝟙 X`. -/
noncomputable def sodTriangleIsoOfEndofunctor (X : M) :
    @sodTriangle M _ _ _ _ _ _ S.essImage T.essImage
      (isSemiorthogonalDecomposition_essImage_of_endofunctor hST hTS eps η δ hTri) X ≅
      Triangle.mk (eps.app X) (η.app X) (δ X) :=
  let hSOD := isSemiorthogonalDecomposition_essImage_of_endofunctor hST hTS eps η δ hTri
  @sodUniqueTriangleIso M _ _ _ _ _ _ S.essImage T.essImage hSOD.toIsSemiorthogonalPair _ _ _ _
    (@sodTriangle_distinguished M _ _ _ _ _ _ S.essImage T.essImage hSOD X) (hTri X)
    (@sodRightObj_prop M _ _ _ _ _ _ S.essImage T.essImage hSOD X)
    (@sodLeftObj_prop M _ _ _ _ _ _ S.essImage T.essImage hSOD X)
    (T.obj_mem_essImage X) (S.obj_mem_essImage X) (Iso.refl X)

private lemma sodTriangleMorphism_hom₁_eq_map {X Y : M} (f : X ⟶ Y) :
    ((@sodTriangleMorphism M _ _ _ _ _ _ S.essImage T.essImage
      (isSemiorthogonalPair_essImage_of_endofunctor hST hTS eps η δ hTri) _ _ _ _
      (hTri X) (hTri Y) (T.obj_mem_essImage X) (S.obj_mem_essImage Y) f).hom₁ :
      T.obj X ⟶ T.obj Y) = T.map f := by
  have := isSemiorthogonalPair_essImage_of_endofunctor hST hTS eps η δ hTri
  let ψ := sodTriangleMorphism S.essImage T.essImage (hTri X) (hTri Y)
    (T.obj_mem_essImage X) (S.obj_mem_essImage Y) f
  let g₁ : T.obj X ⟶ T.obj Y := ψ.hom₁
  have hψ₂ : (ψ.hom₂ : X ⟶ Y) = f := sodTriangleMorphism_hom₂ S.essImage T.essImage
    (hTri X) (hTri Y) (T.obj_mem_essImage X) (S.obj_mem_essImage Y) f
  have hcomm₁ : eps.app X ≫ (ψ.hom₂ : X ⟶ Y) = g₁ ≫ eps.app Y := ψ.comm₁
  have hnat₁ : T.map f ≫ eps.app Y = eps.app X ≫ f := eps.naturality f
  have hcomm : g₁ ≫ eps.app Y = T.map f ≫ eps.app Y :=
    hcomm₁.symm.trans ((congrArg (eps.app X ≫ ·) hψ₂).trans hnat₁.symm)
  have hd : (g₁ - T.map f) ≫ (Triangle.mk (eps.app Y) (η.app Y) (δ Y)).mor₁ = 0 :=
    (Preadditive.sub_comp _ _ _).trans (sub_eq_zero.mpr hcomm)
  obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ (hTri Y)) (g₁ - T.map f) hd
  have hk0 : k = 0 := IsSemiorthogonalPair.eq_zero (T.obj_mem_essImage X)
    ((S.essImage.prop_shift_iff_of_isStableUnderShift (S.obj Y) (-1 : ℤ)).mpr
      (S.obj_mem_essImage Y)) k
  exact sub_eq_zero.mp (hk.trans (hk0 ▸ zero_comp))

private lemma sodTriangleMorphism_hom₃_eq_map {X Y : M} (f : X ⟶ Y) :
    ((@sodTriangleMorphism M _ _ _ _ _ _ S.essImage T.essImage
      (isSemiorthogonalPair_essImage_of_endofunctor hST hTS eps η δ hTri) _ _ _ _
      (hTri X) (hTri Y) (T.obj_mem_essImage X) (S.obj_mem_essImage Y) f).hom₃ :
      S.obj X ⟶ S.obj Y) = S.map f := by
  have := isSemiorthogonalPair_essImage_of_endofunctor hST hTS eps η δ hTri
  let ψ := sodTriangleMorphism S.essImage T.essImage (hTri X) (hTri Y)
    (T.obj_mem_essImage X) (S.obj_mem_essImage Y) f
  let g₃ : S.obj X ⟶ S.obj Y := ψ.hom₃
  have hψ₂ : (ψ.hom₂ : X ⟶ Y) = f := sodTriangleMorphism_hom₂ S.essImage T.essImage
    (hTri X) (hTri Y) (T.obj_mem_essImage X) (S.obj_mem_essImage Y) f
  have hcomm₂ : η.app X ≫ g₃ = (ψ.hom₂ : X ⟶ Y) ≫ η.app Y := ψ.comm₂
  have hnat₂ : f ≫ η.app Y = η.app X ≫ S.map f := η.naturality f
  have hcomm : η.app X ≫ g₃ = η.app X ≫ S.map f :=
    hcomm₂.trans ((congrArg (· ≫ η.app Y) hψ₂).trans hnat₂)
  have hd : (Triangle.mk (eps.app X) (η.app X) (δ X)).mor₂ ≫ (g₃ - S.map f) = 0 :=
    (Preadditive.comp_sub _ _ _).trans (sub_eq_zero.mpr hcomm)
  obtain ⟨k, hk⟩ := Triangle.yoneda_exact₃ _ (hTri X) (g₃ - S.map f) hd
  have hk0 : k = 0 := IsSemiorthogonalPair.eq_zero
    ((T.essImage.prop_shift_iff_of_isStableUnderShift (T.obj X) (1 : ℤ)).mpr
      (T.obj_mem_essImage X))
    (S.obj_mem_essImage Y) k
  exact sub_eq_zero.mp (hk.trans (hk0 ▸ comp_zero))

private lemma sodTriangleIsoOfEndofunctor_comm {X Y : M} (f : X ⟶ Y) :
    let hSOD := isSemiorthogonalDecomposition_essImage_of_endofunctor hST hTS eps η δ hTri
    @sodTriangleMorphism M _ _ _ _ _ _ S.essImage T.essImage hSOD.toIsSemiorthogonalPair _ _ _ _
        (@sodTriangle_distinguished M _ _ _ _ _ _ S.essImage T.essImage hSOD X)
        (@sodTriangle_distinguished M _ _ _ _ _ _ S.essImage T.essImage hSOD Y)
        (@sodRightObj_prop M _ _ _ _ _ _ S.essImage T.essImage hSOD X)
        (@sodLeftObj_prop M _ _ _ _ _ _ S.essImage T.essImage hSOD Y) f ≫
      (sodTriangleIsoOfEndofunctor hST hTS eps η δ hTri Y).hom =
      (sodTriangleIsoOfEndofunctor hST hTS eps η δ hTri X).hom ≫
      @sodTriangleMorphism M _ _ _ _ _ _ S.essImage T.essImage hSOD.toIsSemiorthogonalPair _ _ _ _
        (hTri X) (hTri Y) (T.obj_mem_essImage X) (S.obj_mem_essImage Y) f := by
  have hSOD := isSemiorthogonalDecomposition_essImage_of_endofunctor hST hTS eps η δ hTri
  let hDX := sodTriangle_distinguished S.essImage T.essImage X
  let hDY := sodTriangle_distinguished S.essImage T.essImage Y
  let φ := sodTriangleMorphism S.essImage T.essImage hDX hDY
    (sodRightObj_prop _ _ X) (sodLeftObj_prop _ _ Y) f
  let ψ := sodTriangleMorphism S.essImage T.essImage (hTri X) (hTri Y)
    (T.obj_mem_essImage X) (S.obj_mem_essImage Y) f
  let ΦX := sodTriangleIsoOfEndofunctor hST hTS eps η δ hTri X
  let ΦY := sodTriangleIsoOfEndofunctor hST hTS eps η δ hTri Y
  have hΦX₂ : (ΦX.hom.hom₂ : X ⟶ X) = 𝟙 X :=
    sodUniqueTriangleIso_hom_hom₂ S.essImage T.essImage hDX (hTri X) _ _ _ _ (Iso.refl X)
  have hΦY₂ : (ΦY.hom.hom₂ : Y ⟶ Y) = 𝟙 Y :=
    sodUniqueTriangleIso_hom_hom₂ S.essImage T.essImage hDY (hTri Y) _ _ _ _ (Iso.refl Y)
  have hL : (φ ≫ ΦY.hom).hom₂ = f :=
    (congrArg₂ (· ≫ ·) (sodTriangleMorphism_hom₂ S.essImage T.essImage hDX hDY _ _ f) hΦY₂).trans
      (Category.comp_id f)
  have hR : (ΦX.hom ≫ ψ).hom₂ = f :=
    (congrArg₂ (· ≫ ·) hΦX₂
      (sodTriangleMorphism_hom₂ S.essImage T.essImage (hTri X) (hTri Y) _ _ f)).trans
      (Category.id_comp f)
  exact (eq_sodTriangleMorphism S.essImage T.essImage hDX (hTri Y) (sodRightObj_prop _ _ X)
    (S.obj_mem_essImage Y) (φ ≫ ΦY.hom) hL).trans
    (eq_sodTriangleMorphism S.essImage T.essImage hDX (hTri Y) (sodRightObj_prop _ _ X)
      (S.obj_mem_essImage Y) (ΦX.hom ≫ ψ) hR).symm

/-- Naturality of the first vertex of `sodTriangleIsoOfEndofunctor` with respect to `T`. -/
theorem sodTriangleIsoOfEndofunctor_hom₁_naturality {X Y : M} (f : X ⟶ Y) :
    ((@sodRightProj M _ _ _ _ _ _ S.essImage T.essImage
        (isThick_essImage_left_of_endofunctor hST hTS eps η δ hTri).toIsTriangulated
        (isThick_essImage_right_of_endofunctor hST hTS eps η δ hTri).toIsTriangulated
        (isSemiorthogonalDecomposition_essImage_of_endofunctor hST hTS eps η δ hTri) ⋙
      T.essImage.ι).map f) ≫
      (Triangle.π₁.mapIso (sodTriangleIsoOfEndofunctor hST hTS eps η δ hTri Y)).hom =
      (Triangle.π₁.mapIso (sodTriangleIsoOfEndofunctor hST hTS eps η δ hTri X)).hom ≫
        T.map f :=
  (congrArg TriangleMorphism.hom₁
    (sodTriangleIsoOfEndofunctor_comm hST hTS eps η δ hTri f)).trans
    (congrArg _ (sodTriangleMorphism_hom₁_eq_map hST hTS eps η δ hTri f))

/-- Naturality of the third vertex of `sodTriangleIsoOfEndofunctor` with respect to `S`. -/
theorem sodTriangleIsoOfEndofunctor_hom₃_naturality {X Y : M} (f : X ⟶ Y) :
    ((@sodLeftProj M _ _ _ _ _ _ S.essImage T.essImage
        (isThick_essImage_left_of_endofunctor hST hTS eps η δ hTri).toIsTriangulated
        (isThick_essImage_right_of_endofunctor hST hTS eps η δ hTri).toIsTriangulated
        (isSemiorthogonalDecomposition_essImage_of_endofunctor hST hTS eps η δ hTri) ⋙
      S.essImage.ι).map f) ≫
      (Triangle.π₃.mapIso (sodTriangleIsoOfEndofunctor hST hTS eps η δ hTri Y)).hom =
      (Triangle.π₃.mapIso (sodTriangleIsoOfEndofunctor hST hTS eps η δ hTri X)).hom ≫
        S.map f :=
  (congrArg TriangleMorphism.hom₃
    (sodTriangleIsoOfEndofunctor_comm hST hTS eps η δ hTri f)).trans
    (congrArg _ (sodTriangleMorphism_hom₃_eq_map hST hTS eps η δ hTri f))

/-- **Right SOD projection isomorphism**: for shift-commuting complementary endofunctors `(T, S)`
on `M`, `sodRightProj S.essImage T.essImage ⋙ T.essImage.ι` is canonically naturally isomorphic
to `T`. -/
noncomputable def sodRightProjCompIotaIsoOfEndofunctor :
    @sodRightProj M _ _ _ _ _ _ S.essImage T.essImage
      (isThick_essImage_left_of_endofunctor hST hTS eps η δ hTri).toIsTriangulated
      (isThick_essImage_right_of_endofunctor hST hTS eps η δ hTri).toIsTriangulated
      (isSemiorthogonalDecomposition_essImage_of_endofunctor hST hTS eps η δ hTri) ⋙
      T.essImage.ι ≅ T :=
  NatIso.ofComponents
    (fun X ↦ Triangle.π₁.mapIso (sodTriangleIsoOfEndofunctor hST hTS eps η δ hTri X))
    (fun f ↦ sodTriangleIsoOfEndofunctor_hom₁_naturality hST hTS eps η δ hTri f)

/-- Forward component of `sodRightProjCompIotaIsoOfEndofunctor` at `X`. -/
@[simp, grind =] theorem sodRightProjCompIotaIsoOfEndofunctor_hom_app (X : M) :
    (sodRightProjCompIotaIsoOfEndofunctor hST hTS eps η δ hTri).hom.app X =
      (sodTriangleIsoOfEndofunctor hST hTS eps η δ hTri X).hom.hom₁ :=
  NatIso.ofComponents_hom_app _ _ X

/-- Inverse component of `sodRightProjCompIotaIsoOfEndofunctor` at `X`. -/
@[simp, grind =] theorem sodRightProjCompIotaIsoOfEndofunctor_inv_app (X : M) :
    (sodRightProjCompIotaIsoOfEndofunctor hST hTS eps η δ hTri).inv.app X =
      (sodTriangleIsoOfEndofunctor hST hTS eps η δ hTri X).inv.hom₁ :=
  NatIso.ofComponents_inv_app _ _ X

/-- Compatibility of `sodRightProjCompIotaIsoOfEndofunctor` with `eps` and `sodCounitMor`. -/
@[reassoc] theorem sodRightProjCompIotaIsoOfEndofunctor_hom_app_comp_counit (X : M) :
    (sodRightProjCompIotaIsoOfEndofunctor hST hTS eps η δ hTri).hom.app X ≫ eps.app X =
      @sodCounitMor M _ _ _ _ _ _ S.essImage T.essImage
        (isSemiorthogonalDecomposition_essImage_of_endofunctor hST hTS eps η δ hTri) X := by
  rw [sodRightProjCompIotaIsoOfEndofunctor_hom_app]
  have hSOD := isSemiorthogonalDecomposition_essImage_of_endofunctor hST hTS eps η δ hTri
  let ΦX := sodTriangleIsoOfEndofunctor hST hTS eps η δ hTri X
  have hcomm₁ : sodCounitMor S.essImage T.essImage X ≫ (ΦX.hom.hom₂ : X ⟶ X) =
      ΦX.hom.hom₁ ≫ eps.app X := ΦX.hom.comm₁
  have hΦX₂ : (ΦX.hom.hom₂ : X ⟶ X) = 𝟙 X :=
    sodUniqueTriangleIso_hom_hom₂ S.essImage T.essImage
      (sodTriangle_distinguished S.essImage T.essImage X) (hTri X) _ _ _ _ (Iso.refl X)
  exact hcomm₁.symm.trans ((congrArg (sodCounitMor _ _ X ≫ ·) hΦX₂).trans (Category.comp_id _))

/-- **Left SOD projection isomorphism**: for shift-commuting complementary endofunctors `(T, S)`
on `M`, `sodLeftProj S.essImage T.essImage ⋙ S.essImage.ι` is canonically naturally isomorphic
to `S`. -/
noncomputable def sodLeftProjCompIotaIsoOfEndofunctor :
    @sodLeftProj M _ _ _ _ _ _ S.essImage T.essImage
      (isThick_essImage_left_of_endofunctor hST hTS eps η δ hTri).toIsTriangulated
      (isThick_essImage_right_of_endofunctor hST hTS eps η δ hTri).toIsTriangulated
      (isSemiorthogonalDecomposition_essImage_of_endofunctor hST hTS eps η δ hTri) ⋙
      S.essImage.ι ≅ S :=
  NatIso.ofComponents
    (fun X ↦ Triangle.π₃.mapIso (sodTriangleIsoOfEndofunctor hST hTS eps η δ hTri X))
    (fun f ↦ sodTriangleIsoOfEndofunctor_hom₃_naturality hST hTS eps η δ hTri f)

/-- Forward component of `sodLeftProjCompIotaIsoOfEndofunctor` at `X`. -/
@[simp, grind =] theorem sodLeftProjCompIotaIsoOfEndofunctor_hom_app (X : M) :
    (sodLeftProjCompIotaIsoOfEndofunctor hST hTS eps η δ hTri).hom.app X =
      (sodTriangleIsoOfEndofunctor hST hTS eps η δ hTri X).hom.hom₃ :=
  NatIso.ofComponents_hom_app _ _ X

/-- Inverse component of `sodLeftProjCompIotaIsoOfEndofunctor` at `X`. -/
@[simp, grind =] theorem sodLeftProjCompIotaIsoOfEndofunctor_inv_app (X : M) :
    (sodLeftProjCompIotaIsoOfEndofunctor hST hTS eps η δ hTri).inv.app X =
      (sodTriangleIsoOfEndofunctor hST hTS eps η δ hTri X).inv.hom₃ :=
  NatIso.ofComponents_inv_app _ _ X

/-- Compatibility of `sodLeftProjCompIotaIsoOfEndofunctor` with `sodUnitMor` and `η`. -/
@[reassoc] theorem sodUnitMor_comp_sodLeftProjCompIotaIsoOfEndofunctor_hom_app (X : M) :
    @sodUnitMor M _ _ _ _ _ _ S.essImage T.essImage
      (isSemiorthogonalDecomposition_essImage_of_endofunctor hST hTS eps η δ hTri) X ≫
      (sodLeftProjCompIotaIsoOfEndofunctor hST hTS eps η δ hTri).hom.app X = η.app X := by
  rw [sodLeftProjCompIotaIsoOfEndofunctor_hom_app]
  have hSOD := isSemiorthogonalDecomposition_essImage_of_endofunctor hST hTS eps η δ hTri
  let ΦX := sodTriangleIsoOfEndofunctor hST hTS eps η δ hTri X
  have hcomm₂ : sodUnitMor S.essImage T.essImage X ≫ ΦX.hom.hom₃ =
      (ΦX.hom.hom₂ : X ⟶ X) ≫ η.app X := ΦX.hom.comm₂
  have hΦX₂ : (ΦX.hom.hom₂ : X ⟶ X) = 𝟙 X :=
    sodUniqueTriangleIso_hom_hom₂ S.essImage T.essImage
      (sodTriangle_distinguished S.essImage T.essImage X) (hTri X) _ _ _ _ (Iso.refl X)
  exact hcomm₂.trans ((congrArg (· ≫ η.app X) hΦX₂).trans (Category.id_comp _))
end ShiftProjections
end ComplementaryEndofunctors
end DirectEndofunctor

section MonoidalAction
variable {D : Type u₁} [Category.{v₁} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
  {M : Type u₂} [Category.{v₂} M] [HasZeroObject M] [HasShift M ℤ] [Preadditive M]
  [∀ n : ℤ, (shiftFunctor M n).Additive] [Pretriangulated M]
  (act : D ⥤ (M ⥤ M)) [act.Monoidal]
  [∀ X : M, Functor.CommShift (act ⋙ (evaluation M M).obj X) ℤ]
  [∀ X : M, (act ⋙ (evaluation M M).obj X).IsTriangulated]
/-- For a strong monoidal triangulated action `act : D ⥤ (M ⥤ M)` and a complementary idempotent
pair `(T, S)` in `D`, `(act.obj S) ⊗ (act.obj T)` is zero in `M ⥤ M`. -/
theorem isZero_act_comp_right_left {T S : D} [hTS : IsComplementaryIdempotentPair T S] :
    IsZero (act.obj S ⊗ act.obj T) :=
  ((Functor.isZero_iff _).mpr fun X ↦
    (act ⋙ (evaluation M M).obj X).map_isZero hTS.isZero_right_tensor_left).of_iso
    (Functor.Monoidal.μIso act S T)

/-- For a strong monoidal triangulated action `act : D ⥤ (M ⥤ M)` and a complementary idempotent
pair `(T, S)` in `D`, `(act.obj T) ⊗ (act.obj S)` is zero in `M ⥤ M`. -/
theorem isZero_act_comp_left_right {T S : D} [hTS : IsComplementaryIdempotentPair T S] :
    IsZero (act.obj T ⊗ act.obj S) :=
  ((Functor.isZero_iff _).mpr fun X ↦
    (act ⋙ (evaluation M M).obj X).map_isZero hTS.isZero_left_tensor_right).of_iso
    (Functor.Monoidal.μIso act T S)

/-- Under a strong monoidal objectwise-triangulated action `act`, any distinguished triangle
`T ⟶ 𝟙_ D ⟶ S ⟶ T⟦1⟧` in `D` maps to a pointwise distinguished triangle in `M`. -/
theorem act_triangle_distinguished {T S : D}
    {eps : T ⟶ 𝟙_ D} {η : 𝟙_ D ⟶ S} {δ : S ⟶ T⟦(1 : ℤ)⟧}
    (ht : Triangle.mk eps η δ ∈ distTriang D) (X : M) :
    Triangle.mk ((act.map eps ≫ (Functor.Monoidal.εIso act).inv).app X)
      (((Functor.Monoidal.εIso act).hom ≫ act.map η).app X)
      ((act.map δ).app X ≫ ((act ⋙ (evaluation M M).obj X).commShiftIso (1 : ℤ)).hom.app T) ∈
      distTriang M :=
  isomorphic_distinguished _
    ((act ⋙ (evaluation M M).obj X).map_distinguished (Triangle.mk eps η δ) ht) _
    (Triangle.isoMk _ _ (Iso.refl _) ((Functor.Monoidal.εIso act).app X) (Iso.refl _)
      (by simp) (by simp) (by simp))

/-- **Semiorthogonal decomposition from a triangulated monoidal action**: if `act : D ⥤ (M ⥤ M)`
is strong monoidal and objectwise triangulated, then any complementary idempotent pair `(T, S)`
in `D` induces `IsSemiorthogonalDecomposition (act.obj S).essImage (act.obj T).essImage` on `M`. -/
theorem isSemiorthogonalDecomposition_essImage_of_act {T S : D}
    [hTS : IsComplementaryIdempotentPair T S] :
    IsSemiorthogonalDecomposition (act.obj S).essImage (act.obj T).essImage := by
  obtain ⟨eps, η, δ, ht⟩ := hTS.exists_distTriang
  exact isSemiorthogonalDecomposition_essImage_of_endofunctor
    (isZero_act_comp_right_left act (T := T) (S := S))
    (isZero_act_comp_left_right act (T := T) (S := S))
    (act.map eps ≫ (Functor.Monoidal.εIso act).inv)
    ((Functor.Monoidal.εIso act).hom ≫ act.map η)
    (fun X ↦ (act.map δ).app X ≫
      ((act ⋙ (evaluation M M).obj X).commShiftIso (1 : ℤ)).hom.app T)
    (act_triangle_distinguished act ht)

/-- Under a strong monoidal triangulated action `act`, `(act.obj S).essImage` is a thick
triangulated subcategory whenever `act.obj T` commutes with `ℤ`-shifts. -/
theorem isThick_essImage_left_of_act {T S : D} [IsComplementaryIdempotentPair T S]
    [Functor.CommShift (act.obj T) ℤ] : (act.obj S).essImage.IsThick := by
  have := isSemiorthogonalDecomposition_essImage_of_act act (T := T) (S := S)
  have : (act.obj S).essImage.IsTriangulated :=
    (eq_rightOrthogonal_of_isSemiorthogonalDecomposition
      (act.obj S).essImage (act.obj T).essImage).symm ▸ inferInstance
  exact isThick_left_of_isSemiorthogonalDecomposition (act.obj S).essImage (act.obj T).essImage

/-- Under a strong monoidal triangulated action `act`, `(act.obj T).essImage` is a thick
triangulated subcategory whenever `act.obj S` and `act.obj T` commute with `ℤ`-shifts. -/
theorem isThick_essImage_right_of_act {T S : D} [IsComplementaryIdempotentPair T S]
    [Functor.CommShift (act.obj S) ℤ] [Functor.CommShift (act.obj T) ℤ] :
    (act.obj T).essImage.IsThick := by
  have := isSemiorthogonalDecomposition_essImage_of_act act (T := T) (S := S)
  have : (act.obj T).essImage.IsTriangulated :=
    (eq_leftOrthogonal_of_isSemiorthogonalDecomposition
      (act.obj S).essImage (act.obj T).essImage).symm ▸ inferInstance
  exact isThick_right_of_isSemiorthogonalDecomposition (act.obj S).essImage (act.obj T).essImage

/-- Under `act`, `(act.obj S).essImage` equals its own thick closure when `act.obj T` commutes
with `ℤ`-shifts. -/
theorem thickClosure_essImage_left_of_act {T S : D} [IsComplementaryIdempotentPair T S]
    [Functor.CommShift (act.obj T) ℤ] : (act.obj S).essImage.thickClosure = (act.obj S).essImage :=
  have := isThick_essImage_left_of_act act (T := T) (S := S)
  thickClosure_eq_self (act.obj S).essImage

/-- Under `act`, `(act.obj T).essImage` equals its own thick closure when `act.obj S` and
`act.obj T` commute with `ℤ`-shifts. -/
theorem thickClosure_essImage_right_of_act {T S : D} [IsComplementaryIdempotentPair T S]
    [Functor.CommShift (act.obj S) ℤ] [Functor.CommShift (act.obj T) ℤ] :
    (act.obj T).essImage.thickClosure = (act.obj T).essImage :=
  have := isThick_essImage_right_of_act act (T := T) (S := S)
  thickClosure_eq_self (act.obj T).essImage

/-- **Thick-closure semiorthogonal decomposition from a triangulated monoidal action**: when
`act.obj S` and `act.obj T` commute with `ℤ`-shifts, `(T, S)` induces
`IsSemiorthogonalDecomposition (act.obj S).essImage.thickClosure (act.obj T).essImage.thickClosure`
on `M`. -/
theorem isSemiorthogonalDecomposition_thickClosure_essImage_of_act {T S : D}
    [IsComplementaryIdempotentPair T S] [Functor.CommShift (act.obj S) ℤ]
    [Functor.CommShift (act.obj T) ℤ] :
    IsSemiorthogonalDecomposition
      (act.obj S).essImage.thickClosure (act.obj T).essImage.thickClosure := by
  rw [thickClosure_essImage_left_of_act act (T := T) (S := S),
    thickClosure_essImage_right_of_act act (T := T) (S := S)]
  exact isSemiorthogonalDecomposition_essImage_of_act act (T := T) (S := S)

/-- **Right SOD projection isomorphism under a monoidal action**: when `act.obj S` and `act.obj T`
commute with `ℤ`-shifts, `sodRightProj (act.obj S).essImage (act.obj T).essImage ⋙
(act.obj T).essImage.ι` is naturally isomorphic to `act.obj T`. -/
noncomputable def sodRightProjCompIotaIsoOfAct {T S : D} [hTS : IsComplementaryIdempotentPair T S]
    [Functor.CommShift (act.obj S) ℤ] [Functor.CommShift (act.obj T) ℤ] :
    @sodRightProj M _ _ _ _ _ _ (act.obj S).essImage (act.obj T).essImage
      (isThick_essImage_left_of_act act (T := T) (S := S)).toIsTriangulated
      (isThick_essImage_right_of_act act (T := T) (S := S)).toIsTriangulated
      (isSemiorthogonalDecomposition_essImage_of_act act (T := T) (S := S)) ⋙
      (act.obj T).essImage.ι ≅ act.obj T :=
  let h := hTS.exists_distTriang
  sodRightProjCompIotaIsoOfEndofunctor
    (isZero_act_comp_right_left act (T := T) (S := S))
    (isZero_act_comp_left_right act (T := T) (S := S))
    (act.map h.choose ≫ (Functor.Monoidal.εIso act).inv)
    ((Functor.Monoidal.εIso act).hom ≫ act.map h.choose_spec.choose)
    (fun X ↦ (act.map h.choose_spec.choose_spec.choose).app X ≫
      ((act ⋙ (evaluation M M).obj X).commShiftIso (1 : ℤ)).hom.app T)
    (act_triangle_distinguished act h.choose_spec.choose_spec.choose_spec)

/-- **Left SOD projection isomorphism under a monoidal action**: when `act.obj S` and `act.obj T`
commute with `ℤ`-shifts, `sodLeftProj (act.obj S).essImage (act.obj T).essImage ⋙
(act.obj S).essImage.ι` is naturally isomorphic to `act.obj S`. -/
noncomputable def sodLeftProjCompIotaIsoOfAct {T S : D} [hTS : IsComplementaryIdempotentPair T S]
    [Functor.CommShift (act.obj S) ℤ] [Functor.CommShift (act.obj T) ℤ] :
    @sodLeftProj M _ _ _ _ _ _ (act.obj S).essImage (act.obj T).essImage
      (isThick_essImage_left_of_act act (T := T) (S := S)).toIsTriangulated
      (isThick_essImage_right_of_act act (T := T) (S := S)).toIsTriangulated
      (isSemiorthogonalDecomposition_essImage_of_act act (T := T) (S := S)) ⋙
      (act.obj S).essImage.ι ≅ act.obj S :=
  let h := hTS.exists_distTriang
  sodLeftProjCompIotaIsoOfEndofunctor
    (isZero_act_comp_right_left act (T := T) (S := S))
    (isZero_act_comp_left_right act (T := T) (S := S))
    (act.map h.choose ≫ (Functor.Monoidal.εIso act).inv)
    ((Functor.Monoidal.εIso act).hom ≫ act.map h.choose_spec.choose)
    (fun X ↦ (act.map h.choose_spec.choose_spec.choose).app X ≫
      ((act ⋙ (evaluation M M).obj X).commShiftIso (1 : ℤ)).hom.app T)
    (act_triangle_distinguished act h.choose_spec.choose_spec.choose_spec)

/-- Orthogonality between `(act.obj T).essImage` and `(act.obj S).essImage`. -/
theorem hom_eq_zero_of_mem_essImage_act {T S : D} [IsComplementaryIdempotentPair T S]
    {A B : M} (hA : (act.obj T).essImage A) (hB : (act.obj S).essImage B) (f : A ⟶ B) :
    f = 0 :=
  have := isSemiorthogonalDecomposition_essImage_of_act act (T := T) (S := S)
  IsSemiorthogonalPair.eq_zero hA hB f

/-- Under `act`, `(εIso act).hom ≫ act.map η` is an isomorphism at `X ∈ (act.obj S).essImage`. -/
theorem isIso_act_unit_app_of_mem_essImage {T S : D}
    {eps : T ⟶ 𝟙_ D} {η : 𝟙_ D ⟶ S} {δ : S ⟶ T⟦(1 : ℤ)⟧}
    (ht : Triangle.mk eps η δ ∈ distTriang D) (hST : IsZero (S ⊗ T)) (hTS : IsZero (T ⊗ S))
    {X : M} (hX : (act.obj S).essImage X) :
    IsIso (((Functor.Monoidal.εIso act).hom ≫ act.map η).app X) := by
  have : IsComplementaryIdempotentPair T S := ⟨hST, hTS, ⟨eps, η, δ, ht⟩⟩
  obtain ⟨X₀, ⟨eX⟩⟩ := hX
  have hT0 : IsZero ((act.obj T).obj X) :=
    (((evaluation M M).obj X₀).map_isZero
      (isZero_act_comp_right_left act (T := T) (S := S))).of_iso ((act.obj T).mapIso eX.symm)
  have : IsIso ((act.map η).app X) := (Triangle.isZero₁_iff_isIso₂ _
    ((act ⋙ (evaluation M M).obj X).map_distinguished (Triangle.mk eps η δ) ht)).mp hT0
  rw [NatTrans.comp_app]; infer_instance

/-- Under `act`, `act.map eps ≫ (εIso act).inv` is an isomorphism at `X ∈ (act.obj T).essImage`. -/
theorem isIso_act_counit_app_of_mem_essImage {T S : D}
    {eps : T ⟶ 𝟙_ D} {η : 𝟙_ D ⟶ S} {δ : S ⟶ T⟦(1 : ℤ)⟧}
    (ht : Triangle.mk eps η δ ∈ distTriang D) (hST : IsZero (S ⊗ T)) (hTS : IsZero (T ⊗ S))
    {X : M} (hX : (act.obj T).essImage X) :
    IsIso ((act.map eps ≫ (Functor.Monoidal.εIso act).inv).app X) := by
  have : IsComplementaryIdempotentPair T S := ⟨hST, hTS, ⟨eps, η, δ, ht⟩⟩
  obtain ⟨X₀, ⟨eX⟩⟩ := hX
  have hS0 : IsZero ((act.obj S).obj X) :=
    (((evaluation M M).obj X₀).map_isZero
      (isZero_act_comp_left_right act (T := T) (S := S))).of_iso ((act.obj S).mapIso eX.symm)
  have : IsIso ((act.map eps).app X) := (Triangle.isZero₃_iff_isIso₁ _
    ((act ⋙ (evaluation M M).obj X).map_distinguished (Triangle.mk eps η δ) ht)).mp hS0
  rw [NatTrans.comp_app]; infer_instance
end MonoidalAction
end EndofunctorActionSOD
end ObjectProperty
/-! ### 6. `[Nontrivial]` witnesses -/
namespace Pretriangulated
/-- **Product complementary idempotent pair**: in `C₁ × C₂`, `((𝟙_ C₁, 0), (0, 𝟙_ C₂))` is a
complementary idempotent pair whenever `C₁` and `C₂` are pretriangulated monoidal categories with
preadditive tensoring. -/
theorem isComplementaryIdempotentPair_prod
    (C₁ : Type u₁) [Category.{v₁} C₁] [HasZeroObject C₁] [HasShift C₁ ℤ] [Preadditive C₁]
    [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁] [MonoidalCategory C₁]
    [MonoidalPreadditive C₁]
    (C₂ : Type u₂) [Category.{v₂} C₂] [HasZeroObject C₂] [HasShift C₂ ℤ] [Preadditive C₂]
    [∀ n : ℤ, (shiftFunctor C₂ n).Additive] [Pretriangulated C₂] [MonoidalCategory C₂]
    [MonoidalPreadditive C₂] :
    IsComplementaryIdempotentPair
      ((𝟙_ C₁, (0 : C₂)) : C₁ × C₂) (((0 : C₁), 𝟙_ C₂) : C₁ × C₂) where
  isZero_right_tensor_left := (IsZero.iff_id_eq_zero _).mpr <| Prod.hom_ext
    (((tensorRight (𝟙_ C₁)).map_isZero (isZero_zero C₁)).eq_of_src _ _)
    (((tensorLeft (𝟙_ C₂)).map_isZero (isZero_zero C₂)).eq_of_src _ _)
  isZero_left_tensor_right := (IsZero.iff_id_eq_zero _).mpr <| Prod.hom_ext
    (((tensorLeft (𝟙_ C₁)).map_isZero (isZero_zero C₁)).eq_of_src _ _)
    (((tensorRight (𝟙_ C₂)).map_isZero (isZero_zero C₂)).eq_of_src _ _)
  exists_distTriang := ⟨(𝟙 (𝟙_ C₁), 0), (0, 𝟙 (𝟙_ C₂)), 0,
    (TauCeti.mem_distTriang_prod_iff _).mpr
      ⟨(Triangle.distinguished_iff_of_isZero₃ _ (isZero_zero C₁)).mpr
        (by change IsIso (𝟙 (𝟙_ C₁)); infer_instance),
       (Triangle.distinguished_iff_of_isZero₁ _ (isZero_zero C₂)).mpr
        (by change IsIso (𝟙 (𝟙_ C₂)); infer_instance)⟩⟩

/-- **Negative non-example**: in any pretriangulated monoidal category `D` with `¬ IsZero (𝟙_ D)`,
`(𝟙_ D, 𝟙_ D)` is never a complementary idempotent pair. -/
theorem not_isComplementaryIdempotentPair_unit_self {D : Type u₁} [Category.{v₁} D]
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] [MonoidalCategory D] (hUnit : ¬ IsZero (𝟙_ D)) :
    ¬ IsComplementaryIdempotentPair (𝟙_ D) (𝟙_ D) := fun h ↦
  hUnit (h.isZero_right_tensor_left.of_iso (λ_ (𝟙_ D)).symm)

/-- **Concrete `[Nontrivial]` `IsComplementaryIdempotentPair` positive and negative witnesses** on
the tensor-triangulated category `PeriodicVectorCat ℚ × PeriodicVectorCat ℚ`. -/
theorem exists_nontrivial_compIdemPair_periodicVector_rat :
    let D := PeriodicVectorCat ℚ × PeriodicVectorCat ℚ
    Nontrivial D ∧
      (∃ T S : D, ¬ IsZero T ∧ ¬ IsZero S ∧ IsComplementaryIdempotentPair T S) ∧
      ¬ IsComplementaryIdempotentPair (𝟙_ D) (𝟙_ D) := by
  let P := PeriodicVectorCat ℚ
  refine ⟨inferInstance, ⟨(𝟙_ P, 0), (0, 𝟙_ P), ?_, ?_, isComplementaryIdempotentPair_prod P P⟩,
    not_isComplementaryIdempotentPair_unit_self fun h ↦
      PeriodicVectorCat.not_isZero_unit ℚ ((CategoryTheory.Prod.fst P P).map_isZero h)⟩
  · exact fun h ↦ PeriodicVectorCat.not_isZero_unit ℚ ((CategoryTheory.Prod.fst P P).map_isZero h)
  · exact fun h ↦ PeriodicVectorCat.not_isZero_unit ℚ ((CategoryTheory.Prod.snd P P).map_isZero h)
end Pretriangulated
namespace ObjectProperty
section HomotopyWitnesses
open Pretriangulated
attribute [local instance] endofunctorMonoidalCategory
private noncomputable def ratSingleZeroObj :
    HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) :=
  (HomotopyCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)

private lemma not_isZero_ratSingleZeroObj : ¬ IsZero ratSingleZeroObj := fun h ↦
  not_subsingleton ℚ <| ModuleCat.isZero_of_iff_subsingleton.mp <|
    (HomotopyCategory.isZero_singleFunctor_obj_iff 0 (ModuleCat.of ℚ ℚ)).mp h

/-- Left projection endofunctor `(X, Y) ↦ (X, 0)` on `K × K` (`K = K(Mod_ℚ)`). -/
noncomputable def prodProjLeftEndo :
    (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) ×
      HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) ⥤
    (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) ×
      HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) where
  obj X := (X.1, 0)
  map f := (f.1, 0)
  map_id _ := Prod.hom_ext rfl ((isZero_zero _).eq_of_src _ _)
  map_comp _ _ := Prod.hom_ext rfl ((isZero_zero _).eq_of_src _ _)

/-- Right projection endofunctor `(X, Y) ↦ (0, Y)` on `K × K` (`K = K(Mod_ℚ)`). -/
noncomputable def prodProjRightEndo :
    (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) ×
      HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) ⥤
    (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) ×
      HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) where
  obj X := (0, X.2)
  map f := (0, f.2)
  map_id _ := Prod.hom_ext ((isZero_zero _).eq_of_src _ _) rfl
  map_comp _ _ := Prod.hom_ext ((isZero_zero _).eq_of_src _ _) rfl

/-- Counit natural transformation `prodProjLeftEndo ⟶ 𝟭 (K × K)`. -/
noncomputable def prodProjLeftCounit :
    let K := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)
    prodProjLeftEndo ⟶ 𝟙_ ((K × K) ⥤ (K × K)) where
  app X := (𝟙 X.1, 0)
  naturality _ _ _ := Prod.hom_ext (by dsimp [prodProjLeftEndo]; simp)
    ((isZero_zero _).eq_of_src _ _)

/-- Unit natural transformation `𝟭 (K × K) ⟶ prodProjRightEndo`. -/
noncomputable def prodProjRightUnit :
    let K := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)
    𝟙_ ((K × K) ⥤ (K × K)) ⟶ prodProjRightEndo where
  app X := (0, 𝟙 X.2)
  naturality _ _ _ := Prod.hom_ext ((isZero_zero _).eq_of_tgt _ _)
    (by dsimp [prodProjRightEndo]; simp)

/-- **Nontrivial homotopy-category positive and negative witnesses**: on `K × K` with
`K = HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)`, `(prodProjLeftEndo,
prodProjRightEndo)` gives non-zero complementary weak idempotents with `IsIdempotentCounit
prodProjLeftCounit`, `IsIdempotentUnit prodProjRightUnit`, and an induced semiorthogonal
decomposition on `K × K`, whereas `𝟙_ (K ⥤ K)` is weakly idempotent yet
`¬ IsZero (𝟙_ (K ⥤ K) ⊗ 𝟙_ (K ⥤ K))`. -/
theorem exists_nontrivial_compIdem_homotopyCategory_rat :
    let K := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)
    Nontrivial K ∧
      ¬ IsZero prodProjLeftEndo ∧ ¬ IsZero prodProjRightEndo ∧
      IsWeakIdempotent prodProjLeftEndo ∧ IsWeakIdempotent prodProjRightEndo ∧
      IsIdempotentCounit prodProjLeftCounit ∧ IsIdempotentUnit prodProjRightUnit ∧
      IsZero (prodProjRightEndo ⊗ prodProjLeftEndo) ∧
      IsZero (prodProjLeftEndo ⊗ prodProjRightEndo) ∧
      IsSemiorthogonalDecomposition prodProjRightEndo.essImage prodProjLeftEndo.essImage ∧
      (IsWeakIdempotent (𝟙_ (K ⥤ K)) ∧ ¬ IsZero (𝟙_ (K ⥤ K) ⊗ 𝟙_ (K ⥤ K))) := by
  let K := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)
  have hT_nz : ¬ IsZero prodProjLeftEndo := fun h ↦ not_isZero_ratSingleZeroObj <|
    (CategoryTheory.Prod.fst K K).map_isZero
      (((evaluation (K × K) (K × K)).obj (ratSingleZeroObj, 0)).map_isZero h)
  have hS_nz : ¬ IsZero prodProjRightEndo := fun h ↦ not_isZero_ratSingleZeroObj <|
    (CategoryTheory.Prod.snd K K).map_isZero
      (((evaluation (K × K) (K × K)).obj (0, ratSingleZeroObj)).map_isZero h)
  have hZeroPair : IsZero ((0 : K), (0 : K)) := (IsZero.iff_id_eq_zero _).mpr
    (Prod.hom_ext ((isZero_zero K).eq_of_src _ _) ((isZero_zero K).eq_of_src _ _))
  have hST : IsZero (prodProjRightEndo ⊗ prodProjLeftEndo) := (Functor.isZero_iff _).mpr fun _ ↦
    hZeroPair
  have hTS : IsZero (prodProjLeftEndo ⊗ prodProjRightEndo) := (Functor.isZero_iff _).mpr fun _ ↦
    hZeroPair
  have hCounit : IsIdempotentCounit prodProjLeftCounit := by
    refine ⟨(NatTrans.isIso_iff_isIso_app _).mpr fun X ↦ ?_,
      (NatTrans.isIso_iff_isIso_app _).mpr fun X ↦ ?_⟩
    · exact ⟨(𝟙 X.1, 0), Prod.hom_ext (by dsimp [prodProjLeftEndo, prodProjLeftCounit]; simp)
        ((isZero_zero K).eq_of_src _ _), Prod.hom_ext
        (by dsimp [prodProjLeftEndo, prodProjLeftCounit]; simp) ((isZero_zero K).eq_of_src _ _)⟩
    · exact ⟨(𝟙 X.1, 0), Prod.hom_ext (by dsimp [prodProjLeftEndo, prodProjLeftCounit]; simp)
        ((isZero_zero K).eq_of_src _ _), Prod.hom_ext
        (by dsimp [prodProjLeftEndo, prodProjLeftCounit]; simp) ((isZero_zero K).eq_of_src _ _)⟩
  have hUnit : IsIdempotentUnit prodProjRightUnit := by
    refine ⟨(NatTrans.isIso_iff_isIso_app _).mpr fun X ↦ ?_,
      (NatTrans.isIso_iff_isIso_app _).mpr fun X ↦ ?_⟩
    · exact ⟨(0, 𝟙 X.2), Prod.hom_ext ((isZero_zero K).eq_of_src _ _)
        (by dsimp [prodProjRightEndo, prodProjRightUnit]; simp), Prod.hom_ext
        ((isZero_zero K).eq_of_src _ _) (by dsimp [prodProjRightEndo, prodProjRightUnit]; simp)⟩
    · exact ⟨(0, 𝟙 X.2), Prod.hom_ext ((isZero_zero K).eq_of_src _ _)
        (by dsimp [prodProjRightEndo, prodProjRightUnit]; simp), Prod.hom_ext
        ((isZero_zero K).eq_of_src _ _) (by dsimp [prodProjRightEndo, prodProjRightUnit]; simp)⟩
  have hSOD : IsSemiorthogonalDecomposition prodProjRightEndo.essImage prodProjLeftEndo.essImage :=
    isSemiorthogonalDecomposition_essImage_of_endofunctor hST hTS prodProjLeftCounit
      prodProjRightUnit (fun _ ↦ 0) fun X ↦ (TauCeti.mem_distTriang_prod_iff _).mpr
        ⟨(Triangle.distinguished_iff_of_isZero₃ _ (isZero_zero K)).mpr
          (by change IsIso (𝟙 X.1); infer_instance),
         (Triangle.distinguished_iff_of_isZero₁ _ (isZero_zero K)).mpr
          (by change IsIso (𝟙 X.2); infer_instance)⟩
  refine ⟨inferInstance, hT_nz, hS_nz,
    @isWeakIdempotent_of_isIdempotentCounit _ _ _ _ prodProjLeftCounit hCounit,
    @isWeakIdempotent_of_isIdempotentUnit _ _ _ _ prodProjRightUnit hUnit,
    hCounit, hUnit, hST, hTS, hSOD, inferInstance, fun h0 ↦ not_isZero_ratSingleZeroObj ?_⟩
  exact ((evaluation K K).obj ratSingleZeroObj).map_isZero (h0.of_iso (λ_ (𝟙_ (K ⥤ K))).symm)
end HomotopyWitnesses
end ObjectProperty
end CategoryTheory
