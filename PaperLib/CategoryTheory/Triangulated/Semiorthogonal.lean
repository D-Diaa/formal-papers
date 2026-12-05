module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.ThickSubcategory.Balmer
public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.ThickSubcategory.Basic
public import PaperLib.CategoryTheory.Localization.ObjectProperty.Orthogonal
public import PaperLib.CategoryTheory.Triangulated.TriangleFunctor
public import Mathlib.CategoryTheory.Triangulated.Orthogonal

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Basic

/-!
# Semiorthogonal Decompositions, Admissible Subcategories, and Bondal–Kapranov Mutations

Semiorthogonal pairs and decompositions, right/left and two-sided admissible subcategories,
triangulated Grothendieck group splittings, and Bondal–Kapranov mutation equivalences.

## Main declarations
- `IsSemiorthogonalPair`, `IsSemiorthogonalDecomposition`, `sodTriangle`, `IsRightAdmissible`,
  `IsLeftAdmissible`, `IsTwoSidedAdmissible`, `isZero_rightAdjoint_obj_of_rightOrthogonal`,
  `isZero_leftAdjoint_obj_of_leftOrthogonal`, `leftOrthogonal_obj₁_of_bijective`, `sodLeftProj`,
  `sodRightProj`, `sodLeftAdjunction`, `sodRightAdjunction`,
  `isRightAdmissible_iff_isSemiorthogonalDecomposition`,
  `isLeftAdmissible_iff_isSemiorthogonalDecomposition`, `sodGrothendieckGroupAddEquiv`,
  `leftMutationFunctor`, `rightMutationFunctor`, `mutationEquivalence`.
-/
@[expose] public section
universe w v u
namespace CategoryTheory.ObjectProperty
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject
/-! ### 1. Semiorthogonal pairs and admissible subcategories -/
section SemiorthogonalPair
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
/-- `(A, B)` is a **semiorthogonal pair** if every morphism from `B` to `A` vanishes. -/
class IsSemiorthogonalPair (A B : ObjectProperty C) : Prop where
  /-- Every morphism `X ⟶ Y` with `B X` and `A Y` vanishes. -/
  hom_eq_zero : ∀ ⦃X Y : C⦄, B X → A Y → ∀ f : X ⟶ Y, f = 0

/-- Unfolding characterization of `IsSemiorthogonalPair`. -/
@[simp, grind =] theorem isSemiorthogonalPair_iff (A B : ObjectProperty C) :
    IsSemiorthogonalPair A B ↔ ∀ ⦃X Y : C⦄, B X → A Y → ∀ f : X ⟶ Y, f = 0 :=
  ⟨fun h ↦ h.hom_eq_zero, fun h ↦ ⟨h⟩⟩

/-- `(A, B)` is semiorthogonal iff `B ≤ A.leftOrthogonal`. -/
theorem isSemiorthogonalPair_iff_le_leftOrthogonal (A B : ObjectProperty C) :
    IsSemiorthogonalPair A B ↔ B ≤ A.leftOrthogonal :=
  ⟨fun h _ hB _ f hA ↦ h.hom_eq_zero hB hA f, fun h ↦ ⟨fun _ _ hB hA f ↦ h _ hB f hA⟩⟩

/-- `(A, B)` is semiorthogonal iff `A ≤ B.rightOrthogonal`. -/
theorem isSemiorthogonalPair_iff_le_rightOrthogonal (A B : ObjectProperty C) :
    IsSemiorthogonalPair A B ↔ A ≤ B.rightOrthogonal := by
  rw [isSemiorthogonalPair_iff_le_leftOrthogonal, B.le_leftOrthogonal_iff_le_rightOrthogonal A]

/-- In a semiorthogonal pair `(A, B)`, every morphism `X ⟶ Y` with `B X` and `A Y` vanishes. -/
theorem IsSemiorthogonalPair.eq_zero {A B : ObjectProperty C} [IsSemiorthogonalPair A B] {X Y : C}
    (hB : B X) (hA : A Y) (f : X ⟶ Y) : f = 0 := IsSemiorthogonalPair.hom_eq_zero hB hA f

/-- In a semiorthogonal pair `(A, B)`, `B ≤ A.leftOrthogonal`. -/
theorem le_leftOrthogonal_of_isSemiorthogonalPair (A B : ObjectProperty C)
    [IsSemiorthogonalPair A B] : B ≤ A.leftOrthogonal := fun _ hB _ f hA ↦
  IsSemiorthogonalPair.eq_zero hB hA f

/-- In a semiorthogonal pair `(A, B)`, `A ≤ B.rightOrthogonal`. -/
theorem le_rightOrthogonal_of_isSemiorthogonalPair (A B : ObjectProperty C)
    [IsSemiorthogonalPair A B] : A ≤ B.rightOrthogonal := fun _ hA _ f hB ↦
  IsSemiorthogonalPair.eq_zero hB hA f

/-- Antitone closure of `IsSemiorthogonalPair` in both arguments. -/
theorem IsSemiorthogonalPair.mono {A A' B B' : ObjectProperty C} [IsSemiorthogonalPair A B]
    (hA : A' ≤ A) (hB : B' ≤ B) : IsSemiorthogonalPair A' B' :=
  ⟨fun _ _ hB' hA' f ↦ IsSemiorthogonalPair.eq_zero (hB _ hB') (hA _ hA') f⟩

/-- `(A, A.leftOrthogonal)` is a semiorthogonal pair. -/
instance instIsSemiorthogonalPairLeftOrthogonal (A : ObjectProperty C) :
    IsSemiorthogonalPair A A.leftOrthogonal := ⟨fun _ _ hB hA f ↦ hB f hA⟩

/-- `(P.rightOrthogonal, P)` is a semiorthogonal pair. -/
instance instIsSemiorthogonalPairRightOrthogonal (P : ObjectProperty C) :
    IsSemiorthogonalPair P.rightOrthogonal P := ⟨fun _ _ hB hA f ↦ hA f hB⟩

/-- `(⊥, P)` is a semiorthogonal pair. -/
instance instIsSemiorthogonalPairBotLeft (P : ObjectProperty C) : IsSemiorthogonalPair ⊥ P :=
  ⟨fun _ _ _ hA _ ↦ False.elim hA⟩

/-- `(P, ⊥)` is a semiorthogonal pair. -/
instance instIsSemiorthogonalPairBotRight (P : ObjectProperty C) : IsSemiorthogonalPair P ⊥ :=
  ⟨fun _ _ hB _ _ ↦ False.elim hB⟩

/-- `(B.op, A.op)` is a semiorthogonal pair iff `(A, B)` is. -/
@[grind =] theorem isSemiorthogonalPair_op_iff (A B : ObjectProperty C) :
    IsSemiorthogonalPair B.op A.op ↔ IsSemiorthogonalPair A B :=
  ⟨fun h ↦ ⟨fun _ _ hB hA f ↦ Quiver.Hom.op_inj (h.hom_eq_zero hA hB f.op)⟩,
    fun h ↦ ⟨fun _ _ hA hB f ↦ Quiver.Hom.unop_inj (h.hom_eq_zero hB hA f.unop)⟩⟩

/-- `(B.op, A.op)` is semiorthogonal when `(A, B)` is. -/
instance instIsSemiorthogonalPairOp (A B : ObjectProperty C) [IsSemiorthogonalPair A B] :
    IsSemiorthogonalPair B.op A.op := (isSemiorthogonalPair_op_iff A B).mpr inferInstance

/-- Isomorphism closure preserves `IsSemiorthogonalPair`. -/
@[grind =] theorem isSemiorthogonalPair_isoClosure_iff (A B : ObjectProperty C) :
    IsSemiorthogonalPair A.isoClosure B.isoClosure ↔ IsSemiorthogonalPair A B := by
  rw [isSemiorthogonalPair_iff_le_leftOrthogonal,
    PaperLib.CategoryTheory.ObjectProperty.leftOrthogonal_isoClosure, B.isoClosure_le_iff,
    ← isSemiorthogonalPair_iff_le_leftOrthogonal]

/-- Any object in `A ⊓ B` for a semiorthogonal pair `(A, B)` is a zero object. -/
theorem isZero_of_mem_inf_of_isSemiorthogonalPair {A B : ObjectProperty C}
    [IsSemiorthogonalPair A B] {X : C} (hA : A X) (hB : B X) : IsZero X :=
  (IsZero.iff_id_eq_zero X).mpr (IsSemiorthogonalPair.eq_zero hB hA (𝟙 X))
end SemiorthogonalPair
private lemma hom_shift_eq_zero {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasShift C ℤ]
    (A B : ObjectProperty C) [IsSemiorthogonalPair A B] [IsStableUnderShift A ℤ] {X Y : C}
    (hB : B X) (hA : A Y) (n : ℤ) (f : X ⟶ Y⟦n⟧) : f = 0 :=
  (PaperLib.CategoryTheory.ObjectProperty.leftOrthogonal_isoClosure A ▸
    le_leftOrthogonal_of_isSemiorthogonalPair A B X hB) f
    (A.le_isoClosure _ (A.le_shift n Y hA))

private lemma shift_hom_eq_zero {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasShift C ℤ]
    (A B : ObjectProperty C) [IsSemiorthogonalPair A B] [IsStableUnderShift B ℤ] {X Y : C}
    (hB : B X) (hA : A Y) (n : ℤ) (f : X⟦n⟧ ⟶ Y) : f = 0 :=
  (PaperLib.CategoryTheory.ObjectProperty.rightOrthogonal_isoClosure B ▸
    le_rightOrthogonal_of_isSemiorthogonalPair A B Y hA) f
    (B.le_isoClosure _ (B.le_shift n X hB))
section AdmissibleDefs
variable {C : Type u} [Category.{v} C]
/-- `P : ObjectProperty C` is **right admissible** if `P.ι` admits a right adjoint. -/
class IsRightAdmissible (P : ObjectProperty C) : Prop where
  /-- Existence of a right adjoint to `P.ι`. -/
  exists_rightAdjoint : ∃ R : C ⥤ P.FullSubcategory, Nonempty (P.ι ⊣ R)

/-- Unfolding characterization of `IsRightAdmissible`. -/
@[simp, grind =] theorem isRightAdmissible_iff (P : ObjectProperty C) :
    P.IsRightAdmissible ↔ ∃ R : C ⥤ P.FullSubcategory, Nonempty (P.ι ⊣ R) :=
  ⟨fun h ↦ h.exists_rightAdjoint, fun h ↦ ⟨h⟩⟩

/-- `P` is right admissible iff `P.ι.IsLeftAdjoint`. -/
@[grind =] theorem isRightAdmissible_iff_isLeftAdjoint_ι (P : ObjectProperty C) :
    P.IsRightAdmissible ↔ P.ι.IsLeftAdjoint :=
  ⟨fun ⟨R, ⟨a⟩⟩ ↦ ⟨R, ⟨a⟩⟩, fun ⟨R, ⟨a⟩⟩ ↦ ⟨R, ⟨a⟩⟩⟩

/-- If `P` is right admissible, `P.ι` is a left adjoint. -/
instance instIsLeftAdjointIotaOfIsRightAdmissible (P : ObjectProperty C) [IsRightAdmissible P] :
    P.ι.IsLeftAdjoint := (isRightAdmissible_iff_isLeftAdjoint_ι P).mp inferInstance

/-- `P : ObjectProperty C` is **left admissible** if `P.ι` admits a left adjoint. -/
class IsLeftAdmissible (P : ObjectProperty C) : Prop where
  /-- Existence of a left adjoint to `P.ι`. -/
  exists_leftAdjoint : ∃ L : C ⥤ P.FullSubcategory, Nonempty (L ⊣ P.ι)

/-- Unfolding characterization of `IsLeftAdmissible`. -/
@[simp, grind =] theorem isLeftAdmissible_iff (P : ObjectProperty C) :
    P.IsLeftAdmissible ↔ ∃ L : C ⥤ P.FullSubcategory, Nonempty (L ⊣ P.ι) :=
  ⟨fun h ↦ h.exists_leftAdjoint, fun h ↦ ⟨h⟩⟩

/-- `P` is left admissible iff `P.ι.IsRightAdjoint`. -/
@[grind =] theorem isLeftAdmissible_iff_isRightAdjoint_ι (P : ObjectProperty C) :
    P.IsLeftAdmissible ↔ P.ι.IsRightAdjoint :=
  ⟨fun ⟨L, ⟨a⟩⟩ ↦ ⟨L, ⟨a⟩⟩, fun ⟨L, ⟨a⟩⟩ ↦ ⟨L, ⟨a⟩⟩⟩

/-- If `P` is left admissible, `P.ι` is a right adjoint. -/
instance instIsRightAdjointIotaOfIsLeftAdmissible (P : ObjectProperty C) [IsLeftAdmissible P] :
    P.ι.IsRightAdjoint := (isLeftAdmissible_iff_isRightAdjoint_ι P).mp inferInstance

/-- `P : ObjectProperty C` is **two-sided admissible** if it is right and left admissible. -/
class IsTwoSidedAdmissible (P : ObjectProperty C) : Prop extends
    P.IsRightAdmissible, P.IsLeftAdmissible

/-- Unfolding characterization of `IsTwoSidedAdmissible`. -/
@[simp, grind =] theorem isTwoSidedAdmissible_iff (P : ObjectProperty C) :
    P.IsTwoSidedAdmissible ↔ P.IsRightAdmissible ∧ P.IsLeftAdmissible :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ @IsTwoSidedAdmissible.mk _ _ P h.1 h.2⟩

section AdmissibleAdjointInstances

variable [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- Shift commutation structure on the right adjoint `P.ι.rightAdjoint` of a right admissible
shift-stable subcategory `P`. -/
@[instance_reducible] noncomputable instance instCommShiftIotaRightAdjoint
    (P : ObjectProperty C) [P.IsStableUnderShift ℤ] [P.IsRightAdmissible] :
    P.ι.rightAdjoint.CommShift ℤ :=
  (Adjunction.ofIsLeftAdjoint P.ι).rightAdjointCommShift ℤ

/-- Compatibility of `P.ι ⊣ P.ι.rightAdjoint` with `ℤ`-shifts. -/
instance instCommShiftOfIsLeftAdjoint (P : ObjectProperty C) [P.IsStableUnderShift ℤ]
    [P.IsRightAdmissible] :
    (Adjunction.ofIsLeftAdjoint P.ι).CommShift ℤ :=
  Adjunction.commShift_of_leftAdjoint _ ℤ

/-- Shift commutation structure on the left adjoint `P.ι.leftAdjoint` of a left admissible
shift-stable subcategory `P`. -/
@[instance_reducible] noncomputable instance instCommShiftIotaLeftAdjoint
    (P : ObjectProperty C) [P.IsStableUnderShift ℤ] [P.IsLeftAdmissible] :
    P.ι.leftAdjoint.CommShift ℤ :=
  (Adjunction.ofIsRightAdjoint P.ι).leftAdjointCommShift ℤ

/-- Compatibility of `P.ι.leftAdjoint ⊣ P.ι` with `ℤ`-shifts. -/
instance instCommShiftOfIsRightAdjoint (P : ObjectProperty C) [P.IsStableUnderShift ℤ]
    [P.IsLeftAdmissible] :
    (Adjunction.ofIsRightAdjoint P.ι).CommShift ℤ :=
  Adjunction.commShift_of_rightAdjoint _ ℤ

section Triangulated

variable [HasZeroObject C] [Pretriangulated C]

/-- The right adjoint `P.ι.rightAdjoint` of a right admissible triangulated subcategory `P` is a
triangulated functor. -/
instance instIsTriangulatedIotaRightAdjoint (P : ObjectProperty C) [P.IsTriangulated]
    [P.IsRightAdmissible] :
    P.ι.rightAdjoint.IsTriangulated :=
  (Adjunction.ofIsLeftAdjoint P.ι).isTriangulated_rightAdjoint

/-- The adjunction `P.ι ⊣ P.ι.rightAdjoint` of a right admissible triangulated subcategory `P` is
triangulated. -/
instance instIsTriangulatedOfIsLeftAdjoint (P : ObjectProperty C) [P.IsTriangulated]
    [P.IsRightAdmissible] :
    (Adjunction.ofIsLeftAdjoint P.ι).IsTriangulated :=
  Adjunction.IsTriangulated.mk' _

/-- The left adjoint `P.ι.leftAdjoint` of a left admissible triangulated subcategory `P` is a
triangulated functor. -/
instance instIsTriangulatedIotaLeftAdjoint (P : ObjectProperty C) [P.IsTriangulated]
    [P.IsLeftAdmissible] :
    P.ι.leftAdjoint.IsTriangulated :=
  (Adjunction.ofIsRightAdjoint P.ι).isTriangulated_leftAdjoint

/-- The adjunction `P.ι.leftAdjoint ⊣ P.ι` of a left admissible triangulated subcategory `P` is
triangulated. -/
instance instIsTriangulatedOfIsRightAdjoint (P : ObjectProperty C) [P.IsTriangulated]
    [P.IsLeftAdmissible] :
    (Adjunction.ofIsRightAdjoint P.ι).IsTriangulated :=
  Adjunction.IsTriangulated.mk'' _

end Triangulated

end AdmissibleAdjointInstances

/-- The right adjoint `P.ι.rightAdjoint` annihilates every object in `P.rightOrthogonal`. -/
theorem isZero_rightAdjoint_obj_of_rightOrthogonal [HasZeroMorphisms C]
    (P : ObjectProperty C) [P.IsRightAdmissible] {Y : C} (hY : P.rightOrthogonal Y) :
    IsZero (P.ι.rightAdjoint.obj Y) :=
  (IsZero.iff_id_eq_zero _).mpr <|
    ((Adjunction.ofIsLeftAdjoint P.ι).homEquiv _ _).symm.injective <| by
      rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, P.ι.map_zero, zero_comp]
      exact hY _ (P.ι.rightAdjoint.obj Y).property

/-- The left adjoint `P.ι.leftAdjoint` annihilates every object in `P.leftOrthogonal`. -/
theorem isZero_leftAdjoint_obj_of_leftOrthogonal [HasZeroMorphisms C]
    (P : ObjectProperty C) [P.IsLeftAdmissible] {X : C} (hX : P.leftOrthogonal X) :
    IsZero (P.ι.leftAdjoint.obj X) :=
  (IsZero.iff_id_eq_zero _).mpr <|
    ((Adjunction.ofIsRightAdjoint P.ι).homEquiv X _).injective <| by
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, P.ι.map_zero, comp_zero]
      exact hX _ (P.ι.leftAdjoint.obj X).property
end AdmissibleDefs
/-! ### 2. Semiorthogonal decompositions, unique functoriality, and adjoint projections -/
section SemiorthogonalDecomposition
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
/-- `(A, B)` forms a **semiorthogonal decomposition** $\mathcal{C} = \langle A, B \rangle$ if
semiorthogonal and every `X` decomposes as `BX ⟶ X ⟶ AX ⟶ BX⟦1⟧`. -/
class IsSemiorthogonalDecomposition (A B : ObjectProperty C) : Prop extends
    IsSemiorthogonalPair A B where
  /-- Every `X : C` admits a distinguished decomposition triangle `BX ⟶ X ⟶ AX ⟶ BX⟦1⟧`. -/
  exists_distTriang : ∀ X : C,
    ∃ (BX AX : C) (u : BX ⟶ X) (v : X ⟶ AX) (w : AX ⟶ BX⟦(1 : ℤ)⟧),
      B BX ∧ A AX ∧ Triangle.mk u v w ∈ distTriang C

/-- Unfolding characterization of `IsSemiorthogonalDecomposition`. -/
@[simp, grind =] theorem isSemiorthogonalDecomposition_iff (A B : ObjectProperty C) :
    IsSemiorthogonalDecomposition A B ↔ IsSemiorthogonalPair A B ∧
      ∀ X : C, ∃ (BX AX : C) (u : BX ⟶ X) (v : X ⟶ AX) (w : AX ⟶ BX⟦(1 : ℤ)⟧),
        B BX ∧ A AX ∧ Triangle.mk u v w ∈ distTriang C :=
  ⟨fun h ↦ ⟨h.toIsSemiorthogonalPair, h.exists_distTriang⟩, fun ⟨_, h₂⟩ ↦ ⟨h₂⟩⟩

/-- `(A, B)` is an SOD iff semiorthogonal and `B.extensionProduct A = ⊤`. -/
theorem isSemiorthogonalDecomposition_iff_extensionProduct_eq_top (A B : ObjectProperty C) :
    IsSemiorthogonalDecomposition A B ↔
      IsSemiorthogonalPair A B ∧ B.extensionProduct A = ⊤ := by
  rw [isSemiorthogonalDecomposition_iff, eq_top_iff]
  exact and_congr_right'
    ⟨fun h X _ ↦ let ⟨BX, AX, u, v, w, hB, hA, hT⟩ := h X; ⟨BX, AX, u, v, w, hT, hB, hA⟩,
     fun h X ↦ let ⟨BX, AX, u, v, w, hT, hB, hA⟩ := h X trivial; ⟨BX, AX, u, v, w, hB, hA, hT⟩⟩
section SodChoices
variable (A B : ObjectProperty C) [hAB : IsSemiorthogonalDecomposition A B] (X : C)
/-- Chosen right-component object $B_X \in \mathcal{B}$. -/
noncomputable def sodRightObj : C := (hAB.exists_distTriang X).choose

/-- Chosen left-component object $A_X \in \mathcal{A}$. -/
noncomputable def sodLeftObj : C := (hAB.exists_distTriang X).choose_spec.choose

/-- Chosen counit-side morphism $u_X : B_X \to X$ of the decomposition triangle of `X`. -/
noncomputable def sodCounitMor : sodRightObj A B X ⟶ X :=
  (hAB.exists_distTriang X).choose_spec.choose_spec.choose

/-- Chosen unit-side morphism $v_X : X \to A_X$ of the decomposition triangle of `X`. -/
noncomputable def sodUnitMor : X ⟶ sodLeftObj A B X :=
  (hAB.exists_distTriang X).choose_spec.choose_spec.choose_spec.choose

/-- Chosen connecting morphism $w_X : A_X \to B_X[1]$ of the decomposition triangle of `X`. -/
noncomputable def sodConnMor : sodLeftObj A B X ⟶ (sodRightObj A B X)⟦(1 : ℤ)⟧ :=
  (hAB.exists_distTriang X).choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- Chosen decomposition triangle `sodRightObj A B X ⟶ X ⟶ sodLeftObj A B X ⟶ ...` for `X`. -/
noncomputable def sodTriangle : Triangle C :=
  Triangle.mk (sodCounitMor A B X) (sodUnitMor A B X) (sodConnMor A B X)

/-- Unfolding identity for `sodTriangle A B X`. -/
theorem sodTriangle_def : sodTriangle A B X =
    Triangle.mk (sodCounitMor A B X) (sodUnitMor A B X) (sodConnMor A B X) := rfl

/-- The first object of `sodTriangle A B X` is `sodRightObj A B X`. -/
@[simp, grind =] theorem sodTriangle_obj₁ : (sodTriangle A B X).obj₁ = sodRightObj A B X := rfl

/-- The second object of `sodTriangle A B X` is `X`. -/
@[simp, grind =] theorem sodTriangle_obj₂ : (sodTriangle A B X).obj₂ = X := rfl

/-- The third object of `sodTriangle A B X` is `sodLeftObj A B X`. -/
@[simp, grind =] theorem sodTriangle_obj₃ : (sodTriangle A B X).obj₃ = sodLeftObj A B X := rfl

/-- The first morphism of `sodTriangle A B X` is `sodCounitMor A B X`. -/
@[simp, grind =] theorem sodTriangle_mor₁ : (sodTriangle A B X).mor₁ = sodCounitMor A B X := rfl

/-- The second morphism of `sodTriangle A B X` is `sodUnitMor A B X`. -/
@[simp, grind =] theorem sodTriangle_mor₂ : (sodTriangle A B X).mor₂ = sodUnitMor A B X := rfl

/-- The third morphism of `sodTriangle A B X` is `sodConnMor A B X`. -/
@[simp, grind =] theorem sodTriangle_mor₃ : (sodTriangle A B X).mor₃ = sodConnMor A B X := rfl

/-- `sodRightObj A B X` satisfies `B`. -/
theorem sodRightObj_prop : B (sodRightObj A B X) :=
  (hAB.exists_distTriang X).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1

/-- `sodLeftObj A B X` satisfies `A`. -/
theorem sodLeftObj_prop : A (sodLeftObj A B X) :=
  (hAB.exists_distTriang X).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1

/-- `sodTriangle A B X` is a distinguished triangle in `C`. -/
theorem sodTriangle_distinguished : sodTriangle A B X ∈ distTriang C :=
  (hAB.exists_distTriang X).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2
end SodChoices
section TriangleFunctoriality
variable (A B : ObjectProperty C) [IsSemiorthogonalPair A B]
  [IsStableUnderShift A ℤ] [IsStableUnderShift B ℤ]
/-- **Unique functoriality of decomposition triangles**: for shift-stable semiorthogonal `(A, B)`
and `T₁, T₂ ∈ distTriang C` with `B T₁.obj₁`, `A T₂.obj₃`, every `f : T₁.obj₂ ⟶ T₂.obj₂`
extends to a unique `φ : T₁ ⟶ T₂` with `φ.hom₂ = f`. -/
theorem existsUnique_triangleMorphism_of_isSemiorthogonalPair {T₁ T₂ : Triangle C}
    (hT₁ : T₁ ∈ distTriang C) (hT₂ : T₂ ∈ distTriang C) (hB₁ : B T₁.obj₁)
    (hA₂ : A T₂.obj₃) (f : T₁.obj₂ ⟶ T₂.obj₂) : ∃! φ : T₁ ⟶ T₂, φ.hom₂ = f := by
  have h0 : (T₁.mor₁ ≫ f) ≫ T₂.mor₂ = 0 :=
    Category.assoc T₁.mor₁ f T₂.mor₂ ▸ IsSemiorthogonalPair.eq_zero hB₁ hA₂ _
  obtain ⟨gB, hgB⟩ := Triangle.coyoneda_exact₂ T₂ hT₂ (T₁.mor₁ ≫ f) h0
  obtain ⟨gA, hgA₁, hgA₂⟩ := complete_distinguished_triangle_morphism T₁ T₂ hT₁ hT₂ gB f hgB
  refine ⟨Triangle.homMk T₁ T₂ gB f gA hgB hgA₁ hgA₂, rfl, fun ψ hψ ↦ ?_⟩; subst hψ
  have hgB_eq : ψ.hom₁ = gB := by
    have hd : (ψ.hom₁ - gB) ≫ T₂.mor₁ = 0 := by
      rw [Preadditive.sub_comp, ← ψ.comm₁, hgB, sub_self]
    obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₂ T₂.invRotate (inv_rot_of_distTriang T₂ hT₂) _ hd
    exact sub_eq_zero.mp (hk.trans ((hom_shift_eq_zero A B hB₁ hA₂ (-1) k) ▸ zero_comp))
  have hgA_eq : ψ.hom₃ = gA := by
    have hd : T₁.mor₂ ≫ (ψ.hom₃ - gA) = 0 := by
      rw [Preadditive.comp_sub, ψ.comm₂, hgA₁, sub_self]
    obtain ⟨k, hk⟩ := Triangle.yoneda_exact₃ T₁ hT₁ _ hd
    exact sub_eq_zero.mp (hk.trans ((shift_hom_eq_zero A B hB₁ hA₂ 1 k) ▸ comp_zero))
  ext <;> [exact hgB_eq; rfl; exact hgA_eq]

/-- Chosen unique triangle morphism `T₁ ⟶ T₂` extending `f : T₁.obj₂ ⟶ T₂.obj₂`. -/
noncomputable def sodTriangleMorphism {T₁ T₂ : Triangle C} (hT₁ : T₁ ∈ distTriang C)
    (hT₂ : T₂ ∈ distTriang C) (hB₁ : B T₁.obj₁) (hA₂ : A T₂.obj₃)
    (f : T₁.obj₂ ⟶ T₂.obj₂) : T₁ ⟶ T₂ :=
  (existsUnique_triangleMorphism_of_isSemiorthogonalPair A B hT₁ hT₂ hB₁ hA₂ f).choose

/-- The middle component of `sodTriangleMorphism` along `f` is `f`. -/
@[simp, grind =] theorem sodTriangleMorphism_hom₂ {T₁ T₂ : Triangle C}
    (hT₁ : T₁ ∈ distTriang C) (hT₂ : T₂ ∈ distTriang C) (hB₁ : B T₁.obj₁)
    (hA₂ : A T₂.obj₃) (f : T₁.obj₂ ⟶ T₂.obj₂) :
    (sodTriangleMorphism A B hT₁ hT₂ hB₁ hA₂ f).hom₂ = f :=
  (existsUnique_triangleMorphism_of_isSemiorthogonalPair A B hT₁ hT₂ hB₁ hA₂ f).choose_spec.1

/-- Uniqueness of `sodTriangleMorphism` among triangle morphisms extending `f`. -/
theorem eq_sodTriangleMorphism {T₁ T₂ : Triangle C} (hT₁ : T₁ ∈ distTriang C)
    (hT₂ : T₂ ∈ distTriang C) (hB₁ : B T₁.obj₁) (hA₂ : A T₂.obj₃)
    {f : T₁.obj₂ ⟶ T₂.obj₂} (ψ : T₁ ⟶ T₂) (hψ : ψ.hom₂ = f) :
    ψ = sodTriangleMorphism A B hT₁ hT₂ hB₁ hA₂ f :=
  (existsUnique_triangleMorphism_of_isSemiorthogonalPair A B hT₁ hT₂ hB₁ hA₂ f).choose_spec.2 ψ hψ

/-- The unique triangle morphism extending `𝟙 T.obj₂` is `𝟙 T`. -/
@[simp, grind =] theorem sodTriangleMorphism_id {T : Triangle C} (hT : T ∈ distTriang C)
    (hB : B T.obj₁) (hA : A T.obj₃) :
    sodTriangleMorphism A B hT hT hB hA (𝟙 T.obj₂) = 𝟙 T :=
  (eq_sodTriangleMorphism A B hT hT hB hA (𝟙 T) rfl).symm

/-- Functoriality of `sodTriangleMorphism` with respect to morphism composition. -/
@[grind =] theorem sodTriangleMorphism_comp {T₁ T₂ T₃ : Triangle C}
    (hT₁ : T₁ ∈ distTriang C) (hT₂ : T₂ ∈ distTriang C) (hT₃ : T₃ ∈ distTriang C)
    (hB₁ : B T₁.obj₁) (hB₂ : B T₂.obj₁) (hA₂ : A T₂.obj₃) (hA₃ : A T₃.obj₃)
    (f : T₁.obj₂ ⟶ T₂.obj₂) (g : T₂.obj₂ ⟶ T₃.obj₂) :
    sodTriangleMorphism A B hT₁ hT₃ hB₁ hA₃ (f ≫ g) =
      sodTriangleMorphism A B hT₁ hT₂ hB₁ hA₂ f ≫
        sodTriangleMorphism A B hT₂ hT₃ hB₂ hA₃ g :=
  (eq_sodTriangleMorphism A B hT₁ hT₃ hB₁ hA₃ _ (by simp)).symm

/-- Canonical isomorphism between decomposition triangles along `e : T₁.obj₂ ≅ T₂.obj₂`. -/
noncomputable def sodUniqueTriangleIso {T₁ T₂ : Triangle C} (hT₁ : T₁ ∈ distTriang C)
    (hT₂ : T₂ ∈ distTriang C) (hB₁ : B T₁.obj₁) (hA₁ : A T₁.obj₃)
    (hB₂ : B T₂.obj₁) (hA₂ : A T₂.obj₃) (e : T₁.obj₂ ≅ T₂.obj₂) : T₁ ≅ T₂ where
  hom := sodTriangleMorphism A B hT₁ hT₂ hB₁ hA₂ e.hom
  inv := sodTriangleMorphism A B hT₂ hT₁ hB₂ hA₁ e.inv
  hom_inv_id := by rw [← sodTriangleMorphism_comp A B, e.hom_inv_id, sodTriangleMorphism_id]
  inv_hom_id := by rw [← sodTriangleMorphism_comp A B, e.inv_hom_id, sodTriangleMorphism_id]

/-- The middle component of `(sodUniqueTriangleIso ... e).hom` is `e.hom`. -/
@[simp, grind =] theorem sodUniqueTriangleIso_hom_hom₂ {T₁ T₂ : Triangle C}
    (hT₁ : T₁ ∈ distTriang C) (hT₂ : T₂ ∈ distTriang C) (hB₁ : B T₁.obj₁)
    (hA₁ : A T₁.obj₃) (hB₂ : B T₂.obj₁) (hA₂ : A T₂.obj₃) (e : T₁.obj₂ ≅ T₂.obj₂) :
    (sodUniqueTriangleIso A B hT₁ hT₂ hB₁ hA₁ hB₂ hA₂ e).hom.hom₂ = e.hom :=
  sodTriangleMorphism_hom₂ A B hT₁ hT₂ hB₁ hA₂ e.hom

/-- The middle component of `(sodUniqueTriangleIso ... e).inv` is `e.inv`. -/
@[simp, grind =] theorem sodUniqueTriangleIso_inv_hom₂ {T₁ T₂ : Triangle C}
    (hT₁ : T₁ ∈ distTriang C) (hT₂ : T₂ ∈ distTriang C) (hB₁ : B T₁.obj₁)
    (hA₁ : A T₁.obj₃) (hB₂ : B T₂.obj₁) (hA₂ : A T₂.obj₃) (e : T₁.obj₂ ≅ T₂.obj₂) :
    (sodUniqueTriangleIso A B hT₁ hT₂ hB₁ hA₁ hB₂ hA₂ e).inv.hom₂ = e.inv :=
  sodTriangleMorphism_hom₂ A B hT₂ hT₁ hB₂ hA₁ e.inv

/-- **Canonical uniqueness of decomposition triangles over `𝟙 X`**: any two decomposition
triangles with `T₁.obj₂ = T₂.obj₂` admit a unique triangle isomorphism extending `eqToHom h₂`. -/
theorem existsUnique_triangleIso_of_isSemiorthogonalPair {T₁ T₂ : Triangle C}
    (hT₁ : T₁ ∈ distTriang C) (hT₂ : T₂ ∈ distTriang C) (hB₁ : B T₁.obj₁)
    (hA₁ : A T₁.obj₃) (hB₂ : B T₂.obj₁) (hA₂ : A T₂.obj₃) (h₂ : T₁.obj₂ = T₂.obj₂) :
    ∃! Φ : T₁ ≅ T₂, Φ.hom.hom₂ = eqToHom h₂ :=
  ⟨sodUniqueTriangleIso A B hT₁ hT₂ hB₁ hA₁ hB₂ hA₂ (eqToIso h₂), by simp,
    fun Φ hΦ ↦ Iso.ext (eq_sodTriangleMorphism A B hT₁ hT₂ hB₁ hA₂ Φ.hom hΦ)⟩
end TriangleFunctoriality
section ProjFunctors
variable (A B : ObjectProperty C) [ObjectProperty.IsTriangulated A]
  [ObjectProperty.IsTriangulated B] [IsSemiorthogonalDecomposition A B]
/-- The left projection functor $\pi_{\mathcal{A}} : \mathcal{C} \to \mathcal{A}$. -/
noncomputable def sodLeftProj : C ⥤ A.FullSubcategory where
  obj X := ⟨sodLeftObj A B X, sodLeftObj_prop A B X⟩
  map {X Y} f := homMk (sodTriangleMorphism A B (sodTriangle_distinguished A B X)
    (sodTriangle_distinguished A B Y) (sodRightObj_prop A B X) (sodLeftObj_prop A B Y) f).hom₃
  map_id _ := A.hom_ext <| congrArg TriangleMorphism.hom₃ (sodTriangleMorphism_id A B _ _ _)
  map_comp {X Y Z} f g := A.hom_ext <| congrArg TriangleMorphism.hom₃
    (sodTriangleMorphism_comp A B (sodTriangle_distinguished A B X)
      (sodTriangle_distinguished A B Y) (sodTriangle_distinguished A B Z) _ _ _ _ f g)

/-- The right projection functor $\pi_{\mathcal{B}} : \mathcal{C} \to \mathcal{B}$. -/
noncomputable def sodRightProj : C ⥤ B.FullSubcategory where
  obj X := ⟨sodRightObj A B X, sodRightObj_prop A B X⟩
  map {X Y} f := homMk (sodTriangleMorphism A B (sodTriangle_distinguished A B X)
    (sodTriangle_distinguished A B Y) (sodRightObj_prop A B X) (sodLeftObj_prop A B Y) f).hom₁
  map_id _ := B.hom_ext <| congrArg TriangleMorphism.hom₁ (sodTriangleMorphism_id A B _ _ _)
  map_comp {X Y Z} f g := B.hom_ext <| congrArg TriangleMorphism.hom₁
    (sodTriangleMorphism_comp A B (sodTriangle_distinguished A B X)
      (sodTriangle_distinguished A B Y) (sodTriangle_distinguished A B Z) _ _ _ _ f g)

/-- The underlying object of `(sodLeftProj A B).obj X` is `sodLeftObj A B X`. -/
@[simp, grind =] theorem sodLeftProj_obj_obj (X : C) :
    ((sodLeftProj A B).obj X).obj = sodLeftObj A B X := rfl

/-- The underlying object of `(sodRightProj A B).obj X` is `sodRightObj A B X`. -/
@[simp, grind =] theorem sodRightProj_obj_obj (X : C) :
    ((sodRightProj A B).obj X).obj = sodRightObj A B X := rfl

/-- Underlying morphism of `(sodLeftProj A B).map f` via `sodTriangleMorphism`. -/
@[simp, grind =] theorem sodLeftProj_map_hom {X Y : C} (f : X ⟶ Y) :
    ((sodLeftProj A B).map f).hom = (sodTriangleMorphism A B (sodTriangle_distinguished A B X)
      (sodTriangle_distinguished A B Y) (sodRightObj_prop A B X) (sodLeftObj_prop A B Y) f).hom₃ :=
  rfl

/-- Underlying morphism of `(sodRightProj A B).map f` via `sodTriangleMorphism`. -/
@[simp, grind =] theorem sodRightProj_map_hom {X Y : C} (f : X ⟶ Y) :
    ((sodRightProj A B).map f).hom = (sodTriangleMorphism A B (sodTriangle_distinguished A B X)
      (sodTriangle_distinguished A B Y) (sodRightObj_prop A B X) (sodLeftObj_prop A B Y) f).hom₁ :=
  rfl

/-- Naturality of `sodUnitMor A B` along any morphism `f : X ⟶ Y`. -/
@[reassoc] theorem sodUnitMor_naturality {X Y : C} (f : X ⟶ Y) :
    sodUnitMor A B X ≫ A.ι.map ((sodLeftProj A B).map f) = f ≫ sodUnitMor A B Y := by
  let hX := sodTriangle_distinguished A B X; let hY := sodTriangle_distinguished A B Y
  exact (sodTriangleMorphism A B hX hY (sodRightObj_prop A B X) (sodLeftObj_prop A B Y)
    f).comm₂.trans (congrArg (· ≫ sodUnitMor A B Y) (sodTriangleMorphism_hom₂ A B hX hY _ _ f))

/-- Naturality of `sodCounitMor A B` along any morphism `f : X ⟶ Y`. -/
@[reassoc] theorem sodCounitMor_naturality {X Y : C} (f : X ⟶ Y) :
    B.ι.map ((sodRightProj A B).map f) ≫ sodCounitMor A B Y = sodCounitMor A B X ≫ f := by
  let hX := sodTriangle_distinguished A B X; let hY := sodTriangle_distinguished A B Y
  exact (sodTriangleMorphism A B hX hY (sodRightObj_prop A B X) (sodLeftObj_prop A B Y)
    f).comm₁.symm.trans
    (congrArg (sodCounitMor A B X ≫ ·) (sodTriangleMorphism_hom₂ A B hX hY _ _ f))

/-- Precomposition with `sodUnitMor A B X` is bijective on `((sodLeftProj A B).obj X ⟶ Y)`. -/
theorem sodUnitMor_precomp_bijective (X : C) (Y : A.FullSubcategory) :
    Function.Bijective (fun g : (sodLeftProj A B).obj X ⟶ Y ↦
      sodUnitMor A B X ≫ A.ι.map g) := by
  refine ⟨fun g₁ g₂ hg ↦ A.hom_ext ?_, fun h ↦ ?_⟩
  · have hd : (sodTriangle A B X).mor₂ ≫ (g₁.hom - g₂.hom : sodLeftObj A B X ⟶ Y.obj) = 0 :=
      (Preadditive.comp_sub _ _ _).trans (sub_eq_zero.mpr hg)
    obtain ⟨k, hk⟩ := Triangle.yoneda_exact₃ _ (sodTriangle_distinguished A B X) _ hd
    exact sub_eq_zero.mp
      (hk.trans ((shift_hom_eq_zero A B (sodRightObj_prop A B X) Y.property 1 k) ▸ comp_zero))
  · obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (sodTriangle_distinguished A B X) h
      (IsSemiorthogonalPair.eq_zero (sodRightObj_prop A B X) Y.property _)
    exact ⟨homMk g, hg.symm⟩

/-- Postcomposition with `sodCounitMor A B Y` is bijective on `(X ⟶ (sodRightProj A B).obj Y)`. -/
theorem sodCounitMor_postcomp_bijective (X : B.FullSubcategory) (Y : C) :
    Function.Bijective (fun g : X ⟶ (sodRightProj A B).obj Y ↦
      B.ι.map g ≫ sodCounitMor A B Y) := by
  refine ⟨fun g₁ g₂ hg ↦ B.hom_ext ?_, fun h ↦ ?_⟩
  · have hd : (g₁.hom - g₂.hom : X.obj ⟶ sodRightObj A B Y) ≫ (sodTriangle A B Y).mor₁ = 0 :=
      (Preadditive.sub_comp _ _ _).trans (sub_eq_zero.mpr hg)
    obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₂ (sodTriangle A B Y).invRotate
      (inv_rot_of_distTriang _ (sodTriangle_distinguished A B Y)) _ hd
    exact sub_eq_zero.mp
      (hk.trans ((hom_shift_eq_zero A B X.property (sodLeftObj_prop A B Y) (-1) k) ▸ zero_comp))
  · obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (sodTriangle_distinguished A B Y) h
      (IsSemiorthogonalPair.eq_zero X.property (sodLeftObj_prop A B Y) _)
    exact ⟨homMk g, hg.symm⟩

/-- The adjunction $\pi_{\mathcal{A}} \dashv \iota_{\mathcal{A}}$ of $\langle A, B \rangle$. -/
noncomputable def sodLeftAdjunction : sodLeftProj A B ⊣ A.ι := Adjunction.mkOfHomEquiv
  { homEquiv := fun X Y ↦ Equiv.ofBijective _ (sodUnitMor_precomp_bijective A B X Y)
    homEquiv_naturality_left_symm := fun {X' X Y} f g ↦ by
      let eX' := Equiv.ofBijective _ (sodUnitMor_precomp_bijective A B X' Y)
      let eX := Equiv.ofBijective _ (sodUnitMor_precomp_bijective A B X Y)
      refine eX'.injective ((eX'.apply_symm_apply (f ≫ g)).trans ((congrArg (f ≫ ·)
        (eX.apply_symm_apply g).symm).trans ((Category.assoc _ _ _).symm.trans ?_)))
      exact (congrArg (· ≫ A.ι.map (eX.symm g)) (sodUnitMor_naturality A B f).symm).trans
        ((Category.assoc _ _ _).trans (congrArg (sodUnitMor A B X' ≫ ·) (A.ι.map_comp _ _)).symm)
    homEquiv_naturality_right := fun f g ↦ (Category.assoc _ _ _).symm }

/-- The unit component of `sodLeftAdjunction A B` at `X` is `sodUnitMor A B X`. -/
@[simp, grind =] theorem sodLeftAdjunction_unit_app (X : C) :
    (sodLeftAdjunction A B).unit.app X = sodUnitMor A B X :=
  (Adjunction.mkOfHomEquiv_unit_app _ X).trans (Category.comp_id _)

/-- The adjunction $\iota_{\mathcal{B}} \dashv \pi_{\mathcal{B}}$ of $\langle A, B \rangle$. -/
noncomputable def sodRightAdjunction : B.ι ⊣ sodRightProj A B := Adjunction.mkOfHomEquiv
  { homEquiv := fun X Y ↦ (Equiv.ofBijective _ (sodCounitMor_postcomp_bijective A B X Y)).symm
    homEquiv_naturality_left_symm := fun f g ↦ Category.assoc _ _ _
    homEquiv_naturality_right := fun {X Y Y'} f g ↦ by
      let eY' := Equiv.ofBijective _ (sodCounitMor_postcomp_bijective A B X Y')
      let eY := Equiv.ofBijective _ (sodCounitMor_postcomp_bijective A B X Y)
      refine eY'.injective ((eY'.apply_symm_apply (f ≫ g)).trans ((congrArg (· ≫ g)
        (eY.apply_symm_apply f).symm).trans ((Category.assoc _ _ _).trans ?_)))
      exact (congrArg (B.ι.map (eY.symm f) ≫ ·) (sodCounitMor_naturality A B g).symm).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ sodCounitMor A B Y') (B.ι.map_comp _ _)).symm) }

/-- The counit component of `sodRightAdjunction A B` at `Y` is `sodCounitMor A B Y`. -/
@[simp, grind =] theorem sodRightAdjunction_counit_app (Y : C) :
    (sodRightAdjunction A B).counit.app Y = sodCounitMor A B Y :=
  (Adjunction.mkOfHomEquiv_counit_app _ Y).trans (Category.id_comp _)

/-- For $X \in \mathcal{A}$, $\pi_{\mathcal{B}}(\iota_{\mathcal{A}}(X))$ is a zero object. -/
theorem isZero_sodRightProj_iota_obj (X : A.FullSubcategory) :
    IsZero ((sodRightProj A B).obj (A.ι.obj X)) := by
  let Z := (sodRightProj A B).obj (A.ι.obj X)
  have hz : sodCounitMor A B (A.ι.obj X) = 0 :=
    IsSemiorthogonalPair.eq_zero Z.property X.property _
  exact (IsZero.iff_id_eq_zero Z).mpr ((sodCounitMor_postcomp_bijective A B Z (A.ι.obj X)).1
    ((hz ▸ comp_zero).trans (hz ▸ comp_zero).symm))

/-- For $Y \in \mathcal{B}$, $\pi_{\mathcal{A}}(\iota_{\mathcal{B}}(Y))$ is a zero object. -/
theorem isZero_sodLeftProj_iota_obj (Y : B.FullSubcategory) :
    IsZero ((sodLeftProj A B).obj (B.ι.obj Y)) := by
  let Z := (sodLeftProj A B).obj (B.ι.obj Y)
  have hz : sodUnitMor A B (B.ι.obj Y) = 0 :=
    IsSemiorthogonalPair.eq_zero Y.property Z.property _
  exact (IsZero.iff_id_eq_zero Z).mpr ((sodUnitMor_precomp_bijective A B (B.ι.obj Y) Z).1
    ((hz ▸ zero_comp).trans (hz ▸ zero_comp).symm))

include B in
/-- In $\mathcal{C} = \langle \mathcal{A}, \mathcal{B} \rangle$, `A` is left admissible. -/
theorem isLeftAdmissible_of_isSemiorthogonalDecomposition : A.IsLeftAdmissible :=
  ⟨sodLeftProj A B, ⟨sodLeftAdjunction A B⟩⟩

include A in
/-- In $\mathcal{C} = \langle \mathcal{A}, \mathcal{B} \rangle$, `B` is right admissible. -/
theorem isRightAdmissible_of_isSemiorthogonalDecomposition : B.IsRightAdmissible :=
  ⟨sodRightProj A B, ⟨sodRightAdjunction A B⟩⟩
end ProjFunctors
section OrthogonalAndThick
/-- **Orthogonal identification**: `B = A.leftOrthogonal` for iso-closed shift-stable `B`. -/
theorem eq_leftOrthogonal_of_isSemiorthogonalDecomposition (A B : ObjectProperty C)
    [IsClosedUnderIsomorphisms B] [IsStableUnderShift B ℤ] [IsSemiorthogonalDecomposition A B] :
    B = A.leftOrthogonal := by
  refine le_antisymm (le_leftOrthogonal_of_isSemiorthogonalPair A B) fun X hX ↦ ?_
  have hmono : Mono (sodConnMor A B X) := Triangle.mono₃ (sodTriangle A B X)
    (sodTriangle_distinguished A B X) (hX (sodUnitMor A B X) (sodLeftObj_prop A B X))
  have hsplit : IsSplitMono (sodConnMor A B X) := SplitMonoCategory.isSplitMono_of_mono _
  have hidA : 𝟙 (sodLeftObj A B X) = 0 := (IsSplitMono.id (sodConnMor A B X)).symm.trans
    ((shift_hom_eq_zero A B (sodRightObj_prop A B X) (sodLeftObj_prop A B X) 1
      (retraction (sodConnMor A B X))) ▸ comp_zero)
  have hiso : IsIso (sodCounitMor A B X) := (Triangle.isZero₃_iff_isIso₁ _
    (sodTriangle_distinguished A B X)).mp ((IsZero.iff_id_eq_zero _).mpr hidA)
  exact B.prop_of_iso (asIso (sodCounitMor A B X)) (sodRightObj_prop A B X)

/-- **Orthogonal identification**: `A = B.rightOrthogonal` for iso-closed `A`, shift-stable `B`. -/
theorem eq_rightOrthogonal_of_isSemiorthogonalDecomposition (A B : ObjectProperty C)
    [IsClosedUnderIsomorphisms A] [IsStableUnderShift B ℤ] [IsSemiorthogonalDecomposition A B] :
    A = B.rightOrthogonal := by
  refine le_antisymm (le_rightOrthogonal_of_isSemiorthogonalPair A B) fun X hX ↦ ?_
  have hepi : Epi (sodConnMor A B X) := Triangle.epi₃ (sodTriangle A B X)
    (sodTriangle_distinguished A B X) (hX (sodCounitMor A B X) (sodRightObj_prop A B X))
  have hsplit : IsSplitEpi (sodConnMor A B X) := SplitEpiCategory.isSplitEpi_of_epi _
  have hidB1 : 𝟙 ((sodRightObj A B X)⟦(1 : ℤ)⟧) = 0 :=
    (IsSplitEpi.id (sodConnMor A B X)).symm.trans
      ((shift_hom_eq_zero A B (sodRightObj_prop A B X) (sodLeftObj_prop A B X) 1
        (section_ (sodConnMor A B X))) ▸ zero_comp)
  have hZB : IsZero (sodRightObj A B X) := (IsZero.iff_id_eq_zero _).mpr
    (((shiftFunctor C (1 : ℤ)).map_eq_zero_iff).mp (by simpa using hidB1))
  have hiso : IsIso (sodUnitMor A B X) :=
    (Triangle.isZero₁_iff_isIso₂ _ (sodTriangle_distinguished A B X)).mp hZB
  exact A.prop_of_iso (asIso (sodUnitMor A B X)).symm (sodLeftObj_prop A B X)

/-- Left factor `A` of $\langle A, B \rangle$ is stable under retracts when iso-closed. -/
theorem isStableUnderRetracts_left_of_isSemiorthogonalDecomposition (A B : ObjectProperty C)
    [IsClosedUnderIsomorphisms A] [IsStableUnderShift B ℤ] [IsSemiorthogonalDecomposition A B] :
    A.IsStableUnderRetracts := eq_rightOrthogonal_of_isSemiorthogonalDecomposition A B ▸
  inferInstance

/-- Right factor `B` of $\langle A, B \rangle$ is stable under retracts when iso-closed. -/
theorem isStableUnderRetracts_right_of_isSemiorthogonalDecomposition (A B : ObjectProperty C)
    [IsClosedUnderIsomorphisms B] [IsStableUnderShift B ℤ] [IsSemiorthogonalDecomposition A B] :
    B.IsStableUnderRetracts := eq_leftOrthogonal_of_isSemiorthogonalDecomposition A B ▸
  inferInstance

/-- Left factor `A` of $\langle A, B \rangle$ is thick when isomorphism-closed and triangulated. -/
theorem isThick_left_of_isSemiorthogonalDecomposition (A B : ObjectProperty C)
    [IsClosedUnderIsomorphisms A] [ObjectProperty.IsTriangulated A] [IsStableUnderShift B ℤ]
    [IsSemiorthogonalDecomposition A B] : A.IsThick :=
  { toIsStableUnderRetracts := isStableUnderRetracts_left_of_isSemiorthogonalDecomposition A B }

/-- Right factor `B` of $\langle A, B \rangle$ is thick when isomorphism-closed and triangulated. -/
theorem isThick_right_of_isSemiorthogonalDecomposition (A B : ObjectProperty C)
    [IsClosedUnderIsomorphisms B] [ObjectProperty.IsTriangulated B]
    [IsSemiorthogonalDecomposition A B] : B.IsThick :=
  { toIsStableUnderRetracts := isStableUnderRetracts_right_of_isSemiorthogonalDecomposition A B }
end OrthogonalAndThick
section AdjointInstances
variable (A B : ObjectProperty C) [ObjectProperty.IsTriangulated A]
  [ObjectProperty.IsTriangulated B] [IsSemiorthogonalDecomposition A B]
/-- Canonical `CommShift ℤ` structure on `sodLeftProj A B`. -/
@[instance_reducible] noncomputable instance instCommShiftSodLeftProj :
    (sodLeftProj A B).CommShift ℤ := (sodLeftAdjunction A B).leftAdjointCommShift ℤ

/-- Compatibility of `sodLeftAdjunction A B` with `ℤ`-shifts. -/
instance instCommShiftSodLeftAdjunction : (sodLeftAdjunction A B).CommShift ℤ :=
  (sodLeftAdjunction A B).commShift_of_rightAdjoint ℤ

/-- `sodLeftProj A B` is a triangulated functor. -/
instance instIsTriangulatedSodLeftProj : (sodLeftProj A B).IsTriangulated :=
  (sodLeftAdjunction A B).isTriangulated_leftAdjoint

/-- Canonical `CommShift ℤ` structure on `sodRightProj A B`. -/
@[instance_reducible] noncomputable instance instCommShiftSodRightProj :
    (sodRightProj A B).CommShift ℤ := (sodRightAdjunction A B).rightAdjointCommShift ℤ

/-- Compatibility of `sodRightAdjunction A B` with `ℤ`-shifts. -/
instance instCommShiftSodRightAdjunction : (sodRightAdjunction A B).CommShift ℤ :=
  (sodRightAdjunction A B).commShift_of_leftAdjoint ℤ

/-- `sodRightProj A B` is a triangulated functor. -/
instance instIsTriangulatedSodRightProj : (sodRightProj A B).IsTriangulated :=
  (sodRightAdjunction A B).isTriangulated_rightAdjoint
section GrothendieckGroupSplitting
/-- Every full subcategory of a `w`-essentially small category is `w`-essentially small. -/
instance instEssentiallySmallFullSubcategory {D : Type u} [Category.{v} D] [EssentiallySmall.{w} D]
    (P : ObjectProperty D) : EssentiallySmall.{w} P.FullSubcategory :=
  essentiallySmall_of_fully_faithful.{w} P.ι
variable [CategoryTheory.EssentiallySmall.{w} C]
open TauCeti (TriangulatedK0)
/-- **Grothendieck group splitting**: $K_0^{\triangle}(A) \oplus K_0^{\triangle}(B) \simeq
K_0^{\triangle}(C)$ for essentially small `C` with $\mathcal{C} = \langle A, B \rangle$. -/
@[simps! apply symm_apply] noncomputable def sodGrothendieckGroupAddEquiv :
    (TriangulatedK0 A.FullSubcategory × TriangulatedK0 B.FullSubcategory) ≃+ TriangulatedK0 C where
  toFun p := TriangulatedK0.map A.ι p.1 + TriangulatedK0.map B.ι p.2
  invFun z := (TriangulatedK0.map (sodLeftProj A B) z, TriangulatedK0.map (sodRightProj A B) z)
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  left_inv := fun ⟨x, y⟩ ↦ by
    have hAA := (TriangulatedK0.map_comp A.ι (sodLeftProj A B)).symm.trans <|
      (TriangulatedK0.map_congr (F := A.ι ⋙ sodLeftProj A B) (F' := 𝟭 _)
        (fun X ↦ ⟨(asIso (sodLeftAdjunction A B).counit).app X⟩)).trans (TriangulatedK0.map_id _)
    have hBB := (TriangulatedK0.map_comp B.ι (sodRightProj A B)).symm.trans <|
      (TriangulatedK0.map_congr (F := B.ι ⋙ sodRightProj A B) (F' := 𝟭 _)
        (fun Y ↦ ⟨(asIso (sodRightAdjunction A B).unit).symm.app Y⟩)).trans
        (TriangulatedK0.map_id _)
    have hAB : (TriangulatedK0.map (sodRightProj A B)).comp (TriangulatedK0.map A.ι) = 0 :=
      TriangulatedK0.hom_ext fun X ↦ by
        simpa using TriangulatedK0.of_eq_zero_of_isZero (isZero_sodRightProj_iota_obj A B X)
    have hBA : (TriangulatedK0.map (sodLeftProj A B)).comp (TriangulatedK0.map B.ι) = 0 :=
      TriangulatedK0.hom_ext fun Y ↦ by
        simpa using TriangulatedK0.of_eq_zero_of_isZero (isZero_sodLeftProj_iota_obj A B Y)
    ext <;> simp only [map_add]
    · simpa using congrArg₂ (· + ·) (DFunLike.congr_fun hAA x) (DFunLike.congr_fun hBA y)
    · simpa using congrArg₂ (· + ·) (DFunLike.congr_fun hAB x) (DFunLike.congr_fun hBB y)
  right_inv z := DFunLike.congr_fun (f := (TriangulatedK0.map A.ι).comp
      (TriangulatedK0.map (sodLeftProj A B)) + (TriangulatedK0.map B.ι).comp
      (TriangulatedK0.map (sodRightProj A B))) (g := AddMonoidHom.id _)
    (TriangulatedK0.hom_ext fun X ↦ by
      simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, TriangulatedK0.map_of,
        AddMonoidHom.id_apply, ι_obj, sodLeftProj_obj_obj, sodRightProj_obj_obj]
      exact (add_comm _ _).trans
        (TriangulatedK0.of_distTriang (sodTriangle_distinguished A B X)).symm) z
end GrothendieckGroupSplitting
end AdjointInstances
/-! ### 3. Characterization of right and left admissibility -/
/-- Dual of `ObjectProperty.rightOrthogonal_obj₃_of_bijective`: if `T` is distinguished and
precomposition with `T.mor₂` is bijective on morphisms into a shift-stable property `P`, then
`T.obj₁ ∈ P.leftOrthogonal`. -/
theorem leftOrthogonal_obj₁_of_bijective (P : ObjectProperty C) [IsStableUnderShift P ℤ]
    (T : Triangle C) (hT : T ∈ distTriang C)
    (H : ∀ K, P K → Function.Bijective fun g : T.obj₃ ⟶ K ↦ T.mor₂ ≫ g) :
    P.leftOrthogonal T.obj₁ := by
  intro K φ hK
  have hvw : T.mor₂ ≫ T.mor₃ = 0 := comp_distTriang_mor_zero₂₃ T hT
  have h₀ : T.mor₂ ≫ (T.mor₃ ≫ φ⟦(1 : ℤ)⟧') = T.mor₂ ≫ 0 := by
    rw [← Category.assoc, hvw, zero_comp, comp_zero]
  have hφ : T.mor₃ ≫ φ⟦(1 : ℤ)⟧' = 0 := (H _ (P.le_shift (1 : ℤ) K hK)).1 h₀
  obtain ⟨ψ, hψ⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hT) (φ⟦(1 : ℤ)⟧') hφ
  let ψ' : T.obj₂⟦(1 : ℤ)⟧ ⟶ K⟦(1 : ℤ)⟧ := ψ
  obtain ⟨ψ₀, hψ₀⟩ := (shiftFunctor C (1 : ℤ)).map_surjective ψ'
  have h_un : φ = T.mor₁ ≫ (-ψ₀) := (shiftFunctor C (1 : ℤ)).map_injective <| by
    change φ⟦(1 : ℤ)⟧' = (-T.mor₁⟦(1 : ℤ)⟧') ≫ ψ' at hψ
    rw [hψ, ← hψ₀, Functor.map_comp, Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg]
  obtain ⟨χ, hχ⟩ := (H K hK).2 (-ψ₀)
  have huv : T.mor₁ ≫ T.mor₂ = 0 := comp_distTriang_mor_zero₁₂ T hT
  rw [h_un, ← hχ, ← Category.assoc, huv, zero_comp]
section SubcategoryIff
variable (P : ObjectProperty C) [ObjectProperty.IsTriangulated P]
/-- **Right admissibility iff SOD**: triangulated `P` is right admissible iff
$\mathcal{C} = \langle P^{\perp}, P \rangle$. -/
theorem isRightAdmissible_iff_isSemiorthogonalDecomposition :
    P.IsRightAdmissible ↔ IsSemiorthogonalDecomposition P.rightOrthogonal P := by
  refine ⟨fun ⟨R, ⟨adj⟩⟩ ↦ { exists_distTriang := fun X ↦ ?_ }, fun _ ↦
    isRightAdmissible_of_isSemiorthogonalDecomposition P.rightOrthogonal P⟩
  obtain ⟨QX, v, w, hT⟩ := distinguished_cocone_triangle (adj.counit.app X)
  refine ⟨P.ι.obj (R.obj X), QX, adj.counit.app X, v, w, (R.obj X).property,
    P.rightOrthogonal_obj₃_of_bijective (Triangle.mk (adj.counit.app X) v w) hT
      fun K hK ↦ ?_, hT⟩
  let K' : P.FullSubcategory := ⟨K, hK⟩
  refine ⟨fun f₁ f₂ hf ↦ congrArg P.ι.map ((adj.homEquiv K' X).symm.injective ?_),
    fun h ↦ ⟨P.ι.map ((adj.homEquiv K' X) h),
      (adj.homEquiv_counit K' X _).symm.trans ((adj.homEquiv K' X).symm_apply_apply h)⟩⟩
  exact (adj.homEquiv_counit K' X (homMk f₁)).trans
    (hf.trans (adj.homEquiv_counit K' X (homMk f₂)).symm)

/-- Right admissible triangulated `P` gives `IsSemiorthogonalDecomposition P.rightOrthogonal P`. -/
instance instIsSemiorthogonalDecompositionOfIsRightAdmissible [IsRightAdmissible P] :
    IsSemiorthogonalDecomposition P.rightOrthogonal P :=
  (isRightAdmissible_iff_isSemiorthogonalDecomposition P).mp inferInstance

/-- Right orthogonal `P.rightOrthogonal` of right admissible triangulated `P` is left admissible. -/
instance instIsLeftAdmissibleRightOrthogonal [IsRightAdmissible P] :
    P.rightOrthogonal.IsLeftAdmissible := isLeftAdmissible_of_isSemiorthogonalDecomposition _ P

/-- Double orthogonal ${}^{\perp}(P^{\perp}) = P$ for right admissible iso-closed `P`. -/
@[simp, grind =] theorem leftOrthogonal_rightOrthogonal_eq_self_of_isRightAdmissible
    [IsClosedUnderIsomorphisms P] [IsRightAdmissible P] : P.rightOrthogonal.leftOrthogonal = P :=
  (eq_leftOrthogonal_of_isSemiorthogonalDecomposition P.rightOrthogonal P).symm

/-- Every right admissible isomorphism-closed triangulated subcategory is thick. -/
instance instIsThickOfIsRightAdmissible [IsClosedUnderIsomorphisms P] [IsRightAdmissible P] :
    P.IsThick := isThick_right_of_isSemiorthogonalDecomposition P.rightOrthogonal P

/-- **Left admissibility iff SOD**: triangulated `P` is left admissible iff
$\mathcal{C} = \langle P, {}^{\perp}P \rangle$. -/
theorem isLeftAdmissible_iff_isSemiorthogonalDecomposition :
    P.IsLeftAdmissible ↔ IsSemiorthogonalDecomposition P P.leftOrthogonal := by
  refine ⟨fun ⟨L, ⟨adj⟩⟩ ↦ { exists_distTriang := fun X ↦ ?_ }, fun _ ↦
    isLeftAdmissible_of_isSemiorthogonalDecomposition P P.leftOrthogonal⟩
  obtain ⟨RX, u, w, hT⟩ := distinguished_cocone_triangle₁ (adj.unit.app X)
  refine ⟨RX, P.ι.obj (L.obj X), u, adj.unit.app X, w,
    leftOrthogonal_obj₁_of_bijective P (Triangle.mk u (adj.unit.app X) w) hT fun K hK ↦ ?_,
    (L.obj X).property, hT⟩
  let K' : P.FullSubcategory := ⟨K, hK⟩
  refine ⟨fun f₁ f₂ hf ↦ congrArg P.ι.map ((adj.homEquiv X K').injective ?_),
    fun h ↦ ⟨P.ι.map ((adj.homEquiv X K').symm h),
      (adj.homEquiv_unit X K' _).symm.trans ((adj.homEquiv X K').apply_symm_apply h)⟩⟩
  exact (adj.homEquiv_unit X K' (homMk f₁)).trans
    (hf.trans (adj.homEquiv_unit X K' (homMk f₂)).symm)

/-- Left admissible triangulated `P` gives `IsSemiorthogonalDecomposition P P.leftOrthogonal`. -/
instance instIsSemiorthogonalDecompositionOfIsLeftAdmissible [IsLeftAdmissible P] :
    IsSemiorthogonalDecomposition P P.leftOrthogonal :=
  (isLeftAdmissible_iff_isSemiorthogonalDecomposition P).mp inferInstance

/-- Left orthogonal `P.leftOrthogonal` of left admissible triangulated `P` is right admissible. -/
instance instIsRightAdmissibleLeftOrthogonal [IsLeftAdmissible P] :
    P.leftOrthogonal.IsRightAdmissible := isRightAdmissible_of_isSemiorthogonalDecomposition P _

/-- Double orthogonal $({}^{\perp}P)^{\perp} = P$ for left admissible isomorphism-closed `P`. -/
@[simp, grind =] theorem rightOrthogonal_leftOrthogonal_eq_self
    [IsClosedUnderIsomorphisms P] [IsLeftAdmissible P] : P.leftOrthogonal.rightOrthogonal = P :=
  (eq_rightOrthogonal_of_isSemiorthogonalDecomposition P P.leftOrthogonal).symm

/-- Every left admissible isomorphism-closed triangulated subcategory is thick. -/
instance instIsThickOfIsLeftAdmissible [IsClosedUnderIsomorphisms P] [IsLeftAdmissible P] :
    P.IsThick := isThick_left_of_isSemiorthogonalDecomposition P P.leftOrthogonal
end SubcategoryIff
/-! ### 4. Bondal–Kapranov categorical mutation equivalence -/
section MutationEquivalence
variable (P : ObjectProperty C) [ObjectProperty.IsTriangulated P] [IsTwoSidedAdmissible P]
/-- **Bondal–Kapranov left mutation functor** $\mathbb{L}_P : {}^{\perp}P \to P^{\perp}$. -/
noncomputable def leftMutationFunctor :
    P.leftOrthogonal.FullSubcategory ⥤ P.rightOrthogonal.FullSubcategory :=
  P.leftOrthogonal.ι ⋙ sodLeftProj P.rightOrthogonal P

/-- Unfolding identity for `leftMutationFunctor P`. -/
theorem leftMutationFunctor_def :
    leftMutationFunctor P = P.leftOrthogonal.ι ⋙ sodLeftProj P.rightOrthogonal P := rfl

/-- **Bondal–Kapranov right mutation functor** $\mathbb{R}_P : P^{\perp} \to {}^{\perp}P$. -/
noncomputable def rightMutationFunctor :
    P.rightOrthogonal.FullSubcategory ⥤ P.leftOrthogonal.FullSubcategory :=
  P.rightOrthogonal.ι ⋙ sodRightProj P P.leftOrthogonal

/-- Unfolding identity for `rightMutationFunctor P`. -/
theorem rightMutationFunctor_def :
    rightMutationFunctor P = P.rightOrthogonal.ι ⋙ sodRightProj P P.leftOrthogonal := rfl

/-- Underlying object of `(leftMutationFunctor P).obj X`. -/
@[simp, grind =] theorem leftMutationFunctor_obj_obj (X : P.leftOrthogonal.FullSubcategory) :
    ((leftMutationFunctor P).obj X).obj = sodLeftObj P.rightOrthogonal P X.obj := rfl

/-- Underlying object of `(rightMutationFunctor P).obj Y`. -/
@[simp, grind =] theorem rightMutationFunctor_obj_obj (Y : P.rightOrthogonal.FullSubcategory) :
    ((rightMutationFunctor P).obj Y).obj = sodRightObj P P.leftOrthogonal Y.obj := rfl

/-- Action of `leftMutationFunctor P` on morphisms. -/
@[simp, grind =] theorem leftMutationFunctor_map {X₁ X₂ : P.leftOrthogonal.FullSubcategory}
    (f : X₁ ⟶ X₂) : (leftMutationFunctor P).map f =
      (sodLeftProj P.rightOrthogonal P).map (P.leftOrthogonal.ι.map f) := rfl

/-- Action of `rightMutationFunctor P` on morphisms. -/
@[simp, grind =] theorem rightMutationFunctor_map {Y₁ Y₂ : P.rightOrthogonal.FullSubcategory}
    (g : Y₁ ⟶ Y₂) : (rightMutationFunctor P).map g =
      (sodRightProj P P.leftOrthogonal).map (P.rightOrthogonal.ι.map g) := rfl

/-- `leftMutationFunctor P` commutes with `ℤ`-shifts. -/
@[instance_reducible] noncomputable instance instCommShiftLeftMutationFunctor :
    (leftMutationFunctor P).CommShift ℤ :=
  inferInstanceAs ((P.leftOrthogonal.ι ⋙ sodLeftProj P.rightOrthogonal P).CommShift ℤ)

/-- `leftMutationFunctor P` is a triangulated functor. -/
instance instIsTriangulatedLeftMutationFunctor : (leftMutationFunctor P).IsTriangulated :=
  inferInstanceAs ((P.leftOrthogonal.ι ⋙ sodLeftProj P.rightOrthogonal P).IsTriangulated)

/-- Unit natural isomorphism $\mathrm{id} \xrightarrow{\sim} \mathbb{R}_P \circ \mathbb{L}_P$. -/
noncomputable def mutationUnitIso [IsClosedUnderIsomorphisms P] :
    𝟭 P.leftOrthogonal.FullSubcategory ≅ leftMutationFunctor P ⋙ rightMutationFunctor P :=
  NatIso.ofComponents
    (fun X ↦ P.leftOrthogonal.fullyFaithfulι.preimageIso <| Triangle.π₁.mapIso <|
      sodUniqueTriangleIso P P.leftOrthogonal
        (rot_of_distTriang _ (sodTriangle_distinguished P.rightOrthogonal P X.obj))
        (sodTriangle_distinguished P P.leftOrthogonal ((leftMutationFunctor P).obj X).obj)
        X.property ((P.prop_shift_iff_of_isStableUnderShift _ 1).mpr
          (sodRightObj_prop P.rightOrthogonal P X.obj))
        (sodRightObj_prop P P.leftOrthogonal _) (sodLeftObj_prop P P.leftOrthogonal _)
        (Iso.refl (sodLeftObj P.rightOrthogonal P X.obj)))
    (fun {X₁ X₂} f ↦ P.leftOrthogonal.hom_ext <| by
      let hD₁ := sodTriangle_distinguished P.rightOrthogonal P X₁.obj
      let hD₂ := sodTriangle_distinguished P.rightOrthogonal P X₂.obj
      let hMX₁ := sodTriangle_distinguished P P.leftOrthogonal
        ((leftMutationFunctor P).obj X₁).obj
      let hMX₂ := sodTriangle_distinguished P P.leftOrthogonal
        ((leftMutationFunctor P).obj X₂).obj
      let hML₂ := sodLeftObj_prop P P.leftOrthogonal ((leftMutationFunctor P).obj X₂).obj
      let φ := sodTriangleMorphism P.rightOrthogonal P hD₁ hD₂
        (sodRightObj_prop _ _ _) (sodLeftObj_prop _ _ _) f.hom
      let ψ₁ := sodTriangleMorphism P P.leftOrthogonal (rot_of_distTriang _ hD₁) hMX₁
        X₁.property (sodLeftObj_prop _ _ _) (𝟙 _)
      let ψ₂ := sodTriangleMorphism P P.leftOrthogonal (rot_of_distTriang _ hD₂) hMX₂
        X₂.property hML₂ (𝟙 _)
      let χ := sodTriangleMorphism P P.leftOrthogonal hMX₁ hMX₂
        (sodRightObj_prop _ _ _) hML₂ φ.hom₃
      have hL : ((rotate C).map φ ≫ ψ₂).hom₂ = φ.hom₃ := (congrArg (φ.hom₃ ≫ ·)
        (sodTriangleMorphism_hom₂ P P.leftOrthogonal _ _ _ _ _)).trans (Category.comp_id _)
      have hR : (ψ₁ ≫ χ).hom₂ = φ.hom₃ :=
        (congrArg (· ≫ χ.hom₂) (sodTriangleMorphism_hom₂ P P.leftOrthogonal _ _ _ _ _)).trans
          ((Category.id_comp _).trans (sodTriangleMorphism_hom₂ P P.leftOrthogonal _ _ _ _ _))
      have h_eq : ((rotate C).map φ ≫ ψ₂ :
          (sodTriangle P.rightOrthogonal P X₁.obj).rotate ⟶
            sodTriangle P P.leftOrthogonal ((leftMutationFunctor P).obj X₂).obj) = ψ₁ ≫ χ :=
        (eq_sodTriangleMorphism P P.leftOrthogonal (rot_of_distTriang _ hD₁) hMX₂ X₁.property hML₂
          ((rotate C).map φ ≫ ψ₂) hL).trans (eq_sodTriangleMorphism P P.leftOrthogonal
            (rot_of_distTriang _ hD₁) hMX₂ X₁.property hML₂ (ψ₁ ≫ χ) hR).symm
      exact (congrArg (· ≫ ψ₂.hom₁) (sodTriangleMorphism_hom₂ P.rightOrthogonal P hD₁ hD₂ _ _
        f.hom)).symm.trans (congrArg TriangleMorphism.hom₁ h_eq))

/-- Counit natural isomorphism $\mathbb{L}_P \circ \mathbb{R}_P \xrightarrow{\sim} \mathrm{id}$. -/
noncomputable def mutationCounitIso [IsClosedUnderIsomorphisms P] :
    rightMutationFunctor P ⋙ leftMutationFunctor P ≅ 𝟭 P.rightOrthogonal.FullSubcategory :=
  NatIso.ofComponents
    (fun Y ↦ P.rightOrthogonal.fullyFaithfulι.preimageIso <| Triangle.π₃.mapIso <|
      sodUniqueTriangleIso P.rightOrthogonal P
        (sodTriangle_distinguished P.rightOrthogonal P ((rightMutationFunctor P).obj Y).obj)
        (inv_rot_of_distTriang _ (sodTriangle_distinguished P P.leftOrthogonal Y.obj))
        (sodRightObj_prop _ _ _) (sodLeftObj_prop _ _ _)
        ((P.prop_shift_iff_of_isStableUnderShift _ (-1)).mpr
          (sodLeftObj_prop P P.leftOrthogonal Y.obj))
        Y.property (Iso.refl (sodRightObj P P.leftOrthogonal Y.obj)))
    (fun {Y₁ Y₂} g ↦ P.rightOrthogonal.hom_ext <| by
      let hD₁ := sodTriangle_distinguished P P.leftOrthogonal Y₁.obj
      let hD₂ := sodTriangle_distinguished P P.leftOrthogonal Y₂.obj
      let hMY₁ := sodTriangle_distinguished P.rightOrthogonal P
        ((rightMutationFunctor P).obj Y₁).obj
      let hMY₂ := sodTriangle_distinguished P.rightOrthogonal P
        ((rightMutationFunctor P).obj Y₂).obj
      let hMR₁ := sodRightObj_prop P.rightOrthogonal P ((rightMutationFunctor P).obj Y₁).obj
      let φ := sodTriangleMorphism P P.leftOrthogonal hD₁ hD₂
        (sodRightObj_prop _ _ _) (sodLeftObj_prop _ _ _) g.hom
      let ψ₁ := sodTriangleMorphism P.rightOrthogonal P hMY₁ (inv_rot_of_distTriang _ hD₁)
        hMR₁ Y₁.property (𝟙 _)
      let ψ₂ := sodTriangleMorphism P.rightOrthogonal P hMY₂ (inv_rot_of_distTriang _ hD₂)
        (sodRightObj_prop _ _ _) Y₂.property (𝟙 _)
      let χ := sodTriangleMorphism P.rightOrthogonal P hMY₁ hMY₂
        hMR₁ (sodLeftObj_prop _ _ _) φ.hom₁
      have hL : (χ ≫ ψ₂).hom₂ = φ.hom₁ :=
        (congrArg (· ≫ ψ₂.hom₂) (sodTriangleMorphism_hom₂ P.rightOrthogonal P _ _ _ _ _)).trans
          ((congrArg (φ.hom₁ ≫ ·) (sodTriangleMorphism_hom₂ P.rightOrthogonal P _ _ _ _ _)).trans
            (Category.comp_id _))
      have hR : (ψ₁ ≫ (invRotate C).map φ).hom₂ = φ.hom₁ := (congrArg (· ≫ φ.hom₁)
        (sodTriangleMorphism_hom₂ P.rightOrthogonal P _ _ _ _ _)).trans (Category.id_comp _)
      have h_eq : (χ ≫ ψ₂ :
          sodTriangle P.rightOrthogonal P ((rightMutationFunctor P).obj Y₁).obj ⟶
            (sodTriangle P P.leftOrthogonal Y₂.obj).invRotate) =
          ψ₁ ≫ (invRotate C).map φ :=
        (eq_sodTriangleMorphism P.rightOrthogonal P hMY₁ (inv_rot_of_distTriang _ hD₂) hMR₁
          Y₂.property (χ ≫ ψ₂) hL).trans (eq_sodTriangleMorphism P.rightOrthogonal P hMY₁
            (inv_rot_of_distTriang _ hD₂) hMR₁ Y₂.property (ψ₁ ≫ (invRotate C).map φ) hR).symm
      exact (congrArg TriangleMorphism.hom₃ h_eq).trans
        (congrArg (ψ₁.hom₃ ≫ ·) (sodTriangleMorphism_hom₂ P P.leftOrthogonal hD₁ hD₂ _ _ g.hom)))
section ClosedMutation
variable [IsClosedUnderIsomorphisms P]
/-- **Bondal–Kapranov mutation equivalence** ${}^{\perp}P \simeq P^{\perp}$. -/
@[simps functor inverse] noncomputable def mutationEquivalence :
    P.leftOrthogonal.FullSubcategory ≌ P.rightOrthogonal.FullSubcategory where
  functor := leftMutationFunctor P
  inverse := rightMutationFunctor P
  unitIso := Equivalence.adjointifyη (mutationUnitIso P) (mutationCounitIso P)
  counitIso := mutationCounitIso P
  functor_unitIso_comp := Equivalence.adjointify_η_ε (mutationUnitIso P) (mutationCounitIso P)

/-- `CommShift ℤ` on `(mutationEquivalence P).functor`. -/
@[instance_reducible] noncomputable instance instCommShiftMutationEquivalenceFunctor :
    (mutationEquivalence P).functor.CommShift ℤ := instCommShiftLeftMutationFunctor P

/-- Canonical `CommShift ℤ` structure on `rightMutationFunctor P` via `commShiftInverse`. -/
@[instance_reducible] noncomputable instance instCommShiftRightMutationFunctor :
    (rightMutationFunctor P).CommShift ℤ := (mutationEquivalence P).commShiftInverse ℤ

/-- `CommShift ℤ` on `(mutationEquivalence P).inverse`. -/
@[instance_reducible] noncomputable instance instCommShiftMutationEquivalenceInverse :
    (mutationEquivalence P).inverse.CommShift ℤ := instCommShiftRightMutationFunctor P

/-- Compatibility of `mutationEquivalence P` with `ℤ`-shifts. -/
noncomputable instance instCommShiftMutationEquivalence : (mutationEquivalence P).CommShift ℤ :=
  (mutationEquivalence P).commShift_of_functor ℤ

/-- `IsTriangulated` on `(mutationEquivalence P).functor`. -/
instance instIsTriangulatedMutationEquivalenceFunctor :
    (mutationEquivalence P).functor.IsTriangulated := instIsTriangulatedLeftMutationFunctor P

/-- `mutationEquivalence P` is a triangulated equivalence of pretriangulated categories. -/
instance instIsTriangulatedMutationEquivalence : (mutationEquivalence P).IsTriangulated :=
  Equivalence.IsTriangulated.mk' (mutationEquivalence P) inferInstance

/-- `rightMutationFunctor P` is a triangulated functor. -/
instance instIsTriangulatedRightMutationFunctor : (rightMutationFunctor P).IsTriangulated :=
  inferInstanceAs (mutationEquivalence P).inverse.IsTriangulated
end ClosedMutation
end MutationEquivalence
end SemiorthogonalDecomposition
/-! ### 5. Nontrivial positive and negative witnesses -/
section ProductDecomposition
variable (C D : Type*) [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* D] [Preadditive D]
  [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
/-- Semiorthogonal decomposition `C × D = ⟨C × {0}, {0} × D⟩` on `C × D`. -/
instance instIsSemiorthogonalDecompositionProdKernel : IsSemiorthogonalDecomposition
    (CategoryTheory.Prod.snd C D).kernel (CategoryTheory.Prod.fst C D).kernel where
  hom_eq_zero {_ _} hB hA f := Prod.hom_ext (hB.eq_of_src f.1 0) (hA.eq_of_tgt f.2 0)
  exists_distTriang X := ⟨((0 : C), X.2), (X.1, (0 : D)), ((0 : (0 : C) ⟶ X.1), 𝟙 X.2),
    (𝟙 X.1, (0 : X.2 ⟶ (0 : D))), 0, isZero_zero C, isZero_zero D,
    (TauCeti.mem_distTriang_prod_iff _).2
      ⟨(Triangle.distinguished_iff_of_isZero₁ _ (isZero_zero C)).2 (by dsimp; infer_instance),
        (Triangle.distinguished_iff_of_isZero₃ _ (isZero_zero D)).2 (by dsimp; infer_instance)⟩⟩

/-- Symmetric semiorthogonal decomposition `C × D = ⟨{0} × D, C × {0}⟩` on `C × D`. -/
instance instIsSemiorthogonalDecompositionProdKernelSwap : IsSemiorthogonalDecomposition
    (CategoryTheory.Prod.fst C D).kernel (CategoryTheory.Prod.snd C D).kernel where
  hom_eq_zero {_ _} hB hA f := Prod.hom_ext (hA.eq_of_tgt f.1 0) (hB.eq_of_src f.2 0)
  exists_distTriang X := ⟨(X.1, (0 : D)), ((0 : C), X.2), (𝟙 X.1, (0 : (0 : D) ⟶ X.2)),
    ((0 : X.1 ⟶ (0 : C)), 𝟙 X.2), 0, isZero_zero D, isZero_zero C,
    (TauCeti.mem_distTriang_prod_iff _).2
      ⟨(Triangle.distinguished_iff_of_isZero₃ _ (isZero_zero C)).2 (by dsimp; infer_instance),
        (Triangle.distinguished_iff_of_isZero₁ _ (isZero_zero D)).2 (by dsimp; infer_instance)⟩⟩

/-- On `C × D`, `(Prod.snd C D).kernel` ($C \times \{0\}$) is two-sided admissible. -/
instance instIsTwoSidedAdmissibleProdSndKernel :
    (CategoryTheory.Prod.snd C D).kernel.IsTwoSidedAdmissible :=
  (isTwoSidedAdmissible_iff _).mpr ⟨isRightAdmissible_of_isSemiorthogonalDecomposition
    (CategoryTheory.Prod.fst C D).kernel _, isLeftAdmissible_of_isSemiorthogonalDecomposition _
    (CategoryTheory.Prod.fst C D).kernel⟩

/-- On `C × D`, `(Prod.fst C D).kernel` ($\{0\} \times D$) is two-sided admissible. -/
instance instIsTwoSidedAdmissibleProdFstKernel :
    (CategoryTheory.Prod.fst C D).kernel.IsTwoSidedAdmissible :=
  (isTwoSidedAdmissible_iff _).mpr ⟨isRightAdmissible_of_isSemiorthogonalDecomposition
    (CategoryTheory.Prod.snd C D).kernel _, isLeftAdmissible_of_isSemiorthogonalDecomposition _
    (CategoryTheory.Prod.snd C D).kernel⟩
end ProductDecomposition
section ConcreteHomotopyWitnesses
/-- The degree-`0` single complex `ℤ[0]` in `K(Mod_ℤ)`. -/
noncomputable def intSingleZeroObj : HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) :=
  (HomotopyCategory.quotient (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)).obj
    ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj
      (ModuleCat.of ℤ ℤ))

/-- Unfolding identity for `intSingleZeroObj`. -/
theorem intSingleZeroObj_def : intSingleZeroObj = (HomotopyCategory.quotient (ModuleCat.{0} ℤ)
    (ComplexShape.up ℤ)).obj ((HomologicalComplex.single _ _ 0).obj (ModuleCat.of ℤ ℤ)) := rfl

/-- `intSingleZeroObj` is non-zero in `K(Mod_ℤ)`. -/
theorem not_isZero_intSingleZeroObj : ¬ IsZero intSingleZeroObj := fun h ↦
  not_subsingleton ℤ <| ModuleCat.isZero_of_iff_subsingleton.mp <|
    (HomotopyCategory.isZero_singleFunctor_obj_iff 0 (ModuleCat.of ℤ ℤ)).mp <|
      (HomotopyCategory.quotient_obj_singleFunctors_obj (ModuleCat.{0} ℤ) 0 _).symm ▸ h

/-- **Positive nontrivial witness**: on `H × H` (`H = K(Mod_ℤ)`), both two-sided admissible
factors contain non-zero objects. -/
theorem exists_nonZero_mem_prodKernel_intHomotopy :
    let H := HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)
    IsSemiorthogonalDecomposition (CategoryTheory.Prod.snd H H).kernel
      (CategoryTheory.Prod.fst H H).kernel ∧
      (CategoryTheory.Prod.snd H H).kernel.IsTwoSidedAdmissible ∧
      (∃ X, (CategoryTheory.Prod.snd H H).kernel X ∧ ¬ IsZero X) ∧
      (∃ Y, (CategoryTheory.Prod.fst H H).kernel Y ∧ ¬ IsZero Y) :=
  ⟨inferInstance, inferInstance, ⟨(intSingleZeroObj, 0), isZero_zero _, fun hZ ↦
    not_isZero_intSingleZeroObj ((CategoryTheory.Prod.fst _ _).map_isZero hZ)⟩,
    ⟨(0, intSingleZeroObj), isZero_zero _, fun hZ ↦
      not_isZero_intSingleZeroObj ((CategoryTheory.Prod.snd _ _).map_isZero hZ)⟩⟩

/-- **Negative nontrivial witness (`IsSemiorthogonalPair`)**: `(⊤, ⊤)` fails on `K(Mod_ℤ)`. -/
theorem not_isSemiorthogonalPair_top_intHomotopy : ¬ IsSemiorthogonalPair
    (⊤ : ObjectProperty (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ))) ⊤ :=
  fun h ↦ not_isZero_intSingleZeroObj
    ((IsZero.iff_id_eq_zero _).mpr (h.hom_eq_zero trivial trivial (𝟙 _)))

/-- **Negative nontrivial witness (`IsSemiorthogonalDecomposition`)**: `(IsZero, IsZero)` is a
semiorthogonal pair on `K(Mod_ℤ)` that fails to decompose `intSingleZeroObj`. -/
theorem not_isSemiorthogonalDecomposition_isZero_intHomotopy :
    let H := HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)
    IsSemiorthogonalPair (IsZero : ObjectProperty H) IsZero ∧
      ¬ IsSemiorthogonalDecomposition (IsZero : ObjectProperty H) IsZero :=
  ⟨⟨fun _ _ hB _ f ↦ hB.eq_of_src f 0⟩, fun h ↦ by
    obtain ⟨BX, AX, u, v, w, hB, hA, hT⟩ := h.exists_distTriang intSingleZeroObj
    have hiso : IsIso u := (Triangle.isZero₃_iff_isIso₁ _ hT).mp hA
    exact not_isZero_intSingleZeroObj (hB.of_iso (asIso u).symm)⟩

/-- Full subcategory of `K(Mod_ℚ)` of complexes with finite cohomological support. -/
def finCohomSupport : ObjectProperty (HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) :=
  fun X ↦ ({n : ℤ | ¬ IsZero ((HomotopyCategory.homologyFunctor
    (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) n).obj X)}).Finite

/-- Unfolding characterization of `finCohomSupport X`. -/
@[simp, grind =] theorem finCohomSupport_iff
    (X : HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)) : finCohomSupport X ↔
      ({n : ℤ | ¬ IsZero ((HomotopyCategory.homologyFunctor _ _ n).obj X)}).Finite := Iff.rfl

/-- `finCohomSupport` is closed under isomorphisms. -/
scoped instance instIsClosedUnderIsomorphismsFinCohomSupport :
    finCohomSupport.IsClosedUnderIsomorphisms where
  of_iso e hX := hX.subset fun n hn hYn ↦
    hn (hYn.of_iso ((HomotopyCategory.homologyFunctor _ _ n).mapIso e.symm))

/-- `finCohomSupport` is a triangulated subcategory of `K(Mod_ℚ)`. -/
scoped instance instIsTriangulatedFinCohomSupport : finCohomSupport.IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, Set.Finite.subset Set.finite_empty fun n hn ↦
    False.elim (hn ((HomotopyCategory.homologyFunctor _ _ n).map_isZero (isZero_zero _)))⟩
  toIsStableUnderShift := ⟨fun a ↦ ⟨fun X hX ↦ (hX.image (· - a)).subset fun n hn ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_image] at hn ⊢
    exact ⟨a + n, fun hm ↦ hn (hm.of_iso (((HomotopyCategory.homologyFunctor (ModuleCat.{0} ℚ)
      (ComplexShape.up ℤ) 0).shiftIso a n (a + n) rfl).app X)), by omega⟩⟩⟩
  toIsTriangulatedClosed₂ := IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ ↦
    (h₁.union h₃).subset fun n hn ↦ by
      by_contra hboth; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hboth
      exact hn (((HomotopyCategory.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)
        n).map_distinguished_exact T hT).isZero_of_both_zeros
        (hboth.1.eq_of_src _ _) (hboth.2.eq_of_tgt _ _))

private lemma finCohomSupport_single (n : ℤ) :
    finCohomSupport ((HomotopyCategory.quotient _ _).obj
      ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) n).obj
        (ModuleCat.of ℚ ℚ))) :=
  (Set.finite_singleton n).subset fun m hm ↦ by
    by_contra hmn
    exact hm <| (HomotopyCategory.quotient_obj_singleFunctors_obj (ModuleCat.{0} ℚ) n _).symm ▸
      CategoryTheory.Functor.kernel_homologyFunctor_singleFunctor_of_ne ℚ (ModuleCat.of ℚ ℚ)
        (Set.notMem_singleton_iff.mp hmn)

private lemma rightOrthogonal_finCohomSupport_eq_isZero :
    finCohomSupport.rightOrthogonal = IsZero := by
  refine le_antisymm (fun Y hY ↦ ?_) (fun Y hY X f _ ↦ hY.eq_of_tgt f 0)
  obtain ⟨K, rfl⟩ := Y.quotient_obj_surjective
  rw [HomotopyCategory.isZero_quotient_obj_iff_acyclic]; intro n
  rw [HomologicalComplex.exactAt_iff_isZero_homology]; by_contra hn
  have : Nontrivial (K.homology n) :=
    not_subsingleton_iff_nontrivial.mp (mt ModuleCat.isZero_iff_subsingleton.mpr hn)
  obtain ⟨x, hx0⟩ := exists_ne (0 : K.homology n)
  let Q1 : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  let φ_mod : Q1 ⟶ K.homology n := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ x)
  let ψ : Q1 ⟶ K.cycles n := Projective.factorThru φ_mod (K.homologyπ n)
  let f : (HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) n).obj Q1 ⟶ K :=
    HomologicalComplex.mkHomFromSingle (ψ ≫ K.iCycles n) (by simp)
  have hHf0 : HomologicalComplex.homologyMap f n = 0 := by
    have h0 := hY ((HomotopyCategory.quotient _ _).map f) (finCohomSupport_single n)
    simpa using (HomotopyCategory.homotopyOfEq f 0 (by simpa using h0)).homologyMap_eq n
  have hcyc : HomologicalComplex.cyclesMap f n =
      (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) n Q1).hom ≫ ψ := by
    rw [← cancel_mono (K.iCycles n), HomologicalComplex.cyclesMap_i, Category.assoc]
    have hfn : f.f n = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n Q1).hom ≫
        ψ ≫ K.iCycles n := by simp [f]
    rw [hfn, ← Category.assoc]; rfl
  have hφ0 : φ_mod = 0 := by
    rw [← cancel_epi (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) n Q1).hom,
      ← Projective.factorThru_comp φ_mod (K.homologyπ n), ← Category.assoc, ← hcyc,
      ← HomologicalComplex.homologyπ_naturality f n, hHf0, comp_zero, comp_zero]
  have hx1 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 hφ0) (1 : ℚ)
  change (1 : ℚ) • x = 0 at hx1; exact hx0 ((one_smul ℚ x).symm.trans hx1)

private lemma leftOrthogonal_finCohomSupport_eq_isZero :
    finCohomSupport.leftOrthogonal = IsZero := by
  refine le_antisymm (fun X hX ↦ ?_) (fun X hX Y f _ ↦ hX.eq_of_src f 0)
  obtain ⟨K, rfl⟩ := X.quotient_obj_surjective
  rw [HomotopyCategory.isZero_quotient_obj_iff_acyclic]; intro n
  rw [HomologicalComplex.exactAt_iff_isZero_homology]; by_contra hn
  have : Nontrivial (K.homology n) :=
    not_subsingleton_iff_nontrivial.mp (mt ModuleCat.isZero_iff_subsingleton.mpr hn)
  obtain ⟨x, hx0⟩ := exists_ne (0 : K.homology n)
  let Q1 : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  have hinj : Function.Injective ((K.homologyι n).hom ∘ₗ LinearMap.toSpanSingleton ℚ _ x) :=
    ((ModuleCat.mono_iff_injective (K.homologyι n)).mp inferInstance).comp
      (fun _ _ hab ↦ smul_left_injective ℚ hx0 hab)
  obtain ⟨g_lin, hg_lin⟩ :=
    LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hinj)
  let g_mod : K.opcycles n ⟶ Q1 := ModuleCat.ofHom g_lin
  let f : K ⟶ (HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) n).obj Q1 :=
    HomologicalComplex.mkHomToSingle (K.pOpcycles n ≫ g_mod)
      (fun i _ ↦ by rw [← Category.assoc, HomologicalComplex.d_pOpcycles, zero_comp])
  have hHf0 : HomologicalComplex.homologyMap f n = 0 := by
    have h0 := hX ((HomotopyCategory.quotient _ _).map f) (finCohomSupport_single n)
    simpa using (HomotopyCategory.homotopyOfEq f 0 (by simpa using h0)).homologyMap_eq n
  have hop : HomologicalComplex.opcyclesMap f n =
      g_mod ≫ (HomologicalComplex.singleObjOpcyclesSelfIso (ComplexShape.up ℤ) n Q1).hom := by
    rw [← cancel_epi (K.pOpcycles n), HomologicalComplex.p_opcyclesMap, ← Category.assoc]
    have hfn : f.f n = K.pOpcycles n ≫ g_mod ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n Q1).inv := by simp [f]
    rw [hfn, Category.assoc, Category.assoc]; rfl
  have h0' : K.homologyι n ≫ g_mod = 0 := by
    rw [← cancel_mono (HomologicalComplex.singleObjOpcyclesSelfIso (ComplexShape.up ℤ) n Q1).hom,
      Category.assoc, ← hop, ← HomologicalComplex.homologyι_naturality f n, hHf0, zero_comp,
      zero_comp]
  have h1 : g_lin ((K.homologyι n).hom x) = 1 := by simpa using LinearMap.congr_fun hg_lin (1 : ℚ)
  exact one_ne_zero (h1.symm.trans (LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 h0') x))

private def constRatComplex : CochainComplex (ModuleCat.{0} ℚ) ℤ :=
  { X := fun _ ↦ ModuleCat.of ℚ ℚ, d := fun _ _ ↦ 0, shape := fun _ _ _ ↦ rfl,
    d_comp_d' := fun _ _ _ _ _ ↦ comp_zero }

private lemma not_finCohomSupport_constRatComplex :
    ¬ finCohomSupport ((HomotopyCategory.quotient _ _).obj constRatComplex) := fun hfin ↦ by
  have huniv : {n : ℤ | ¬ IsZero ((HomotopyCategory.homologyFunctor _ _ n).obj
      ((HomotopyCategory.quotient _ _).obj constRatComplex))} = Set.univ := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; intro hZ
    exact not_subsingleton ℚ <| ModuleCat.isZero_of_iff_subsingleton.mp <|
      (hZ.of_iso ((HomotopyCategory.homologyFunctorFactors _ _ n).app constRatComplex).symm).of_iso
        (constRatComplex.XIsoHomologyOfDEqZero n rfl rfl)
  rw [finCohomSupport_iff, huniv] at hfin; exact Set.infinite_univ hfin

/-- **Negative witness (`IsRightAdmissible`)**: `finCohomSupport` fails on `K(Mod_ℚ)`. -/
theorem not_isRightAdmissible_finCohomSupport :
    ¬ finCohomSupport.IsRightAdmissible := fun hR ↦ by
  have heq : ObjectProperty.leftOrthogonal IsZero = finCohomSupport :=
    rightOrthogonal_finCohomSupport_eq_isZero ▸
      @leftOrthogonal_rightOrthogonal_eq_self_of_isRightAdmissible _ _ _ _ _ _ _
        finCohomSupport _ _ hR
  exact not_finCohomSupport_constRatComplex (heq ▸ fun _ f hZ ↦ hZ.eq_of_tgt f 0)

/-- **Negative witness (`IsLeftAdmissible`)**: `finCohomSupport` fails on `K(Mod_ℚ)`. -/
theorem not_isLeftAdmissible_finCohomSupport :
    ¬ finCohomSupport.IsLeftAdmissible := fun hL ↦ by
  have heq : ObjectProperty.rightOrthogonal IsZero = finCohomSupport :=
    leftOrthogonal_finCohomSupport_eq_isZero ▸
      @rightOrthogonal_leftOrthogonal_eq_self _ _ _ _ _ _ _ finCohomSupport _ _ hL
  exact not_finCohomSupport_constRatComplex (heq ▸ fun _ f hZ ↦ hZ.eq_of_src f 0)

/-- **Negative witness (`IsTwoSidedAdmissible`)**: `finCohomSupport` fails on `K(Mod_ℚ)`. -/
theorem not_isTwoSidedAdmissible_finCohomSupport : ¬ finCohomSupport.IsTwoSidedAdmissible :=
  fun h ↦ not_isRightAdmissible_finCohomSupport h.toIsRightAdmissible
end ConcreteHomotopyWitnesses
end CategoryTheory.ObjectProperty
